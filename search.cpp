// search.cpp: looks for large sets of points in the n x n x n grid with no three on a straight line.
//
// The set is forced to have a chosen symmetry, so the search picks whole orbits of points, not single points.
// For a set S let
//     E(S) = -|S| + sum over all straight lines L of max(0, |S on L| - 2).
// Removing one point for each excess point on a line leaves a valid set with at least -E(S) points, so the
// search may pass through sets that break the rule. It is plain simulated annealing on E. At the end the best
// state is repaired, any free points are added, and every triple is checked.
//
// Build:   c++ -O3 -std=c++17 search.cpp -o search
// Use:     ./search n group sweeps runs seed output-file
//   group    diag   12 symmetries: all permutations of the axes, with and without reflection in the centre
//            tetra  24 symmetries: those of a regular tetrahedron placed in the cube
//            none   no symmetry
//   sweeps   length of one run, in thousands of passes over all the orbits
//   runs     number of runs, where run number k = 0, 1, 2, ... uses seed + k
// The best set found is written to the output file.
#include <climits>
#include <cmath>
#include <cstdint>
#include <map>

#include "grid.h"

// Calls f with every line that meets the grid in at least three points, given as a list of point numbers.
template <class F> static void forEachLine(F f) {
  const int m = (n - 1) / 2;  // longer steps leave room for only two points
  std::vector<int> line;
  for (int a = 0; a <= m; a++) for (int b = -m; b <= m; b++) for (int c = -m; c <= m; c++) {
    if (std::gcd(std::gcd(a, b), c) != 1) continue;
    if (a == 0 && (b < 0 || (b == 0 && c < 0))) continue;  // each direction once
    for (int i = 0; i < n * n * n; i++) {
      Point p = point(i);
      if (inside({p[0] - a, p[1] - b, p[2] - c})) continue;  // not the first point of its line
      line.clear();
      for (; inside(p); p = {p[0] + a, p[1] + b, p[2] + c}) line.push_back(number(p));
      if (line.size() >= 3) f(line);
    }
  }
}

// The images of point number i under the chosen group.
static std::vector<int> images(int i, const std::string &group) {
  if (group == "none") return {i};
  std::vector<int> result;
  const Point p = point(i);
  int axis[3] = {0, 1, 2};
  do for (int flip = 0; flip < 8; flip++) {
    const int flips = (flip & 1) + (flip >> 1 & 1) + (flip >> 2);
    if (group == "diag" ? flips % 3 != 0 : flips % 2 != 0) continue;  // diag: none or all, tetra: none or two
    Point q;
    for (int k = 0; k < 3; k++) q[k] = flip >> k & 1 ? n - 1 - p[axis[k]] : p[axis[k]];
    result.push_back(number(q));
  } while (std::next_permutation(axis, axis + 3));
  return result;
}

struct Member { int orbit, count; };              // an orbit on a line, with the number of its points there
struct Line { int first, last, copies; bool simple; };  // members [first, last); simple: every count is 1
struct Visit { int line, count; };
struct Pair { uint16_t a, b, copies; };           // the two other orbits on a line with one point from each of three

struct Model {
  int orbits = 0, order = 1;
  std::vector<std::vector<int>> points;           // points of each orbit
  std::vector<Member> members;
  std::vector<Line> lines;                        // lines that look the same to the orbits are stored once
  std::vector<std::vector<Visit>> visits;         // the lines through each orbit
  std::vector<std::vector<Pair>> pairs;           // the same for lines with three single points, which are most of them
};

static Model makeModel(const std::string &group) {
  Model m;
  std::vector<int> orbitOf(n * n * n, -1);
  m.order = (int)images(0, group).size();
  for (int i = 0; i < n * n * n; i++) if (orbitOf[i] < 0) {
    std::vector<int> orbit;
    for (int j : images(i, group)) if (orbitOf[j] < 0) { orbitOf[j] = m.orbits; orbit.push_back(j); }
    m.points.push_back(orbit);
    m.orbits++;
  }
  std::map<std::vector<int>, int> kinds;          // the sorted list of orbits on a line, and how many lines have it
  forEachLine([&](const std::vector<int> &line) {
    std::vector<int> kind;
    for (int p : line) kind.push_back(orbitOf[p]);
    std::sort(kind.begin(), kind.end());
    kinds[kind]++;
  });
  m.visits.resize(m.orbits);
  m.pairs.resize(m.orbits);
  for (auto &[kind, copies] : kinds) {
    if (kind.size() == 3 && kind[0] != kind[1] && kind[1] != kind[2]) {
      for (int k = 0; k < 3; k++) m.pairs[kind[k]].push_back({(uint16_t)kind[(k + 1) % 3], (uint16_t)kind[(k + 2) % 3], (uint16_t)copies});
      continue;
    }
    Line line{(int)m.members.size(), 0, copies, true};
    for (size_t k = 0, next; k < kind.size(); k = next) {
      for (next = k; next < kind.size() && kind[next] == kind[k];) next++;
      const int count = (int)(next - k);
      m.members.push_back({kind[k], count});
      m.visits[kind[k]].push_back({(int)m.lines.size(), count});
      if (count > 1) line.simple = false;
    }
    line.last = (int)m.members.size();
    m.lines.push_back(line);
  }
  return m;
}

static int excess(int load) { return load > 2 ? load - 2 : 0; }

struct State {
  const Model &m;
  std::vector<int> in, load, change;              // change[i]: how E changes if orbit i is flipped
  int energy = 0;

  explicit State(const Model &model) : m(model), in(m.orbits), load(m.lines.size()), change((m.orbits + 15) / 16 * 16, INT_MAX) {
    for (int i = 0; i < m.orbits; i++) {
      change[i] = -(int)m.points[i].size();
      for (auto &v : m.visits[i]) change[i] += m.lines[v.line].copies * excess(v.count);
    }
  }

  void flip(int i) {
    const int sign = in[i] ? -1 : 1, own = change[i];
    energy += own;
    for (auto &p : m.pairs[i]) {  // here the excess is simply the product of the three
      const int a = in[p.a], b = in[p.b], step = sign * p.copies;
      change[p.a] += step * b * (1 - 2 * a);
      change[p.b] += step * a * (1 - 2 * b);
    }
    for (auto &v : m.visits[i]) {
      const Line &line = m.lines[v.line];
      const int before = load[v.line], after = before + sign * v.count;
      load[v.line] = after;
      const Member *a = m.members.data() + line.first, *b = m.members.data() + line.last;
      if (line.simple) {  // only the steps between 1 and 2 and between 2 and 3 points matter
        const int low = std::min(before, after), step = sign * line.copies;
        if (low == 1) for (; a < b; a++) change[a->orbit] += step * (1 - in[a->orbit]);
        if (low == 2) for (; a < b; a++) change[a->orbit] -= step * in[a->orbit];
      } else for (; a < b; a++) {
        const int c = in[a->orbit] ? -a->count : a->count;
        change[a->orbit] += line.copies * (excess(after + c) - excess(after) - excess(before + c) + excess(before));
      }
    }
    in[i] ^= 1;
    change[i] = -own;
  }
};

// One annealing run. Returns the best state as a list of points.
static std::vector<int> anneal(const Model &m, long sweeps, Random &random) {
  const double hot = 0.24 * m.order, cold = 0.14 * m.order;
  const int steps = 200, never = INT_MIN;
  State s(m);
  std::vector<int> best = s.in, limit(1 << 16);
  int bestEnergy = 0;
  for (int t = 0; t < steps; t++) {
    const double temperature = hot * std::pow(cold / hot, t / (steps - 1.0));
    // A flip that raises E by c is accepted with probability exp(-c / T), that is when c <= -T log(u).
    // Half of the limits are "never", so each sweep looks at a random half of the orbits.
    for (int &x : limit) {
      const double u = ((random() >> 11) + 1) * 0x1.0p-53;
      x = random() & 1 ? never : (int)(-temperature * std::log(u));
    }
    for (long k = 0; k < sweeps / steps; k++) {
      const int *lim = limit.data() + random() % (limit.size() - s.change.size());
      for (int b = 0; b < m.orbits; b += 16) {
        int any = 0;
        for (int i = b; i < b + 16; i++) any |= s.change[i] <= lim[i];
        if (any) for (int i = b; i < b + 16; i++) if (s.change[i] <= lim[i]) {
          s.flip(i);
          if (s.energy < bestEnergy) { bestEnergy = s.energy; best = s.in; }
        }
      }
    }
  }
  std::vector<int> set;
  for (int i = 0; i < m.orbits; i++) if (best[i]) set.insert(set.end(), m.points[i].begin(), m.points[i].end());
  return set;
}

int main(int argc, char **argv) {
  if (argc != 7) {
    std::fprintf(stderr, "use: ./search n group sweeps runs seed output-file   (group: diag, tetra or none)\n");
    return 2;
  }
  n = std::atoi(argv[1]);
  const std::string group = argv[2];
  const long sweeps = std::atol(argv[3]) * 1000;
  const int runs = std::atoi(argv[4]);
  const unsigned long seed = std::strtoul(argv[5], nullptr, 10);
  if (n < 3 || n > 31 || sweeps < 1000 || runs < 1 || (group != "diag" && group != "tetra" && group != "none")) {
    std::fprintf(stderr, "bad argument: n must be 3 to 31, sweeps and runs at least 1, group diag, tetra or none\n");
    return 2;
  }
  const Model model = makeModel(group);
  size_t record = 0;
  for (int k = 0; k < runs; k++) {
    Random random(seed + k);
    std::vector<int> points = anneal(model, sweeps, random), best;
    for (int attempt = 0; attempt < 20; attempt++) {
      shuffle(points, random);
      PointSet set;
      for (int i : points) set.add(i);
      set.repair();
      set.fill(random);
      if (set.points.size() > best.size()) best = set.points;
    }
    std::printf("seed %lu: %zu points\n", seed + k, best.size());
    std::fflush(stdout);
    if (best.size() <= record) continue;
    record = best.size();
    write(argv[6], best, "./search " + std::to_string(n) + " " + group + " " + std::to_string(sweeps / 1000) + " 1 " + std::to_string(seed + k) + " out.txt");
  }
}
