// quadric.cpp: makes sets with no three points on a line from curved surfaces modulo a prime.
//
// Let p be an odd prime, and let a, b, c be numbers such that -abc is not a square modulo p. These two surfaces
// have no three points on a line, not even when the lines are taken modulo p:
//     paraboloid    a x^2 + b y^2 + z = 0          (here c = 1)       p^2 points
//     sphere        a x^2 + b y^2 + c z^2 = 1                         p^2 - p points
// The set for n = p is known. Here n and p can differ. If n < p, the program keeps the part of the surface that
// lands in the grid. If n > p, it repeats the surface with period p and then removes points until no three are on
// a line. In both cases it ends by adding free points in random order.
//
// Half of the tries keep the axes and put the centre of the surface in the centre of the cube, which makes the set
// symmetric. The other half mix the axes at random, which gives another set without three on a line. For n < p
// they also move the grid along one axis at a time, with any step length modulo p, to where it catches the most points.
//
// Build:   c++ -O3 -std=c++17 quadric.cpp -o quadric
// Use:     ./quadric n p tries seed output-file       (try number k = 0, 1, 2, ... uses seed + k)
#include "grid.h"

struct Axis {
  std::vector<int> value;     // the value of each surface point along this axis, modulo p
  std::vector<int> position;  // position[v]: the coordinate given to the value v, from 0 to p - 1

  void place(int start, int step) {
    const int p = (int)position.size();
    for (int i = 0; i < p; i++) position[(start + i * step) % p] = i;
  }
  int at(size_t i) const { return position[value[i]]; }
};

static std::vector<Point> makeSurface(int p, bool sphere, Random &random) {
  std::vector<char> square(p);
  for (int i = 0; i < p; i++) square[i * i % p] = 1;
  int a, b, c;
  do {
    a = 1 + (int)(random() % (p - 1));
    b = 1 + (int)(random() % (p - 1));
    c = sphere ? 1 + (int)(random() % (p - 1)) : 1;
  } while (square[(p - a * b % p * c % p) % p]);
  std::vector<Point> points;
  for (int x = 0; x < p; x++) for (int y = 0; y < p; y++) for (int z = 0; z < p; z++)
    if ((a * x * x + b * y * y + (sphere ? c * z * z - 1 : z)) % p == 0) points.push_back({x, y, z});
  return points;
}

static PointSet attempt(int p, Random &random) {
  const bool sphere = random() & 1, centred = random() & 1;
  const std::vector<Point> surface = makeSurface(p, sphere, random);
  int m[3][3] = {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}, determinant = 1;
  if (!centred) do {
    for (auto &row : m) for (int &x : row) x = (int)(random() % p);
    determinant = 0;
    for (int i = 0, j = 1, k = 2; i < 3; j = k, k = i++) determinant += m[0][i] * (m[1][j] * m[2][k] - m[1][k] * m[2][j]);
  } while (determinant % p == 0);

  Axis axis[3];
  const int centre = (n - 1) * (p + 1) / 2 % p;  // half of n - 1 modulo p
  for (int k = 0; k < 3; k++) {
    axis[k].position.resize(p);
    for (auto &q : surface) axis[k].value.push_back((m[k][0] * q[0] + m[k][1] * q[1] + m[k][2] * q[2]) % p);
    if (!centred || (k == 2 && !sphere)) axis[k].place((int)(random() % p), 1);
    else axis[k].place((p - centre) % p, 1);
  }
  for (bool moved = !centred && n < p; moved;) {
    moved = false;
    for (int k = 0; k < 3; k++) {
      std::vector<int> layer(p);  // points with each value, counting those that are inside along the other two axes
      for (size_t i = 0; i < surface.size(); i++) if (axis[(k + 1) % 3].at(i) < n && axis[(k + 2) % 3].at(i) < n) layer[axis[k].value[i]]++;
      int most = 0;
      for (int v = 0; v < p; v++) if (axis[k].position[v] < n) most += layer[v];
      for (int step = 1; step < p; step++) for (int start = 0; start < p; start++) {
        int sum = 0;
        for (int i = 0; i < n; i++) sum += layer[(start + i * step) % p];
        if (sum > most) { most = sum; axis[k].place(start, step); moved = true; }
      }
    }
  }

  PointSet set;
  for (size_t i = 0; i < surface.size(); i++)
    for (int x = axis[0].at(i); x < n; x += p) for (int y = axis[1].at(i); y < n; y += p) for (int z = axis[2].at(i); z < n; z += p) set.add(number({x, y, z}));
  set.repair();
  set.fill(random);
  return set;
}

int main(int argc, char **argv) {
  if (argc != 6) { std::fprintf(stderr, "use: ./quadric n p tries seed output-file\n"); return 2; }
  n = std::atoi(argv[1]);
  const int p = std::atoi(argv[2]), tries = std::atoi(argv[3]);
  const unsigned long seed = std::strtoul(argv[4], nullptr, 10);
  bool prime = p > 2;
  for (int i = 2; i * i <= p; i++) if (p % i == 0) prime = false;
  if (!prime || p > 97 || n < 3 || n > 60 || tries < 1) {
    std::fprintf(stderr, "bad argument: p must be an odd prime below 100, n from 3 to 60 and tries at least 1\n");
    return 2;
  }
  size_t record = 0;
  for (int k = 0; k < tries; k++) {
    Random random(seed + k);
    const PointSet set = attempt(p, random);
    if (set.points.size() <= record) continue;
    record = set.points.size();
    std::printf("seed %lu: %zu points\n", seed + k, record);
    std::fflush(stdout);
    write(argv[5], set.points, "./quadric " + std::string(argv[1]) + " " + argv[2] + " 1 " + std::to_string(seed + k) + " out.txt");
  }
}
