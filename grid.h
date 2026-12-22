// grid.h: points, lines and point sets in the n x n x n grid. Used by search.cpp and quadric.cpp.
#ifndef GRID_H
#define GRID_H

#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <string>
#include <utility>
#include <vector>

using Point = std::array<int, 3>;
using Random = std::mt19937_64;

inline int n;  // side of the cube, coordinates run from 0 to n - 1

// The points are also numbered from 0 to n^3 - 1.
inline int number(const Point &p) { return (p[0] * n + p[1]) * n + p[2]; }
inline Point point(int i) { return {i / (n * n), i / n % n, i % n}; }

inline bool inside(const Point &p) {
  for (int c : p) if (c < 0 || c >= n) return false;
  return true;
}

inline void shuffle(std::vector<int> &v, Random &random) {
  for (size_t k = v.size(); k > 1; k--) std::swap(v[k - 1], v[random() % k]);
}

// Calls f for every grid point on the line through a and b, except a and b themselves.
template <class F> void onLine(int a, int b, F f) {
  const Point p = point(a), q = point(b);
  int d[3] = {q[0] - p[0], q[1] - p[1], q[2] - p[2]};
  const int g = std::gcd(std::gcd(d[0], d[1]), d[2]);
  for (int &c : d) c /= g;
  for (int sign : {-1, 1}) {
    Point r = p;
    while (true) {
      for (int k = 0; k < 3; k++) r[k] += sign * d[k];
      if (!inside(r)) break;
      if (number(r) != b) f(number(r));
    }
  }
}

// A set of points that knows which grid points it blocks.
struct PointSet {
  std::vector<int> points, blocked;  // blocked[i]: number of pairs in the set whose line passes through point i
  std::vector<char> in;

  PointSet() : blocked(n * n * n), in(n * n * n) {}

  void add(int i) {
    for (int p : points) onLine(i, p, [&](int q) { blocked[q]++; });
    points.push_back(i);
    in[i] = 1;
  }

  void removeAt(size_t k) {
    const int i = points[k];
    points[k] = points.back();
    points.pop_back();
    in[i] = 0;
    for (int p : points) onLine(i, p, [&](int q) { blocked[q]--; });
  }

  // Removes points until no three are on a line. The point that is on a line with the most pairs goes first.
  void repair() {
    while (!points.empty()) {
      size_t worst = 0;
      for (size_t k = 1; k < points.size(); k++) if (blocked[points[k]] > blocked[points[worst]]) worst = k;
      if (blocked[points[worst]] == 0) return;
      removeAt(worst);
    }
  }

  // Adds free points in random order until there are none left.
  void fill(Random &random) {
    std::vector<int> free;
    for (int i = 0; i < n * n * n; i++) if (!in[i] && !blocked[i]) free.push_back(i);
    shuffle(free, random);
    for (int i : free) if (!blocked[i]) add(i);
  }
};

// Tries every group of three points.
inline bool valid(const std::vector<int> &set) {
  for (size_t i = 0; i < set.size(); i++) for (size_t j = i + 1; j < set.size(); j++) for (size_t k = j + 1; k < set.size(); k++) {
    const Point a = point(set[i]), b = point(set[j]), c = point(set[k]);
    const int u[3] = {b[0] - a[0], b[1] - a[1], b[2] - a[2]}, v[3] = {c[0] - a[0], c[1] - a[1], c[2] - a[2]};
    if (u[1] * v[2] == u[2] * v[1] && u[2] * v[0] == u[0] * v[2] && u[0] * v[1] == u[1] * v[0]) return false;
  }
  return true;
}

// Writes a set to a file, one point per line, after checking it. The command says how to make it again.
inline void write(const char *name, std::vector<int> set, const std::string &command) {
  if (!valid(set)) { std::fprintf(stderr, "error: the set has three points on a line\n"); std::exit(1); }
  std::sort(set.begin(), set.end());
  FILE *out = std::fopen(name, "w");
  if (!out) { std::perror(name); std::exit(1); }
  std::fprintf(out, "# n = %d\n# %zu points, no three on a line\n# %s\n", n, set.size(), command.c_str());
  for (int i : set) { const Point p = point(i); std::fprintf(out, "%d %d %d\n", p[0], p[1], p[2]); }
  std::fclose(out);
}

#endif
