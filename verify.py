#!/usr/bin/env python3
"""Checks that no three points in a set lie on a straight line, by trying every group of three.

Use:  python3 verify.py sets/*.txt

File format: the line "# n = 14" gives the size of the grid, then one point per line as "x y z" with
coordinates from 0 to n - 1. Other lines starting with # are ignored. Everything is done with whole numbers.
All the files together take about a minute.
"""
import re
import sys
from itertools import combinations
from multiprocessing import Pool


def on_a_line(a, b, c):
    """True if the cross product of b - a and c - a is zero."""
    u = (b[0] - a[0], b[1] - a[1], b[2] - a[2])
    v = (c[0] - a[0], c[1] - a[1], c[2] - a[2])
    return u[1] * v[2] == u[2] * v[1] and u[2] * v[0] == u[0] * v[2] and u[0] * v[1] == u[1] * v[0]


# The test itself is tested: two slanted lines with uneven spacing, and a corner.
assert on_a_line((0, 0, 0), (1, 2, 3), (3, 6, 9))
assert on_a_line((3, 1, 3), (0, 1, 0), (1, 1, 1))
assert not on_a_line((0, 0, 0), (1, 0, 0), (0, 1, 0))


def check(name):
    with open(name, encoding="utf-8") as f:
        text = f.read()
    n = int(re.search(r"^# n = (\d+)", text, re.M).group(1))
    points = [tuple(map(int, line.split())) for line in text.splitlines() if line.strip() and line[0] != "#"]
    errors = []
    if any(len(p) != 3 or min(p) < 0 or max(p) >= n for p in points):
        errors.append("a point is outside the grid")
    if len(set(points)) != len(points):
        errors.append("a point is listed twice")
    if not errors:
        lines = sum(on_a_line(a, b, c) for a, b, c in combinations(points, 3))
        if lines:
            errors.append(f"{lines} groups of three on a line")
    return n, len(points), errors


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    with Pool() as pool:
        results = pool.map(check, sys.argv[1:], chunksize=1)
    for n, size, errors in sorted(results):
        print(f"n = {n}: {size} points, {'NOT VALID: ' + ', '.join(errors) if errors else 'no three on a line'}")
    sys.exit(1 if any(errors for _, _, errors in results) else 0)
