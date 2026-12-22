"""Exhaustively check the base, the original 530 points and the new 532 points."""
from collections import defaultdict
from itertools import combinations, product
from math import gcd
from pathlib import Path
from make22 import base, construct, EXTRAS, REMOVED, ADDED


def analyse(points):
    """Return unblocked sites and sites released by deleting a single point."""
    cube = set(product(range(22), repeat=3))
    if not points <= cube:
        raise ValueError("point out of bounds")
    blockers = {q: [] for q in cube - points}
    for a, b in combinations(sorted(points), 2):
        x, y, z = a
        u, v, w = b[0]-x, b[1]-y, b[2]-z
        g = gcd(gcd(u, v), w)
        u, v, w = u//g, v//g, w//g
        for sign in (-1, 1):
            i, j, k = x+sign*u, y+sign*v, z+sign*w
            while 0 <= i < 22 and 0 <= j < 22 and 0 <= k < 22:
                q = i, j, k
                if q != b:
                    if q in points:
                        raise ValueError(f"collinear triple {a}, {b}, {q}")
                    blockers[q].append((a,b))
                i, j, k = i+sign*u, j+sign*v, k+sign*w
    free = {q for q, pairs in blockers.items() if not pairs}
    unlock = defaultdict(set)
    for q, pairs in blockers.items():
        if not pairs:
            continue
        # A single deletion must hit every blocking pair for q.
        for p in pairs[0]:
            if all(p in pair for pair in pairs):
                unlock[p].add(q)
    return free, unlock


if __name__ == "__main__":
    S = base()
    if len(S) != 526 or analyse(S)[0] != EXTRAS:
        raise ValueError("unexpected base or extension sites")
    original = S | EXTRAS
    free, unlock = analyse(original)
    if len(original) != 530 or free:
        raise ValueError("unexpected original configuration")
    if {p: qs for p, qs in unlock.items() if len(qs) >= 3} != {REMOVED: ADDED}:
        raise ValueError("unexpected one-deletion alternatives")
    full = construct()
    if full != (original - {REMOVED}) | ADDED or len(full) != 532:
        raise ValueError("unexpected new configuration")
    if analyse(full)[0]:
        raise ValueError("unexpected extension of 532-point set")
    src = Path(__file__).resolve().parent / "sets" / "n22.txt"
    rows = [tuple(map(int, row.split())) for row in src.read_text().splitlines()
            if row.strip() and not row.startswith("#")]
    if sorted(full) != sorted(rows):
        raise ValueError("file does not match construction")
    print("Keeping the 526 base points, the unique largest extension has 530 points.")
    print("Keeping at least 529 of those 530, the unique largest set has 532 points.")
    print("The 532-point file matches the construction. No global maximum is claimed.")
