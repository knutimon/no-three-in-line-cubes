"""Exact check of the symmetric 526-point base and every possible addition."""
from itertools import combinations, product
from math import gcd
from pathlib import Path
from make22 import base, EXTRAS

def check(points):
    """Return every empty site that is not on a line through two points."""
    cube = set(product(range(22), repeat=3))
    if not points <= cube:
        raise ValueError("point out of bounds")
    available = cube - points
    for a, b in combinations(sorted(points), 2):
        x, y, z = a
        u, v, w = b[0]-x, b[1]-y, b[2]-z
        g = gcd(gcd(u, v), w)
        u, v, w = u//g, v//g, w//g
        # The primitive step visits all lattice sites on this line.
        for sign in (-1, 1):
            i, j, k = x+sign*u, y+sign*v, z+sign*w
            while 0 <= i < 22 and 0 <= j < 22 and 0 <= k < 22:
                q = i, j, k
                if q != b and q in points:
                    raise ValueError(f"collinear triple {a}, {b}, {q}")
                available.discard(q)
                i, j, k = i+sign*u, j+sign*v, k+sign*w
    return available

if __name__ == "__main__":
    S = base()
    if len(S) != 526:
        raise ValueError("base size")
    extra = check(S)
    print("All possible single additions to the 526-point base:", sorted(extra))
    if extra != EXTRAS:
        raise ValueError("unexpected additions")
    full = S | extra
    if len(full) != 530 or check(full):
        raise ValueError("unexpected size or extension")
    src = Path(__file__).resolve().parent / "sets" / "n22.txt"
    rows = [tuple(map(int, row.split())) for row in src.read_text().splitlines()
            if row.strip() and not row.startswith("#")]
    if sorted(full) != sorted(rows):
        raise ValueError("file does not match construction")
    print("The four additions work together. The unique largest extension of this base has 530 points.")
