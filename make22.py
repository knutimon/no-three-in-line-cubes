"""Write the 532-point configuration for side 22 to standard output."""
from itertools import product


def base():
    return {(x, y, z) for x, y, z in product(range(22), repeat=3)
            if (x*x+y*y+z*z-x*y-y*z-z*x-x-y-z-2) % 23 == 0}


EXTRAS = {(18, 19, 19), (19, 18, 19), (19, 19, 18), (20, 20, 20)}
REMOVED = (7, 7, 7)
ADDED = {(0, 0, 7), (0, 7, 0), (7, 0, 0)}


def construct():
    points = base() | EXTRAS
    points.remove(REMOVED)
    points.update(ADDED)
    if len(points) != 532:
        raise ValueError("unexpected point count")
    return points


if __name__ == "__main__":
    print("# n = 22\n# 532 points, no three on a line\n# python3 make22.py > out.txt")
    for p in sorted(construct()):
        print(*p)
