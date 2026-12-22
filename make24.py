"""Write the 616-point configuration for side 24 to standard output."""
from itertools import product


def surface():
    return {(x, y, z) for x, y, z in product(range(24), repeat=3)
            if ((y-2)*(z-2) + (z-2)*(x-2) - 2*(x-2)*(y-2) - 1) % 19 == 0}


def images(points):
    """The points and their images when x and y are swapped and when the cube is reflected in its centre."""
    points = points | {(y, x, z) for x, y, z in points}
    return points | {(23-x, 23-y, 23-z) for x, y, z in points}


# One point from each group of images. The groups have 68 and 4 points in all.
REMOVED = images({(0, 20, 13), (0, 21, 11), (1, 4, 18), (1, 21, 1), (2, 20, 20), (3, 19, 5),
                  (4, 6, 8), (4, 9, 1), (4, 13, 23), (4, 15, 22), (4, 17, 19), (5, 14, 17),
                  (6, 7, 15), (6, 8, 5), (7, 7, 9), (8, 9, 10), (10, 12, 12), (11, 11, 10)})
ADDED = images({(0, 0, 3), (1, 1, 6)})


def construct():
    points = surface()
    if len(points) != 680 or not REMOVED <= points or ADDED & points:
        raise ValueError("unexpected surface")
    points = (points - REMOVED) | ADDED
    if len(points) != 616:
        raise ValueError("unexpected point count")
    return points


if __name__ == "__main__":
    print("# n = 24\n# 616 points, no three on a line\n# python3 make24.py > out.txt")
    for p in sorted(construct()):
        print(*p)
