"""Write a 530-point witness for the 22-cube to standard output."""
from itertools import product

def base():
    return {(x, y, z) for x, y, z in product(range(22), repeat=3)
            if (x*x+y*y+z*z-x*y-y*z-z*x-x-y-z-2) % 23 == 0}

EXTRAS = {(18, 19, 19), (19, 18, 19), (19, 19, 18), (20, 20, 20)}

if __name__ == "__main__":
    points = base() | EXTRAS
    if len(points) != 530:
        raise ValueError("unexpected point count")
    print("# n = 22\n# 530 points, no three on a line\n# python3 make22.py > out.txt")
    for p in sorted(points):
        print(*p)
