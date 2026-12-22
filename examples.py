"""Small independent examples for the two constructions in bounds.md."""
from itertools import product
from math import gcd

def examples(p):
    squares = {x*x % p for x in range(p)}
    t = next(x for x in range(p) if (x*x-1) % p not in squares)
    d = (1-t*t) % p
    q = lambda a,b: (a*a+d*b*b-1) % p
    a = {(q(u,v), q(u-1,v), q(u,v-1)) for u,v in product(range(p), repeat=2)}
    a = {row for row in a if max(row) < p-1}
    code = lambda x: ((x-3)*((p+1)//2)) % p
    b = {(code(x), code(y), code(t*x+d*z)) for x,y,z in product(range(p), repeat=3)
         if (x*x+y*y+d*z*z-1) % p == 0}
    b = {row for row in b if max(row) < p-2}
    return a,b

def check(points, n, count):
    if len(points) != count or any(min(q) < 0 or max(q) >= n for q in points):
        raise ValueError("wrong point count or coordinates")
    rows = sorted(points)
    for i, (x,y,z) in enumerate(rows):
        seen = set()
        for a,b,c in rows[i+1:]:
            u,v,w = a-x,b-y,c-z
            g = gcd(gcd(u,v),w)
            key = u//g,v//g,w//g
            if key in seen:
                raise ValueError("collinear triple")
            seen.add(key)

if __name__ == '__main__':
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43):
        a,b = examples(p)
        check(a,p-1,p*p-3)
        check(b,p-2,p*p-p-6)
        print(f"p={p}: {len(a)} for side {p-1}, {len(b)} for side {p-2}")
