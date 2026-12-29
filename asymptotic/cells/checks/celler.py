"""Independent cell test. All geometry uses integer coordinates in cell units.
Only a direction with two nonzero components can need a geometric test in this file.
We check this precondition, without assuming it of the input.
"""
from itertools import permutations,product,combinations
from math import gcd
from functools import cache
from pathlib import Path
from hashlib import sha256
from collections import Counter

if not __debug__:
    raise SystemExit("Run without -O")

R = list(permutations(range(3)))
vertices=[tuple(tuple(int(k>=i) for k in r) for i in (3,2,1,0)) for r in R]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def plus(a,b,s=1):return tuple(x+s*y for x,y in zip(a,b))
def cross(a,b):
    x,y,z=a;u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)
def normal(v):
    if not any(v):return v
    g=gcd(*v)*(1 if v>(0,0,0) else -1)
    return tuple(x//g for x in v)
def edges(h):
    return [plus(x,y,-1) for x,y in combinations(h,2)]
@cache
def projections(h,e):
    k=vertices[e]
    # Face normals and crosses of edge directions. Equal endpoints
    # certify only boundary contact and are excluded.
    a=edges(h);b=edges(k)
    axes={normal(cross(x,y)) for x,y in [*combinations(a,2),*combinations(b,2),*product(a,b)]}
    axes.discard((0,0,0))
    out=[]
    for u in sorted(axes,key=lambda u:sum(map(abs,u))):
        hh=[dot(x,u) for x in h];kk=[dot(x,u) for x in k]
        out.append((u,min(hh)-max(kk),max(hh)-min(kk)))
    return out
@cache
def form(d):
    x,y,z=d; q=y*z+x*z-2*x*y
    if q==0:return None
    b=z-2*y,z-2*x,x+y
    g=gcd(q,*b)
    if abs(q)!=g:raise ValueError(f"non-integral reflection {d}")
    return tuple(-v//q for v in b)
@cache
def overlaps(d,e):
    b=form(d)
    h=tuple(plus(v,d,dot(b,v)) for v in vertices[e])
    res=[]
    for v in product(*(range(min(c),max(c)) for c in zip(*h))):
        for f in range(6):
            if all(lo<dot(v,u)<hi for u,lo,hi in projections(h,f)):
                res.append((v,f))
    return res

def load(M,K,file):
    assert M>=1 and 0<=K<M
    raw=Path(file).read_bytes()
    assert len(raw)==6*M**3
    cells=set();pairs=[]
    for l,m in enumerate(raw):
        i,e=divmod(l,6); i,z=divmod(i,M); x,y=divmod(i,M)
        lifts=[(x+M*(t&1),y+M*(t>>1&1),z+M*(t>>2&1)) for t in range(8) if m>>t&1]
        for a in lifts:
            assert min(a)>=0 and max(a)<M+K and (a,e) not in cells
            cells.add((a,e))
        for a,c in combinations(sorted(lifts),2):
            d=tuple((j-i)//M for i,j in zip(a,c))
            if form(d):pairs.append((a,e,d))
    return cells,pairs

def check(M,K,cells,pairs,center):
    n=M+K; hits=conflicts=0; example=None
    for a,e,d in pairs:
        t=dot(form(d),plus(a,center,-1))
        for v,f in overlaps(d,e):
            y=plus(plus(a,v),d,t)
            # First nonzero component is +1. Restrict its target
            # coordinate to [0,n), exhaustively, including negative J.
            i=d.index(1)
            for j in range(-(y[i]//M),(n-1-y[i])//M+1):
                w=plus(y,d,M*j)
                if min(w)<0 or max(w)>=n:continue
                hits+=1
                if (w,f) in cells:
                    conflicts+=1
                    if example is None:example=(a,e,plus(a,d,M),w,f)
    print('centre',center,'interior meetings',hits,'conflicts',conflicts,'first',example)
    return hits,conflicts
if __name__=='__main__':
    M,K=20,4
    assert sha256(Path("tables/e_20_4.bin").read_bytes()).hexdigest()=="acdaea126967ff7661b5b60a78d4c90629cc854662b73705a5d932c8ed85128f"
    cells,pairs=load(M,K,'tables/e_20_4.bin')
    print('selected',len(cells),'nonisotropic pairs',len(pairs),'shapes',len(set((d,e) for _,e,d in pairs)))
    print(Counter(d for _,_,d in pairs))
    print('offsets',Counter(len(overlaps(d,e)) for d,e in set((d,e) for _,e,d in pairs)))
    ok=check(M,K,cells,pairs,(2,12,12))
    bad=check(M,K,cells,pairs,(2,2,2))
    assert (len(cells),len(pairs))==(74661,5376)
    assert ok==(9099,0) and bad==(9969,1480)
