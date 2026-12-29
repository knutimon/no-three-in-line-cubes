"""Lift points on Umit Kaan Usta's surface using a modification of 00sodj's rule.
Bit i adds p to coordinate i. Run python3 generate.py p output.csv [r].
"""
import sys
from itertools import product
from math import isqrt

def bits(P,p,r):
    def near(x):
        return (x+r)%p <= 2*r
    def mask(X):
        return ([i for i in range(3) if near(X[i])],
                [i for i in range(3) if near(X[(i+1)%3]-X[(i+2)%3])])
    def flip(i):
        return tuple(P[i] if j==i else (P[i]-P[3-i-j])%p for j in range(3))
    def erased(X):
        A,H=mask(X)
        return (not A and len(H)>=2) or (len(A)==1 and len(H)==3)
    def double(X):
        x,y,z=X
        return any(max(abs(4*x-t*p),abs(4*y-t*p),abs(4*z-(4-t)*p))<=r for t in (1,3))
    if erased(P) or double(P): return []
    A,H=mask(P)
    m,u=len(A),len(H)
    if not A: return [0]
    if m==3 and u in (1,2):
        if u==2:
            i,=set(A)-set(H)
            j,k=H
            return [0,1<<j,7-(1<<k),7]
        i,=H
        j,k=sorted(set(A)-{i})
        chain=[0,1<<i,7-(1<<k),7]
        return chain if 2*P[i]<p else [7-b for b in chain]
    if m==2:
        i,=set(range(3))-set(A)
        j,k=A
        end=(1<<j)+(1<<k)
        if u==3:
            B=[1<<k,end] if 2*P[i]<p else [0,1<<k]
        elif u==2 and i in H:
            t,=set(A)&set(H)
            l,=set(A)-{t}
            B=[0,1<<(t if 2*P[i]<p else l),end]
        else:
            B=[0,1<<j]+([end] if erased(flip(i)) else [])
        if i!=2:
            x,y,z=P
            N=((x,(z-3*x)%p,(y+3*x)%p) if i==0
               else ((z-3*y)%p,y,(x+3*y)%p))
            if erased(N) or double(N):
                assert not (u==3 or u==2 and i in H)
                B.append(4)
        return B
    if m==3:
        assert u==3
        c=int(P<flip(0))
        return [c,c+2,c+6]
    return [0,1<<A[0]]

def generate(p,r,k):
    for x in range(p):
        for y in range(p):
            if (x+y)%p==0:continue
            z=(k+4*x*y)*pow(2*(x+y),-1,p)%p
            P=(x,y,z)
            for b in bits(P,p,r):
                yield tuple((v+r)%p+p*((b>>i)&1) for i,v in enumerate(P))

if __name__=='__main__':
    p=int(sys.argv[1])
    assert p>2 and all(p%i for i in range(2,isqrt(p)+1))
    r=int(sys.argv[3]) if len(sys.argv)>3 else p//11
    assert r>=0 and 11*r<=p
    k=next(t for t in range(2,p) if pow(t,p//2,p)==p-1)
    S=list(generate(p,r,k))
    with open(sys.argv[2],'w') as f:
        for row in S: print(*row,sep=',',file=f)
    print(p,r,k,p+2*r+1,len(S))
