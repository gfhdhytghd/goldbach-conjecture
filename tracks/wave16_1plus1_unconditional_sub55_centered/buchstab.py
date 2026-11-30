"""Outward enclosures from Buchstab's integral equation. No floating point."""
from fractions import Fraction
from functools import lru_cache

N = 64
Q = 1_000_000
END = 9*N//2


def ceildiv(numerator, denominator):
    return -(-numerator//denominator)


def log_bounds(x, terms=10):
    t=(x-1)/(x+1)
    assert 0<=t<=Fraction(1,3)
    base=sum(2*t**(2*j+1)/(2*j+1) for j in range(terms))
    return base,base+2*t**(2*terms+1)/((2*terms+1)*(1-t*t))


def floor_scaled(x):
    return x.numerator//x.denominator


def ceil_scaled(x):
    return ceildiv(x.numerator,x.denominator)


@lru_cache(1)
def envelope():
    """Row j encloses omega((j+t)/N), 0<=t<=1, in millionths."""
    rows=[(N*Q//(j+1),ceildiv(N*Q,j)) for j in range(N,2*N)]
    moments=[]
    for j in range(2*N,END):
        if j<=3*N:
            ll,lu=log_bounds(Fraction(j-N,N))
            low=floor_scaled(N*Q*(1+ll))
            high=ceil_scaled(N*Q*(1+lu))
        dl,du=rows[j-2*N]
        moments.append((low,high))
        rows.append((min(low//j,(low+dl)//(j+1)),
                     max(ceildiv(high,j),ceildiv(high+du,j+1))))
        low+=dl
        high+=du
    tail= min(l for l,h in rows[-N:]),max(h for l,h in rows[-N:])
    return tuple(rows+[tail]),tuple(moments)


@lru_cache(4096)
def range_bounds(i,j):
    rows,_=envelope()
    region=rows[i-N:j-N+1]
    assert region
    return min(l for l,h in region),max(h for l,h in region)


def bounds(numlo,denlo,numhi,denhi,cut=2):
    # At a cell boundary either adjoining enclosure is valid.
    first=min(END,max(cut*N,numlo*N//denlo))
    last=min(END,max(cut*N,numhi*N//denhi))
    return range_bounds(first,last)
