"""Outward cell bounds. All arguments are integer mesh coordinates."""
from math import prod

def integral_prime(area,a,b,w,c,ch):
    """Convexity on the two axes: average at four vertices."""
    dens=[x*y*(ch-(x-a)-(y-b)) for x in (a,a+w) for y in (b,b+w)]
    common=prod(dens)
    return (area*sum(common//d for d in dens)+4*common-1)//(4*common)


def terminal(area,a,b,c,l,h):
    # The reciprocal of r*(c-r) is convex on (0,c).
    left=l*(c-l)
    right=h*(c-h)
    den=2*a*b*left*right
    return (area*(h-l)*(left+right)+den-1)//den
