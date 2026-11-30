"""Directed Riemann sums for the balanced-mask obstruction at 11/20."""
UNIT=10**12
MESH=1000


def cell(a,b):
    # a,b are lower mesh endpoints; c=1-a-b is a terminal prime exponent.
    high=MESH-a-b
    low=high-2
    lower=upper=0
    if b+1<=a and b+1<=low and high<=450:
        lower=UNIT*MESH//((a+1)*(b+1)*high)
    if b<a+1 and b<high and low<450:
        d=a*b*low
        upper=(UNIT*MESH+d-1)//d
    return lower,upper


def interval():
    rows=[cell(a,b) for a in range(100,450) for b in range(100,450)]
    return [sum(p) for p in zip(*rows)]
