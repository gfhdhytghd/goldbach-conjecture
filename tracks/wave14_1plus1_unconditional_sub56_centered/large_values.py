"""Exact deficit bounds for simultaneous levels at translated 1-spaced ordinates."""
from functools import lru_cache

D = 60_000
LEVEL_STEP = 120
LENGTH_STEP = 60
RATIO = 120_000
POWERS = range(1, 9)


def lower_ratio(k, length, tau, lo, hi, use_gm=True):
    """Lower bound for d/r in units of 1/RATIO, uniform on [lo,hi]."""
    x = k * length
    long = RATIO // (2*k)
    if lo == 0:
        # Only the logarithmic-loss classical large-value estimate is available here.
        return long if 2*x > tau+2*hi else 0

    def limb(c, shift, divisor):
        # (c + shift/r)/divisor takes its minimum at an endpoint.
        r = hi if shift >= 0 else lo
        return RATIO*(c*r+shift)//(divisor*r)

    mv = limb(1, -max(0, tau-x), 2*k)
    classical = min(long, limb(1, 2*x-tau, 6*k))
    gm = min(long, limb(5, 2*x, 20*k), limb(5, 8*x-5*tau, 20*k))
    return max(0, mv, classical, gm if use_gm else 0)


@lru_cache(32768)
def profile(length, tau, use_gm=True):
    return tuple(max(lower_ratio(k, length, tau, lo, min(lo+LEVEL_STEP,tau), use_gm)
                     for k in POWERS) for lo in range(0,tau,LEVEL_STEP))


BITS = 20
GUARD = 1 << (BITS-1)


@lru_cache(4096)
def packed(length,tau,use_gm=True):
    vals=profile(length,tau,use_gm)
    return sum(v << (BITS*i) for i,v in enumerate(vals))


@lru_cache(32)
def lanes(tau):
    n=(tau+LEVEL_STEP-1)//LEVEL_STEP
    ones=((1<<(BITS*n))-1)//((1<<BITS)-1)
    return ones*(GUARD-RATIO-1),ones*GUARD


def sufficient(lengths, tau, use_gm=True):
    pad,mask=lanes(tau)
    total=pad+sum(packed(min((tau//LENGTH_STEP+1)*LENGTH_STEP,x),tau,use_gm) for x in lengths)
    return total & mask == mask


def make_table(tau, width=LENGTH_STEP):
    # Only ordered triples are used. A saturated sentinel cannot pass.
    size = D // width + 1
    rows = []
    for small in range(size//3 + 1):
        row = [size] * size
        largest = size
        for mid in range(small,(size-small+1)//2+1):
            while largest > mid and sufficient((small*width, mid*width, (largest-1)*width),tau):
                largest -= 1
            row[mid] = max(mid, largest)
        rows.append(row)
    return rows


@lru_cache(32)
def four_frontier(tau):
    """At fixed small/middle lengths retain the least sufficient largest length."""
    step=1000
    rows={}
    for a in range(2,16):
        for b in range(a,21):
            for c in range(b,31):
                if a+b+2*c > 60: break
                d=60-a-b-c
                if not sufficient((a*step,b*step,c*step,d*step),tau): continue
                while d>c and sufficient((a*step,b*step,c*step,(d-1)*step),tau): d-=1
                rows[a,b,c]=d
    return rows
