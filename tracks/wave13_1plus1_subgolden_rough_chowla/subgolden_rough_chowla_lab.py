#!/usr/bin/env python3
"""AG2. Strict rational enclosures and independent finite Goldbach pair counts."""
from __future__ import annotations

import argparse
import hashlib
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import ceil, floor, isqrt
from pathlib import Path

HALF = Q(1, 2)
THIRD = Q(1, 3)
QUARTER = Q(1, 4)
PRECISION = 10**24
OUTPUT = Path(__file__).with_name("results.json")


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        if self.lo > self.hi:
            raise ValueError("reversed interval")

    def __add__(self, other):
        other = interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        other = interval(other)
        values = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(values), max(values))

    __rmul__ = __mul__

    def outward(self, scale=PRECISION):
        return Interval(Q(floor(scale*self.lo), scale), Q(ceil(scale*self.hi), scale))

    def report(self, digits=13):
        value = self.outward(10**digits)
        return [decimal(value.lo, digits), decimal(value.hi, digits)]


def interval(value):
    return value if isinstance(value, Interval) else Interval(Q(value), Q(value))


def decimal(value, digits):
    scaled = abs(value) * 10**digits
    assert scaled.denominator == 1
    a, b = divmod(int(scaled), 10**digits)
    return f"{'-' if value < 0 else ''}{a}.{b:0{digits}d}"


@cache
def log_on_unit_octave(x):
    """1 <= x <= 2. The omitted atanh terms have a geometric majorant."""
    assert 1 <= x <= 2
    y = (x-1)/(x+1)
    terms = 28
    power, total = y, Q(0)
    for j in range(terms):
        total += 2*power/(2*j+1)
        power *= y*y
    tail = 2*power / ((2*terms+1)*(1-y*y))
    return Interval(total, total+tail).outward()


@cache
def logq(x):
    x = Q(x)
    assert x > 0
    if x < 1:
        return -logq(1/x)
    k = 0
    while x > 2:
        k += 1
        x /= 2
    return k*log_on_unit_octave(Q(2)) + log_on_unit_octave(x)


# Each interval ends at the first coordinate and has level A+B*alpha.
KINK = Q(103, 256)
PROFILES = {
    "BV": [(HALF, HALF, 0)],
    "Maynard_III_5_3": [(Q(2,5), HALF, 0), (Q(8,17), THIRD, Q(5,12)),
                        (HALF, Q(7,11), -Q(5,22))],
    "Lichtman_5_2_direct": [(KINK, Q(57,160), Q(3,5)), (HALF, 1, -1)],
    "Lichtman_with_5_9_floor": [(Q(287,864), Q(5,9), 0),
                                (KINK, Q(57,160), Q(3,5)),
                                (Q(4,9), 1, -1), (HALF, Q(5,9), 0)],
    "hypothetical_constant_4_7": [(HALF, Q(4,7), 0)],
}


def i2(g):
    return logq((1-g)/g)


def primitive_difference(l, h, a, b):
    """Integral of 2/[x(1-x)(a+b*x)] on [l,h], including the double pole case."""
    if a + b == 0:
        return (2/a)*(logq(h/l) + logq((1-l)/(1-h)) + 1/(1-h) - 1/(1-l))
    return ((2/a)*logq(h/l) + (2/(a+b))*logq((1-l)/(1-h))
            - (2*b/(a*(a+b)))*logq((a+b*h)/(a+b*l)))


def segments(name, lo, hi=HALF):
    for end, a, b in PROFILES[name]:
        h = min(end, hi)
        if h > lo:
            yield lo, h, Q(a), Q(b)
            lo = h


def upper_cost(name, g):
    return sum((primitive_difference(l, h, a, b)
                for l, h, a, b in segments(name, g)), interval(0))


def surplus(name, g):
    i = i2(g)
    return 1+i+i*i-upper_cost(name, g)


def bracket(name, digits=13):
    lo, hi = (10**digits)//3+1, (10**digits)//2
    while hi-lo > 1:
        n = (lo+hi)//2
        s = surplus(name, Q(n,10**digits))
        if s.lo > 0:
            hi = n
        elif s.hi < 0:
            lo = n
        else:
            raise ArithmeticError("increase Taylor precision")
    g0, g1 = Q(lo,10**digits), Q(hi,10**digits)
    left, right = surplus(name,g0), surplus(name,g1)
    assert left.hi < 0 < right.lo
    return {"threshold": [decimal(g0,digits), decimal(g1,digits)],
            "surplus_at_lo": left.report(19), "surplus_at_hi": right.report(19)}


def darbouxs(name, g, cells=96):
    """Independent proof using constant endpoint envelopes on rational cells."""
    mass, cost = interval(0), interval(0)
    for l,h,a,b in segments(name,g):
        step = (h-l)/cells
        for j in range(cells):
            x, y = l+j*step, l+(j+1)*step
            m = Interval(1/(y*(1-y)), 1/(x*(1-x)))
            t1, t2 = a+b*x, a+b*y
            part = m*Interval(2/max(t1,t2), 2/min(t1,t2))
            mass += (step*m).outward(10**10)
            cost += (step*part).outward(10**10)
    return mass, cost


@cache
def i3(g):
    """h=(1+t)/(1-t), so dt/(1-t)=dh/(1+h). Integrated power series."""
    t = (1-3*g)/(1-g)
    assert 0 <= t <= THIRD
    c, total = Q(0), Q(0)
    for k in range(37):
        if k % 2:
            c += Q(2,k)
        total += c*t**(k+1)/(k+1)
    # c_k <= 2*k, including all omitted k >= 37.
    return Interval(total, total+2*t**38/(1-t)).outward()


def triprime_cost(g, cells=128):
    """Slice at the smallest prime. Both I3 and the level have exact cell bounds."""
    total = interval(0)
    for l,h,a,b in segments("Lichtman_with_5_9_floor",g,THIRD):
        step = (h-l)/cells
        for j in range(cells):
            x, y = l+j*step, l+(j+1)*step
            theta_x, theta_y = a+b*x, a+b*y
            weight = i3(x)-i3(y)
            total += weight*Interval(2/max(theta_x,theta_y),2/min(theta_x,theta_y))
    return total


def fourth_strip():
    # Comparative, optimistic level 3/5 for all three rows.
    top = Q(3,5)
    cells = 96
    worst = [Q(-10)]*3
    for j in range(cells):
        l, h = QUARTER+Q(j,12*cells), QUARTER+Q(j+1,12*cells)
        i = Interval(i2(h).lo,i2(l).hi)
        j3 = Interval(i3(h).lo,i3(l).hi)
        c = 1+j3
        low = (2/top)*logq(max(Q(1),top/l-1))
        rows = (c*c+c*i+i*i-(2/top)*(i+2*j3),
                low-c*i-(2/top)*j3,
                2*low-(c+i)*(c+i))
        for idx,row in enumerate(rows):
            worst[idx] = max(worst[idx],row.hi)
    assert max(worst) < 0
    samples = {}
    for g in (QUARTER,Q(27,100),Q(3,10),THIRD):
        samples[str(g)] = {"I2":i2(g).report(),"I3":i3(g).report(),
                           "U2":upper_cost("Lichtman_with_5_9_floor",g).report(),
                           "U3":triprime_cost(g).report(10)}
    return {"closed_cells":cells, "comparison_level":str(top),
            "LP_row_upper_certificates":[decimal(x.outward(10**9).hi,9)
                                         for x in map(interval,worst)], "samples":samples}


def residual_ratio(beta, t, dispersion):
    """Exponent available for the quotient, divided by 1/2-beta."""
    w = HALF-beta
    maynard = (4-t)/2
    lichtman = 2*(1-t)
    if w:
        maynard = min(maynard, Q(7,12)+1/(24*w))
        lichtman = min(lichtman, (2-t)/5+Q(25,32)/(5*w))
    return max(Q(1),maynard,lichtman if dispersion else Q(0))


def triangle_cost(g, dispersion, cells=64):
    """Nonsingular integral after ordering the two smaller primes."""
    total = interval(0)
    db, dt = (HALF-g)/cells, Q(1,cells)
    for j in range(cells):
        l,h = g+j*db, g+(j+1)*db
        for k in range(cells):
            s,t = k*dt,(k+1)*dt
            a,b = l+(HALF-l)*s,h+(HALF-h)*t
            hi = 1/(a*(1-a)*l*residual_ratio(l,t,dispersion))
            lo = 1/(b*(1-b)*h*residual_ratio(h,s,dispersion))
            total += (4*db*dt*Interval(lo,hi)).outward(10**12)
    return total


def switched_examples():
    theta = Q(4,7)
    out = {}
    for g in (THIRD,Q(9,25),Q(37,100),Q(19,50),Q(2,5)):
        i = i2(g)
        j = (2/theta)*logq((theta-g)/(g*(2*theta-1)))
        same = 1+i*i
        out[str(g)] = {"I2":i.report(), "J_at_assumed_4_7":j.report(),
                       "I2_times_J":(i*j).report(), "K":same.report(),
                       "K_minus_I2J":(same-i*j).report(),
                       "direct_margin_at_assumed_4_7":surplus("hypothetical_constant_4_7",g).report()}
    for g in (THIRD,Q(19,50),Q(2,5)):
        row = out[str(g)]
        row["ordered_triangle_published"] = triangle_cost(g,False).report(8)
        row["ordered_triangle_with_preprint"] = triangle_cost(g,True).report(8)
    assert (8*logq(Q(5,4))-1-i2(THIRD)*i2(THIRD)).lo > 0
    return out


def least_prime_table(limit):
    least = list(range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if least[p] == p:
            for n in range(p*p,limit+1,p):
                if least[n] == n:
                    least[n] = p
    factors = [(),()]
    for n in range(2,limit+1):
        factors.append((least[n],)+factors[n//least[n]])
    return factors


def ceil_power(n, exponent):
    num, den = exponent.as_integer_ratio()
    target = n**num
    lo, hi = 1, n
    while lo < hi:
        mid = (lo+hi)//2
        if mid**den < target:
            lo = mid+1
        else:
            hi = mid
    return lo


def finite_counts(n,z,t,factors):
    def masks(k):
        fs = factors[k]
        window = z <= k <= n-z
        prime = window and len(fs) == 1
        rough = window and fs[0] >= z
        b = rough and len(fs) == 2
        c = rough and len(fs) == 3
        return (prime,rough,b,c,(-1)**len(fs) if rough else 0,
                rough and fs[0] >= t, prime and k < t, b and fs[0] < t,
                b and fs[0] >= t)
    counts = dict.fromkeys(("aa","rr","ss","rb2","b2b2","rb3","b2b3","b3b3",
                            "resift_b2","small_prime_b2","small_factor_b2","ab2"),0)
    for m in range(z,n-z+1):
        a,r,b,c,s,high,short,small,large = masks(m)
        A,R,B,C,S,*_ = masks(n-m)
        assert b == small+large
        if n <= z**3:
            assert r == high + short + small
        counts["aa"] += a*A
        counts["rr"] += r*R
        counts["ss"] += s*S
        counts["rb2"] += r*B
        counts["rb3"] += r*C
        counts["b2b2"] += b*B
        counts["b2b3"] += b*C
        counts["b3b3"] += c*C
        counts["ab2"] += a*B
        counts["resift_b2"] += high*B
        counts["small_prime_b2"] += short*B
        counts["small_factor_b2"] += small*B
    a,r,s,rb,bb,rc,bc,cc,high,short,small,ab = counts.values()
    assert n <= z**4 and 4*a == 3*r+s-4*rb-8*rc+8*bc+4*cc
    if n <= z**3:
        assert 2*(a+bb) == r+s and 4*ab == r-s
        assert 4*a == 3*r+s-4*rb and rb == high+short+small
    return counts


def trial_prime(x):
    return x >= 2 and all(x % p for p in range(2,isqrt(x)+1))


def direct_pairs(n,z):
    # Independent primality test and ordered p<=P, q<=Q quadruple enumeration.
    primes = [p for p in range(z,n-z+1) if trial_prime(p)]
    prime_set = set(primes)
    aa = sum(n-p in prime_set for p in primes)
    small_primes = [p for p in primes if p*p <= n-z]
    bb = 0
    for p in small_primes:
        for P in primes:
            if P < p:
                continue
            other = n-p*P
            if other < z*z:
                break
            for q in small_primes:
                if q*q > other:
                    break
                if other % q == 0 and other//q in prime_set:
                    bb += 1
    return aa,bb


def finite_certificates():
    targets = sorted(set(range(12,1001,2)) | {2048,4096,8100,12000})
    profiles = (Q(1,4),Q(3,10),THIRD,Q(11,29),Q(2,5))
    factors = least_prime_table(max(targets))
    digest = hashlib.sha256()
    tests, direct = 0, 0
    examples = []
    for n in targets:
        for g in profiles:
            z = ceil_power(n,g)
            t = max(z,isqrt(n))
            counts = finite_counts(n,z,t,factors)
            if n in {54,128,510,1000,2048,4096,8100,12000}:
                assert direct_pairs(n,z) == (counts["aa"], counts["b2b2"])
                direct += 1
            digest.update((json.dumps([n,z,t,counts],sort_keys=True)+"\n").encode())
            tests += 1
            if n == 12000 and g in {QUARTER,Q(11,29)}:
                examples.append({"N":n,"z":z,"t":t,**counts})
    edge = finite_counts(54,4,7,factors)
    assert edge["small_prime_b2"] and direct_pairs(54,4) == (edge["aa"],edge["b2b2"])
    return {"targets":len(targets),"profiles":[str(g) for g in profiles],"rows":tests,
            "independent_quadruple_checks":direct+1,"sha256":digest.hexdigest(),
            "boundary_regression":{"N":54,"z":4,"t":7,**edge},"examples":examples}


def certificate():
    roots = {name:bracket(name) for name in PROFILES}
    witnesses = {}
    for name,g in (("Maynard_III_5_3",Q(2,5)), ("Lichtman_5_2_direct",Q(193,500)),
                   ("Lichtman_with_5_9_floor",Q(11,29))):
        i,u = darbouxs(name,g)
        log_i, analytic = i2(g), upper_cost(name,g)
        assert i.lo <= log_i.lo <= log_i.hi <= i.hi
        assert u.lo <= analytic.lo <= analytic.hi <= u.hi
        s = 1+i+i*i-u
        assert s.lo > 0 and u.hi < 4*i.lo
        witnesses[name] = {"gamma":str(g),"I2_darboux":i.report(),"U_darboux":u.report(),
                           "margin_darboux":s.report(),"I2":log_i.report(),
                           "U":analytic.report(),"margin":surplus(name,g).report()}
    return {"format":1, "scope":"model thresholds; arithmetic extraction uses an actual-target margin",
            "piecewise_levels":{k:[[str(x),str(a),str(b)] for x,a,b in v] for k,v in PROFILES.items()},
            "roots":roots,"witnesses":witnesses,"fourth_strip":fourth_strip(),
            "switched_comparison":switched_examples(),"finite":finite_certificates()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify",action="store_true")
    mode.add_argument("--write",action="store_true")
    args = parser.parse_args()
    data = certificate()
    if args.verify:
        if json.loads(OUTPUT.read_text()) != data:
            raise SystemExit("certificate mismatch")
        print(f"Verified {data['finite']['rows']} finite rows, all root brackets and fourth-strip cells.")
    elif args.write:
        OUTPUT.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    else:
        print(json.dumps(data,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
