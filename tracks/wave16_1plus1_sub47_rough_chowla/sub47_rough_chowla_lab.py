#!/usr/bin/env python3
"""AJ4. Exact certificates for moving-residue upper budgets and finite pair tests."""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import ceil, floor, isqrt
from pathlib import Path

HALF = Q(1, 2)
THIRD = Q(1, 3)
KAPPA = Q(7, 32)
FLOOR = Q(249, 448)
LEVELS = (FLOOR, Q(57, 100), Q(58, 100), Q(117, 200), Q(59, 100), Q(74, 125))
STAR_LOSS = Q(81, 10**6)
BETA0, BETA1 = Q(3, 25), Q(1, 5)
CELLS, AREA_SCALE = 256, 10**9
LOG_SCALE, DEPTH = 10**22, 34
OUTPUT = Path(__file__).with_name("results.json")


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    def __post_init__(self):
        if self.lo > self.hi:
            raise ArithmeticError("reversed enclosure")

    def __add__(self, other):
        other = box(other)
        return Box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        other = box(other)
        ends = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Box(min(ends), max(ends))

    __rmul__ = __mul__

    def outward(self, scale):
        return Box(Q(floor(self.lo*scale), scale), Q(ceil(self.hi*scale), scale))


def box(x):
    return x if isinstance(x, Box) else Box(Q(x), Q(x))


def decimal(x, digits):
    scaled = abs(x) * 10**digits
    assert scaled.denominator == 1
    head, tail = divmod(int(scaled), 10**digits)
    return f"{'-' if x < 0 else ''}{head}.{tail:0{digits}d}"


def report(iv, digits=16):
    rounded = iv.outward(10**digits)
    return [decimal(rounded.lo, digits), decimal(rounded.hi, digits)]


@cache
def log_loss(x):
    """Integral of 1/(1-v) on [0,x]. Its tail is at most 2*x**(n+1)."""
    assert 0 <= x <= HALF
    power, partial = Q(1), Q(0)
    for j in range(1, DEPTH + 1):
        power *= x
        partial += power/j
    return Box(partial, partial + 2*power*x).outward(LOG_SCALE)


def primitive(h, w):
    """Integral of 1/((1-v²)(1-h*v)) on [0,w]."""
    return (log_loss(w) + ((h-1)/2)*log_loss(w*w)
            - h*log_loss(h*w)) * (1/(1-h*h))


def mass(g):
    return 2*primitive(Q(0), 1-2*g)


def mixed(b):
    # On the chosen beta interval the third affine ceiling is redundant.
    return min((1+b)/2, (2-KAPPA-3*b)/2)


def lower_log(s):
    # log(max(1,s-1)) = 2 atanh(max(0,(s-2)/s)).
    v = max(Q(0), (s-2)/s)
    assert 0 <= v <= HALF
    polynomial = 2*(v + v**3/3 + v**5/5)
    return Box(polynomial, polynomial + 2*v**7/(7*(1-v*v)))


def cell_saving(t, l, h):
    s1, s2 = mixed(h)/h-1, mixed(l)/l-1
    a1, a2 = t/h-1, t/l-1
    assert 0 < s1 <= s2 <= 4 and 0 < a1 <= a2 <= 4
    delta = 2*lower_log(s1).lo/s1 - 2*lower_log(a2).hi/a2
    return floor(AREA_SCALE*(h-l)*max(Q(0), delta)/(h*h))


@cache
def savings(t):
    step = (BETA1-BETA0)/CELLS
    units = sum(cell_saving(t, BETA0+j*step, BETA0+(j+1)*step)
                for j in range(CELLS))
    cost = (2/t)*(1+STAR_LOSS) - Q(units, AREA_SCALE)
    return units, Q(ceil(10**4*cost), 10**4)


def left_cut(t):
    return (5*t-2+KAPPA)/3


@dataclass(frozen=True)
class Piece:
    end: Q
    kind: str
    c: Q

    def integral_to(self, w):
        if self.kind == "constant":
            return 2*self.c*primitive(Q(0), w)
        if self.kind == "published_rising":
            return Q(216, 29)*primitive(Q(5, 29), w)
        if self.kind == "direct_rising":
            return Q(640, 105)*primitive(Q(48, 105), w)
        if self.kind == "falling":
            return 4*primitive(Q(0), w) + 4*w/(1+w)
        raise ValueError(self.kind)


@cache
def pieces(name):
    if name == "published":
        return (Piece(Q(15, 32), "published_rising", 0),
                Piece(Q(8, 17), "falling", 0),
                Piece(HALF, "constant", Q(34, 9)))
    if name != "preprint":
        raise ValueError(name)
    costs = [savings(t)[1] for t in LEVELS]
    assert all(s > t for s, t in zip(costs, costs[1:]))
    # Each nonfloor base is allowed on [left_cut(t), 1-t]. Inside the
    # innermost cell retain the better direct two-factorable bound.
    top = 2/costs[-1]
    assert LEVELS[-1] < top < Q(153, 256)
    rows = [Piece(left_cut(t), "constant", c)
            for t, c in zip(LEVELS[1:], costs)]
    rows += [Piece(left_cut(top), "constant", costs[-1]),
             Piece(Q(103, 256), "direct_rising", 0),
             Piece(1-top, "falling", 0)]
    rows += [Piece(1-t, "constant", c)
             for t, c in reversed(list(zip(LEVELS[1:], costs[1:])))]
    rows += [Piece(HALF, "constant", costs[0])]
    assert all(a.end < b.end for a, b in zip(rows, rows[1:]))
    return tuple(rows)


@cache
def primitive_at(piece, g):
    return piece.integral_to(1-2*g)


def cost(name, g):
    result = box(0)
    for row in pieces(name):
        if g < row.end:
            result += primitive_at(row, g) - primitive_at(row, row.end)
            g = row.end
    return result


def margin(name, g):
    i = mass(g)
    return 1+i+i*i-cost(name, g)


def root(name):
    den = 10**13
    lo, hi = den//3+1, den//2
    while hi-lo > 1:
        k = (lo+hi)//2
        val = margin(name, Q(k, den))
        if val.hi < 0:
            lo = k
        elif val.lo > 0:
            hi = k
        else:
            raise ArithmeticError("Taylor interval contains zero")
    left, right = Q(lo, den), Q(hi, den)
    a, b = margin(name, left), margin(name, right)
    assert a.hi < 0 < b.lo
    return {"bracket": [decimal(left, 13), decimal(right, 13)],
            "left_margin": report(a, 19), "right_margin": report(b, 19)}


def triprime(g):
    # Write v=(h-1)/(h+1) in the integral of log(h)/(1+h).
    x = (1-3*g)/(1-g)
    assert 0 <= x <= THIRD
    coeff, partial = Q(0), Q(0)
    for k in range(27):
        if k % 2:
            coeff += Q(2, k)
        partial += coeff*x**(k+1)/(k+1)
    return Box(partial, partial + 2*x**28/(1-x)).outward(LOG_SCALE)


def optimistic_lower(g):
    # 2/t log max(1,t/g-1), t=3/5.
    x = max(Q(1), Q(3, 5)/g-1)
    return Q(10, 3)*log_loss(1-1/x)


def fourth_strip():
    """Explicit zero-prime-pair witness including all three lower rows."""
    worst = {}
    for j in range(96):
        l, h = Q(1, 4)+Q(j, 1152), Q(1, 4)+Q(j+1, 1152)
        i = Box(mass(h).lo, mass(l).hi)
        k = Box(triprime(h).lo, triprime(l).hi)
        c = 1+k
        H, K = c*i, c*c+i*i
        ell = Box(optimistic_lower(h).lo, optimistic_lower(l).hi)
        L, Le, Lo = ell, ell*i, ell*k
        U, V = Q(10, 3)*i, Q(10, 3)*k
        lows = {"zero": box(0), "even_upper": (H+K-U)*HALF,
                "prime_lower": L-H, "odd_lower": Lo}
        highs = {"table": K*HALF, "even_lower": (H+K-Le)*HALF, "odd_upper": V}
        for n, low in lows.items():
            for m, high in highs.items():
                if m == "odd_upper" and n in ("zero", "odd_lower"):
                    # Both comparisons factor k >= 0, including k=0 at 1/3.
                    assert ell.hi < Q(10, 3)
                    continue
                key = f"{n} <= {m}"
                worst[key] = max(worst.get(key, Q(-10)), (low-high).hi)
    assert max(worst.values()) < 0
    return {"closed_cells": 96, "optimistic_level": "3/5",
            "upper_bounds_on_lower_minus_upper":
                {k: decimal(Q(ceil(v*10**8), 10**8), 8) for k, v in worst.items()}}


def finite_tests():
    limit = 512
    primes = {n for n in range(2, limit+1) if all(n % d for d in range(2, isqrt(n)+1))}
    factors = [[] for _ in range(limit+1)]
    for n in range(2, limit+1):
        p = next(p for p in sorted(primes) if n % p == 0)
        factors[n] = [p] + factors[n//p]
    checked = 0
    for n in range(10, limit+1, 2):
        for z in (3, 4, 5, 7, 11):
            rr = ss = re = ro = eo = oo = 0
            aa = sum(p >= z and n-p >= z and n-p in primes for p in primes)
            for m in range(z, n-z+1):
                p, q = factors[m], factors[n-m]
                if p[0] < z or q[0] < z:
                    continue
                rr += 1
                ss += (-1)**(len(p)+len(q))
                even = len(p) % 2 == 0
                odd = len(q) % 2 == 1 and len(q) > 1
                re += even
                ro += odd
                eo += even and odd
                oo += len(p) > 1 and len(p) % 2 == 1 and odd
            assert 4*aa == 3*rr+ss-4*re-8*ro+8*eo+4*oo
            if n <= z**3:
                assert 4*aa == 3*rr+ss-4*re
            checked += 1
    return checked


def certificate():
    roots = {name: root(name) for name in ("published", "preprint")}
    cut = Q(13, 35)
    i_cut = mass(cut)
    assert Q(roots["published"]["bracket"][1]) < Q("0.3995915010887")
    assert Q(roots["preprint"]["bracket"][1]) < Q(3, 8)
    return {"scope": "model zeros for unconditional sieve budgets; per-target score is a hypothesis",
            "format": 1, "kernel_log_terms": DEPTH, "roots": roots,
            "buchstab": {"beta": [str(BETA0), str(BETA1)], "cells": CELLS,
                         "area_scale": AREA_SCALE, "star_relative_surcharge": str(STAR_LOSS),
                         "rows": [{"base": str(t), "saving_units": savings(t)[0],
                                   "certified_cost": str(savings(t)[1])} for t in LEVELS]},
            "pieces": {n: [[str(p.end), p.kind, str(p.c)] for p in pieces(n)] for n in roots},
            "margins": {n: {str(g): report(margin(n, g)) for g in
                           (THIRD, Q(37, 100), Q(13, 35), Q(3, 8),
                            Q("0.3775"), Q(7, 18), Q(39, 100))}
                        for n in roots},
            "cut_13_35": {"upper_cost": report(cost("preprint", cut)),
                          "model_score": report(1+i_cut+i_cut*i_cut)},
            "fourth_root_strip": fourth_strip(), "finite_pair_rows": finite_tests()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    data = certificate()
    if args.verify:
        if json.loads(OUTPUT.read_text()) != data:
            raise SystemExit("results.json differs from the regenerated certificate")
        print("Verified both root brackets, six Buchstab budgets, 96 LP cells and",
              data["finite_pair_rows"], "finite pair tables.")
    elif args.write:
        OUTPUT.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n")
    else:
        print(json.dumps(data, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
