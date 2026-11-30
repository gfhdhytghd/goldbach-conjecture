#!/usr/bin/env python3
"""Exact AM3 sieve budgets. All endpoint decisions use rational arithmetic."""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as Q
from functools import cache
from math import ceil, floor
from pathlib import Path

HALF, THIRD, K = Q(1, 2), Q(1, 3), Q(7, 32)
FLOOR, SEED, D = Q(249, 448), Q(57, 100), Q(267, 2500)
PUB = Q(11, 20)
HIGH_CREDIT = Q(4, 10**9)
SCALE = 10**20
BUDGET = 10**7
OUTPUT = Path(__file__).with_name("results.json")


def down(x, unit=SCALE):
    return Q(floor(x*unit), unit)


def up(x, unit=SCALE):
    return Q(ceil(x*unit), unit)


def fixed(x, places):
    n = abs(x)*10**places
    assert n.denominator == 1
    a, b = divmod(int(n), 10**places)
    return f"{'-' if x < 0 else ''}{a}.{b:0{places}d}"


def show(interval, n=17):
    return [fixed(down(interval[0], 10**n), n), fixed(up(interval[1], 10**n), n)]


@cache
def oddlog(v):
    """log((1+v)/(1-v)), using an odd Taylor polynomial."""
    assert 0 <= v <= Q(3, 4)
    p = sum(2*v**(2*j+1)/(2*j+1) for j in range(32))
    return down(p), up(p+2*v**65/(65*(1-v*v)))


@cache
def mass(a):
    return oddlog(1-2*a)


@cache
def G(s):
    """Integral from 2 to max(2,s) of 2 log(w-1)/w, s <= 4."""
    if s <= 2:
        return Q(0), Q(0)
    v = (s-2)/s
    assert 0 < v <= HALF
    n = 40
    h = Q(0)
    val = Q(0)
    for j in range(1, n+1):
        if j % 2:
            h += Q(1, j)
        val += 4*h*v**(j+1)/(j+1)
    return down(val), up(val+4*v**(n+2)/(1-v))


def one_pin(t, public=False):
    """Exact-change-of-variable quadrature on the increasing/decreasing arms."""
    b = 3+K if public else Q(3)
    a = 2+2*K if public else Q(2)
    intercept = Q(2) if public else 2-K
    # theta(q) = min((1+q)/2, (intercept-b*q)/a)
    joint = (2*intercept-a)/(a+2*b)
    lo = max(Q(5), b/(intercept-a*t))
    hi = min(Q(25, 3) if public else 1/(2*t-1), 1/(2*t-1))
    assert lo <= 1/joint <= hi or hi < lo
    if hi <= lo:
        return Q(0)
    def segment(m, c, l, r):
        L, R = G(m*l+c), G(m*r+c)
        return (R[0]-L[1])/m, (R[1]-L[0])/m
    rise = segment(HALF, -HALF, 1/joint, hi)
    fall = segment(intercept/a, -1-b/a, lo, 1/joint)
    base = segment(t, -1, lo, hi)
    return down(max(Q(0), rise[0]+fall[0]-base[1]))


def mixed(b):
    return min((1+b)/2, (2-K-3*b)/2)


@cache
def slope_bin(j):
    # Normalized lower-sieve derivative on s <= j/25, s >= 3.
    s = Q(j, 25)
    assert 3 < s <= 6
    upper_f = Q(9, 16)
    if s <= 5:
        # f(s) <= f(s_endpoint) <= (2 log(s-1) + (s-4)_+^3/18)/s.
        upper_f = min(upper_f, (2*oddlog((s-2)/s)[1]+max(Q(0), s-4)**3/18)/s)
    lower_F = (2+G(s-2)[0])/(s-1)
    return down(max(Q(0), (lower_F-upper_f)/s), 10**7)


def lift(t):
    if t >= SEED:
        return Q(0)
    total = Q(0)
    lo, hi = Q(86, 1000), Q(141, 1000)
    for j in range(80):
        l = lo + (hi-lo)*j/80
        h = l + (hi-lo)/80
        ylo, yhi = min(l, D), min(h, D)
        s_hi = (SEED-l)/ylo
        base = max(t, mixed(h))
        total += (h-l)*max(0, SEED-base)*slope_bin(ceil(25*s_hi))/(h*yhi*yhi)
    return down(total)


@cache
def rows():
    levels = [FLOOR] + [Q(i, 2500) for i in range(1390, 1495)
                         if FLOOR < Q(i, 2500) < Q(153, 256)]
    out = []
    for t in levels:
        gain, seed = one_pin(t), lift(t)
        cost = up(2/t-gain-seed, BUDGET) - (HIGH_CREDIT if t <= Q(59,100) else 0)
        out.append((t, cost, gain, seed))
    assert all(a[1] > b[1] for a,b in zip(out,out[1:]))
    return out


@cache
def pieces(name):
    if name == "published":
        return [(HALF, up(2/PUB-one_pin(PUB, True), BUDGET))]
    R = rows()
    def low(t):
        return max(THIRD, (5*t-2+K)/3)
    return ([(low(R[j+1][0]), R[j][1]) for j in range(len(R)-1)] +
            [(1-t,c) for t,c,_,_ in reversed(R[1:])] + [(HALF,R[0][1])])


@cache
def cost(name, a):
    l = h = Q(0)
    for e,c in pieces(name):
        if a < e:
            x, y = mass(a), mass(e)
            l += c*(x[0]-y[1])
            h += c*(x[1]-y[0])
            a = e
    return l,h


def margin(name, a):
    l,h = mass(a)
    L,H = cost(name,a)
    return 1+l+l*l-H,1+h+h*h-L


def crossing(name):
    den = 10**13
    a,b = den//3+1, den//2
    while b-a > 1:
        m = (a+b)//2
        L,H = margin(name,Q(m,den))
        if H < 0:
            a=m
        elif 0 < L:
            b=m
        else:
            raise ArithmeticError("increase Taylor order")
    l,h = Q(a,den),Q(b,den)
    return {"open_root": [fixed(l,13),fixed(h,13)],
            "left_margin": show(margin(name,l),19),
            "right_margin": show(margin(name,h),19)}


def high_pin_test():
    """Two Buchstab steps where the direct lower function is already zero."""
    q0, width = Q(19,96), Q(1,10**6)
    q1, cut, l, h = q0+width, Q(19,100), Q(193,1000), Q(195,1000)
    t0, t1 = mixed(q0), mixed(q1)
    assert t0 == 3*q0 and t1 < 3*q1
    assert cut < l < h < q0 and 2*q1 < mixed(h)-h
    assert 2*(h-l) > 0 and Q(1,2)-2*q1 > Q(1,10)
    # log(1-u) >= -u/(1-u), where u=(3q-t)/q.
    u = (3*q1-t1)/q0
    baseline_loss = 2/(t1-q1)*u/(1-u)
    sliver_loss = 20*(3*q1-t1)/(2*cut)
    # Both residual levels on [l,h] are positive and at most 21/100.
    assert max(t0, mixed(h))-q0-l < Q(21,100)
    saving = 2*(mixed(l)-t0)/Q(21,100)**2*(h-l)/h
    lower = saving-baseline_loss-sliver_loss
    assert lower > Q(8,10000)
    assert lower*width/Q(1,5) > HIGH_CREDIT and q1 < Q(1,5)
    return {"q_interval":[str(q0),str(q1)], "lower_cut":str(cut),
            "swapped_interval":[str(l),str(h)], "reference_loss_upper":str(baseline_loss),
            "sliver_loss_upper":str(sliver_loss),"double_upper_saving_lower":str(saving),
            "net_lower":str(lower),"outer_credit":str(HIGH_CREDIT),
            "used_for_preprint_levels_at_most":"59/100"}


def dense_obstructions():
    """Open exponent boxes for squarefree moduli in the modified support."""
    eps = Q(1,10**6)
    witnesses = []
    for count, big, tiny_count, outer, inner in (
        (4, Q(195,1000), 52, Q(66,100), Q(33,100)),
        (2, Q(32,100), 87, Q(59,100), Q(30,100)),
    ):
        centers = [big]*count + [Q(4,1000)]*tiny_count
        upper = [v+eps for v in centers]
        lower = [v-eps for v in centers]
        max_cube = max(sum(upper[:j])+3*upper[j] for j in range(0,len(upper),2))
        # Remove the first prime. Every remaining lower-sieve cube test
        # plus the pinned exponent equals an original odd-prefix test.
        lower_max = max(upper[0]+sum(upper[1:j])+3*upper[j] for j in range(2,len(upper),2))
        assert max(max_cube, lower_max) < 1
        assert Q(987,1000) < sum(lower) <= sum(upper) < Q(989,1000)
        assert lower[0] > Q(3,10) or upper[1]+upper[3] < Q(2,5)
        assert lower[0]+lower[1] > Q(3,10)
        assert lower[0] > Q(3,10) or lower[1]+lower[2] > Q(3,10)
        slack = Q(14,1000)
        bins = [inner, outer-inner+slack, sum(upper)-outer+slack]
        capacity = sum(int(v//lower[0]) for v in bins)
        assert capacity < count
        witnesses.append({"large_count":count,"large_center":str(big),"small_count":tiny_count,
                          "small_center":"1/250","radius":str(eps),"odd_prefix_cube_upper":str(max_cube),
                          "pinned_lower_cube_plus_pin_upper":str(lower_max),
                          "recursive_scales":[str(outer),str(inner)],
                          "maximum_large_primes_in_three_bins":capacity})
    return witnesses


def build():
    assert 2 + G(4)[1] < 5 * Q(9, 16)
    result = {
        "published": crossing("published"),
        "preprint": crossing("preprint"),
        "published_level": str(PUB),
        "published_cost": str(pieces("published")[0][1]),
        "published_saving_lower": str(one_pin(PUB, True)),
        "seed_level": str(SEED),
        "seed_cutoff": str(D),
        "above_parity_test": high_pin_test(),
        "dense_support_obstructions": dense_obstructions(),
        "base_levels": [
            {
                "t": str(t),
                "one_pin_lower": str(gain),
                "seed_lift_lower": str(seed),
                "cost": str(coefficient),
            }
            for t, coefficient, gain, seed in rows()
        ],
    }
    for name, benchmark in [("published", Q(7, 18)), ("preprint", Q(10, 27))]:
        benchmark_margin = margin(name, benchmark)
        assert benchmark_margin[0] > 0
        result[name]["benchmark"] = str(benchmark)
        result[name]["benchmark_margin"] = show(benchmark_margin)
        result[name]["benchmark_cost"] = show(cost(name, benchmark))
        result[name]["margin_at_0.370"] = show(margin(name, Q(37, 100)))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true",
                        help="recompute every field and compare it with results.json")
    args = parser.parse_args()
    result = build()
    if args.verify:
        if json.loads(OUTPUT.read_text()) != result:
            raise SystemExit("certificate mismatch")
    else:
        OUTPUT.write_text(json.dumps(result, indent=2) + "\n")
    for name in ("published", "preprint"):
        print(name, result[name])


if __name__ == "__main__":
    main()
