#!/usr/bin/env python3
"""Exact AO3 sieve budgets. All endpoint decisions use rational arithmetic."""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as Q
from functools import cache
from math import ceil, floor
from pathlib import Path

HALF, THIRD, K = Q(1, 2), Q(1, 3), Q(7, 32)
FLOOR = Q(249, 448)
PUB = Q(27, 49)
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
    hi = min(Q(9) if public else 1/(2*t-1), 1/(2*t-1))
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



# Integer geometry in thousandths. The interval prefixes contain real
# exponents. Endpoint sums and all branch decisions below are exact.
def middle_ceiling(t, public):
    if public:
        return min(2000-3*t, (64000-78*t)//103)
    return min((57000-64*t)//96, (64000-78*t)//68)


@cache
def subsets(n):
    return tuple(tuple(i for i in range(n) if mask >> i & 1)
                 for mask in range(1 << n))


def all_capacities(prefix, t, v, u, small_tail):
    """Cover A in [0, 1000/3] by exact intervals of peripheral assignments."""
    intervals = []
    for middle in subsets(len(prefix)):
        b_lo = sum(prefix[i][0] for i in middle)
        b_hi = sum(prefix[i][1] for i in middle)
        if b_hi > u:
            continue
        if b_lo < v:
            if not small_tail or b_hi > v:
                continue
            b_hi = v
        rest = [h for i, (_, h) in enumerate(prefix) if i not in middle]
        cap = t - b_hi
        total = sum(rest)
        if total > cap:
            continue
        # This is the prefix-square two-bin lemma for the remaining prefix.
        if 3*cap >= 1000 and all(sum(rest[:j])+2*p <= cap for j,p in enumerate(rest)):
            return True
        for indices in subsets(len(rest)):
            left = sum(rest[i] for i in indices)
            intervals.append((left, cap-total+left))
    reached = 0
    for left, right in sorted(intervals):
        if left > reached:
            break
        reached = max(reached, right)
        if 3*reached >= 1000:
            return True
    return False


@cache
def supports(t, pins, cutoff, public):
    """Sufficient recursive test. Failure only discards a candidate bound."""
    v, u = 2*t-1000, middle_ceiling(t, public)
    w = u-v
    if w <= 0 or t-v < 334:
        return False

    def visit(prefix, largest):
        if all_capacities(prefix, t, v, u, False):
            return True
        if not all_capacities(prefix, t, v, u, True):
            return False
        index = len(prefix)-len(pins)+1
        # One pin uses a lower vector. Two pins use an upper vector.
        cube = (index % 2 == 1) if len(pins) == 2 else (index % 2 == 0)
        factor = 3 if cube else 2
        room = t - sum(l for l, _ in prefix)
        limit = min(largest, (room+factor-1)//factor)
        if limit <= w:
            return True
        if len(prefix) >= 7:
            return False
        for lo in range(w, limit, 4):
            hi = min(lo+4, limit)
            if not visit(prefix+((lo,hi),), hi):
                return False
        return True

    return visit(pins, cutoff)


@cache
def g_node(i):
    return G(Q(i,1000))


def g_lo(s):
    return g_node(max(2000, floor(s*1000)))[0]


def g_hi(s):
    assert s <= 4
    return g_node(max(2000, ceil(s*1000)))[1]


def middle(b, public):
    if public:
        return min((1+b)/2, (2-(3+K)*b)/(2+2*K), (2-b)/3)
    return min(mixed(b), (2-(3-4*K)*b)/(2+2*K))


def joint(public):
    return ((2-2*K)/(8+4*K) if public else (1-K)/4)


def high_test(public):
    # The cutoff 3*q first meets the descending arm here.
    return Q(2)/(9+7*K) if public else (2-K)/9


@cache
def seed_level(public, qbin):
    levels = (562,566,570,574) if public else (570,574,578,582,584)
    c = 92 if public else 96
    return max((t for t in levels if supports(t, ((qbin,qbin+4),),
                                              min(c,qbin+4), public)), default=0)


@cache
def alternatives(public, qbin, rbin):
    """A fixed list of two-pin upper sieve candidates on a closed pin box."""
    pins = ((qbin,qbin+4), (rbin,rbin+4))
    levels = (562,564,566,568,570,572,574,576) if public else (570,574,578,580,582,584)
    out = []
    for t in levels:
        # Each candidate is independently certified at the chosen cutoff.
        for d in range(min(rbin+4,106), 83, -2):
            if supports(t, pins, d, public):
                out.append((Q(t,1000),Q(d,1000)))
                break
    return tuple(out)


def shifted_qbin(j):
    return 4*(j//8)  # j is in units of 1/2000


def candidate_upper(t, y, ql, qh, rl, rh):
    """Separate the reciprocal so that the cell width does not spoil its gain."""
    low, high = t-qh-rh, t-ql-rl
    arg = high/y-1
    if low <= 0 or arg > 4:
        return None
    return 2/high+g_hi(arg)/low


@cache
def double_cells(public):
    cells = []
    c = 92 if public else 96
    for j in range(2*c, 328):
        ql, qh = Q(j,2000), Q(j+1,2000)
        for i in range(2*c, j):  # closed rectangles below the diagonal
            rl, rh = Q(i,2000), Q(i+1,2000)
            opts = [(t,d,False) for t,d in alternatives(public,shifted_qbin(j),shifted_qbin(i))]
            # Two distinct pins in the middle; the quotient splits in two.
            merged = min(middle(ql+rl,public), middle(qh+rh,public))
            if merged >= (PUB if public else FLOOR) and merged-qh-rh >= THIRD:
                opts.append((merged,rl,True))
            bounds = [(candidate_upper(t,min(rl,d),ql,qh,rl,rh),t,d,merged_pin)
                      for t,d,merged_pin in opts]
            bounds = [entry for entry in bounds if entry[0] is not None]
            if bounds:
                cells.append((ql,qh,rl,rh,min(bounds)))
    return cells


@cache
def occupied(public):
    """Witnesses that actually receive positive credit at one of the row caps."""
    boxes = set()
    merged_credit = Q(0)
    merged_count = 0
    caps = (PUB,) if public else CAPS
    for ql,qh,rl,rh,(upper,level,d,merged) in double_cells(public):
        for cap in caps:
            ref = max(cap,middle(qh,public))
            if level < ref:
                continue
            low = (2+g_lo((ref-qh-rh)/rh-1))/(ref-ql-rl)
            if low <= upper:
                continue
            if merged:
                if cap == caps[0]:
                    merged_count += 1
                    merged_credit += down((low-upper)*(qh-ql)*(rh-rl)/(qh*rh))
            else:
                boxes.add((shifted_qbin(int(ql*2000)),shifted_qbin(int(rl*2000)),
                           int(level*1000),int(d*1000)))
            break
    return sorted(boxes), merged_count, down(merged_credit,10**8)


def micro_surplus():
    """A positive first lower strictly past 19/96, with a BV fallback."""
    a, width, c = Q(19,96),Q(1,100000),Q(19,100)
    h = a+width
    s = 3*h-mixed(h)
    frac = s/a
    neg = 2/(mixed(h)-h)*frac/(1-frac)
    # Relative to the reciprocal reference: BV costs <= 20; the reference >= 10.
    assert HALF-2*h > Q(1,10)
    assert mixed(a)-h-(mixed(h)-h)/2 <= Q(1,5)
    # On the sliver r >= (theta(q)-q)/2, D_ref <= (theta(q)-q)/2 <= 1/5.
    assert (mixed(a)-a)/2 <= Q(1,5)
    loss = 10*s/(2*c)
    saving = Q(0)
    for i in range(190,197):
        l,r = Q(i,1000),Q(i+1,1000)
        m = min(mixed(l),mixed(r))
        assert 2*h <= m-r and r <= (mixed(h)-h)/2
        den = max(mixed(joint(False)),mixed(a))-a-l
        assert m > mixed(a)
        saving += 2*(m-mixed(a))*(r-l)/(den*den*r)
    net = saving-neg-loss
    assert net > 0 and 2 < (mixed(h)-h)/c and (mixed(a)-a)/c < 4
    return down(net*width/h), net


@cache
def credits(public, cap):
    c = Q(92 if public else 96,1000)
    seed = Q(0)
    for j in range(172,328):
        lo, hi = Q(j,2000), Q(j+1,2000)
        t = Q(seed_level(public,shifted_qbin(j)),1000)
        ref = max(cap,middle(hi,public))  # increasing before .164
        if t > ref:
            ylo,yhi = min(lo,c),min(hi,c)
            assert 3*yhi <= max(PUB if public else FLOOR,middle(lo,public))-hi
            seed += (hi-lo)*(t-ref)*slope_bin(ceil(25*(t-lo)/ylo))/(hi*yhi*yhi)
    small = Q(0)
    for ql,qh,rl,rh,(upper,level,_,_) in double_cells(public):
        ref = max(cap,middle(qh,public))
        if level < ref:
            continue
        low = (2+g_lo((ref-qh-rh)/rh-1))/(ref-ql-rl)
        gain = max(0,low-upper)
        small += down(gain*(qh-ql)*(rh-rl)/(qh*rh))
    high = Q(0)
    peak, stop = joint(public), high_test(public)
    # Where t drives the reference, its two slots accept both pins by 3q <= t.
    for j in range(ceil(4000*peak),floor(4000*stop)):
        ql,qh = Q(j,4000),Q(j+1,4000)
        ref = max(cap,middle(ql,public))   # decreasing on this interval
        for i in range(640,j):
            rl,rh = Q(i,4000),Q(i+1,4000)
            alt = min(middle(rl,public),middle(rh,public))
            if alt <= ref or 2*qh > alt-rh:
                continue
            assert alt-rh >= THIRD and alt-ql-rl <= 3*rl
            den0,den1 = ref-ql-rl,alt-ql-rl
            high += down(2*(alt-ref)/(den0*den1)*(qh-ql)*(rh-rl)/(qh*rh))
    beyond = micro_surplus()[0] if not public and cap <= Q(59,100) else Q(0)
    return tuple(down(x,10**8) if j!=3 else x for j,x in enumerate((seed,small,high,beyond)))


CAPS = tuple(Q(i,1000) for i in (556,560,564,568,572,576,580,584,590,598))


@cache
def rows(name):
    public = name != "preprint"
    if public:
        levels = [PUB]
        if name == "published":
            levels += [Q(i,1000) for i in range(570,589,2)]
    else:
        levels = [FLOOR]+[Q(i,1000) for i in range(556,598)]
    out = []
    for t in levels:
        cap = (t if t == PUB else Q(3,5)) if public else next(c for c in CAPS if t<=c)
        one = one_pin(t,public)
        charge = up(2/t-one-sum(credits(public,cap)), BUDGET)
        out.append((t,charge,one,cap))
    return out


@cache
def selected(name):
    picked = []
    for t,c,_,_ in rows(name):
        if not picked or c < picked[-1][1]:
            picked.append((t,c))
    return picked


@cache
def pieces(name):
    r = selected(name)
    def low(t):
        if name != "preprint":
            return max(THIRD,((5+3*K)*t-2)/(3+K),4*t-2)
        return max(THIRD,(5*t-2+K)/3)
    return ([(low(r[j+1][0]),r[j][1]) for j in range(len(r)-1)]+
            [(1-t,c) for t,c in reversed(r[1:])]+[(HALF,r[0][1])])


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




def build():
    assert middle_ceiling(562,True) >= 2*92
    assert 2*(2*PUB-1) == (2-(2+2*K)*PUB)/(3+K)
    assert Q(17,32) < PUB and Q(9,17) < PUB
    assert Q(153,256)/3 == Q(51,256) < Q(1,5)
    report = {}
    for name,g in (("published",Q(3,8)),("preprint",Q(37,100))):
        public = name == "published"
        result = crossing(name)
        result.update(benchmark=str(g), margin=show(margin(name,g)),
                      cost_at_benchmark=show(cost(name,g)),
                      ordinary_rows=[{"level":str(t),"charge":str(c),"one_pin":str(a),"cap":str(cap)}
                                     for t,c,a,cap in rows(name)],
                      credit_caps={str(cap):dict(zip(("seed","double","swapped","past_parity"),
                                                     map(str,credits(public,cap))))
                                   for cap in dict.fromkeys(row[3] for row in rows(name))},
                      retained_rows=len(selected(name)),
                      used_packing_witnesses=len(occupied(public)[0]),
                      merged_middle_cells_at_first_cap=occupied(public)[1],
                      merged_middle_credit_at_first_cap=str(occupied(public)[2]),
                      seed_staircase={str(j):seed_level(public,j) for j in range(84,164,4)})
        left, right = map(Q, result["open_root"])
        assert right-left == Q(1,10**13) and left < right < g
        assert margin(name,left)[1] < 0 < margin(name,right)[0]
        tol = Q(1,10000) if public else Q(1,1000)
        assert 2*tol < margin(name,g)[0] and all(3 <= c <= 4 for _,c in pieces(name))
        assert all(a < b for (a,_),(b,_) in zip(pieces(name),pieces(name)[1:]))
        report[name] = result
    report["v1_past_parity"] = {"outer_width":"1/100000","inner_lower":str(micro_surplus()[1]),
                                "common_level_zero_from":"51/256"}
    uniform = "published_uniform"
    report[uniform] = dict(crossing(uniform), charge=str(rows(uniform)[0][1]),
                           margin_at_3_8=show(margin(uniform,Q(3,8))))
    assert margin(uniform,Q(3,8))[0] > Q(1,5000)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify",action="store_true")
    args = parser.parse_args()
    result = build()
    if args.verify:
        if result != json.loads(OUTPUT.read_text()):
            raise SystemExit("certificate mismatch")
    else:
        OUTPUT.write_text(json.dumps(result,indent=2)+"\n")
    for name in ("published","preprint"):
        print(name,result[name]["open_root"],result[name]["margin"])


if __name__ == "__main__":
    main()
