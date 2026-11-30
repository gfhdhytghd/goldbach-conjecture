#!/usr/bin/env python3
"""AP3. Integer geometry and outward rational Buchstab quadrature."""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as Q
from functools import cache, lru_cache
from itertools import combinations, product
from math import ceil, floor
from pathlib import Path

OUTPUT = Path(__file__).with_name("results.json")
K = Q(7, 32)
BASE = Q(249, 448)
PEAK = Q(153, 256)
SCALE = 10**20
GRID = 4000


def down(x, scale=SCALE):
    return Q(floor(x*scale), scale)


def up(x, scale=SCALE):
    return Q(ceil(x*scale), scale)


def fixed(x, digits):
    a = abs(x)*10**digits
    assert a.denominator == 1
    whole, rest = divmod(int(a), 10**digits)
    return f"{'-' if x < 0 else ''}{whole}.{rest:0{digits}d}"


@cache
def log_box(v):
    assert 0 <= v <= Q(3, 4)
    val = sum(2*v**(2*j+1)/(2*j+1) for j in range(32))
    return down(val), up(val + 2*v**65/(65*(1-v*v)))


@cache
def area(s):
    if s <= 2:
        return Q(0), Q(0)
    v = (s-2)/s
    assert v <= Q(1, 2)
    val = h = Q(0)
    for j in range(1, 41):
        if j % 2:
            h += Q(1, j)
        val += 4*h*v**(j+1)/(j+1)
    return down(val), up(val + 4*v**42/(1-v))


@cache
def one_pin(t):
    """Integral of the improved one-pin lower minus the constant-level lower."""
    h, b, a = 2-K, Q(3), Q(2)
    joint = (2*h-a)/(a+2*b)
    lo, hi = max(Q(5), b/(h-a*t)), 1/(2*t-1)
    if lo >= hi:
        return Q(0)
    assert lo <= 1/joint <= hi
    def arc(m, c, l, r):
        L, R = area(m*l+c), area(m*r+c)
        return (R[0]-L[1])/m, (R[1]-L[0])/m
    rise = arc(Q(1, 2), Q(-1, 2), 1/joint, hi)
    fall = arc(h/a, -1-b/a, lo, 1/joint)
    base = arc(t, -1, lo, hi)
    return down(max(Q(0), rise[0]+fall[0]-base[1]))


# Geometry in 1/1000 units. U is rounded DOWN. Every bit of a coverage
# mask represents a full CLOSED interval of input exponents of length 1/1000.
@lru_cache(maxsize=1800)
def assignments(cells):
    if not cells:
        return ((0, 0, 0, 0, 0, 0),)
    (lo, hi), *tail = cells
    out = []
    for a, A, b, B, c, C in assignments(tuple(tail)):
        out.extend(((a+lo,A+hi,b,B,c,C), (a,A,b+lo,B+hi,c,C),
                    (a,A,b,B,c+lo,C+hi)))
    return tuple(out)


def window(t):
    return min(2000-3*t, (57000-64*t)//96)


def mask(l, r):
    return ((1 << max(0, r-l))-1) << max(l, 0)


@lru_cache(maxsize=35000)
def cover(t, cells, small):
    v, u = 2*t-1000, window(t)
    covered = 0
    for a,A,b,B,c,C in assignments(cells):
        if b >= v and B <= u:                 # middle frozen
            covered |= mask(A, t-B-C)
        if small and B <= v:                  # grow middle
            covered |= mask(A, t-v-C)
        if B <= u:                            # last frozen
            covered |= mask(max(A, t-u-c), t-C-max(B,v))
            if small:                         # grow last from t-n-u
                covered |= mask(A, t-C-u)
        # First frozen. A deficit d=n-a changes the lower endpoint of the
        # middle interval to v+2d and its upper endpoint to u(t,d).
        room = t-A-C
        if B <= room and B <= u and v <= room:
            d = min((57000-64*t-96*B)//32, (2000-3*t-B)//2,
                    (153000-256*t)//224, (3000-5*t)//4, (room-v)//2)
            covered |= mask(A, a+d)
    return covered


def covered(t, cells, limit, small):
    return cover(t, cells, small) & limit == limit


@cache
def supports(t, pins, cutoff, upper, domain, fuel=3):
    """Each allowed ordered free continuation is certified, including the empty one."""
    v, u = 2*t-1000, window(t)
    if u < v:
        return False
    w = u-v
    def visit(cells, largest, spent, j, depth):
        if covered(t,cells,mask(*domain),False):
            return True
        if not covered(t,cells,mask(*domain),True):
            return False
        factor = 3 if upper is not None and ((j % 2 == 1) == upper) else 2
        top = min(largest, (t-spent+factor-1)//factor)
        if top <= w:
            return True
        if not depth:
            return False
        for l in range(w, top, 4):
            h = min(top, l+4)
            if not visit(cells+((l,h),), h, spent+l, j+1, depth-1):
                return False
        return True
    return visit(pins, cutoff, sum(l for l,_ in pins), 1, fuel)

# Relative levels and lengths have denominator UNIT. Costs are rounded down
# in COST units at each improvement, then multiplied by lower reciprocal masses.
UNIT, COST, MASS, SLOPE = 224000, 10**9, 10**10, 10**8
def tick(i):
    return i*(UNIT//1000)


def theta(x):
    return min((UNIT+x)//2, (57*(UNIT//32)-3*x)//2)


def theta_range(l, h):
    peak_at = 25*UNIT//128
    return min(theta(l),theta(h)), theta(min(max(l,peak_at), h))


@cache
def reciprocal(l, h):
    """4 fine cells per thousandth, including every diagonal half cell."""
    return floor(MASS*sum((Q(1,i+1) for i in range(4*l,4*h)), Q(0)))


@cache
def derivative(lower, j):
    s = Q(j, 40)
    if j>400:
        return 0
    # F >= exp(-gamma) >= f. Integrating the opposite derivative on
    # [v-1,v-1/40] gives an independent strictly positive lower slope.
    boot=0
    if (lower and j>120) or (not lower and j>120):
        boot=sum(derivative(not lower,max(40 if lower else 80,j-i))
                 for i in range(1,40))//j
        if not lower:
            boot=min(boot,2*SLOPE//9)
    if lower:
        if s < 2 or s > 6:
            return boot
        f = Q(9,16)
        if s <= 5:
            f = min(f,(2*log_box((s-2)/s)[1]+max(Q(0),s-4)**3/18)/s)
        F = (2+area(s-2)[0])/(s-1)
    else:
        if s <= 3:
            return floor(SLOPE*2/s**2) if s > 0 else 0
        if s > 5:
            return boot
        F = (2+area(s-1)[0])/s
        f = 2*log_box((s-3)/(s-1))[1]/(s-1)
    return max(boot, floor(SLOPE*(F-f)/s))


def gain(lower, t, base, a, A, y, Y):
    """(Positive) level difference at one cutoff; includes the zero of f."""
    ll = max(base, A+2*Y) if lower else base
    if t <= ll:
        return 0
    if not lower and t-a <= 3*y:
        return 2*COST*UNIT*(t-ll)//((ll-a)*(t-a))
    total = 0
    for step in range(4):
        left=ll+(t-ll)*step//4
        right=ll+(t-ll)*(step+1)//4
        j = (40*(right-a)+y-1)//y
        total += (right-left)*derivative(lower,j)
    return COST*UNIT*total//(SLOPE*Y**2)


# Nominal levels whose coefficients are used on the large rectangular tiles.
LEVELS = tuple(range(564,598,2))
CUTS = (60,64,72,80,88,96,104,112,120,132,144,160,176,192)
SHORT = (0,334)
# Coarse geometry boxes have width four thousandths. Exponents in each box
# are real; the numerical quadrature inside is twice as fine on each axis.
@cache
def certified(pins, cutoff, domain):
    for t in reversed(LEVELS):
        if supports(t,pins,cutoff,len(pins)%2==0,domain,4):
            return t
    return 0


def box(i):
    lo = 4*(i//4)
    return lo,lo+4


@cache
def options(js, domain):
    pins = tuple(box(j) for j in js)
    last = js[-1]
    cuts = tuple(d for d in CUTS if d < last)+(last,)
    out = []
    for d in reversed(cuts):
        T = max(certified(pins, d, SHORT),
                certified(pins,d,domain) if domain else 0)
        if T and (not out or T > out[-1][0]):
            out.append((T,d))
    return tuple(out)


def merged(pins):
    """Freeze a nonempty subset in the middle; other pins split in two."""
    best = code = 0
    for flags in product((False,True), repeat=len(pins)):
        if not any(flags):
            continue
        lo = sum(l for on,(l,_) in zip(flags,pins) if on)
        hi = sum(h for on,(_,h) in zip(flags,pins) if on)
        t = theta_range(lo,hi)[0]
        if t-hi < tick(334):
            continue
        spent = 0
        for on,(_,h) in zip(flags,pins):
            if not on:
                if spent+2*h > t-hi:
                    break
                spent += h
        else:
            if t>best:
                best=t
                code=sum(1<<i for i,on in enumerate(flags) if on)
    return best,code


# a third pin uses an unconditionally two-factorable quotient on frozen
# subsets. In the paired expansion its fourth upper can always use the
# reference when q+r+3s <= B. A smaller cutoff also has a small-tail witness.
@cache
def triple_options(j,i,k):
    pins = tuple((tick(l),tick(l+2)) for l in (j,i,k))
    return merged(pins)


@cache
def fourth_option(j,i,k,u,h):
    # In this slab the fourth pin is strictly below the third. The others
    # may share a band; their ordered simplex factors are applied outside.
    pins = tuple((tick(l),tick(l+step)) for l,step in ((j,4),(i,4),(k,4),(u,h-u)))
    return merged(pins)


@cache
def cap_data(cap, domain):
    """Bellman comparisons on closed pin boxes, rounded in the safe direction."""
    total = one = two = three = four = 0
    diag2 = diag3 = 0
    # In each pair we can use a moving last cutoff or a fixed preceding one.
    outer_rows = []
    decisions = []
    for j in range(60,196,2):
        q,Qh = tick(j),tick(j+2)
        Bmin = max(int(BASE*UNIT),theta_range(q,Qh)[0])
        B = max(cap,theta_range(q,Qh)[1])
        assert Bmin >= 3*Qh or theta_range(q,Qh)[0] >= 3*Qh
        # A high cutoff certified for a lower weight can also be used at a
        # smaller cutoff, so retain all such choices.
        first_cuts = sorted({d for d in CUTS if 72 <= d < j} | {min(72,j),j})
        best = (0,0,0,0,0,0,0)
        pair_scores = {}
        pair_choices = {}
        for i in range(min(72,j), j+1, 2):
            r,Rh = tick(i),tick(i+2)
            a,A = q+r,Qh+Rh
            opt = options((j,i), domain)
            exact, mask2 = merged(((q,Qh),(r,Rh)))
            choices=[(0,i,exact)]   # moving r
            for d in sorted({60,i}|{x for x in CUTS if x<=i}|{x for _,x in opt}):
                high=max((tick(T) for T,y in opt if y>=d),default=0)
                choices.append((1,d,max(exact,high)))
            by_cut = {}
            subpolicy = {}
            cum3=cum4=cumd=0
            for k in range(i,59,-2):
                s,Sh=tick(k),tick(k+2)
                if a+3*s <= tick(598):
                    T,mask3 = triple_options(j,i,k)
                    g3 = gain(True,T,B,a+s,A+Sh,s,Sh)
                    g4 = selected_e = selected_mask = 0
                    if Bmin>=A+3*Sh:
                        # Each child exists at B over the whole interval.
                        # The fourth upper uses a frozen subset or a certified
                        # small tail, including the first free upper cube test.
                        fourth=code4=0
                        for u in reversed(range(36,k+1,2)):
                            h=u+2
                            T4,mask4=fourth_option(4*(j//4),4*(i//4),4*(k//4),u,h)
                            term=gain(False,T4,B,a+s+tick(u),A+Sh+tick(h),
                                      tick(u),tick(h))*reciprocal(u,h)//(MASS*(1+(u==k)+(u==i)+(u==j)))
                            if term:
                                code4|=mask4 << (4*((u-36)//2))
                                fourth+=term
                            if u in (36,44,52,60,64,72,80,88,96,104,112,120):
                                candidate=fourth+gain(True,T,B,a+s,A+Sh,tick(u),tick(u))
                                if candidate>g4:
                                    g4,selected_e,selected_mask=candidate,u,code4
                    if g3>0 or g4>0:
                        subpolicy[k]=(k,mask3,selected_e if g4>g3 else 0,
                                      selected_mask if g4>g3 else 0)
                    div = 1+int(k==i)+int(k==j)
                    m = reciprocal(k,k+2)
                    cum3+=g3*m//(MASS*div)
                    cum4+=max(0,g4-g3)*m//(MASS*div)
                    if k==i:
                        cumd+=max(g3,g4)*m//(MASS*div)
                by_cut[k]=(cum3,cum4,cumd)
            # A moving cutoff r has no triple integral. A fixed cutoff at the
            # bottom of its band includes the appropriate diagonal simplex.
            best_pair=(0,0,0,0)
            for fixed_d,d,T in choices:
                level_gain=gain(False,T,B,a,A,tick(d) if fixed_d else r,tick(d) if fixed_d else Rh)
                tr,qu,di=by_cut[d] if fixed_d else (0,0,0)
                if level_gain+tr+qu>sum(best_pair[:3]):
                    best_pair=(level_gain,tr,qu,di)
                    pair_choices[i]=(i,d if fixed_d else 0,T,mask2,
                                     [v for k,v in sorted(subpolicy.items()) if fixed_d and k>=d])
            pair_scores[i]=best_pair
        chosen=(j,j,0,[])
        for c in first_cuts:
            seed,T1 = max(((gain(True,tick(T),B,q,Qh,tick(c),tick(c)),T)
                           for T,d in options((j,),domain) if d>=c),default=(0,0))
            d2=d3=d4=di2=di3=0
            for i in range(c,j+1,2):
                if i not in pair_scores:
                    continue
                s2,s3,s4,di=pair_scores[i]
                rm=reciprocal(i,i+2)
                denom=MASS*(1+int(i==j))
                d2+=s2*rm//denom
                d3+=s3*rm//denom
                d4+=s4*rm//denom
                di2+=(s2+s3+s4)*rm//denom if i==j else 0
                di3+=di*rm//denom
            vals=[x*reciprocal(j,j+2)//MASS for x in (seed,d2,d3,d4,di2,di3)]
            score=sum(vals[:4])
            if score>best[0]:
                best=(score,*vals)
                chosen=(j,c,T1 if seed else 0,[v for i,v in sorted(pair_choices.items()) if i>=c])
        total+=best[0]
        one+=best[1]; two+=best[2]; three+=best[3]; four+=best[4]
        diag2+=best[5]; diag3+=best[6]
        outer_rows.append(best[1:5])
        decisions.append(chosen)
    assert total==one+two+three+four
    return (total,one,two,three,four,diag2,diag3,outer_rows,decisions)


@cache
def swapped(cap):
    total=0
    for j in range(784,791):
        q,Qh=j*(UNIT//4000),(j+1)*(UNIT//4000)
        ref=max(cap,theta_range(q,Qh)[1])
        assert theta_range(q,Qh)[0]>=3*Qh
        for i in range(640,j):
            r,Rh=i*(UNIT//4000),(i+1)*(UNIT//4000)
            T=theta_range(r,Rh)[0]
            if T>=tick(334)+Rh and 2*Qh<=T-Rh:
                total+=gain(False,T,ref,q+r,Qh+Rh,r,Rh)//((i+1)*(j+1))
    return total


# Descending direct windows are nested. Rates are evaluated at each actual
# row; only the extra credits use the next higher reference cap.
CAPS = (int(BASE*UNIT),)+tuple(tick(c) for c in (560,566,572,578,584,590,594,598))


def rows():
    out = []
    last = None
    for t in [BASE]+[Q(i,3200) for i in range(1779,1913)]:
        cap=next(c for c in CAPS if t*UNIT<=c)
        credit=cap_data(cap,None)[0]+swapped(cap)
        charge=up(2/t-one_pin(t)-Q(credit,COST),10**7)
        if last is None or charge<last:
            out.append((t,charge,cap))
            last=charge
    return out


def partitions(rs):
    steps=[(max(Q(1,3),(5*t-2+K)/3),None) for t,_,_ in rs[1:]]
    pieces=[(x,rs[j][1]) for j,(x,_) in enumerate(steps) if x>Q(1,3)]
    # On the rising side the next direct level enters at its own left edge.
    return pieces+[(1-t,c) for t,c,_ in reversed(rs[1:])]+[(Q(1,2),rs[0][1])]


def margin(pieces,g):
    lo,hi=log_box(1-2*g)
    lb=1+lo+lo*lo
    ub=1+hi+hi*hi
    for end,c in pieces:
        if g<end:
            l,h=log_box(1-2*end)
            lb-=c*(hi-l)
            ub-=c*(lo-h)
            g,lo,hi=end,l,h
    return lb,ub


def crossing(pieces):
    lo,hi=10**13//3+1,10**13//2
    while hi-lo>1:
        m=(lo+hi)//2
        l,h=margin(pieces,Q(m,10**13))
        if h<0: lo=m
        elif l>0: hi=m
        else: raise ValueError("unresolved root sign")
    return lo,hi


def extra_direct():
    # q in [788,789]/4000, r in [710,711]/4000, n in [.375,.376].
    q,Qh,r,Rh=(Q(i,4000) for i in (788,789,710,711))
    T=Q(477,800)
    delta=Q(376,1000)-q-r
    b=2*T-1+2*delta
    assert Qh+Rh<=Q(3,8) and 3*b<=2-K-2*T-delta and b<=2-3*T-2*delta
    assert Qh+Rh+b<T and (2-K+3*Q(376,1000))/5< Q(theta(int(q*UNIT)),UNIT)
    assert theta(int(Rh*UNIT))<theta(int(Qh*UNIT))
    return gain(False,int(T*UNIT),theta(int(q*UNIT)),int((q+r)*UNIT),
                int((Qh+Rh)*UNIT),int(r*UNIT),int(Rh*UNIT))//(789*711)


def final_pieces(rs):
    intervals=[]
    start=Q(1,3)
    for end,c in partitions(rs):
        if end<=start:
            continue
        for x in sorted({x for x in (Q(3,8),Q(47,125),end) if start<x<=end}):
            charge=c-(Q(extra_direct(),COST) if Q(3,8)<=start<Q(47,125) else 0)
            intervals.append((x,charge))
            start=x
    return intervals


def decimal_box(bounds,digits=18):
    return [fixed(down(bounds[0],10**digits),digits),fixed(up(bounds[1],10**digits),digits)]


def raw_slot_maxima(n, mass):
    """Enumerate every vertex of the bounded raw three-slot polytope."""
    constraints = [
        ((-1,0,0),0), ((0,-1,0),0), ((0,0,-1),0), ((1,0,0),n),
        ((0,1,2),1-2*n), ((1,5,2),2-K-n),
        ((1,5+3*K,2+2*K),2-(1+2*K)*n), ((1,4,3),2-2*n),
        ((-1,-1,-1),-mass),
    ]
    def det(rows):
        (a,b,c),(d,e,f),(g,h,i)=rows
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    vertices=[]
    for active in combinations(constraints,3):
        matrix=[row for row,_ in active]
        denominator=det(matrix)
        if not denominator:
            continue
        values=tuple(Q(det([tuple(v if i==column else row[i] for i in range(3))
                            for row,v in active]),denominator) for column in range(3))
        if all(sum(c*x for c,x in zip(a,values))<=rhs for a,rhs in constraints):
            vertices.append(values)
    assert vertices
    return tuple(map(max,zip(*vertices)))


def clean_geometry():
    n=Q(3,8)
    raw=Q(167,284)
    old=(2+(3+K)*n)/(5+3*K)
    sharp=PEAK
    def conditions(t,b,refined):
        c=t-n-b
        return (n+t<=1 and 2*n+2*c+b<=1 and
                2*n+n+3*c+4*b<=2 and
                (K if refined else K*(1+max(0,2*n+2*c+3*b-1)))+
                2*n+2*c+5*b<=2)
    assert conditions(raw,2*raw-1,False) and raw-old>Q(21,1000)
    assert conditions(sharp,2*sharp-1,True)
    values=[225]*12+[1]*232
    assert sum(values)==2932
    assert all(sum(values[:i])+(3 if i%2==0 else 2)*v<=2935 for i,v in enumerate(values))
    maxima=raw_slot_maxima(n,Q(2932,5000))
    bounds=[floor(x/Q(45,1000)) for x in maxima]
    assert bounds==[8,3,0] and sum(bounds)<12
    return dict(raw_level=str(raw), raw_two_bin=str(old),raw_gain=str(raw-old),
                raw_slots=list(map(str,(n,2*raw-1,1-n-raw))),
                refined_level=str(sharp),refined_slots=list(map(str,(n,2*sharp-1,1-n-sharp))),
                ordinary_obstruction={"units":5000,"large":[12,225],"small":[232,1],
                                      "nominal":2935,"mass":2932,"maximum_large_per_slot":bounds,"maximal_capacities":list(map(str,maxima))})


def build():
    rs=rows()
    ps=final_pieces(rs)
    lo,hi=crossing(ps)
    gl,gh=Q(lo,10**13),Q(hi,10**13)
    assert gh-gl==Q(1,10**13) and margin(ps,gl)[1]<0<margin(ps,gh)[0]
    assert 40<=len(rs)-1<=100 and len(ps)<=224 and all(3<c<4 for _,c in ps)
    assert all(a<b for (a,_),(b,_) in zip(ps,ps[1:]))
    benchmarks=(Q(3,8),Q(28,75),Q(373,1000),Q(93,250),Q(13,35),Q(371,1000),
                Q(10,27),Q(369,1000),Q(7,19),Q(11,30))
    checks={str(g):decimal_box(margin(ps,g)) for g in benchmarks}
    assert 2*Q(1,10000)<margin(ps,Q(7,19))[0] and margin(ps,Q(11,30))[1]<0
    frontier=Q(11,30)
    Mlo,Mhi=margin(ps,frontier)
    Ilo,Ihi=log_box(1-2*frontier)
    missing=decimal_box((-Mhi/Ihi,-Mlo/Ilo),16)
    assert Q(missing[0])>Q(16,1000)
    ledger={}
    for cap in CAPS:
        z=cap_data(cap,None)
        ledger[str(cap)]={"credit_units":list(z[1:5]),"swapped_units":swapped(cap),
                          "pair_diagonal_units":z[5],"triple_diagonal_units":z[6],
                          "outer_sums":[list(x) for x in z[7]],"policy":z[8]}
    return {"scale":{"level":UNIT,"credits":COST,"reciprocal":MASS,"derivative":SLOPE},
            "geometry":clean_geometry(),"coefficients":ledger,"direct_strip_units":extra_direct(),
            "rows":[[str(t),str(c),cap] for t,c,cap in rs],
            "pieces":[[str(x),str(c)] for x,c in ps],
            "published":{"open_root":[fixed(gl,13),fixed(gh,13)],"left":decimal_box(margin(ps,gl),19),
                         "right":decimal_box(margin(ps,gh),19),"benchmarks":checks},
            "frontier_mean_charge_reduction_at_11_30":missing,
            "including_v1":{"same_geometric_window_on_all_retained_rows":True,
                            "open_root":[fixed(gl,13),fixed(gh,13)],"benchmarks":checks}}


PACKAGE="ThreeBinSub372RoughChowla1Plus1"
LEAN=Path(__file__).resolve().parents[2]/"lean"/PACKAGE/PACKAGE


def arr(entries):
    return "#["+ ",".join(map(str,entries))+"]"


def lst(entries):
    return "["+",".join(map(str,entries))+"]"


def fmt_rat(x):
    return str(x) if "/" not in str(x) else "("+str(x)+")"


def replay_stream(t, pins, largest, upper, stream):
    """Decode a proposed proof, checking each marked interval at both physical endpoints."""
    v, u = 2*t-1000, window(t)
    assert 560<=t<=597 and v<=u
    target=mask(0,334)
    def reach(cells,slot,small):
        a=A=b=B=c=C=0
        for l,h in cells:
            slot,index=divmod(slot,3)
            if index==0: a,A=a+l,A+h
            elif index==1: b,B=b+l,B+h
            else: c,C=c+l,C+h
        assert slot==0
        covered=0
        def mark(l,h,test):
            return mask(l,h) if l<h and test else 0
        h=t-B-C
        covered |= mark(A,h,v<=b and B<=u and h+B+C<=t)
        if small:
            h=t-v-C
            covered |= mark(A,h,B<=v and h+v+C<=t)
        l,h=max(A,t-u-c),t-C-max(B,v)
        covered |= mark(l,h,h+C+max(B,v)<=t and t<=l+c+u)
        if small:
            h=t-C-u
            covered |= mark(A,h,B<=u and h+C+u<=t)
        d=min((57000-64*t-96*B)//32,(2000-3*t-B)//2,(153000-256*t)//224,
              (3000-5*t)//4,(t-A-C-v)//2)
        h=a+d
        mid=max(B,v+2*max(0,h-a))
        covered |= mark(A,h,A+mid+C<=t and 96*mid+64*t+32*d<=57000 and mid+3*t+2*d<=2000)
        return covered
    def visit(cells,cut,spent,j,depth,code):
        code,header=divmod(code,128)
        count,small=divmod(header,2)
        bits=0
        for _ in range(count):
            code,slot=divmod(code,1024)
            bits |= reach(cells,slot,small)
        assert bits&target==target
        if small:
            f=3 if ((j%2==1)==upper) else 2
            top=min(cut,(t-spent+f-1)//f)
            for l in range(u-v,top,4):
                assert depth>0
                h=min(l+4,top)
                code=visit(cells+((l,h),),h,spent+l,j+1,depth-1,code)
        return code
    assert visit(pins,largest,sum(l for l,h in pins),1,4,stream)==1


@cache
def proof_stream(t, pins, largest, upper):
    v, u = 2*t-1000, window(t)
    target = mask(0,334)
    tokens = []
    def select(cells,small):
        slots={}
        for code,(a,A,b,B,c,C) in enumerate(assignments(cells)):
            cover=0
            if b>=v and B<=u: cover |= mask(A,t-B-C)
            if small and B<=v: cover |= mask(A,t-v-C)
            if B<=u:
                cover |= mask(max(A,t-u-c),t-C-max(B,v))
                if small: cover |= mask(A,t-C-u)
            if B<=t-A-C and B<=u and v<=t-A-C:
                delta=min((57000-64*t-96*B)//32,(2000-3*t-B)//2,
                          (153000-256*t)//224,(3000-5*t)//4,(t-A-C-v)//2)
                cover |= mask(A,a+delta)
            cover &= target
            if cover:
                slots.setdefault(cover,code)
        missing=target
        witness=[]
        while missing:
            piece=max(slots,key=lambda m:(missing&m).bit_count(),default=0)
            if not missing&piece: return None
            witness.append(slots[piece])
            missing &= ~piece
        return witness
    def visit(cells,cut,spent,j):
        w=select(cells,False)
        small=w is None
        if small: w=select(cells,True)
        assert w is not None and len(w)<64
        tokens.append((2*len(w)+int(small),7))
        for slot in w:
            assert slot<1024
            tokens.append((slot,10))
        if small:
            f=3 if ((j%2==1)==upper) else 2
            top=min(cut,(t-spent+f-1)//f)
            for l in range(u-v,top,4):
                h=min(l+4,top)
                visit(cells+((l,h),),h,spent+l,j+1)
    visit(pins,largest,sum(l for l,h in pins),1)
    stream=1
    for token,bits in reversed(tokens):
        stream=(stream<<bits)|token
    replay_stream(t,pins,largest,upper,stream)
    return stream


def choice_list(opts,pins):
    upper=len(pins)%2==0
    return lst(f"⟨{t},{d},{hex(proof_stream(t,pins,d,upper))}⟩" for t,d in opts)


def credit_lit(z):
    return "⟨"+",".join(map(str,z))+"⟩"


def band_records(j, caps, policies, values):
    """Share identical policies. Pack the fixed-width triple records of each row."""
    parts = []
    inners, seen = {}, {}
    for cap, item, z in zip(caps, policies, values):
        outer, cut, level, children = item
        ps = []
        for i, d, t, mask, subs in children:
            numbers = tuple(k | (m << 8) | (y << 11) | (code << 19) for k,m,y,code in subs)
            ref = "[]"
            if numbers:
                if numbers not in inners:
                    ref = f"inner{j}_{len(inners)}"
                    inners[numbers] = ref
                    width = max(n.bit_length() for n in numbers)
                    val = sum(n << (width*k) for k,n in enumerate(numbers))
                    parts.append(f"def {ref} := unpackTriples {len(numbers)} {width} {hex(val)}\n")
                ref = inners[numbers]
            ps.append(f"⟨{i},{d},{t},{mask},{ref}⟩")
        body = f"⟨{outer},{cut},{level}," + lst(ps) + "⟩"
        key = f"{j}_{cap}"
        old = seen.get(body)
        parts.append(f"def policy{key} : Outer := {('policy'+old[0]) if old else body}\n")
        parts.append(f"def credit{key} : Credit := {credit_lit(z)}\n")
        stmt = f"theorem band{key} : policy{key}.j={j} ∧ outerCredit tables one{j} two{j} {cap} policy{key} = credit{key}"
        if old and list(z)==list(old[2]) and max(cap,theta_range(tick(j),tick(j+2))[1]) == max(old[1],theta_range(tick(j),tick(j+2))[1]):
            parts.append(stmt+f" := by\n  rw [same_reference (other := {old[1]}) (by decide +kernel : reference {cap} {j}=reference {old[1]} {j})]\n  exact band{old[0]}\n")
        else:
            parts.append(stmt+" := by decide +kernel\n")
            seen[body] = key,cap,z
    return "".join(parts)


def lean_sources(report):
    ns=PACKAGE+".AP3"
    head=lambda mod: (f"import {PACKAGE}.{mod}\n\nnamespace {ns}\n"
                      "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n")
    close="\nend "+ns+"\n"
    text=head("QuadratureCheck")
    lows=[derivative(True,j) for j in range(401)]
    ups=[derivative(False,j) for j in range(401)]
    masses=[reciprocal(2*j,2*j+2) if j>=18 else 0 for j in range(99)]
    def packed(values):
        assert all(0<=x<2**40 for x in values)
        return hex(sum(x << (40*j) for j,x in enumerate(values)))
    text+=f"def tables : Tables := ⟨{packed(lows)},{packed(ups)},{packed(masses)}⟩\n"
    for j in range(0,401,20):
        count=min(20,401-j)
        text+=(f"theorem slopes{j} : (List.range {count}).all (fun i =>\n"
               f"  let k := i+{j}\n"
               "  digit tables.lo k == slopeBound tables.lo tables.up true k &&\n"
               "  digit tables.up k == slopeBound tables.lo tables.up false k) := by decide +kernel\n")
    text+=("theorem masses_verified : (List.range 81).all (fun i =>\n"
           "  digit tables.mass (i+18) == reciprocalMass (2*(i+18)) (2*(i+19))) := by decide +kernel\n")
    yield "SlopeTable.lean", text+close
    # Keep source and kernel jobs small. Adjacent bands share their universal
    # packing witnesses; acceptance checks the entire ordinary free tail.
    modules=[]
    for j in range(60,196,2):
        mod=f"Band{j:03d}"
        modules.append(mod)
        s=head("SlopeTable" if j<68 else f"Band{j-8:03d}")
        one=options((j,),None)
        # Only witnesses used by some charged cell are retained. A larger
        # verified cutoff also proves every smaller cutoff of the same level.
        policies=[cap_data(cap,None)[8][(j-60)//2] for cap in CAPS]
        def minimal(opts,requests):
            kept=set()
            for t,d in requests:
                if t:
                    picked=next((item for item in opts if item[0]*tick(1)>=t and item[1]>=d),None)
                    assert picked is not None,(opts,t,d)
                    kept.add(picked)
            return sorted(kept)
        one=minimal(one,[(tick(item[2]),item[1]) for item in policies])
        pairs=[]
        for i in range(60,j+1,2):
            req=[]
            frozen,_=merged(((tick(j),tick(j+2)),(tick(i),tick(i+2))))
            for _,_,_,children in policies:
                for pi,d,t,_,_ in children:
                    if pi==i and t>frozen:
                        assert d>0
                        req.append((t,d))
            pairs.append(minimal(options((j,i),None),req) if req else [])
        s+=f"def one{j} : List Choice := {choice_list(one,(box(j),))}\n"
        s+=f"def two{j} : Array (List Choice) := {arr(choice_list(x,(box(j),box(60+2*i))) for i,x in enumerate(pairs))}\n"
        s+=(f"theorem opts{j} : validOptions [geomCell {j}] false one{j} &&\n"
            f"  (List.range {len(pairs)}).all (fun i => validOptions [geomCell {j},geomCell (60+2*i)] true two{j}[i]!) := by decide +kernel\n")
        values=[cap_data(cap,None)[7][(j-60)//2] for cap in CAPS]
        s+=band_records(j,CAPS,policies,values)
        yield mod+".lean",s+close
    s="".join(f"import {PACKAGE}.{m}\n" for m in modules)+f"\nnamespace {ns}\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
    for cap in CAPS:
        zs=cap_data(cap,None)
        s+=f"def total{cap} : Credit := {credit_lit(zs[1:5])}\n"
        s+=(f"theorem sum{cap} : ({lst(f'credit{j}_{cap}' for j in range(60,196,2))}).foldl Credit.add {{}} = total{cap} ∧ "
            f"swapSum {cap} = {swapped(cap)} := by decide +kernel\n")
    s+="def credits : List (Nat × Nat) := "+lst(
        f"({cap},total{cap}.total+{swapped(cap)})" for cap in CAPS)+"\n"
    yield "Ledger.lean",s+close


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify",action="store_true")
    parser.add_argument("--emit-lean",action="store_true")
    args=parser.parse_args()
    report=build()
    data=json.dumps(report,separators=(",",":"),ensure_ascii=False)+"\n"
    if args.verify:
        assert OUTPUT.read_text()==data,"results.json differs from the rebuilt certificate"
    else:
        OUTPUT.write_text(data)
    if args.emit_lean or args.verify:
        for filename,contents in lean_sources(report):
            target=LEAN/filename
            if args.emit_lean:
                target.write_text(contents)
            if args.verify:
                assert target.read_text()==contents,f"kernel witness mismatch in {filename}"
    print("Published and including v1:",report["published"]["open_root"])
    print("Retained levels:",len(report["rows"]),"; direct strip:",report["direct_strip_units"])
    print("7/19:",report["published"]["benchmarks"]["7/19"],
          "; 11/30:",report["published"]["benchmarks"]["11/30"])


if __name__=="__main__":
    main()
