#!/usr/bin/env python3
"""Exact upper Darboux sums for discarded Buchstab terms. All grid decisions are integer comparisons."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path

import numpy as np


# Every length exponent is in units 1/D.
D = 60000
Z = 7990
# Per outer cell round the loss upwards to a multiple of 1/UNIT.
UNIT = 10**12
BASE = Path(__file__).resolve().parent
THETA = Fraction(17, 30)


def ceildiv(n, d):
    return -(-n // d)


def common(boxes, witness=False):
    """Last coordinate is the complementary exponent. Bounds use the same tuple on both arcs."""
    low = [0]
    high = [0]
    for a, b in boxes:
        low += [x + a for x in low]
        high += [x + b for x in high]
    # This order appends the subsets containing the last factor.
    lo = low + [D - b for b in reversed(high)]
    hi = high + [D - a for a in reversed(low)]
    full = len(lo) - 1
    far = False
    fcode = 0
    ncode = 0
    for i in range(1, len(low)):
        if witness:
            fcode = np.where((fcode == 0) & (30*lo[i] > 13*D) & (30*hi[i] < 17*D), i, fcode)
        far = far | ((30 * lo[i] > 13 * D) & (30 * hi[i] < 17 * D))
    narrow = False
    for i in range(1, full):
        for j in range(1, i):
            if i & j or i + j == full:
                continue
            k = full ^ (i | j)
            t1 = (15 * (hi[i] - lo[j]) < 2 * D) & (15 * (hi[j] - lo[i]) < 2 * D)
            t1 &= 33 * hi[k] < 7 * D
            # The three-case test uses BHP (1997), the proof of Lemma 4.
            # Case 2 needs z < 1 - 12*tau/7, tau=13/30.
            case2 = (30 * lo[i] > 13 * D) | (30 * lo[j] > 13 * D) | (35 * hi[k] < 9 * D)
            def mixed(m, n):
                return (30 * lo[n] > 13 * D) | (
                    (45 * lo[n] > 13 * D) & (
                        (15 * (4 * hi[m] + hi[n]) < 34 * D) |
                        (25 * hi[m] < 12 * D) |
                        (5 * (12 * hi[m] + hi[n] + 4 * hi[k]) < 34 * D)
                    )
                )
            if witness:
                ncode = np.where((ncode == 0) & (t1 | (case2 & mixed(i,j) & mixed(j,i))), 16*i+256*j, ncode)
            narrow = narrow | t1 | (case2 & mixed(i, j) & mixed(j, i))
    if witness:
        return np.where(far & narrow, fcode+ncode, 0)
    return far & narrow


def policy(a, b, w, v):
    """For boxes [a,a+w] x [b,b+w], decide three-factor recovery and four-step expansion."""
    ah, bh = a + w, b + w
    ab = [(a, ah), (b, bh)]
    direct = common(ab)
    expand = (~direct) & (2 * (ah + bh) < D)
    for r in range(Z, int(np.max(bh)), v):
        rh = r + v
        need = expand & (r < bh) & (2 * (ah + bh + rh) >= D)
        if np.any(need):
            ok = common([(a[need], ah[need]), (b[need], bh[need]), (r, rh)])
            expand[need] &= ok
    return direct, expand


def bounded_loss(a, b, direct, expand, w, v):
    """Exact integer upper bound for each outer square, in units 1/UNIT.

    Cast to Python integers for all non-linear numerators; int64 is used
    only for bounded linear coordinate arithmetic and the small final totals.
    """
    ah, bh = a + w, b + w
    c, ch = D - ah - bh, D - a - b
    def obj(x):
        return np.asarray(x, dtype=object)
    a0, b0, c0 = obj(a), obj(b), obj(c)
    # Raw discarded mass: omega(u)=1/u for 1<=u<=2, omega(u)<=4/7 for u>=2.
    prime = ceildiv(UNIT * w*w * D, a0*b0*c0)
    rough = ceildiv(UNIT * w*w * 4*D, 7*a0*b0*b0)
    raw = np.maximum(np.where(c <= 2*bh, prime, 0), np.where(ch >= 2*b, rough, 0))
    loss = np.zeros(len(a), dtype=np.int64)
    modes = np.where(direct, 1, np.where(expand, 2, 0))
    # Four-prime tail: integrate 1/(r s^2) for z<=s<=r<=u.
    u = obj(np.maximum(Z, np.minimum(bh, ch - 2*Z)))
    tail = ceildiv(UNIT * w*w * D * (u - Z)**2, a0*b0*2*u*Z**2)
    loss[expand] = tail[expand].astype(np.int64)
    miss = ~(direct | expand)
    if np.any(miss):
        aa, bb, aah, bbh = a[miss], b[miss], ah[miss], bh[miss]
        cc, cch = c[miss], ch[miss]
        split = prime[miss].copy()
        for r in range(Z, int(np.max(cch)) // 2 + 1, v):
            rh = r + v
            # In the composite residual use its least prime. Its exponent
            # lies between b and c/2. Integer ceilings enlarge this interval.
            left = np.maximum(r, bb)
            right = np.minimum(rh, (cch+1)//2)
            use = right > left
            if not np.any(use):
                continue
            ids = np.flatnonzero(use)
            good = common([(aa[ids], aah[ids]), (bb[ids], bbh[ids]), (r, rh)])
            ids = ids[~good]
            if len(ids):
                # omega<=1 everywhere. When (c-r)/r>=2, omega<=4/7.
                l = obj(left[ids]); width = obj(right[ids]-left[ids])
                weight_num = np.where(cc[ids] >= 3*rh, 4, 1)
                weight_den = np.where(cc[ids] >= 3*rh, 7, 1)
                split[ids] += ceildiv(UNIT*w*w*D * width * weight_num,
                                       obj(aa[ids])*obj(bb[ids])*l*l*weight_den)
        loss[miss] = np.minimum(split, raw[miss]).astype(np.int64)
        modes[miss] = np.where(split < raw[miss], 3, 0)
    return loss, modes


ROOT = 32768
SMALLEST = 32
INNER = 96
PENALTY = 5_500_000


def outside(a,b,w):
    return (2*a >= D) | (b >= a+w) | (a+2*b >= D)


def tree_choices(penalty=PENALTY):
    """Optimise ONLY the size of the certificate. A separate scalar replay checks every leaf."""
    choices = {}
    w = SMALLEST
    while w <= ROOT:
        count = ROOT//w
        loss = np.zeros((count,count), dtype=np.int64)
        mode = np.full((count,count), 4, dtype=np.int8)
        axis = Z + np.arange(count, dtype=np.int64)*w
        if w > SMALLEST:
            sub = (prev[::2,::2]+prev[1::2,::2]+prev[::2,1::2]+prev[1::2,1::2])
            nsub = (leaves[::2,::2]+leaves[1::2,::2]+leaves[::2,1::2]+leaves[1::2,1::2])
        for start in range(0,count,32):
            rows=slice(start,start+32)
            a,b=np.meshgrid(axis[rows],axis,indexing="ij")
            use=~outside(a,b,w)
            if not use.any():
                continue
            if w>1024:
                mode[rows][use]=5
                continue
            aa,bb=a[use],b[use]
            d,e=policy(aa,bb,w,INNER)
            cost,kind=bounded_loss(aa,bb,d,e,w,INNER)
            loss[rows][use]=cost
            mode[rows][use]=kind
        num=np.ones((count,count),dtype=np.int64)
        if w>SMALLEST:
            fork=(mode==5)|((mode!=4)&(sub+penalty*nsub < loss+penalty))
            loss[fork]=sub[fork]
            num[fork]=nsub[fork]
            mode[fork]=5
        choices[w]=mode
        prev,leaves=loss,num
        w*=2
    return choices,int(prev[0,0]),int(leaves[0,0])



def bounds(mask, boxes):
    comp = (mask >> len(boxes)) & 1
    chosen = [box for i,box in enumerate(boxes) if ((mask>>i)&1) != comp]
    lo,hi = sum(p[0] for p in chosen),sum(p[1] for p in chosen)
    return (D-hi,D-lo) if comp else (lo,hi)


def witness_ok(code, boxes):
    full = 2**(len(boxes)+1)-1
    f, m, n = code % 16, (code//16)%16, code//256
    if min(f,m,n)<=0 or max(f,m,n)>=full or (m&n) or (m|n)==full:
        return False
    fl,fh = bounds(f,boxes)
    ml,mh = bounds(m,boxes)
    nl,nh = bounds(n,boxes)
    _,zh = bounds(full^(m|n),boxes)
    far = 13*D<30*fl and 30*fh<17*D
    first = 15*max(mh-nl,nh-ml)<2*D and 33*zh<7*D
    def mixed(x,y0,y):
        return 30*y0>13*D or (45*y0>13*D and (
            15*(4*x+y)<34*D or 25*x<12*D or 5*(12*x+y+4*zh)<34*D))
    case2 = 30*max(ml,nl)>13*D or 35*zh<9*D
    second = case2 and mixed(mh,nl,nh) and mixed(nh,ml,mh)
    return far and (first or second)


def leaf_code(kind, a, b, w):
    """Export only witnesses for retained boxes; omitted intervals carry an outward bound."""
    ab=[(a,a+w),(b,b+w)]
    ah,bh=a+w,b+w
    c,ch=D-ah-bh,D-a-b
    if kind==4:
        return ('o',)
    if kind==0:
        return ('p',)
    if kind==1:
        # Early exit at the first exact pair, without NumPy setup for one box.
        full=7
        for f in range(1,4):
            for m in range(1,full):
                for n in range(1,m):
                    code=f+16*m+256*n
                    if witness_ok(code,ab):
                        return ('d',code)
        raise ValueError('no direct witness')
    lo,hi=(Z,bh) if kind==2 else (b,(ch+1)//2)
    starts=np.arange(Z,hi,INNER,dtype=np.int64)
    starts=starts[starts+INNER>lo]
    tags=common(ab+[(starts,starts+INNER)],witness=True)
    if kind==2:
        tags=np.where(2*(ah+bh+starts+INNER)<D,0,tags)
    else:
        tags=np.where(tags==0,np.where(c>=3*(starts+INNER),1,0),tags)
    steps=[]
    for rr,tt in zip(starts.tolist(),tags.tolist()):
        l,h=max(lo,rr),min(hi,rr+INNER)
        if l>=h:
            continue
        if steps:
            oldl,_,oldtag=steps[-1]
            if oldtag==tt and (tt<2 or witness_ok(tt,ab+[(oldl,h)])):
                steps[-1]=(oldl,h,tt)
                continue
        steps.append((l,h,tt))
    return ('e' if kind==2 else 's',[(h,code) for _,h,code in steps])


def scalar_leaf(leaf,a,b,w):
    """Read the certificate independently of the search and integrate in integer arithmetic."""
    tag=leaf[0]
    ah,bh=a+w,b+w
    c,ch=D-ah-bh,D-a-b
    area=UNIT*w*w*D
    ab=[(a,ah),(b,bh)]
    if tag=='o':
        assert outside(a,b,w)
        return 0
    assert not outside(a,b,w) and c>0
    if tag=='d':
        assert witness_ok(leaf[1],ab)
        return 0
    if tag=='p':
        return max(ceildiv(area,a*b*c) if c<=2*bh else 0,
                   ceildiv(4*area,7*a*b*b) if ch>=2*b else 0)
    expanding=tag=='e'
    assert expanding or tag=='s'
    if expanding:
        assert 2*(ah+bh)<D
    pos,end=(Z,bh) if expanding else (b,(ch+1)//2)
    extra=0
    for stop,code in leaf[1]:
        assert pos < stop <= end
        if code>1:
            assert witness_ok(code,ab+[(pos,stop)])
        elif expanding:
            assert code==0 and 2*(ah+bh+stop)<D
        else:
            assert code in (0,1)
            if code==1:
                assert c>=3*stop
            # Subdivide [pos,stop] into intervals of width <= pos/1024.
            # Its upper sums for 1/r^2 are <=(1025/1024)*(1/pos-1/stop).
            num,den=(4,7) if code==1 else (1,1)
            extra+=ceildiv(area*1025*(stop-pos)*num,1024*a*b*pos*stop*den)
        pos=stop
    assert pos==end
    if expanding:
        u=max(Z,min(bh,ch-2*Z))
        return ceildiv(area*(u-Z)**2,2*a*b*u*Z**2)
    return ceildiv(area,a*b*c)+extra


def make_tree(choices,a=Z,b=Z,w=ROOT):
    kind=int(choices[w][(a-Z)//w,(b-Z)//w])
    if kind!=5:
        leaf=leaf_code(kind,a,b,w)
        return leaf,scalar_leaf(leaf,a,b,w)
    h=w//2
    children=[make_tree(choices,a+i,b+j,h) for i,j in ((0,0),(0,h),(h,0),(h,h))]
    return ('f',*[p[0] for p in children]),sum(p[1] for p in children)



LEAN = BASE.parents[1]/'lean'/'BuchstabCenteredShort1Plus1'/'BuchstabCenteredShort1Plus1'

def lean_certificate(tree):
    """Export the actual search witnesses. Lean recomputes every test and charge."""
    lines=['import BuchstabCenteredShort1Plus1.Grid','',
           'namespace BuchstabCenteredShort1Plus1.Grid.Certificate','',
           'set_option maxRecDepth 20000','set_option maxHeartbeats 0','']
    def tile(node,a,b,w):
        tag=node[0]
        if tag=='f':
            h=w//2
            parts=[tile(child,a+i,b+j,h) for child,(i,j) in zip(node[1:],((0,0),(0,h),(h,0),(h,h)))]
            return '(.fork '+' '.join(p[0] for p in parts)+')',sum(p[1] for p in parts)
        cost=scalar_leaf(node,a,b,w)
        if tag=='o': return '.outside',cost
        if tag=='p': return '.plain',cost
        if tag=='d': return '(.direct '+str(node[1])+')',cost
        steps=', '.join(f'({stop},{code})' for stop,code in node[1])
        return f'(.{"expand" if tag=="e" else "recover"} [{steps}])',cost
    def export(node,a,b,w):
        name=f'box_{a}_{b}_{w}'
        if w>1024 and node[0]=='f':
            h=w//2
            branches=[export(child,a+i,b+j,h) for child,(i,j) in zip(node[1:],((0,0),(0,h),(h,0),(h,h)))]
            lines.append(f'def {name} : Checked {a} {b} {w} := join (by decide) '+' '.join(x for x,_ in branches))
            return name,sum(cap for _,cap in branches)
        body,cap=tile(node,a,b,w)
        lines.extend([f'def {name} : Checked {a} {b} {w} :=',f'  ⟨{body}, {cap}, by decide +kernel⟩'])
        return name,cap
    root,cap=export(tree,Z,Z,ROOT)
    lines.extend(['',f'def grid := {root}',
                  f'theorem grid_cost : cost z z rootWidth grid.plan = some {cap} := by',
                  '  exact grid.checked.trans (by rfl)','',
                  'theorem positive_density_budget : 80 * (unit-grid.value) > unit := by',
                  f'  have checked : grid.value = {cap} := rfl',
                  '  rw [checked]','  decide +kernel','',
                  'end BuchstabCenteredShort1Plus1.Grid.Certificate',''])
    return '\n'.join(lines)



def critical_exponent(code, boxes):
    f, m, n = code % 16, (code//16)%16, code//256
    full=2**(len(boxes)+1)-1
    def unit_box(mask):
        return tuple(Fraction(t,D) for t in bounds(mask,boxes))
    flo,fhi=unit_box(f)
    ml,mh=unit_box(m)
    nl,nh=unit_box(n)
    _,zh=unit_box(full-m-n)
    near1=max((1+max(mh-nl,nh-ml))/2,(zh+2)/4,(11*zh+9)/20,(11*zh+37)/72)
    def mixed(x,ylo,yhi):
        return min(1-ylo,max(1-3*ylo/2,min((4*x+yhi)/4,(5*x+1)/6,(12*x+yhi+4*zh)/12)))
    case2=min(1-ml,1-nl,max(Fraction(11,20),(7*zh+5)/12))
    near2=max(case2,mixed(mh,nl,nh),mixed(nh,ml,mh))
    return max(1-flo,fhi,min(near1,near2))


def audit(tree):
    from collections import Counter
    counts=Counter()
    delta=Fraction(Z,D)
    threshold=max((1+delta)/2,(delta+2)/4,(11*delta+9)/20,(11*delta+37)/72)
    extremal={'kind':'base'}
    def record(code,boxes):
        nonlocal threshold,extremal
        critical=critical_exponent(code,boxes)
        assert critical<THETA
        if critical>threshold:
            threshold=critical
            extremal={'kind':'joint witness','box':boxes,'code':code}
        counts['arc_witnesses']+=1
    def visit(node,a,b,w):
        tag=node[0]
        counts[tag]+=1
        if tag=='f':
            assert w>0 and w%2==0 and len(node)==5
            h=w//2
            return sum(visit(ch,a+i,b+j,h) for ch,(i,j) in zip(node[1:],((0,0),(0,h),(h,0),(h,h))))
        cost=scalar_leaf(node,a,b,w)
        boxes=[(a,a+w),(b,b+w)]
        if tag=='d':
            record(node[1],boxes)
        if tag in ('e','s'):
            start=Z if tag=='e' else b
            for stop,code in node[1]:
                if code>1:
                    record(code,boxes+[(start,stop)])
                start=stop
        return cost
    cost=visit(tree,Z,Z,ROOT)
    return {'units':UNIT,'upper_loss_numerator':cost,'density_floor':str(Fraction(UNIT-cost,UNIT)),
            'fixed_witness_threshold':str(threshold),'exponent_slack':str(THETA-threshold),
            'limiting_witness':extremal,'counts':dict(counts)}


def locate(tree,j,k):
    a=b=Z
    w=ROOT
    if not (a<=j<a+w and b<=k<b+w):
        return ('p',)
    while tree[0]=='f':
        w//=2
        i=int(j>=a+w)
        l=int(k>=b+w)
        tree=tree[1+2*i+l]
        a+=i*w
        b+=l*w
    return tree


def census(tree,limit=100000):
    from collections import Counter
    from functools import lru_cache
    from math import gcd,isqrt
    # Independent Eratosthenes indicator and smallest-divisor table.
    prime=bytearray([1])*(limit+1)
    prime[:2]=bytes(2)
    for d in range(2,isqrt(limit)+1):
        if prime[d]:
            prime[d*d::d]=bytes((limit-d*d)//d+1)
    least=list(range(limit+1))
    for d in range(isqrt(limit),1,-1):
        if prime[d]:
            for k in range(d*d,limit+1,d):
                least[k]=d

    @lru_cache(None)
    def factors(n):
        if n==1:
            return ()
        p=least[n]
        rest=factors(n//p)
        return rest if rest and rest[0]==p else (p,)+rest

    def log_series(v):
        term=v
        value=Fraction(0)
        for j in range(20):
            value+=2*term/(2*j+1)
            term*=v*v
        return value,value+2*term/(41*(1-v*v))
    l2,h2=log_series(Fraction(1,3))
    @lru_cache(None)
    def log_bounds(n):
        k=n.bit_length()-1
        l,h=log_series(Fraction(n-2**k,n+2**k))
        return k*l2+l,k*h2+h

    def floor_power(x):
        l,h=1,x+1
        while h-l>1:
            m=(l+h)//2
            if m**30<=x**17:
                l=m
            else:
                h=m
        return l

    histogram=Counter()
    branches=Counter()
    nwindow=0
    dropped=0
    x=limit
    while x>=2:
        xl,xu=log_bounds(x)
        @lru_cache(None)
        def coord(p):
            pl,pu=log_bounds(p)
            lo=D*pl//xu
            hi=D*pu//xl
            while lo<hi:
                mid=(lo+hi+1)//2
                g=gcd(mid,D)
                if p**(D//g)>=x**(mid//g):
                    lo=mid
                else:
                    hi=mid-1
            return lo
        def zrough(k):
            return k==1 or coord(least[k])>=Z
        def rough(k,q):
            return k==1 or least[k]>=q
        y=isqrt(x)+1
        lower=max(2,x-floor_power(x)+1)
        for n in range(lower,x+1):
            assert n>=y and n<y*y
            val=int(zrough(n))
            missing=0
            full=val
            for p in factors(n):
                if p>=y or coord(p)<Z:
                    continue
                u=n//p
                val-=int(zrough(u))
                full-=int(zrough(u))
                for q in factors(u):
                    if q>=p or coord(q)<Z:
                        continue
                    h=u//q
                    exact=int(rough(h,q))
                    full+=exact
                    node=locate(tree,coord(p),coord(q))
                    tag=node[0]
                    branches[tag]+=1
                    keep=0
                    if tag=='d':
                        keep=exact
                    elif tag=='e':
                        keep=int(zrough(h))
                        four=0
                        for r in factors(h):
                            if r>=q or coord(r)<Z:
                                continue
                            hh=h//r
                            keep-=int(zrough(hh))
                            for s in factors(hh):
                                if s<r and coord(s)>=Z:
                                    four+=int(rough(hh//s,s))
                        assert keep+four==exact
                    elif tag=='s' and h>1 and not prime[h] and exact:
                        r=least[h]
                        # Outside the certified range the positive piece is omitted.
                        start=Z
                        # For .recover the actual lower endpoint is the b coordinate
                        # of the leaf; r>=q puts it above that endpoint automatically.
                        for stop,code in node[1]:
                            if start<=coord(r)<stop:
                                keep=int(code>1)
                                break
                            start=stop
                    assert keep<=exact
                    val+=keep
                    missing+=exact-keep
            assert full==prime[n] and val==prime[n]-missing and val<=prime[n]
            histogram[val]+=1
            dropped+=missing
        x=lower-1
        nwindow+=1
    return {'first':2,'last':limit,'integer_count':sum(histogram.values()),'windows':nwindow,
            'value_counts':{str(k):v for k,v in sorted(histogram.items())},'pair_branches':dict(branches),
            'positive_recovery_omitted_with_multiplicity':dropped,'violations':0}


def fixed_log_bounds(limit):
    """Outward integer bounds for 2^32 log(n) on 1..limit, without floats."""
    unit = 2**32

    def series(num, den):
        # log((1+v)/(1-v)), with 0 <= v <= 1/3. All products fit int64.
        lo, hi = num*unit//den, ceildiv(num*unit, den)
        lo2, hi2 = lo*lo//unit, ceildiv(hi*hi, unit)
        lower, upper = 0, 0
        for odd in range(1, 24, 2):
            lower += 2*(lo//odd)
            upper += 2*ceildiv(hi, odd)
            lo = lo*lo2//unit
            hi = ceildiv(hi*hi2, unit)
        # 2 v^25/(25(1-v²)) <= 9/(4*25*3^25).
        assert 9*unit < 4*25*3**25
        return lower, upper+1

    ns = np.arange(limit+1, dtype=np.int64)
    ns[0] = 1
    k = np.array([max(0, n.bit_length()-1) for n in range(limit+1)], dtype=np.int64)
    base = np.left_shift(1, k)
    lower, upper = series(ns-base, ns+base)
    ln2lo, ln2hi = series(1, 3)
    return k*ln2lo+lower, k*ln2hi+upper


def all_window_census(tree, limit=100000):
    """Check each (upper endpoint, integer) separately in ALL overlapping windows."""
    from math import gcd, isqrt

    ns = np.arange(limit+1, dtype=np.int64)
    smallest = list(range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if smallest[p] == p:
            for multiple in range(p*p, limit+1, p):
                if smallest[multiple] == multiple:
                    smallest[multiple] = p
    divisors = [()] * (limit+1)
    for n in range(2, limit+1):
        p = smallest[n]
        rest = divisors[n//p]
        divisors[n] = rest if rest and rest[0] == p else (p,)+rest

    cuts = np.full(limit+1, 2, dtype=np.int16)
    candidate = 2
    while candidate**6000 < limit**799:
        low, high = 1, limit
        power = candidate**6000
        while high-low > 1:
            mid = (low+high)//2
            if mid**799 <= power:
                low = mid
            else:
                high = mid
        cuts[high:] = candidate+1
        candidate += 1

    loglo, loghi = fixed_log_bounds(limit)
    coordinates = {}
    fallback = 0
    for p in range(2, isqrt(limit)+1):
        if smallest[p] != p:
            continue
        # For a retained p<floor(sqrt(x))+1, or least prime of a composite
        # residual, x>=p². All unused coordinates have sentinel value zero.
        start = p*p
        lo = D*loglo[p]//loghi[start:]
        hi = D*loghi[p]//loglo[start:]
        for index in np.flatnonzero(lo != hi):
            lower, upper = int(lo[index]), int(hi[index])
            x = start+int(index)
            fallback += 1
            while lower < upper:
                mid = (lower+upper+1)//2
                g = gcd(mid, D)
                if p**(D//g) >= x**(mid//g):
                    lower = mid
                else:
                    upper = mid-1
            lo[index] = lower
        arr = np.zeros(limit+1, dtype=np.int32)
        arr[start:] = lo
        coordinates[p] = arr

    size = ROOT//SMALLEST
    leaf_ids = np.zeros((size, size), dtype=np.int16)
    # Leaf 0 is the default outside the root.
    tags = ['p']
    inner_edges = {0, D+1}
    slabs = {}
    def fill(node, a, b, width):
        if node[0] == 'f':
            half = width//2
            for child, (da, db) in zip(node[1:], ((0,0),(0,half),(half,0),(half,half))):
                fill(child, a+da, b+db, half)
            return
        idx = len(tags)
        tags.append(node[0])
        i, j, count = (a-Z)//SMALLEST, (b-Z)//SMALLEST, width//SMALLEST
        leaf_ids[i:i+count, j:j+count] = idx
        if node[0] == 's':
            slabs[idx] = b, node[1]
            inner_edges.add(b)
            inner_edges.update(stop for stop, _ in node[1])
    fill(tree, Z, Z, ROOT)
    tags = np.asarray(tags)
    edges = np.array(sorted(inner_edges), dtype=np.int32)
    col = np.searchsorted(edges, np.arange(D+1), side='right')-1
    keep_slab = np.zeros((len(tags), len(edges)), dtype=np.bool_)
    for idx, (low, parts) in slabs.items():
        for high, code in parts:
            if code > 1:
                keep_slab[idx, col[low]:col[high]] = True
            low = high

    left = np.full(limit+1, 2, dtype=np.int32)
    length = 1
    for x in range(2, limit+1):
        while (length+1)**30 <= x**17:
            length += 1
        left[x] = max(2, x-length+1)
        assert left[x] >= isqrt(x)+1
    assert np.all(left[1:] >= left[:-1])
    past = np.searchsorted(left, ns, side='right')
    total = 0
    prime_pairs = 0
    minimum = 0
    for n in range(2, limit+1):
        sl = slice(n, int(past[n]))
        xs, z = ns[sl], cuts[sl]
        def rough(k):
            least_factor = smallest[k] if k>1 else limit+1
            return least_factor >= z

        value = rough(n).astype(np.int16)
        full = value.copy()
        for p in divisors[n]:
            if p*p > xs[-1]:
                continue
            active = (p >= z) & (p*p <= xs)
            u = n//p
            negative = active & rough(u)
            value -= negative
            full -= negative
            for q in divisors[u]:
                if q >= p:
                    break
                h = u//q
                valid = active & (q >= z)
                original = h == 1 or smallest[h] >= q
                full += valid & original
                pi, qi = coordinates[p][sl], coordinates[q][sl]
                within = (pi >= Z) & (qi >= Z) & (pi < Z+ROOT) & (qi < Z+ROOT)
                ids = np.zeros(len(xs), dtype=np.int16)
                use = valid & within
                ids[use] = leaf_ids[(pi[use]-Z)//SMALLEST, (qi[use]-Z)//SMALLEST]
                kinds = tags[ids]
                recovered = ((kinds == 'd') & original).astype(np.int16)
                expand = kinds == 'e'
                if np.any(expand):
                    nested = rough(h).astype(np.int16)
                    for r in divisors[h]:
                        if r >= q:
                            break
                        nested -= (r >= z) & rough(h//r)
                    recovered[expand] = nested[expand]
                if original and h > 1 and smallest[h] != h:
                    ri = coordinates[smallest[h]][sl]
                    recovered += (kinds == 's') & keep_slab[ids, col[ri]]
                assert np.all(recovered <= int(original))
                value += recovered
        prime = int(n == smallest[n])
        assert np.all(full == prime) and np.all(value <= full)
        if prime:
            assert np.all(value == 1)
            prime_pairs += len(xs)
        total += len(xs)
        minimum = min(minimum, int(value.min()))
    assert total == int(np.sum(ns[2:]-left[2:]+1))
    return {'first_upper_endpoint':2, 'last_upper_endpoint':limit, 'windows':limit-1,
            'endpoint_integer_pairs':total, 'prime_integer_occurrences_with_weight_one':prime_pairs,
            'minimum_weight':minimum, 'exact_log_fallbacks':fallback, 'violations':0}


def main():
    import hashlib
    if not __debug__:
        raise RuntimeError('The certificate verifier requires Python assertions.')
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--verify',action='store_true',help='replay the frozen grid, census and Lean export')
    group.add_argument('--regenerate',action='store_true',help='rebuild the exact box search and both artifacts')
    args=parser.parse_args()
    target=BASE/'results.json'
    if args.regenerate:
        choices,_,_=tree_choices()
        tree,_=make_tree(choices)
    else:
        tree=json.loads(target.read_text())['tree']
    result={'theta':'17/30','grid_scale':D,'sieve_cutoff':str(Fraction(Z,D)),
            'root_width':ROOT,'bounds':audit(tree),'arithmetic_census':census(tree),
            'all_window_census':all_window_census(tree)}
    output=lean_certificate(tree)
    result['lean_certificate_sha256']=hashlib.sha256(output.encode()).hexdigest()
    result['tree']=tree
    if args.regenerate:
        target.write_text(json.dumps(result,separators=(',',':'))+'\n')
        (LEAN/'Certificate.lean').write_text(output)
    else:
        assert json.loads(json.dumps(result))==json.loads(target.read_text()),'stored result differs from replay'
        assert (LEAN/'Certificate.lean').read_text()==output,'Lean witness export differs from replay'
    print(json.dumps({k:v for k,v in result.items() if k!='tree'},indent=2))

if __name__=='__main__':
    main()
