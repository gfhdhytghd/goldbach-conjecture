#!/usr/bin/env python3
"""Replay the closed-cell minorant certificate and test the one-sided transfer."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import importlib.util
import itertools
import json
import math
from pathlib import Path
import sys

# Keep the predecessor's checkout read-only even when using its search routines.
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PREV = HERE.parent / 'wave11_1plus1_centered_minorant_frontier'
NAME = 'UnconditionalSub916Centered1Plus1'
PKG = ROOT / 'lean' / NAME
SPEC = importlib.util.spec_from_file_location('frontier', PREV / 'centered_minorant_frontier_lab.py')
grid = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(grid)
UP = grid.ceildiv


def omega_cap(lo, hi):
    """Upper numerator in thousandths for the portion of [lo,hi] in [2,infinity)."""
    if hi <= F(9, 4):
        return 544
    if hi <= F(5, 2):
        return 563
    if lo >= 3:
        return 566
    return 568


def rough_cap(c, ch, b, bh):
    return omega_cap(F(c, bh), F(ch, b))


def raw_cap(a, b, w):
    c = grid.D - a - b - 2*w
    ch = c + 2*w
    area = grid.UNIT*w*w*grid.D
    one = UP(area, a*b*c) if c <= 2*(b+w) else 0
    rough = 0
    if ch >= 2*b:
        rough = min(UP(rough_cap(c, ch, b, b+w)*area, 1000*a*b*b),
                    UP(area*(ch-b), a*b*b*ch))
    return max(one, rough)


def improved_cap(leaf, a, b, w):
    # Validate the complete arc witness separately, even when its local loss falls.
    base_cost = original_full_cap(leaf, a, b, w)
    if leaf[0] != 's':
        return base_cost
    c = grid.D - a - b - 2*w
    ch = c + 2*w
    area = grid.UNIT*w*w*grid.D
    extra = credit = 0
    pos = b
    for stop, code in leaf[1]:
        if code >= grid.WIDE:
            extra += UP(area*(stop-pos), a*b*pos*(c-stop))
        elif code > 1:
            lo, hi = max(pos, b+w), min(stop, c//2)
            if lo < hi:
                num = area*(hi-lo)
                den = (a+w)*(b+w)*lo*hi
                credit += max(num//(2*den), (num*lo)//(den*(ch-lo)))
        else:
            one = UP(area*(stop-pos), a*b*pos*(c-stop)) if c <= 3*stop else 0
            om = rough_cap(c-stop, ch-pos, pos, stop)
            rough = UP(om*area*(stop-pos), 1000*a*b*pos*stop) if ch >= 3*pos else 0
            extra += max(one, rough)
        pos = stop
    return min(UP(area, a*b*c) + extra, raw_cap(a,b,w) - credit)


original_full_cap = grid.full_area_cap
original_raw_cap = grid.raw_cap
grid.raw_cap = raw_cap
grid.full_area_cap = improved_cap


def parameters(s, z, side, step):
    grid.S, grid.T, grid.Z = s, grid.D-s, z
    grid.SMALLEST, grid.INNER = side, step
    assert z < min(2*s-grid.D, 4*s-2*grid.D)
    assert 11*z < min(20*s-9*grid.D, 72*s-37*grid.D)


def search(s, z, side, step, penalty):
    parameters(s, z, side, step)
    choices, _, _ = grid.tree_choices(penalty)
    tree, _ = grid.make_tree(choices, z, z, grid.ROOT)
    tree = grid.compact(tree, z, z, grid.ROOT)
    return tree


def replay(tree):
    counts = Counter()
    def visit(node, a, b, w):
        tag = node[0]
        counts[tag] += 1
        if tag != 'f':
            return grid.scalar_leaf(node, a, b, w)
        assert w > 1 and w%2 == 0 and len(node) == 5
        h = w//2
        return sum(visit(child, a+i, b+j, h) for child, (i,j) in
                   zip(node[1:], ((0,0),(0,h),(h,0),(h,h))))
    charge = visit(tree, grid.Z, grid.Z, grid.ROOT)
    return charge, dict(sorted(counts.items()))


def deep_probe(tree, limit=256):
    """Disjoint inner cubes on discarded least-prime slabs: p,q,r,v,l and prime cofactor.
    This test retains exactly six-prime products via two successive least factors.
    Credit is rounded down on every cube. No shifted Watt estimate is used.
    """
    D = grid.D
    credit = seen = admissible = tested = 0
    example = None
    # Skip outer cells that meet an ordering boundary; all credits must be interior.
    def leaves(t,a,b,w):
        if t[0]=='f':
            h=w//2
            for child,(i,j) in zip(t[1:],((0,0),(0,h),(h,0),(h,h))):
                yield from leaves(child,a+i,b+j,h)
        elif t[0] in ('p','s') and b+w<=a and 2*(a+w)<=D:
            low=b
            for stop,code in (t[1] if t[0]=='s' else [(D,0)]):
                left=max(b+w,low)
                right=min(stop,(D-a-b-2*w)//4)
                if code<=1 and left+80<=right:
                    yield a,b,w,left,right
                low=stop
    # Rank by area so that the fixed-size test actually samples substantial cells.
    chosen=sorted(leaves(tree,grid.Z,grid.Z,grid.ROOT),key=lambda x:(-x[2]**2*(x[4]-x[3]),x))[:limit]
    for a,b,w,low,high in chosen:
        seen+=1
        step=80
        for r in range(low, high-step+1, step):
            if a+b+2*w+4*(r+step)>D: break
            for v in range(r+step,D,step):
                if a+b+2*w+r+step+3*(v+step)>D: break
                for ell in range(v+step,D,step):
                    if a+b+2*w+r+v+2*step+2*(ell+step)>D: break
                    tested+=1
                    boxes=[(a,a+w),(b,b+w),(r,r+step),(v,v+step),(ell,ell+step)]
                    lo,hi=grid.subset_bounds(boxes)
                    far=next((j for j in range(1,32) if grid.T<lo[j] and hi[j]<grid.S),0)
                    if not far: continue
                    lows=lo+[D-x for x in reversed(hi)]
                    highs=hi+[D-x for x in reversed(lo)]
                    witness=next(((i,j) for i in range(1,63) for j in range(1,i)
                        if not (i&j) and i+j<63 and
                        grid.narrow(lows[i],highs[i],lows[j],highs[j],highs[63-i-j])),None)
                    if witness is None: continue
                    admissible+=1
                    # Independent factors a,b,r,v,l and final prime of exponent c'.
                    # Integral over five coordinates: w² step³ D / (a b r v l c').
                    last=D-a-b-r-v-ell
                    den=(a+w)*(b+w)*(r+step)*(v+step)*(ell+step)*last
                    credit+=grid.UNIT*w*w*step**3*D//den
                    if example is None: example=dict(boxes=boxes,far=far,near=witness)
    return dict(outer_cells=seen,boxes_tested=tested,boxes_retained=admissible,
                credit_numerator=credit,units=grid.UNIT,first=example)


def lean_sources(tree):
    """Small independent kernel jobs; the root joins checked tiles definitionally."""
    namespace=NAME+'.Grid.Certificate'
    module=NAME
    def tile(node,a,b,w):
        tag=node[0]
        if tag=='f':
            h=w//2
            parts=[tile(child,a+i,b+j,h) for child,(i,j) in
                   zip(node[1:],((0,0),(0,h),(h,0),(h,h)))]
            return '(.fork '+' '.join(x for x,_ in parts)+')',sum(y for _,y in parts)
        cap=grid.scalar_leaf(node,a,b,w)
        def steps(slabs):
            return '['+', '.join(f'({hi},{code})' for hi,code in slabs)+']'
        if tag=='o': body='.outside'
        elif tag=='p': body='.plain'
        elif tag=='d': body=f'(.direct {node[1]})'
        elif tag=='e': body=f'(.expand {node[2]} {steps(node[1])} {steps(node[3])})'
        else: body=f'(.recover {steps(node[1])})'
        return body,cap
    shards=[[]]; sizes=[0]; joins=[]
    def export(node,a,b,w):
        name=f'box_{a}_{b}_{w}'
        if node[0]=='f' and w>512:
            h=w//2
            branches=[export(child,a+i,b+j,h) for child,(i,j) in
                      zip(node[1:],((0,0),(0,h),(h,0),(h,h)))]
            joins.append(f'def {name} : Checked {a} {b} {w} := join (by decide) '+' '.join(x for x,_ in branches))
            return name,sum(y for _,y in branches)
        body,cap=tile(node,a,b,w)
        if sizes[-1]>52000:
            shards.append([]); sizes.append(0)
        def checked(t, x, y, side, body, cap, limit):
            label=f'box_{x}_{y}_{side}'
            if t[0]=='f' and len(body)>limit:
                sub=side//2
                labels=[]
                for child,(i,j) in zip(t[1:],((0,0),(0,sub),(sub,0),(sub,sub))):
                    child_body,child_cap=tile(child,x+i,y+j,sub)
                    labels.append(checked(child,x+i,y+j,sub,child_body,child_cap,62000))
                value='join (by decide) '+' '.join(labels)
            else:
                value=f'⟨{body}, {cap}, by decide +kernel⟩'
            shards[-1].append(f'def {label} : Checked {x} {y} {side} :=\n  {value}')
            return label
        checked(node,a,b,w,body,cap,245000)
        sizes[-1]+=len(body)
        return name,cap
    root,cap=export(tree,grid.Z,grid.Z,grid.ROOT)
    def source(imports,body):
        return '\n'.join([*(f'import {module}.{imp}' for imp in imports),'',f'namespace {namespace}',
                          'set_option maxRecDepth 20000','set_option maxHeartbeats 0','',*body,'',
                          f'end {namespace}',''])
    names=[f'Tiles.T{i:02d}' for i in range(len(shards))]
    outputs={n.replace('.','/')+'.lean':source(['Grid'],chunk) for n,chunk in zip(names,shards)}
    statements=[f'def grid := {root}',
                f'theorem grid_cost : cost z z rootWidth grid.plan = some {cap} := grid.checked.trans (by rfl)',
                f'theorem grid_value : grid.value = {cap} := rfl',
                'theorem positive_density_budget : grid.value < unit := by rw [grid_value]; decide +kernel']
    outputs['Certificate.lean']=source(names,joins+['']+statements)
    return outputs


def install_checker():
    prev = ROOT / 'lean' / 'DeepBuchstabMinorant1Plus1' / 'DeepBuchstabMinorant1Plus1'
    dst = PKG / NAME
    for module in ['Grid', 'Parameters', 'Arithmetic']:
        source = (prev / (module + '.lean')).read_text().replace('DeepBuchstabMinorant1Plus1',NAME)
        if module == 'Parameters':
            source = source.replace(':= 33700',f':= {grid.S}').replace(':= 7392',f':= {grid.Z}')
        if module == 'Grid':
            marker = 'def innerCost'
            new = """-- Upper bound in thousandths on the rough portion u >= 2 of [c/bh,ch/b].
def omegaUpper (c ch b bh : Nat) : Nat :=
  if 4*ch ≤ 9*b then 544 else if 2*ch ≤ 5*b then 563
  else if 3*bh ≤ c then 566 else 568

"""
            source = source.replace(marker, new+marker)
            old = 'ceilDiv (4*area*(next-pos)) (7*a*b*pos*next)'
            source = source.replace(old,'ceilDiv (omegaUpper (c-next) (ch-pos) pos next*area*(next-pos)) (1000*a*b*pos*next)')
            source = source.replace('ceilDiv (4*area) (7*a*b*b)', 'ceilDiv (omegaUpper c ch b (b+w)*area) (1000*a*b*b)')
            # Both full-leaf bounds use the sharpened envelopes, without relying on
            # the searcher's comparison to its previous rough upper bound.
        (dst / (module+'.lean')).write_text(source)
    weight = (prev / 'Goldbach.lean').read_text()
    weight = weight[weight.index('def exponentIndex'):weight.index('def inInterval')]
    weight = ('import '+NAME+'.Certificate\nimport '+NAME+'.Arithmetic\nimport Init.Data.Nat.Sqrt.Lemmas\n\nnamespace '+NAME+'\n'
              +weight+'\nend '+NAME+'\n')
    (dst / 'Minorant.lean').write_text(weight)


def log_interval(x):
    """Exact rational enclosure of log x for 1 <= x <= 2."""
    u = (x-1)/(x+1)
    assert 0 <= u <= F(1,3)
    term = u
    val = F(0)
    for j in range(22):
        val += 2*term/(2*j+1)
        term *= u*u
    return val, val + 2*term/(45*(1-u*u))


@lru_cache(None)
def log_nat(n):
    k=n.bit_length()-1
    a,b=log_interval(F(n,2**k))
    l,h=log_interval(F(2))
    return k*l+a,k*h+b


def omega_proof():
    z=F(71,125)
    assert log_interval(1/z)[1]<z
    assert log_interval(F(3,2))[1]<F(2,3)
    assert (1+log_interval(F(5,4))[1])/F(9,4)<F(544,1000)
    assert (1+log_interval(F(3,2))[1])/F(5,2)<F(563,1000)
    w3=1+log_interval(F(2))[1]
    assert w3<3*z and (w3+z)/4<F(566,1000)
    return {'bound_denominator':1000,'rough_numerators':[544,563,566,568],
            'ranges':['2 <= u <= 9/4','2 <= u <= 5/2','3 <= u','2 <= u']}


def power_floor(x,a,b):
    target=x**a
    lo,hi=0,1 << ((target.bit_length()+b-1)//b)
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**b<=target:
            lo=mid
        else:
            hi=mid
    return lo


def intervals(u,h):
    c=(u+1)//2
    return range(c-h,c+h+1),range(u//2-h,c+2*h+1)


def geometry():
    points=0
    for H in range(12,193):
        h=H//3
        for x in (2001,2002):
            cover=[]
            for u in range(x,x+H,h):
                l,r=intervals(u,h)
                assert len(l)==2*h+1 and len(r)==3*h+1+u%2
                for n in range(u+1,min(u+h,x+H)+1):
                    cover.append(n)
                    for p in l:
                        q=n-p
                        assert q in r and abs(2*p-n)==abs(2*q-n)<=3*h<=2*H
                        points+=1
            assert cover==list(range(x+1,x+H+1))
            assert (H+h-1)//h<=4
    return dict(H_range=[12,192],base_parities=2,point_checks=points)


def prime_table(limit):
    flag=bytearray([1])*(limit+1)
    flag[:2]=b'\0\0'
    for p in range(2,math.isqrt(limit)+1):
        if flag[p]:
            flag[p*p::p]=bytes((limit-p*p)//p+1)
    return [i for i in range(2,limit+1) if flag[i]]


def factors_fn(limit):
    primes=prime_table(math.isqrt(limit))
    @lru_cache(None)
    def factor(n):
        q=n
        fs=[]
        for p in primes:
            if p*p>q: break
            if q%p: continue
            fs.append(p)
            while q%p==0: q//=p
        if q>1: fs.append(q)
        return tuple(fs)
    return factor


def weight_fn(x,tree,factor):
    xl,xu=log_nat(x)
    @lru_cache(None)
    def coord(p):
        pl,pu=log_nat(p)
        lo,hi=grid.D*pl//xu,grid.D*pu//xl
        while lo<hi:
            j=(lo+hi+1)//2
            g=math.gcd(j,grid.D)
            if p**(grid.D//g)>=x**(j//g): lo=j
            else: hi=j-1
        return lo
    def prime(n):
        return factor(n)==(n,)
    def zrough(n):
        return n==1 or coord(factor(n)[0])>=grid.Z
    def rough(n,q):
        return n==1 or factor(n)[0]>=q
    def slab(steps,index):
        return next((k for hi,k in steps if index<hi),0)
    @lru_cache(None)
    def weight(n):
        assert math.isqrt(x)+1<=n<=x
        val=int(zrough(n))
        for p in factor(n):
            if p>math.isqrt(x) or coord(p)<grid.Z: continue
            u=n//p
            val-=zrough(u)
            for q in factor(u):
                if q>=p or coord(q)<grid.Z: continue
                h=u//q
                node=grid.locate(tree,coord(p),coord(q))
                term=0
                if node[0]=='d':
                    term=int(rough(h,q))
                elif node[0]=='e':
                    term=int(zrough(h))
                    for r in factor(h):
                        if r>=q or coord(r)<grid.Z: continue
                        v=h//r
                        term-=zrough(v)
                        if slab(node[3],coord(r)):
                            term+=sum(rough(v//ell,ell) for ell in factor(v)
                                      if ell<r and coord(ell)>=grid.Z)
                elif node[0]=='s' and h>1 and not prime(h) and rough(h,q):
                    r=factor(h)[0]
                    k=slab(node[1],coord(r))
                    term=int(k>1 and (k<grid.WIDE or (h//r>1 and not prime(h//r))))
                assert term<=int(rough(h,q))
                val+=term
        assert val<=int(prime(n))
        return val
    return weight,prime


def squarefree_rows(Q):
    fac=factors_fn(Q)
    return [fac(s) for s in range(1,Q+1) if math.prod(fac(s))==s]


def kvalue(row,n):
    return math.prod((-1 if n%p==0 else F(1,p-1)) for p in row)


def bump(v):
    return math.exp(-1/(v*(1-v))) if 0<v<1 else 0.


def fourier_case(X,tree,charge,theta):
    import numpy as np
    H=power_floor(X,theta.numerator,theta.denominator); h=H//3
    left,right=intervals(X,h)
    x=right[-1]; width=len(right)
    fac=factors_fn(x)
    weight,prime=weight_fn(x,tree,fac)
    coeff=F(grid.UNIT-charge,2*grid.UNIT)
    Y=x*math.exp(-3*math.sqrt(math.log(x)))
    nodes,quadrature=np.polynomial.legendre.leggauss(64)
    integral=Y*sum(w*bump((1+t)/2)/2 for t,w in zip(nodes,quadrature))
    Cx=sum(bump((k-x+Y)/Y)*weight(k) for k in range(math.ceil(x-Y),x+1))/integral
    scale=float(coeff)/Cx if Cx>0 else 0
    if scale>math.log(right.start): scale=0
    vals=np.array([weight(k) for k in right],dtype=float)
    nu=scale*vals
    assert all(nu[i] <= (math.log(q) if prime(q) else 0) for i,q in enumerate(right))
    Q=12
    facs=squarefree_rows(Q)
    model=np.array([float(coeff*sum(kvalue(s,q) for s in facs)) for q in right])
    discrepancy=nu-model
    K=1<<(64*width-1).bit_length()
    gridmax=float(np.max(np.abs(np.fft.rfft(discrepancy,n=K))))
    lipschitz=math.pi/K*float(np.abs(discrepancy*(np.arange(width)-(width-1)/2)).sum())
    a=np.array([math.log(p) if prime(p) else 0. for p in left])
    span=len(a)+len(nu)-1
    k=1<<(span-1).bit_length()
    A,E=np.fft.rfft(a,n=k),np.fft.rfft(discrepancy,n=k)
    err=np.fft.irfft(A*E,n=k)
    physical=float(np.dot(err,err))
    bound=float(gridmax**2*np.dot(a,a))  # Nested dyadic grids.
    assert physical<=bound*(1+1e-11) and K%k==0
    # Independent physical coefficients and a direct Parseval energy check.
    direct=np.convolve(a,discrepancy)
    assert np.max(np.abs(direct-err[:span]))<1e-7
    assert abs(float(np.dot(direct,direct))-physical)<1e-10*max(1.,physical)
    cap=np.array([math.log(q) if prime(q) else 0. for q in right])
    ab=np.convolve(a,cap)
    at=np.convolve(a,model)
    assert np.min(ab-at-direct)>-1e-7
    def fmt(x): return float(format(x,'.8g'))
    return dict(X=X,theta=str(theta),H=H,h=h,Q=Q,grid_length=K,right_length=width,
                Cx_quadrature=fmt(Cx),minorant_multiplier=fmt(scale),
                integer_weight_histogram=dict(sorted(Counter(map(int,vals)).items())),
                sample_sup=fmt(gridmax),continuum_additive_mesh_allowance=fmt(lipschitz),
                physical_error_energy=fmt(physical),parseval_cap=fmt(bound))



def overlapping_rows(atoms, W, t, good):
    """Direct lcm-period averages when a row shares factors with two other rows."""
    factors = {5: (5,), 7: (7,), 35: (5, 7)}
    tables = {}
    for modulus, primes in factors.items():
        cells = [F(0)] * modulus
        for n, mass in atoms.items():
            if n % W in good:
                cells[n % modulus] += F(2, len(good)) * mass  # phi(6) = 2
        tables[modulus] = [
            sum(mass * kvalue(primes, n - u) for u, mass in enumerate(cells) if mass)
            for n in range(modulus)
        ]
    period = math.lcm(*tables)
    samples = [t + W*j for j in range(period)]
    tail = [sum(row[n % q] for q, row in tables.items()) for n in samples]
    result = {}
    for k in (2, 4, 6):
        live = F(0)
        vanished = 0
        for e5 in range(k + 1):
            for e7 in range(k + 1 - e5):
                both = k - e5 - e7
                multiplicity = math.comb(k, both) * math.comb(k - both, e5)
                value = sum(tables[5][n % 5]**e5 * tables[7][n % 7]**e7 *
                            tables[35][n % 35]**both for n in samples) / period
                if e5 + both == 1 or e7 + both == 1:
                    assert value == 0
                    vanished += multiplicity
                else:
                    live += multiplicity * value
        mean = sum(value**k for value in tail) / period
        assert mean == live and vanished > 0
        result[k] = dict(full_mean=str(mean), singleton_tuples=vanished)
    return dict(rows=sorted(tables), period=period, moments=result)

def progression_case():
    X=2**22+1; H=power_floor(X,9,16); h=H//3
    left,_=intervals(X,h)
    fac=factors_fn(left[-1])
    atoms={p:F(math.floor(math.log(p)*10**6),10**6*len(left)) for p in left if fac(p)==(p,)}
    W,Q=6,11
    small=[(),(2,),(3,),(2,3)]
    rows=[s for s in squarefree_rows(Q) if math.gcd(W,math.prod(s))==1]
    def masses(q):
        out=[F(0)]*q
        for p,mu in atoms.items(): out[p%q]+=mu
        return out
    ps=squarefree_rows(Q)
    all_rows=[d+s for d in small for s in rows]
    tables={}
    for s in all_rows:
        q=math.prod(s)
        mu=masses(q)
        kernel=[kvalue(s,n) for n in range(q)]
        tables[q]=[sum(m*kernel[(n-r)%q] for r,m in enumerate(mu) if m) for n in range(q)]
    def model(denoms,n): return sum(tables[math.prod(s)][n%math.prod(s)] for s in denoms)
    mods=sorted({W*math.prod(s) for s in rows})
    ph=lambda s: math.prod(p-1 for p in fac(s))
    scaled=[ph(q)*m for q in mods for r,m in enumerate(masses(q)) if math.gcd(r,q)==1]
    delta,C=min(scaled),max(scaled)
    assert delta>0
    exceptions=0
    cases=[]
    for t in range(0,W,2):
        G=[r for r in range(W) if math.gcd(W,r)==math.gcd(W,t-r)==1]
        D=F(W*len(G),ph(W)**2); assert D>=1
        V={}
        for s in rows:
            q=math.prod(s)
            cells=[F(0)]*q
            for p,m in atoms.items():
                if p%W in G: cells[p%q]+=F(ph(W),len(G))*m
            assert max(cells)<=C/ph(q)
            V[q]=[sum(b*kvalue(s,n-u) for u,b in enumerate(cells) if b) for n in range(q)]
            assert max(map(abs,V[q]))<=C*F(2**len(s),ph(q))
        assert V[1][0]>=delta
        targets=[n for n in range(X+1,X+h+1) if n%W==t]
        def tail(n): return sum(v[n%q] for q,v in V.items() if q!=1)
        assert all(model(all_rows,n)==D*(V[1][0]+tail(n)) for n in targets)
        assert all(model(ps,n)>=delta/4 for n in targets if abs(tail(n))<=delta/2
                   and abs(model(ps,n)-model(all_rows,n))<=delta/4)
        exceptions+=sum(model(ps,n)<delta/4 for n in targets)
        # Full-period expectations of the m-th power: independent recomputation
        # by grouping ordered tuples with identical multiplicities.
        qs=sorted(set(V)-{1})
        period=math.prod(qs)
        full=[tail(t+W*j) for j in range(period)]
        moments={}
        for k in (2,4,6):
            avg=sum(v**k for v in full)/period
            live=F(0); shape_count=single_count=0
            for exps in itertools.product(range(k+1),repeat=len(qs)):
                if sum(exps)!=k: continue
                multi=math.factorial(k)//math.prod(math.factorial(e) for e in exps)
                # Here all large denominators are single primes; CRT factorization is exact.
                val=math.prod(sum(v**e for v in V[q])/q for q,e in zip(qs,exps))
                if 1 in exps:
                    assert val==0
                    single_count+=multi
                else: live+=multi*val
                shape_count+=multi
            assert shape_count==len(qs)**k and live==avg
            short=sum(tail(n)**k for n in targets)/len(targets)
            threshold=delta/2
            bad=sum(abs(tail(n))>threshold for n in targets)
            assert bad*threshold**k<=len(targets)*short
            moments[str(k)]=dict(full_mean=str(avg),window_mean=str(short),
                                 singleton_tuples=single_count,bad_count=bad)
        cases.append(dict(t=t,D=str(D),targets=len(targets),base=str(V[1][0]),moments=moments,
                          shared_prime_rows=overlapping_rows(atoms,W,t,G)))
    return dict(X=X,H=H,h=h,atoms=len(atoms),raw_weight='floor(1000000 log p)/(1000000 |I_L|)',
                W=W,Q=Q,moduli=mods,delta=str(delta),C=str(C),classes=cases,
                sharp_cutoff_floor_exceptions=exceptions)


FOURIER_WINDOWS = [(2**20+1, F(9,16)), (2**22+1, F(9,16)),
                   (2**24+1, F(9,16)), (2**24+1, F(8419,15000))]
SELECTED=[33676,7351,8,36,95000]
LOWER=[33600,7196,32,56,280000]


def result(tree,low):
    parameters(*SELECTED[:4])
    charge,counts=replay(tree)
    assert charge<grid.UNIT
    lean=lean_sources(tree)
    assert all((PKG/NAME/name).read_text()==src for name,src in lean.items())
    assert set((PKG/NAME/'Tiles').glob('*.lean'))=={PKG/NAME/name for name in lean if name.startswith('Tiles/')}
    params=(PKG/NAME/'Parameters.lean').read_text()
    assert f'def window : Nat := {grid.S}\n' in params and f'def z : Nat := {grid.Z}\n' in params
    # Replay the unchanged predecessor with its original density and witnesses.
    old=json.loads((PREV/'results.json').read_text())
    newraw,newfull=grid.raw_cap,grid.full_area_cap
    grid.raw_cap,grid.full_area_cap=original_raw_cap,original_full_cap
    parameters(33700,7392,16,42)
    oldcap,_=replay(old['tree'])
    assert oldcap==990505402340
    grid.raw_cap,grid.full_area_cap=newraw,newfull
    parameters(*SELECTED[:4])
    return dict(parameters=SELECTED,exponent=str(F(grid.S,grid.D)),cutoff=str(F(grid.Z,grid.D)),
                units=grid.UNIT,charge=charge,counts=counts,
                major_coefficient=str(F(grid.UNIT-charge,2*grid.UNIT)),
                predecessor={'exponent':'337/600','charge':oldcap,'coefficient':'474729883/100000000000'},
                buchstab_bounds=omega_proof(),lower_probe=low,geometry=geometry(),
                fourier_samples=[fourier_case(x,tree,charge,theta) for x,theta in FOURIER_WINDOWS],
                progression_sample=progression_case(),tree=tree)


def main():
    if not __debug__: raise SystemExit('Verification requires Python assertions.')
    p=argparse.ArgumentParser(description=__doc__)
    opts=p.add_mutually_exclusive_group(required=True)
    opts.add_argument('--search',type=int,nargs=5,metavar=('S','Z','SIDE','STEP','PENALTY'))
    opts.add_argument('--regenerate',action='store_true')
    opts.add_argument('--verify',action='store_true')
    args=p.parse_args()
    if args.search:
        plan=search(*args.search); charge,counts=replay(plan)
        print(json.dumps(dict(parameters=args.search,charge=charge,counts=counts)))
        return
    target=HERE/'results.json'
    old=None if args.regenerate else json.loads(target.read_text())
    if args.regenerate:
        tree=search(*SELECTED)
        install_checker()
        for name,src in lean_sources(tree).items():
            path=PKG/NAME/name
            path.parent.mkdir(exist_ok=True,parents=True)
            path.write_text(src)
    else: tree=old['tree']
    lt=search(*LOWER)
    lc,_=replay(lt)
    deep=deep_probe(lt)
    low=dict(parameters=LOWER,exponent='14/25',upper_loss=lc,
             six_factor=deep,upper_after_credit=lc-deep['credit_numerator'])
    assert low['upper_after_credit']>=grid.UNIT
    report=result(tree,low)
    if args.regenerate:
        target.write_text(json.dumps(report,separators=(',',':'))+'\n')
    else:
        assert old==json.loads(json.dumps(report)), 'results.json differs from replay'
    print(json.dumps({k:report[k] for k in ('exponent','charge','major_coefficient','geometry')},indent=2))


if __name__=='__main__':
    main()
