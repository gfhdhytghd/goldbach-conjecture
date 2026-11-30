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
Z = 7392
S = 33700
T = D-S
FREE = 4096
STEER = 8192
# Per outer cell round the loss upwards to a multiple of 1/UNIT.
UNIT = 10**12
BASE = Path(__file__).resolve().parent
THETA = Fraction(S, D)


def ceildiv(n, d):
    return -(-n // d)


def narrow(ml, mh, nl, nh, lh):
    parallel = ((mh < nl+2*S-D) & (nh < ml+2*S-D) &
                (lh < 4*S-2*D) & (11*lh < 20*S-9*D) & (11*lh < 72*S-37*D))
    def mixed(x, yl, yh):
        return (yl > T) | ((3*yl > 2*T) & (
            (4*x+yh < 4*S) | (5*x < 6*S-D) | (12*x+yh+4*lh < 12*S)))
    cases = ((ml > T) | (nl > T) | ((20*T < 9*D) & (7*lh < 7*D-12*T)))
    return parallel | (cases & mixed(mh,nl,nh) & mixed(nh,ml,mh))


def subset_bounds(boxes):
    low, high = [0], [0]
    for a,b in boxes:
        low += [x+a for x in low]
        high += [x+b for x in high]
    return low,high


def common(boxes, witness=False):
    low,high = subset_bounds(boxes)
    lo = low + [D-b for b in reversed(high)]
    hi = high + [D-a for a in reversed(low)]
    full = len(lo)-1
    far, near = 0, 0
    for f in range(1,len(low)):
        ok = (lo[f]>T) & (hi[f]<S)
        far = np.where((far==0)&ok,f,far) if witness else far|ok
    for m in range(1,full):
        for n in range(1,m):
            if m & n or m+n == full:
                continue
            ok = narrow(lo[m],hi[m],lo[n],hi[n],hi[full-m-n])
            near = np.where((near==0)&ok,16*m+256*n,near) if witness else near|ok
    if witness:
        return np.where((far>0)&(near>0),far+near,0)
    return (far>0)&(near>0)


def microsift(boxes, top, witness=False):
    """One exact Buchstab step to w0. The distinguished prime in each correction is the crossed prime."""
    low,high = subset_bounds(boxes)
    full = len(low)-1
    type_i = high[full] < S
    jcode = 0
    for g in range(1,full):
        m,n = high[g],high[full-g]
        good = 6*np.maximum(m,T)+3*np.maximum(2*n,T)+4*T < 6*D
        jcode = np.where((jcode==0)&good,g,jcode)
    freek = np.where(type_i,0,jcode)
    available = type_i | (jcode>0)
    result = 0
    for f in range(1,full+1):
        fl,fh = low[f],high[f]
        ok = available & (T < fl) & (fh < S)
        for j in range(4):
            l,u = j*top//4, ceildiv((j+1)*top,4)
            ok = ok & narrow(fl,fh,D-fh-u,D-fl-l,u)
        if witness:
            result = np.where((result==0)&ok,FREE+16*freek+f,result)
        else:
            result = result|ok
    return result if witness else result>0


def steer(boxes,top,witness=False):
    """The far proof can stop at a different prefix than the narrow proof."""
    low,high = subset_bounds(boxes)
    full=len(low)-1
    far=np.where(high[full]<S,0,-1)
    for f in range(1,full+1):
        far=np.where((far<0)&(low[f]>T)&(high[f]<S),f,far)
    result=0
    for i,(_,r) in enumerate(boxes):
        g=high[full-(1<<i)]
        ok=((far>=0)&(top<2*S-D)&(r<4*S-2*D)&(11*r<20*S-9*D)&
            (11*r<72*S-37*D)&(2*g+r<2*S)&
            (10*T+3*np.maximum(2*r,T)<6*D))
        if witness:
            result=np.where((result==0)&ok,STEER+16*i+far,result)
        else:
            result=result|ok
    return result if witness else result>0


def tested(boxes, top, witness=False):
    old = common(boxes,witness)
    new = microsift(boxes,top,witness)
    st = steer(boxes,top,witness)
    return np.where(old>0,old,np.where(new>0,new,st)) if witness else old|new|st


def base_ok(boxes, top):
    return (2*sum(h for _,h in boxes) < D) | microsift(boxes,top) | steer(boxes,top)


def policy(a, b, w, v):
    ah,bh = a+w,b+w
    ab = [(a,ah),(b,bh)]
    direct = tested(ab,bh)
    expand = (~direct) & ((2*(ah+bh)<D)|(ah+3*bh<D)) & base_ok(ab,Z)
    for r in range(Z,int(np.max(bh)),v):
        rh = r+v
        need = expand & (r<bh) & (2*(ah+bh+rh)>=D)
        if np.any(need):
            ok = tested([(a[need],ah[need]),(b[need],bh[need]),(r,rh)],Z)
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
            good = tested([(aa[ids], aah[ids]), (bb[ids], bbh[ids]), (r, rh)],rh)
            ids = ids[~good]
            if len(ids):
                l=obj(left[ids]); u=obj(right[ids]); width=u-l
                denom=obj(aa[ids])*obj(bb[ids])
                one=ceildiv(UNIT*w*w*D*width,denom*l*(obj(cc[ids])-u))
                rough=ceildiv(4*UNIT*w*w*D*width,7*denom*l*u)
                split[ids]+=np.maximum(np.where(cc[ids]<=3*u,one,0),
                                      np.where(cch[ids]>=3*l,rough,0))
        loss[miss] = np.minimum(split, raw[miss]).astype(np.int64)
        modes[miss] = np.where(split < raw[miss], 3, 0)
    return loss, modes


ROOT = 32768
SMALLEST = 16
INNER = 42
PENALTY = 500_000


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


def witness_ok(code, boxes, top=None):
    """Scalar verifier. Complement boxes use the exact sum constraint."""
    count=2**len(boxes)
    if code>=STEER:
        f,i=(code-STEER)%16,(code-STEER)//16
        if i>=len(boxes) or f>=count or top is None or top>=2*S-D:
            return False
        far=(sum(h for _,h in boxes)<S if f==0 else T<bounds(f,boxes)[0] and bounds(f,boxes)[1]<S)
        r=boxes[i][1]
        g=bounds(count-1-(1<<i),boxes)[1]
        return (far and 2*g+r<2*S and r<4*S-2*D and 11*r<20*S-9*D and
                11*r<72*S-37*D and 10*T+3*max(2*r,T)<6*D)
    if code>=FREE:
        f,g=(code-FREE)%16,(code-FREE)//16
        if top is None or not 0<f<count or not 0<=g<count-1:
            return False
        if g==0:
            if sum(h for _,h in boxes)>=S:
                return False
        else:
            m,n=bounds(g,boxes)[1],bounds(count-1-g,boxes)[1]
            if 6*max(m,T)+3*max(2*n,T)+4*T >= 6*D:
                return False
        fl,fh=bounds(f,boxes)
        return T<fl<=fh<S and all(narrow(fl,fh,D-fh-ceildiv((j+1)*top,4),
              D-fl-j*top//4,ceildiv((j+1)*top,4)) for j in range(4))
    full = 2*count-1
    f,m,n = code%16,(code//16)%16,code//256
    if min(f,m,n)<=0 or max(f,m,n)>=full or (m&n) or (m|n)==full:
        return False
    fl,fh=bounds(f,boxes)
    ml,mh=bounds(m,boxes)
    nl,nh=bounds(n,boxes)
    return T<fl<=fh<S and narrow(ml,mh,nl,nh,bounds(full-m-n,boxes)[1])


WIDE = 16384


def five_code(boxes):
    """Short-circuit integer search on p,q,r,v and their complementary residual."""
    lo,hi=subset_bounds(boxes)
    lo,hi=lo+[D-y for y in reversed(hi)],hi+[D-x for x in reversed(lo)]
    far=next((i for i in range(1,16) if T<lo[i] and hi[i]<S),0)
    if not far:
        return 0
    for m in range(1,31):
        for n in range(1,m):
            if m & n or m+n==31:
                continue
            if narrow(lo[m],hi[m],lo[n],hi[n],hi[31-m-n]):
                return WIDE+far+32*m+1024*n
    return 0


def five_ok(code,boxes):
    if len(boxes)!=4 or code<WIDE:
        return False
    value=code-WIDE
    f,m,n=value%32,value//32%32,value//1024
    if not(0<f<31 and 0<n<m<31 and not m&n and m+n<31):
        return False
    fl,fh=bounds(f,boxes)
    return T<fl and fh<S and narrow(*bounds(m,boxes),*bounds(n,boxes),bounds(31-m-n,boxes)[1])


def tail_plan(ab,z,u):
    cuts=[z]
    for j in range(1,9):
        t=z+ceildiv(j*(u-z),8)
        if t>cuts[-1]:
            cuts.append(t)
    result=[]
    for l,h in zip(cuts,cuts[1:]):
        code=five_code(ab+[(l,h),(z,h)])
        if result and code==result[-1][1]:
            start=result[-2][0] if len(result)>1 else z
            if code==0 or five_ok(code,ab+[(start,h),(z,h)]):
                result[-1]=(h,code)
                continue
        result.append((h,code))
    return result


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
        code=int(tested(ab,bh,witness=True))
        assert witness_ok(code,ab,bh)
        return ('d',code)
    lo,hi=(Z,bh) if kind==2 else (b,max(b,(ch+1)//2))
    starts=np.arange(Z,hi,INNER,dtype=np.int64)
    starts=starts[starts+INNER>lo]
    tags=tested(ab+[(starts,starts+INNER)],Z if kind==2 else starts+INNER,witness=True)
    if kind==2:
        tags=np.where(2*(ah+bh+starts+INNER)<D,0,tags)
    else:
        tags=np.where(tags==0,np.where(c>=3*(starts+INNER),1,0),tags)
    steps=[]
    for rr,tt in zip(starts.tolist(),tags.tolist()):
        l,h=max(lo,rr),min(hi,rr+INNER)
        if l>=h:
            continue
        if kind==3 and tt<=1 and ch>3*l:
            bound=(ch-l+1)//2
            deep=five_code(ab+[(l,h),(l,bound)])
            if deep:
                tt=deep
        if steps:
            oldl,_,oldtag=steps[-1]
            if oldtag==tt and (tt==0 and kind==2 or 2<=tt<WIDE and witness_ok(tt,ab+[(oldl,h)],Z if kind==2 else h)):
                steps[-1]=(oldl,h,tt)
                continue
        steps.append((l,h,tt))
    partition=[(h,code) for _,h,code in steps]
    if kind==2:
        initial=0 if 2*(ah+bh)<D else int(tested(ab,Z,True))
        u=max(Z,min(bh,ch-2*Z))
        return ('e',partition,initial,tail_plan(ab,Z,u))
    return ('s',partition)


def raw_cap(a,b,w):
    c,ch=D-a-b-2*w,D-a-b
    area=UNIT*w*w*D
    one=ceildiv(area,a*b*c) if c<=2*(b+w) else 0
    rough=0
    if ch>=2*b:
        rough=min(ceildiv(4*area,7*a*b*b),ceildiv(area*(ch-b),a*b*b*ch))
    return max(one,rough)


def clipped_area4(a,b,w):
    # Four times an upper bound for the area in grid-square units.
    span=min(w,max(0,D//2-a))
    d=D-a-2*b
    def square(t):
        return max(0,t)**2
    cap=square(d)-square(d-span)-square(d-2*w)+square(d-span-2*w)
    return min(cap,2*w*w if a==b else 4*w*w)


def scalar_leaf(leaf,a,b,w):
    cap=full_area_cap(leaf,a,b,w)
    return ceildiv(cap*clipped_area4(a,b,w),4*w*w)


def full_area_cap(leaf,a,b,w):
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
        assert witness_ok(leaf[1],ab,bh)
        return 0
    if tag=='p':
        return raw_cap(a,b,w)
    expanding=tag=='e'
    assert expanding or tag=='s'
    if expanding:
        assert 2*(ah+bh)<D or (ah+3*bh<D and witness_ok(leaf[2],ab,Z))
    pos,end=(Z,bh) if expanding else (b,max(b,(ch+1)//2))
    extra=0
    credit=0
    for stop,code in leaf[1]:
        assert pos < stop <= end
        assert expanding or stop<c
        if code>=WIDE:
            assert not expanding and five_ok(code,ab+[(pos,stop),(pos,(ch-pos+1)//2)])
            extra+=ceildiv(area*(stop-pos),a*b*pos*(c-stop))
        elif code>1:
            assert witness_ok(code,ab+[(pos,stop)],Z if expanding else stop)
            lo,hi=max(pos,bh),min(stop,c//2)
            if not expanding and lo<hi:
                common_num=area*(hi-lo)
                common_den=ah*bh*lo*hi
                credit+=max(common_num//(2*common_den),
                            (common_num*lo)//(common_den*(ch-lo)))
        elif expanding:
            assert code==0 and 2*(ah+bh+stop)<D
        else:
            assert code in (0,1)
            if code==1:
                assert c>=3*stop
            one=ceildiv(area*(stop-pos),a*b*pos*(c-stop)) if c<=3*stop else 0
            rough=ceildiv(4*area*(stop-pos),7*a*b*pos*stop) if ch>=3*pos else 0
            extra+=max(one,rough)
        pos=stop
    assert pos==end
    if expanding:
        u=max(Z,min(bh,ch-2*Z))
        l=Z
        for h,k in leaf[3]:
            assert l<h<=u
            if k:
                assert five_ok(k,ab+[(l,h),(Z,h)])
            else:
                # Difference of the outward primitive (r-z)^2/(2*r*z^2).
                num,den=(4,7) if c>=4*h else (1,1)
                extra+=ceildiv(area*(h-l)*(l*h-Z*Z)*num,2*a*b*Z*Z*l*h*den)
            l=h
        assert l==u
        return extra
    return min(ceildiv(area,a*b*c)+extra,raw_cap(a,b,w)-credit)


def make_tree(choices,a=Z,b=Z,w=ROOT):
    kind=int(choices[w][(a-Z)//w,(b-Z)//w])
    if kind!=5:
        leaf=leaf_code(kind,a,b,w)
        cap=scalar_leaf(leaf,a,b,w)
        if kind==0:
            split=leaf_code(3,a,b,w)
            if (other:=scalar_leaf(split,a,b,w))<cap:
                return split,other
        return leaf,cap
    h=w//2
    children=[make_tree(choices,a+i,b+j,h) for i,j in ((0,0),(0,h),(h,0),(h,h))]
    return ('f',*[p[0] for p in children]),sum(p[1] for p in children)



LEAN = BASE.parents[1]/'lean'/'DeepBuchstabMinorant1Plus1'/'DeepBuchstabMinorant1Plus1'

def compact(tree,a=Z,b=Z,w=ROOT):
    """Coalesce adjacent rectangles only if the recomputed total stays within 1/256 locally."""
    tag=tree[0]
    if tag=='f':
        h=w//2
        return ['f',*[compact(child,a+i,b+j,h) for child,(i,j) in
                zip(tree[1:],((0,0),(0,h),(h,0),(h,h)))]]
    if tag!='s':
        return tree
    oldcap=scalar_leaf(tree,a,b,w)
    ab=[(a,a+w),(b,b+w)]
    ch=D-a-b
    for limit in (D,1200,480,200,90):
        chunks=[]
        lo=b
        for hi,k in tree[1]:
            k=0 if k<=1 else k
            if chunks:
                start,prev,code=chunks[-1]
                match=None
                if k==code==0 and hi-start<=limit:
                    match=0
                elif k>=WIDE and code>=WIDE:
                    box=ab+[(start,hi),(start,(ch-start+1)//2)]
                    match=next((t for t in (code,k) if five_ok(t,box)),None)
                elif 1<k<WIDE and 1<code<WIDE:
                    match=next((t for t in (code,k) if witness_ok(t,ab+[(start,hi)],hi)),None)
                if match is not None:
                    chunks[-1]=(start,hi,match)
                    lo=hi
                    continue
            chunks.append((lo,hi,k))
            lo=hi
        candidate=['s',[(hi,k) for _,hi,k in chunks]]
        if scalar_leaf(candidate,a,b,w)*256<=oldcap*257:
            return candidate
    return tree


def lean_sources(tree):
    """Small independent kernel jobs; the root joins checked tiles definitionally."""
    namespace='DeepBuchstabMinorant1Plus1.Grid.Certificate'
    module='DeepBuchstabMinorant1Plus1'
    def tile(node,a,b,w):
        tag=node[0]
        if tag=='f':
            h=w//2
            parts=[tile(child,a+i,b+j,h) for child,(i,j) in
                   zip(node[1:],((0,0),(0,h),(h,0),(h,h)))]
            return '(.fork '+' '.join(x for x,_ in parts)+')',sum(y for _,y in parts)
        cap=scalar_leaf(node,a,b,w)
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
        shards[-1].append(f'def {name} : Checked {a} {b} {w} :=\n  ⟨{body}, {cap}, by decide +kernel⟩')
        sizes[-1]+=len(body)
        return name,cap
    root,cap=export(tree,Z,Z,ROOT)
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


def audit(tree):
    from collections import Counter
    counts=Counter()
    example=None
    def mark(code,coords):
        nonlocal example
        if code>=WIDE: kind='five-factor'
        elif code>=STEER: kind='steered sift'
        elif code>=FREE:
            g=(code-FREE)//16
            kind='Jutila free' if g else 'short free'
            if g and sum(l for l,_ in coords)>=S and example is None:
                example={'coordinates':coords,'code':code,'weighted_lower':str(Fraction(sum(l for l,_ in coords),D))}
        elif code>1: kind='ordinary'
        else: return
        counts[kind]+=1
    def visit(node,a,b,w):
        tag=node[0]; counts[tag]+=1
        if tag=='f':
            h=w//2
            assert h>0 and w==2*h and len(node)==5
            return sum(visit(child,a+i,b+j,h) for child,(i,j) in
                       zip(node[1:],((0,0),(0,h),(h,0),(h,h))))
        coords=[(a,a+w),(b,b+w)]
        if tag=='d': mark(node[1],coords)
        if tag in ('s','e'):
            lo=Z if tag=='e' else b
            for hi,k in node[1]:
                mark(k,coords+[(lo,hi)])
                lo=hi
        if tag=='e':
            mark(node[2],coords)
            for _,k in node[3]: mark(k,coords)
        return scalar_leaf(node,a,b,w)
    cap=visit(tree,Z,Z,ROOT)
    assert 0<cap<UNIT and example is not None
    return {'upper_loss_numerator':cap,'units':UNIT,'density_floor':str(Fraction(UNIT-cap,UNIT)),
            'normalized_major_coefficient':str(Fraction(UNIT-cap,2*UNIT)),'counts':dict(counts),
            'long_free_example':example}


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
            if m**16<=x**9:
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
                                    term=int(rough(hh//s,s))
                                    four+=term
                                    action=next((k for hi,k in node[3] if coord(r)<hi),0)
                                    if action:
                                        keep+=term
                                        four-=term
                                        branches['selected_nested_recovery']+=term
                        assert keep+four==exact
                    elif tag=='s' and h>1 and not prime[h] and exact:
                        r=least[h]
                        # Outside the certified range the positive piece is omitted.
                        start=Z
                        # For .recover the actual lower endpoint is the b coordinate
                        # of the leaf; r>=q puts it above that endpoint automatically.
                        for stop,code in node[1]:
                            if start<=coord(r)<stop:
                                keep=int(code>1 and (code<WIDE or (h//r>1 and not prime[h//r])))
                                if keep and code>=WIDE:
                                    branches['selected_deep_composite']+=1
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
    return {'width_exponent':'9/16','first':2,'last':limit,'integer_count':sum(histogram.values()),'windows':nwindow,
            'value_counts':{str(k):v for k,v in sorted(histogram.items())},'pair_branches':dict(branches),
            'positive_recovery_omitted_with_multiplicity':dropped,'violations':0}



def packet_census():
    """Exact spectral counts and a separate cyclic DFT of the bounded physical inputs."""
    records=[]
    for depth in range(5):
        p,q=[1],[1]
        for _ in range(2*depth):
            p,q=p+q,p+[-k for k in q]
        height=2**depth
        bins=2*len(p)
        h=7; block=2*h; size=bins*block
        eps=Fraction(2,7)
        kept=sum(k==1 for k in p)
        value=eps*h*(2+Fraction(kept,height))
        energy=h*value**2
        assert len(p)==height**2 and sum(p)==height and 2*kept==height**2+height
        assert 4*energy==eps**2*h**3*(height+5)**2
        assert 16*energy>=Fraction(size,h)*eps**2*h**3
        spectrum=np.zeros(bins,dtype=complex)
        spectrum[:len(p)]=p
        raw=np.repeat(2+np.fft.ifft(spectrum).real*bins/height,block)
        a=np.zeros(size); a[:h]=float(eps)
        mask=np.zeros(bins,dtype=bool)
        for k,sign in enumerate(p):
            if sign==1:
                mask[k]=mask[-k]=True
        full_mask=mask[np.arange(size)%bins]
        assert np.max(np.abs(np.fft.fft(a)[full_mask]))<=float(eps*h)+1e-9
        assert abs(np.max(np.abs(np.fft.fft(a)[full_mask]))-float(eps*h))<1e-9
        assert raw.min()>0 and raw.max()<4
        measured=np.fft.ifft(full_mask*np.fft.fft(raw)*np.fft.fft(a))[h:2*h]
        assert np.max(np.abs(measured-float(value)))<1e-8
        assert abs(np.vdot(measured,measured).real-float(energy))<1e-7
        records.append({'depth':depth,'short_width':h,'raw_width':size,'ratio':size//h,
                        'epsilon':str(eps),'local_coefficient':str(value),'local_energy':str(energy)})
    return {'mask':'positive Rudin-Shapiro frequency residues on a cyclic group',
            'exact_counts':True,'numerical_coefficient_tolerance':'1e-8','examples':records}


def main():
    import hashlib
    if not __debug__:
        raise RuntimeError('Run the verifier with Python assertions enabled.')
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--verify',action='store_true',help='replay all certificates and finite checks')
    group.add_argument('--regenerate',action='store_true',help='search again and write the certificate')
    group.add_argument('--probe-lower',choices=('14/25','near-5/9'),
                       help='search a lower exponent and report its exact charge without writing files')
    args=parser.parse_args()
    if args.probe_lower:
        print(json.dumps(lower_probe(args.probe_lower),indent=2))
        return
    target=BASE/'results.json'
    if args.regenerate:
        choices,_,_=tree_choices()
        tree=compact(make_tree(choices)[0])
    else:
        tree=json.loads(target.read_text())['tree']
    result=build_result(tree)
    files=lean_sources(tree)
    result['lean_sha256']={k:hashlib.sha256(v.encode()).hexdigest() for k,v in files.items()}
    if args.regenerate:
        for name,content in files.items():
            path=LEAN/name
            path.parent.mkdir(exist_ok=True,parents=True)
            path.write_text(content)
        target.write_text(json.dumps(result,separators=(',',':'))+'\n')
    else:
        assert json.loads(json.dumps(result))==json.loads(target.read_text())
        assert all((LEAN/name).read_text()==content for name,content in files.items())
        assert {k.name for k in (LEAN/'Tiles').glob('*.lean')}=={
            Path(k).name for k in files if k.startswith('Tiles/')}
        params=(LEAN/'Parameters.lean').read_text()
        for name,value in [('window',S),('scale',D),('z',Z)]:
            assert f'def {name} : Nat := {value}\n' in params
    print(json.dumps({k:v for k,v in result.items() if k not in ('tree','lean_sha256')},indent=2))


def lower_probe(name):
    """Run one exploratory mesh with the production leaf checker, then restore the certificate parameters."""
    global S, T, Z, SMALLEST, INNER
    previous = S, T, Z, SMALLEST, INNER
    try:
        if name == '14/25':
            S, Z, SMALLEST, INNER, penalty = 33600, 7184, 32, 60, 650_000
        else:
            # 60000*(5/9) is not integral. Round the exponent down by 1/180000.
            S, Z, SMALLEST, INNER, penalty = 33333, 6656, 64, 96, 650_000
        T = D-S
        assert Z < 2*S-D and Z < 4*S-2*D and 11*Z < min(20*S-9*D,72*S-37*D)
        choices,_,leaves = tree_choices(penalty)
        _,charge = make_tree(choices, Z, Z, ROOT)
        return {'window_exponent':str(Fraction(S,D)), 'sieve_cutoff':str(Fraction(Z,D)),
                'smallest':SMALLEST, 'inner_step':INNER, 'penalty':penalty, 'leaves':leaves,
                'upper_loss_before_compaction':str(Fraction(charge,UNIT)),
                'upper_loss_numerator':charge, 'units':UNIT, 'positive_budget':charge < UNIT}
    finally:
        S, T, Z, SMALLEST, INNER = previous


def build_result(tree):
    return {'window_exponent':str(THETA),'comparison_exponent':'9/16',
            'slack_to_comparison':str(Fraction(9,16)-THETA),'grid_scale':D,
            'sieve_cutoff':str(Fraction(Z,D)),'root_width':ROOT,'smallest':SMALLEST,
            'inner_step':INNER,'penalty':PENALTY,'bounds':audit(tree),
            'arithmetic_census':census(tree),'fourier_packet':packet_census(),
            'exploratory_meshes':[lower_probe(name) for name in ('14/25','near-5/9')], 'tree':tree}


if __name__=='__main__':
    main()
