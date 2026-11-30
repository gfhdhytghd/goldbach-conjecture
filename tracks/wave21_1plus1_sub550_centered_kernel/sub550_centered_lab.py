#!/usr/bin/env python3
"""Search and certify signed centered-prime minorants on the 1/60000 grid."""
import argparse
import base64
import ctypes
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import zlib
from collections import Counter, defaultdict
from contextlib import contextmanager
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
AJ = HERE.parent / 'wave16_1plus1_unconditional_sub55_centered'
PKG = ROOT / 'lean' / 'Sub550CenteredGoldbach1Plus1'
SCRATCH = PKG / '.search'
sys.path.insert(0, str(AJ))
import arithmetic_search as ar
import large_values as lv
import sieve as sv
import slabs
import numpy as np

D, K, EXTRA = 60000, 120000, 1 << 23
THRESHOLD = 2500000
I32 = ctypes.c_int
NATIVE = None


def native():
    global NATIVE
    if NATIVE is None:
        SCRATCH.mkdir(exist_ok=True)
        lib = SCRATCH/'libsearch.so'
        if not lib.exists() or lib.stat().st_mtime < (PKG/'Search.cpp').stat().st_mtime:
            temporary=lib.with_suffix(f'.{os.getpid()}.tmp')
            subprocess.run(['c++','-O3','-std=c++17','-shared','-fPIC',str(PKG/'Search.cpp'),'-o',str(temporary)],check=True)
            temporary.replace(lib)
        NATIVE = ctypes.CDLL(str(lib))
    return NATIVE


class Search(ar.Search):
    def find(self, xs, top, wide=False):
        return find_tag(xs, top, int(wide))


def find_tag(xs, top, mode):
    coords = tuple(a for box in xs for a in box)
    return native().findtag(len(xs), (I32*len(coords))(*coords), top, mode)


def scalar_knots(m,n):
    return tuple(sorted(max(0,x)//60 for x in (m[0],n[0],D-m[1]-n[1])))


class Arc(sv.Arcs):
    def __init__(self,s,z,setup):
        self.s,self.t,self.z = s,D-s,z
        assert 0<z<2*s-D and self.small(z) and z+sv.ROOT>D//2
        self.average=self.use_continuous=True
        self.setup=setup
        self.gamma_start,self.gamma=self.gamma_bounds()

    def level3(self,m,n):
        row=scalar_knots(m,n)
        return row if self.setup('ns',row) else None

    def multi(self,xs,used=None):
        if len(xs) not in (3,4):return False
        row=tuple(sorted(max(0,x)//240 for x in [l for l,h in xs]+[D-sum(h for l,h in xs)]))
        return self.setup('nm',row)

    def hybrid(self,xs,payload,radix):
        if payload:
            i,j=divmod(payload,radix)
            full=(2<<len(xs))-1
            if not (0<i and 0<j and i+j<full and not i&j):return False
            lengths=[sv.group(xs,k)[0] for k in (i,j,full-i-j)]
            kind,unit='hs',self.mesh
        else:
            lengths=[l for l,h in xs]+[D-sum(h for l,h in xs)]
            if not 4<=len(lengths)<=7:return False
            kind,unit='hm',self.mesh
        row=tuple(sorted(max(0,a)//unit for a in lengths))
        return self.setup(kind,row)

    def witness(self,xs,top,code,used=None):
        if 10000<=code<16384:return self.hybrid(xs,code-10000,64)
        return super().witness(xs,top,code,used)

    def five(self,xs,code,used=None):
        if 175000<=code<262144:return len(xs)==4 and self.hybrid(xs,code-175000,64)
        return super().five(xs,code,used)

    def ordinary(self,xs,radix,code,used=None):
        if code>=EXTRA:return self.hybrid(xs,code-EXTRA,128)
        return super().ordinary(xs,radix,code,used)


class ProfileGrid:
    """Independent signed int64 arithmetic at both ends of every cardinality band."""
    def __init__(self,s,far,cgl,hs,rs,B=30000):
        assert 0<s<=D and 0<B<=D and 0<hs<=D and 0<rs<=D
        self.far,self.cgl,self.B=far,cgl,B
        t=D-s+(8 if far else 2)
        assert not far or t<B+10
        heights=range(t,B+10,hs) if far else [t]
        cells=[(a,b,l,min(l+rs,b)) for a in heights for b in [min(a+hs,B+10) if far else t] for l in range(0,b,rs)]
        self.a,self.h,self.l,self.r=np.asarray(cells,dtype=np.int64).T
        self.bonus=np.minimum(K+1,K*(self.a-t)//(2*self.r))

    @lru_cache(None)
    def values(self,m):
        # All scaled affine numerators are below K*(32*12*14*D+40*2*D).
        # This includes all twelve powers and every Jutila or Guth–Maynard order.
        assert 0<=m<=14*D
        h,r,l=self.h,self.r,np.maximum(1,self.l)
        if self.far:
            kap=np.minimum(np.maximum(0,h-26740),33265-self.B)
        else:
            kap=0
        best=np.zeros_like(r)
        for k in range(1,9 if self.far else 13):
            p=k*m
            cap=K//(2*k)
            def edge(a,b,d):
                return np.minimum(K*(a*l+b)//(d*k*l),K*(a*r+b)//(d*k*r))
            mv=np.minimum(cap,edge(1,p-h,2))
            hx=np.minimum(cap,edge(1,2*p-h,6))
            gm=np.minimum(np.minimum(edge(1,-kap,2),edge(5,2*p-5*kap,20)),edge(5,8*p-5*h,20))
            val=np.maximum.reduce([mv,hx,gm])
            if self.cgl:
                cg=np.minimum(np.minimum(cap,edge(2,2*p-h,8)),edge(5,8*p-5*h,20))
                val=np.maximum(val,np.where(3*p>2*h,cg,0))
            for j in range(1,9):
                ju=np.minimum(cap,np.minimum(edge(1,2*j*p-h,8*j),edge(1,j*(2*p-h),4*j)))
                val=np.maximum(val,ju)
            for j in (1,2,3):
                terms=[edge(0,3*p,10),edge(1,-kap,2),edge(2,2*p-h-kap,8),
                       edge(j+1,j*(2*p-h)-kap,6*j),edge(4*j+3,4*j*p-2*h-(4*j+1)*kap,24*j)]
                long=np.minimum.reduce(terms)
                val=np.maximum(val,np.where(6*p>5*h,long,np.minimum(long,edge(5,8*p-5*h,20))))
            best=np.maximum(best,np.where(self.l==0,np.where(2*p>h+2*r,cap,0),val))
        return best

    def check(self,lengths):
        if not 3<=len(lengths)<=7 or sum(x>0 for x in lengths)<3:return False
        n=len(lengths)
        laws=lv.covers(n) if n in (4,5) else [(1,tuple(1<<i for i in range(n)))]
        good=np.zeros_like(self.r,dtype=bool)
        for den,masks in laws:
            assert all(sum(bool(g&(1<<i)) for g in masks)==den for i in range(n))
            vs=[self.values(sum(x for i,x in enumerate(lengths) if g&(1<<i))) for g in masks]
            good|=(sum(vs)+den*self.bonus>den*K)
            if good.all():return True
        return False


def auditor(s,z,cgl,mesh,hs,rs,B=30000):
    assert 0<mesh<=D
    grids=[ProfileGrid(s,False,cgl,120,120),ProfileGrid(s,True,cgl,hs,rs,B)]
    keys=defaultdict(set)
    @lru_cache(None)
    def check(kind,row):
        far=kind[0]=='h'
        unit=(mesh if far else 60)*(4 if kind=='nm' else 1)
        cap=((B+10 if far else D-s+2)//(mesh if far else 60)+1)*(mesh if far else 60)
        # Products can use the true summed lower knot, even above the cap.
        # Capping the individual lengths makes the independent test conservative.
        lengths=tuple(min(cap,unit*x) for x in row)
        if grids[int(far)].check(lengths):
            keys[kind].add(row)
            return True
        return False
    arc=Arc(s,z,check)
    arc.mesh=mesh
    return arc,keys


def encode(tree):
    raw=json.dumps(tree,separators=(',',':')).encode()
    return base64.b64encode(zlib.compress(raw,9)).decode()


def decode(data):
    return json.loads(zlib.decompress(base64.b64decode(data,validate=True)))


def children(a,b,w):
    h=w//2
    return ((a,b,h),(a,b+h,h),(a+h,b,h),(a+h,b+h,h))


def classical_tail(a,b,w,c,ch,z,l,h):
    if min(h,(ch-l+1)//2)<=z:return 0
    n,d=(4,7) if 4*h<=c else (1,1)
    return sv.up(sv.UNIT*w*w*D*(h-l)*(l*h-z*z)*n,2*a*b*z*z*l*h*d)


def three_tail(a,b,w,c,ch,z,l,h):
    coarse=classical_tail(a,b,w,c,ch,z,l,h)
    if not coarse:return 0
    area=sv.UNIT*w*w*D
    v=min(h,(ch-l+1)//2)
    om=sv.omega.bounds(max(0,c-h-v),v,ch-l-z,z,1)[1]
    return min(coarse,sv.up(area*(h-l)*(h+l-2*z)*om,2*a*b*l*l*z*sv.omega.Q),
               sv.up(area*(h-l)*(v-z)*om,a*b*l*v*z*sv.omega.Q))


@contextmanager
def pricing(mode):
    """Use the same directed upper-bound family for each quadrature of a policy."""
    previous,integral,local=sv.tail_cost,sv.integral.__defaults__,sv.local_cost.__defaults__
    fn={'full':previous,'classical':classical_tail,'three':three_tail}[mode]
    try:
        sv.tail_cost=fn
        sv.integral.__defaults__=(fn,False)
        sv.local_cost.__defaults__=(fn,None)
        yield
    finally:
        sv.tail_cost,sv.integral.__defaults__,sv.local_cost.__defaults__=previous,integral,local


def change_tail(row,mode):
    class A: z=row['z'];average=True
    tree=decode(row['tree'])
    def run(t,a,b,w):
        if t[0]=='f':return sum(run(k,*pos) for k,pos in zip(t[1:],children(a,b,w),strict=True))
        return price(A,t[1] if t[0]=='x' else t,a,b,w)
    with pricing(mode):
        out=dict(row,tail=mode,loss=price(A,tree,A.z,A.z,sv.ROOT),base=run(tree,A.z,A.z,sv.ROOT))
    stem='refined' if row.get('refinement') else 'harvest' if row.get('harvest') else 'raw'
    path=SCRATCH/f'tail_{row["s"]}_{row["z"]}_{row["mesh"]}_{stem}_{mode}.json'
    path.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(path.name,out['loss'],flush=True)


def price(arc,node,a,b,w):
    if node[0]=='f':return sum(price(arc,k,*pos) for k,pos in zip(node[1:],children(a,b,w),strict=True))
    if node[0]=='x':
        base,bs=node[1:]
        val=price(arc,base,a,b,w)
        return max(0,val-sum(slabs.credit([(a,a+w),(b,b+w)]+item[:-1]) for item in bs))
    return sv.local_cost(arc,node,a,b,w,refine_above=THRESHOLD)


def fresh_leaf(engine,arc,a,b,w):
    direct=engine.find([(a,a+w),(b,b+w)],b+w)
    if direct:return ['d',direct],0
    options=[['p'],engine.recover(a,b,w)]
    expanded=engine.expand(a,b,w)
    if expanded is not None:options.append(expanded)
    return min(((v,sv.local_cost(arc,v,a,b,w,refine_above=THRESHOLD)) for v in options),key=lambda e:e[1])


def search_trial(s,z,cgl,side,inner,mesh,hs,rs,limit,boxmesh,cap,B=30000,penalty=45000):
    before=time.monotonic()
    lib=native()
    gamma=lib.init(s,z,int(cgl),mesh,hs,rs,B)
    def check(kind,row):
        if kind=='ns':return bool(lib.baseline(*(x*60 for x in row)))
        assert kind=='nm'
        return bool(lib.coupled(len(row),(I32*len(row))(*(x*240 for x in row))))
    arc=Arc(s,z,check)
    assert gamma==arc.gamma,(gamma,arc.gamma)
    arc.mesh=mesh
    engine=Search(arc,inner)
    def box(a,b,w):
        if sv.outside(a,b,w):return ['o'],0,1
        best=None
        if w<=1024:
            v,c=fresh_leaf(engine,arc,a,b,w)
            best=(v,c,1)
            if c==0 or w<=side:return best
        kids=[box(*pos) for pos in children(a,b,w)]
        cost=sum(c for _,c,_ in kids); count=sum(n for _,_,n in kids)
        if best and best[1]<=cost+(count-1)*penalty:return best
        return ['f',*(v for v,_,_ in kids)],cost,count
    tree,base,leaves=box(z,z,sv.ROOT)
    print('outer',s,z,cgl,base,leaves,round(time.monotonic()-before,1),flush=True)
    old=slabs.ordinary
    slabs.ordinary=lambda arc,xs:find_tag(xs,0,2)
    try:
        slabs.add_boxes(arc,tree,limit,boxmesh,4,THRESHOLD)
        slabs.retain_best(tree,z,cap)
    finally:
        slabs.ordinary=old
    total=price(arc,tree,z,z,sv.ROOT)
    row=dict(s=s,z=z,cgl=bool(cgl),side=side,inner=inner,mesh=mesh,hs=hs,rs=rs,
             limit=limit,boxmesh=boxmesh,cap=cap,B=B,penalty=penalty,gamma=[arc.gamma_start,arc.gamma],base=base,
             loss=total,leaves=leaves,tree=encode(tree))
    out=SCRATCH/('trial_'+'_'.join(map(str,(s,z,int(cgl),side,inner,mesh,hs,rs,limit,boxmesh,cap,B,penalty)))+'.json')
    out.write_text(json.dumps(row,separators=(',',':'))+'\n')
    print('priced',s,z,cgl,total,base-total,round(time.monotonic()-before,1),out.name,flush=True)


def retune(row,s,z,inner):
    """Recompute the cutoffs and all decisions on a neighboring tree's outer breakpoints."""
    lib=native()
    gamma=lib.init(s,z,int(row['cgl']),row['mesh'],row['hs'],row['rs'],row.get('B',30000))
    def check(kind,knots):
        if kind=='ns':return bool(lib.baseline(*(60*x for x in knots)))
        return bool(lib.coupled(len(knots),(I32*len(knots))(*(240*x for x in knots))))
    arc=Arc(s,z,check)
    assert arc.gamma==gamma
    arc.mesh=row['mesh']
    engine=Search(arc,inner)
    def select(old,a,b,w):
        if sv.outside(a,b,w):return ['o'],0,1
        if w<=1024:
            node,local=fresh_leaf(engine,arc,a,b,w)
            if local==0:return node,local,1
            lost=old[0] in ('d','o')
            adapt=w>row['side'] and (lost or (w>=64 and old[0]!='?'))
            if old[0]!='f' and not adapt:return node,local,1
        oldkids=old[1:] if old[0]=='f' else [old if old[0] in ('d','o') else ['?']]*4
        kids=[select(k,*pos) for k,pos in zip(oldkids,children(a,b,w),strict=True)]
        cost=sum(v for _,v,_ in kids)
        leaves=sum(n for _,_,n in kids)
        if w<=1024 and local<=cost+(leaves-1)*row.get('penalty',45000):return node,local,1
        return ['f',*(k for k,_,_ in kids)],cost,leaves
    tree,base,leaves=select(decode(row['tree']),z,z,sv.ROOT)
    old=slabs.ordinary
    slabs.ordinary=lambda arc,xs:find_tag(xs,0,2)
    try:
        slabs.add_boxes(arc,tree,row['limit'],row['boxmesh'],4,THRESHOLD)
        slabs.retain_best(tree,z,row['cap'])
    finally:slabs.ordinary=old
    fresh={k:row[k] for k in ('cgl','side','mesh','hs','rs','limit','boxmesh','cap')}
    fresh.update(s=s,z=z,inner=inner,B=row.get('B',30000),penalty=row.get('penalty',45000),
                 gamma=[arc.gamma_start,arc.gamma],base=base,leaves=leaves,tree=encode(tree),
                 loss=price(arc,tree,z,z,sv.ROOT),outer_source=[row['s'],row['z']])
    path=SCRATCH/f"retune_{s}_{z}_{fresh['mesh']}_{inner}_adaptive.json"
    path.write_text(json.dumps(fresh,separators=(',',':'))+'\n')
    print('retuned',path.name,fresh['loss'],base,leaves,flush=True)


def upgrade(row,step,penalty=0):
    """Refine paid five-group slabs to retain four-group terminal cofactors too."""
    s,z,mesh,hs,rs=(row[k] for k in ('s','z','mesh','hs','rs'))
    B=row.get('B',30000)
    lib=native();lib.init(s,z,int(row['cgl']),mesh,hs,rs,B)
    def check(kind,knots):
        if kind=='ns':return bool(lib.baseline(*(x*60 for x in knots)))
        return bool(lib.coupled(len(knots),(I32*len(knots))(*(x*240 for x in knots))))
    arc=Arc(s,z,check);arc.mesh=mesh
    tree=decode(row['tree'])
    stats=Counter()
    def visit(n,a,b,w):
        if n[0]=='f':
            for child,pos in zip(n[1:],children(a,b,w),strict=True):visit(child,*pos)
            return
        base=n[1] if n[0]=='x' else n
        if base[0]!='s':return
        old=base[1];ss=[];pos=b;outer=[(a,a+w),(b,b+w)];ch=D-a-b
        def split(l,h,tag):
            xs=outer+[(l,h)]
            if tag<=1 or tag>=sv.FIVE:
                direct=find_tag(xs,h,0)
                if direct:
                    stats['new_direct']+=1
                    ss.append([h,direct]);return
                if h-l>step:
                    m=(l+h)//2
                    split(l,m,tag);split(m,h,tag);return
                if tag==0 and 3*l<ch:
                    tag=find_tag(xs+[(l,(ch-l+1)//2)],0,1)
            ss.append([h,tag])
        for h,tag in old:split(pos,h,tag);pos=h
        if ss==old:return
        candidate=['s',ss]
        # Retain only supplemental boxes whose first interval remains unpaid.
        # Compare the two complete policies with directed arithmetic.
        if n[0]=='x':
            intervals=list(slabs.prefix_gaps(candidate,b,ch,z))
            bb=[box for box in n[2] if any(l<=box[0][0]<box[0][1]<=h for l,h in intervals)]
            if bb:candidate=['x',candidate,bb]
        prev=price(arc,n,a,b,w);new=price(arc,candidate,a,b,w)
        if new+penalty<prev:
            n[:]=candidate
            stats['better']+=1;stats['saved']+=prev-new
    visit(tree,z,z,sv.ROOT)
    frozen=price(arc,tree,z,z,sv.ROOT)
    def baseprice(n,a,b,w):
        if n[0]=='f':return sum(baseprice(k,*pos) for k,pos in zip(n[1:],children(a,b,w),strict=True))
        return price(arc,n[1] if n[0]=='x' else n,a,b,w)
    updated=dict(row,tree=encode(tree),base=baseprice(tree,z,z,sv.ROOT),loss=frozen,
                 gamma=[arc.gamma_start,arc.gamma],refinement=step)
    assert row['loss']-frozen==stats['saved']
    path=SCRATCH/('refine_'+str(s)+'_'+str(z)+'_'+str(row['side'])+'_'+str(mesh)+'_'+str(step)+'.json')
    path.write_text(json.dumps(updated,separators=(',',':'))+'\n')
    print('refined',path.name,frozen,dict(stats),flush=True)


def alternate_harvest(row,limit,inner,mesh):
    """Compare disjoint recovery and expansion policies before choosing an outer split."""
    s,z=row['s'],row['z']
    lib=native()
    lib.init(s,z,int(row['cgl']),row['mesh'],row['hs'],row['rs'],row.get('B',30000))
    def check(kind,knots):
        if kind=='ns':return bool(lib.baseline(*(60*x for x in knots)))
        return bool(lib.coupled(len(knots),(I32*len(knots))(*(240*x for x in knots))))
    arc=Arc(s,z,check)
    arc.mesh=row['mesh']
    arc.gamma=row['gamma'][1]
    engine=Search(arc,inner)
    tree=decode(row['tree'])
    candidates=[]
    def collect(n,a,b,w):
        if n[0]=='f':
            value=sum(collect(k,*q) for k,q in zip(n[1:],children(a,b,w),strict=True))
        else:value=price(arc,n,a,b,w)
        if 0<value and w<=512 and b+w<=a and 2*(a+w)<D and a+w+2*(b+w)<D:
            candidates.append((value,a,b,w,n))
        return value
    assert collect(tree,z,z,sv.ROOT)==row['loss']
    keep={(a,b,w) for _,a,b,w,n in sorted(candidates,key=lambda v:-v[0])[:limit]}
    def improve(n,a,b,w):
        if n[0]=='f':
            current=sum(improve(k,*q) for k,q in zip(n[1:],children(a,b,w),strict=True))
        else:current=price(arc,n,a,b,w)
        if (a,b,w) not in keep:return current
        for base in (['p'],engine.recover(a,b,w),engine.expand(a,b,w)):
            if base is None:continue
            raw=price(arc,base,a,b,w)
            if not raw:
                n[:]=base;return 0
            boxes=slabs.find_boxes(arc,base,a,b,w,mesh,4)
            winner=['x',base,boxes] if boxes else base
            val=price(arc,winner,a,b,w)
            if val<current:
                n[:]=winner;current=val
        return current
    fn=slabs.ordinary
    slabs.ordinary=lambda arc,xs:find_tag(xs,0,2)
    try:value=improve(tree,z,z,sv.ROOT)
    finally:slabs.ordinary=fn
    def count(n,a,b,w):
        if n[0]=='f':
            terms=[count(t,*q) for t,q in zip(n[1:],children(a,b,w),strict=True)]
            return tuple(map(sum,zip(*terms)))
        return 1,price(arc,n[1] if n[0]=='x' else n,a,b,w)
    leaves,base=count(tree,z,z,sv.ROOT)
    result=dict(row,leaves=leaves,base=base,loss=value,tree=encode(tree),harvest=[limit,inner,mesh])
    dest=SCRATCH/f'harvest_{s}_{z}_{row["mesh"]}_{limit}_{inner}_{mesh}.json'
    dest.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('alternate',dest.name,row['loss'],value,leaves,flush=True)


def compact(row,price_ceiling):
    """Prune an already positive tree using an exact budget for larger plain squares."""
    s,z=row['s'],row['z']
    class Money:
        average=True
    arc=Money();arc.z=z
    raw=decode(row['tree'])
    def weight(v,w):
        k=v[0]
        if k in ('d','o'):return 1
        if k=='p':return 2+max(1,(w//64)**2)
        if k=='s':return 3+3*len(v[1])
        if k=='e':return 4+3*len(v[1])+7*len(v[3])
        assert k=='x'
        return weight(v[1],w)+sum(7+3*len(it) for it in v[2])
    class Node:
        def __init__(self,node,a,b,w):
            self.children=[];self.options=[]
            if node[0]=='f':
                self.children=[Node(k,*q) for k,q in zip(node[1:],children(a,b,w),strict=True)]
                if w<=512 and D>a+b+2*w:
                    plain=['o'] if sv.outside(a,b,w) else ['p']
                    self.options.append((price(arc,plain,a,b,w),weight(plain,w),plain))
                return
            base=node[1] if node[0]=='x' else node
            normalized=[base]
            if base[0] in ('s','e'):
                stepsindex=1 if base[0]=='s' else 3
                orig=base[stepsindex]
                for span in (90,240,900,4000,60000):
                    steps=[];origin=b if base[0]=='s' else z
                    for stop,tag in orig:
                        if steps and tag==0 and steps[-1][1]==0 and stop-origin<=span:
                            steps[-1]=(stop,tag)
                        else:
                            origin=steps[-1][0] if steps else origin
                            steps.append((stop,tag))
                    v=base.copy();v[stepsindex]=steps
                    normalized.append(v)
            if not sv.outside(a,b,w) and D>a+b+2*w:normalized.append(['p'])
            for v in normalized:
                charge=price(arc,v,a,b,w)
                self.options.append((charge,weight(v,w),v))
                if node[0]!='x' or v[0]!=base[0]:continue
                orig=node[2]
                outer=[(a,a+w),(b,b+w)]
                bb=sorted(((slabs.credit(outer+item[:-1]),item) for item in orig),key=lambda x:-x[0])
                for count in sorted({1,3,8,20,len(bb)}):
                    useful=bb[:count]
                    candidate=['x',v,[item for _,item in useful]]
                    self.options.append((max(0,charge-sum(val for val,_ in useful)),weight(candidate,w),candidate))
        def top(self,penalty,material=False):
            ans=min(self.options,key=lambda opt:opt[0]+penalty*opt[1]) if self.options else None
            if self.children:
                sub=[k.top(penalty,material) for k in self.children]
                value=sum(k[0] for k in sub)
                size=1+sum(k[1] for k in sub)
                if ans is None or value+size*penalty<ans[0]+ans[1]*penalty:
                    return value,size,['f',*(k[2] for k in sub)] if material else None
            return ans
    root=Node(raw,z,z,sv.ROOT)
    low=0;high=1
    assert root.top(0)[0]<=price_ceiling
    def largest_charge(node):
        children_total=sum(largest_charge(child) for child in node.children)
        return max([children_total]+[amount for amount,_,_ in node.options])
    # Above this integer, one unit of plan size dominates every price difference.
    last=largest_charge(root)+1
    while high<last and root.top(high)[0]<=price_ceiling:high=min(last,2*high)
    if high==last and root.top(high)[0]<=price_ceiling:low=high
    while high-low>1:
        mid=(low+high)//2
        if root.top(mid)[0]<=price_ceiling:low=mid
        else:high=mid
    value,size,tree=root.top(low,True)
    def tally(n,a,b,w):
        if n[0]=='f':
            kids=[tally(k,*q) for k,q in zip(n[1:],children(a,b,w),strict=True)]
            return tuple(map(sum,zip(*kids)))
        return 1,price(arc,n[1] if n[0]=='x' else n,a,b,w)
    # The size penalty can remove all rare arities. Reuse the richest valid
    # boxes on surviving parents, including their original disjointness tests.
    by_pos={}
    def leaves_by_pos(v,a,b,w):
        if v[0]=='f':
            for child,pos in zip(v[1:],children(a,b,w),strict=True):leaves_by_pos(child,*pos)
        else:by_pos[(a,b,w)]=v
    leaves_by_pos(tree,z,z,sv.ROOT)
    options=defaultdict(list)
    def reserve(v,a,b,w):
        if v[0]=='f':
            for child,pos in zip(v[1:],children(a,b,w),strict=True):reserve(child,*pos)
            return
        new=by_pos.get((a,b,w))
        if v[0]!='x' or new is None:return
        newbase=new[1] if new[0]=='x' else new
        if newbase[0] not in ('p','e','s') or (newbase[0]=='e')!=(v[1][0]=='e'):return
        unpaid=list(slabs.prefix_gaps(newbase,b,D-a-b,z))
        outer=[(a,a+w),(b,b+w)]
        for item in v[2]:
            l,h=item[0]
            if any(x<=l<h<=y for x,y in unpaid):
                options[len(item)+2].append((slabs.credit(outer+item[:-1]),a,b,w,item))
    reserve(raw,z,z,sv.ROOT)
    for arity in range(4,8):
        for _,a,b,w,item in sorted(options[arity],key=lambda rec:-rec[0])[:500]:
            n=by_pos[(a,b,w)]
            if n[0]!='x':n[:]=['x',n.copy(),[]]
            if item not in n[2]:n[2].append(item)
    value=price(arc,tree,z,z,sv.ROOT)
    leaves,base=tally(tree,z,z,sv.ROOT)
    result=dict(row,leaves=leaves,base=base,loss=value,tree=encode(tree),compact_limit=price_ceiling)
    source=('refined' if row.get('refinement') else 'harvest' if row.get('harvest') else 'raw')
    path=SCRATCH/f'compact_{s}_{z}_{row["mesh"]}_{price_ceiling}_{source}_{row.get("tail","full")}.json'
    path.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('compact',path.name,value,leaves,size,low,flush=True)


def blend(left,right,ceiling,tail):
    """Choose an independently valid policy at each common square by exact charge per added slab."""
    parameters=('s','z','cgl','mesh','hs','rs','gamma')
    assert all(left[k]==right[k] for k in parameters)
    assert left.get('B',30000)==right.get('B',30000)
    class Geometry:
        z=left['z']
        average=True
    arc=Geometry()
    choices=[]
    def weight(node):
        if node[0]=='f':return 1+sum(map(weight,node[1:]))
        if node[0]=='x':return weight(node[1])+sum(3*len(bb)+7 for bb in node[2])
        if node[0]=='s':return 3+3*len(node[1])
        if node[0]=='e':return 4+3*len(node[1])+7*len(node[3])
        return 1
    def compare(u,v,a,b,w):
        if u==v:return u,price(arc,u,a,b,w)
        if u[0]==v[0]=='f':
            kids=[compare(l,r,*pos) for l,r,pos in zip(u[1:],v[1:],children(a,b,w),strict=True)]
            return ['f',*(node for node,_ in kids)],sum(cost for _,cost in kids)
        uc,vc=price(arc,u,a,b,w),price(arc,v,a,b,w)
        uw,vw=weight(u),weight(v)
        if (uw,uc)>(vw,vc):u,v,uc,vc,uw,vw=v,u,vc,uc,vw,uw
        box=u.copy()
        if vc<uc:
            choices.append((uc-vc,vw-uw,box,v))
        return box,uc
    def tally(node,a,b,w):
        if node[0]=='f':
            return tuple(map(sum,zip(*(tally(k,*pos) for k,pos in zip(node[1:],children(a,b,w),strict=True)))))
        base=node[1] if node[0]=='x' else node
        return 1,price(arc,base,a,b,w)
    with pricing(tail):
        tree,initial=compare(decode(left['tree']),decode(right['tree']),arc.z,arc.z,sv.ROOT)
        total=initial
        # Ordering affects policy size only. All acceptance and pricing use exact integers.
        for saving,cost,where,replacement in sorted(choices,key=lambda opt:opt[1]/opt[0]):
            if total<=ceiling:break
            where[:]=replacement
            total-=saving
        assert price(arc,tree,arc.z,arc.z,sv.ROOT)==total
        leaves,base=tally(tree,arc.z,arc.z,sv.ROOT)
    row=dict(left,tail=tail,tree=encode(tree),loss=total,base=base,leaves=leaves,
             blended=[digest(left['tree'].encode()),digest(right['tree'].encode()),ceiling])
    path=SCRATCH/f"blend_{left['s']}_{left['z']}_{left['mesh']}_{ceiling}_{tail}.json"
    path.write_text(json.dumps(row,separators=(',',':'))+'\n')
    print('blend',path.name,initial,total,leaves,flush=True)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()


def source_manifest():
    assert (PKG/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.36.0'
    assert json.loads((PKG/'lake-manifest.json').read_text())['packages']==[]
    paths=[AJ/f for f in ('buchstab.py','quadrature.py','sieve.py','slabs.py','arithmetic_search.py','large_values.py')]
    templates=ROOT/'lean'/'Sub5535TypeI2Centered1Plus1'/'Sub5535TypeI2Centered1Plus1'
    paths += [templates/f for f in ('Grid.lean','Minorant.lean','Physical.lean','PowerWindows.lean')]
    paths += list((PKG/PKG.name).rglob('*.lean'))
    paths += [PKG/f for f in ('Search.cpp','Witness.cpp','Export.py','lean-toolchain','lakefile.toml',
                              'lake-manifest.json','VerifyAxioms.lean',PKG.name+'.lean')]
    paths += [HERE/'sub550_centered_lab.py']
    return {str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sorted(paths)}


def verify_geometry(row):
    with pricing(row.get('tail','full')):
        return checked_geometry(row)


def checked_geometry(row):
    arc,keys=auditor(*(row[k] for k in ('s','z','cgl','mesh','hs','rs')),row.get('B',30000))
    assert arc.gamma_start==row['gamma'][0] and arc.gamma>=row['gamma'][1]
    arc.gamma=row['gamma'][1]
    tree=decode(row['tree'])
    value,stats,_=sv.replay(arc,tree,THRESHOLD)
    leaf_count=sum(stats[k] for k in ('o','x','s','d','p','e'))
    assert value==row['loss'] and value+stats['applied_credit']==row['base']
    assert leaf_count==row['leaves']==3*stats['f']+1
    box_count={str(n):sum(stats[k+'_boxes_'+str(n)] for k in ('e','s','p')) for n in range(4,8)}
    charge=Counter()
    gross_by_group=Counter()
    def add_charge(node,a,b,w):
        if node[0]=='f':
            for child,pos in zip(node[1:],children(a,b,w),strict=True):add_charge(child,*pos)
            return
        base=node[1] if node[0]=='x' else node
        if node[0]=='x':
            for item in node[2]:
                intervals=[(a,a+w),(b,b+w),*(tuple(pair) for pair in item[:-1])]
                gross_by_group[len(item)+2]+=slabs.credit(intervals)
        charge[base[0]]+=price(arc,node,a,b,w)
    add_charge(tree,row['z'],row['z'],sv.ROOT)
    assert sum(charge.values())==value and sum(gross_by_group.values())==stats['credit']
    info=dict(tree_sha256=digest(canonical(tree)),leaves=leaf_count,internal=stats['f'],
              boxes=box_count,credit=stats['applied_credit'],gross_credit=stats['credit'],
              credit_by_group={str(n):gross_by_group[n] for n in range(4,8)},
              profiles={k:len(v) for k,v in keys.items()},net_by_leaf=dict(sorted(charge.items())))
    ProfileGrid.values.cache_clear()
    return info


CLEAR=2794176000
ENTRY=re.compile(r'def (?:ns|nm|hs|hm)E[0-9]+ : Entry (near|far) := ⟨(\[[0-9,]+\]), (.*), rfl⟩')
TOKENS=re.compile(r'\.(heights|levels|vac)|\.cell ([12]) (0x[0-9a-f]+)')

def lean_lines(path):
    return [line.removeprefix('noncomputable ') for line in path.read_text().splitlines()]


def inverse_limbs(method,k,m,h,r,kar):
    p=k*m
    if method==0:return [(0,1)]
    if method==1:return [(r,2),(r+p-h,2)]
    if method==2:return [(r,2),(r+2*p-h,6)]
    if method==3:return [(r-kar,2),(5*r+2*p-5*kar,20),(5*r+8*p-5*h,20)]
    if method==4:return [(r,2),(2*r+2*p-h,8),(5*r+8*p-5*h,20)]
    if method<13:
        j=method-4
        return [(r,2),(r+2*j*p-h,8*j),(r+j*(2*p-h),4*j)]
    j=method-12
    return [(3*p,10),(r-kar,2),(2*r+2*p-h-kar,8),
            ((j+1)*r+j*(2*p-h)-kar,6*j),((4*j+3)*r+4*j*p-2*h-(4*j+1)*kar,24*j)]


def exact_catalogue(row,namespace):
    """Read each proof tree and check integer limbs, fractional multiplicities and coverage."""
    totals=Counter()
    directory=PKG/PKG.name/namespace
    parameters=lean_lines(directory/'Parameters.lean')
    bounds={'scale':D,'window':row['s'],'z':row['z'],'gammaStart':row['gamma'][0],
            'gammaEnd':row['gamma'][1],'recoveryThreshold':THRESHOLD}
    for name,number in bounds.items():
        assert f'def {name} : Nat := {number}' in parameters
    cgl=str(row['cgl']).lower()
    assert f"def near : Params := ⟨{D-row['s']+2},false,{cgl},120,120⟩" in parameters
    assert f"def far : Params := ⟨{D-row['s']+8},true,{cgl},{row['hs']},{row['rs']}⟩" in parameters
    assert f"theorem root_exact : grid.value={row['loss']} := rfl" in lean_lines(directory/'Certificate.lean')
    assert all(row['audit']['boxes'].values())
    for path in sorted((directory/'Rows').glob('*.lean')):
        for line in lean_lines(path):
            if not line.startswith('def '):continue
            match=ENTRY.fullmatch(line)
            assert match,path
            far=match[1]=='far'
            lengths=json.loads(match[2])
            assert len(lengths)<=7 and sum(x>0 for x in lengths)>=3
            t=D-row['s']+(8 if far else 2)
            top=30010 if far else t
            hs,rs=(row['hs'],row['rs']) if far else (120,120)
            assert (row.get('B',30000)==30000 and t>=26740)
            tokens=iter(TOKENS.findall(match[3]))
            def visit(a,b,l,r):
                op,den,word=next(tokens)
                ha,hb=min(t+a*hs,top),min(t+b*hs,top)
                lo,hi=l*rs,min(hb,r*rs)
                if op=='heights':
                    mid=(a+b)//2
                    assert a<mid<b
                    visit(a,mid,l,r);visit(mid,b,l,r);return
                if op=='levels':
                    mid=(l+r)//2
                    assert l<mid<r
                    visit(a,b,l,mid);visit(a,b,mid,r);return
                if op=='vac':
                    assert hi<lo
                    totals['outside']+=1;return
                den,w=int(den),int(word,16)
                assert den in (1,2) and 0<w<65536**8
                aux=[];votes=[0]*len(lengths)
                while w:
                    w,tag=divmod(w,65536)
                    g=tag//256;k=tag%256//16+1;method=tag%16
                    assert 0<g<(1<<len(lengths)) and 1<=k<=(8 if far else 12)
                    m=sum(value for i,value in enumerate(lengths) if g>>i&1)
                    assert method!=4 or (row['cgl'] and 3*k*m>2*hb)
                    for i in range(len(votes)):votes[i]+=g>>i&1
                    aux.append((method,k,m))
                    totals['method_'+str(method)]+=1
                assert all(v==den for v in votes)
                for h in (ha,hb):
                    kar=(3265 if hb>30005 else h-26740) if far else 0
                    for level in (lo,hi):
                        margin=den*((h-t)*(CLEAR//2)-level*CLEAR)
                        for method,k,m in aux:
                            limbs=inverse_limbs(method,k,m,h,level,kar)
                            if method>=13 and 6*k*m<=5*hb:limbs.append((5*level+8*k*m-5*h,20))
                            assert all(CLEAR%(d*k)==0 for _,d in limbs)
                            margin+=min(v*(CLEAR//(d*k)) for v,d in limbs)
                        assert margin>=0 if level==0 else margin>0
                totals['rectangles']+=1
            visit(0,(top-t+hs-1)//hs,0,(top+rs-1)//rs)
            assert next(tokens,None) is None
            totals['profiles']+=1
    assert totals['profiles']>0 and totals['rectangles']>=totals['profiles']
    return dict(sorted(totals.items()))


BLOCK=re.compile(r'def t([0-9]+) : Checked ([0-9]+) ([0-9]+) ([0-9]+) := ⟨(.*),([0-9]+),rfl⟩')
JOIN=re.compile(r'def t([0-9]+) : Checked ([0-9]+) ([0-9]+) ([0-9]+) := join \(by decide\) (.*)')


def lean_policy(node):
    """Physical policy only. Quadrature choices are checked by their prices and the kernel."""
    kind=node[0]
    if kind=='f':return '(.fork '+' '.join(map(lean_policy,node[1:]))+')'
    if kind=='o':return '.outside'
    if kind=='p':return '.plain'
    if kind=='d':return f'(.direct {node[1]})'
    data=node
    boxes='[]'
    if kind=='x':
        data,supplement=node[1:]
        encoded=[]
        for box in supplement:
            bounds=','.join(f'⟨{lo},{hi}⟩' for lo,hi in box[:-1])
            encoded.append(f'⟨[{bounds}],{box[-1]}⟩')
        boxes='['+','.join(encoded)+']'
    def steps(pairs):return '['+','.join(f'({stop},{tag})' for stop,tag in pairs)+']'
    if data[0]=='p':return f'(.boost none {boxes})'
    if data[0]=='s':
        ss=steps(data[1])
        return f'(.boost (some {ss}) {boxes})' if kind=='x' else f'(.recover {ss})'
    assert data[0]=='e'
    return f'(.expand {data[2]} {steps(data[1])} {steps(data[3])} {boxes})'


def tile_plans(row,namespace):
    """Match all sharded Lean declarations to the independently decoded quadtree and root."""
    directory=PKG/PKG.name/namespace
    assert 'def grid : Checked z z rootWidth := t1' in lean_lines(directory/'Certificate.lean')
    tree=decode(row['tree'])
    class Geometry:
        z=row['z']
        average=True
    arc=Geometry()
    def locate(path):
        digits=[]
        while path>1:
            path,digit=divmod(path,4)
            digits.append(digit)
        assert path==1
        node=tree;a=b=arc.z;w=sv.ROOT
        for digit in reversed(digits):
            assert node[0]=='f'
            node=node[1+digit]
            a,b,w=children(a,b,w)[digit]
        return node,a,b,w
    blocks={};joins={}
    tiles=sorted((directory/'Tiles').glob('*.lean'))
    branches=sorted((directory/'Joins').glob('*.lean'))
    with pricing(row.get('tail','full')):
        for file in tiles:
            for line in lean_lines(file):
                if not line.startswith('def '):continue
                m=BLOCK.fullmatch(line)
                assert m,file
                key,a,b,w=map(int,m.groups()[:4])
                node,x,y,width=locate(key)
                assert key not in blocks and (a,b,w)==(x,y,width)
                assert all(int(mask)<16 for mask in re.findall(r' (?:true|false) ([0-9]+)\)',m[5]))
                lists=re.findall(r' (true|false) (\[[0-9,]+\])\)',m[5])
                assert all(len(json.loads(choices))==(4 if fine=='true' else 1) for fine,choices in lists)
                term=re.sub(r' (?:true|false)(?: [0-9]+| \[[0-9,]+\])?\)',')',m[5])
                assert term==lean_policy(node),(file,key)
                blocks[key]=price(arc,node,a,b,w)
                assert blocks[key]==int(m[6]),(file,key)
    for file in branches:
        for line in lean_lines(file):
            if not line.startswith('def '):continue
            m=JOIN.fullmatch(line)
            assert m,file
            key,a,b,w=map(int,m.groups()[:4])
            node,x,y,width=locate(key)
            assert key not in joins and key not in blocks and node[0]=='f' and (a,b,w)==(x,y,width)
            assert m[5]==' '.join(f't{4*key+j}' for j in range(4))
            joins[key]=True
    block_count=len(blocks);join_count=len(joins)
    def total(key):
        if key in blocks:return blocks.pop(key)
        assert joins.pop(key)
        return sum(total(4*key+j) for j in range(4))
    assert total(1)==row['loss'] and not blocks and not joins
    return dict(tile_modules=len(tiles),checked_blocks=block_count,join_modules=len(branches),joins=join_count)


def build_audit(item):
    label,path=item
    row=json.loads(Path(path).read_text())
    row['label']=label
    row['audit']=verify_geometry(row)
    if label in ('Preprint','Published','Diagnostic'):
        if label=='Diagnostic':assert row['s']==33000 and row['loss']>sv.UNIT and row['cgl']
        else:assert row['loss']<sv.UNIT and row['cgl']==(label=='Preprint')
        row['catalogue']=exact_catalogue(row,label)
        row['replay']=tile_plans(row,label)
    return row


def package_results(rows):
    bundle=dict(format='AO2.1',scale=D,unit=sv.UNIT,threshold=THRESHOLD,policies=[])
    with ProcessPoolExecutor(max_workers=2) as pool:
        for row in pool.map(build_audit,rows):
            bundle['policies'].append(row)
            print(row['label'],row['s'],row['loss'],row['audit'],flush=True)
    write_bundle(bundle)


def write_bundle(bundle):
    envelope=dict(bundle)
    envelope.pop('payload_sha256',None)
    envelope['sources']=source_manifest()
    envelope['payload_sha256']=digest(canonical(envelope))
    SCRATCH.mkdir(exist_ok=True)
    staged=SCRATCH/f'results-{os.getpid()}.tmp'
    try:
        staged.write_bytes(canonical(envelope)+b'\n')
        staged.replace(HERE/'results.json')
    finally:
        staged.unlink(missing_ok=True)


def check_audit(row):
    name=row['label']
    info=verify_geometry(row)
    assert info==row['audit']
    if name in ('Preprint','Published','Diagnostic'):
        if name=='Diagnostic':assert row['s']==33000 and row['loss']>sv.UNIT and row['cgl']
        else:assert row['loss']<sv.UNIT and row['cgl']==(name=='Preprint')
        assert exact_catalogue(row,name)==row['catalogue']
        assert tile_plans(row,name)==row['replay']
    return f"{name}: s={row['s']}/60000, loss={row['loss']}, leaves={info['leaves']}, boxes={info['boxes']}"


def verify():
    raw=(HERE/'results.json').read_bytes()
    bundle=json.loads(raw)
    assert raw==canonical(bundle)+b'\n'
    recorded=bundle.pop('payload_sha256')
    assert digest(canonical(bundle))==recorded
    assert (bundle['format'],bundle['scale'],bundle['unit'],bundle['threshold'])==('AO2.1',D,sv.UNIT,THRESHOLD)
    assert source_manifest()==bundle['sources']
    seen=set();landmarks=set();primary={}
    successful={False:[],True:[]}
    for row in bundle['policies']:
        name=row['label']
        assert name not in seen
        seen.add(name)
        if row['cgl']:landmarks.add(row['s'])
        if row['loss']<sv.UNIT:successful[row['cgl']].append(row['s'])
        if name in ('Published','Preprint'):primary[name]=row['s']
    assert primary['Published']==min(successful[False])<33150
    assert primary['Preprint']==min(successful[True])<=33030
    assert {33030,33059,33090}<=set(successful[True])
    with ProcessPoolExecutor(max_workers=4) as pool:
        for result in pool.map(check_audit,bundle['policies']):print(result,flush=True)
    assert {'Preprint','Published','Diagnostic'}<=seen and {33000,33030,33059,33090}<=landmarks
    print('All directed charges, disjoint boxes and profile inequalities verified. SHA-256',digest(raw),flush=True)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with Python assertions enabled.')
    ap=argparse.ArgumentParser(description=__doc__)
    jobs=ap.add_mutually_exclusive_group(required=True)
    jobs.add_argument('--trial',nargs='+',type=int)
    jobs.add_argument('--retune',nargs=4,metavar=('SOURCE','NUMERATOR','CUTOFF','INNER'))
    jobs.add_argument('--refine',nargs=2,metavar=('POLICY','STEP'))
    jobs.add_argument('--bundle',nargs='+',metavar='LABEL=POLICY')
    jobs.add_argument('--harvest',nargs=4,metavar=('POLICY','LIMIT','INNER','MESH'))
    jobs.add_argument('--compact',nargs=2,metavar=('POLICY','CEILING'))
    jobs.add_argument('--blend',nargs=4,metavar=('FIRST','SECOND','CEILING','TAIL'))
    jobs.add_argument('--tail',nargs=2,metavar=('POLICY','MODE'))
    jobs.add_argument('--verify',action='store_true')
    args=ap.parse_args()
    if args.trial:search_trial(*args.trial)
    elif args.retune:retune(json.loads(Path(args.retune[0]).read_text()),*map(int,args.retune[1:]))
    elif args.refine:upgrade(json.loads(Path(args.refine[0]).read_text()),int(args.refine[1]))
    elif args.harvest:alternate_harvest(json.loads(Path(args.harvest[0]).read_text()),*map(int,args.harvest[1:]))
    elif args.tail:change_tail(json.loads(Path(args.tail[0]).read_text()),args.tail[1])
    elif args.blend:
        a,b,ceiling,tail=args.blend
        blend(json.loads(Path(a).read_text()),json.loads(Path(b).read_text()),int(ceiling),tail)
    elif args.compact:
        row=json.loads(Path(args.compact[0]).read_text())
        with pricing(row.get('tail','full')):compact(row,int(args.compact[1]))
    elif args.bundle:package_results(x.split('=',1) for x in args.bundle)
    else:verify()
