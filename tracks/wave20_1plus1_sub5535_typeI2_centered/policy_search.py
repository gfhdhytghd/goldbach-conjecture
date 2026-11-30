"""Exact search for the AN3 signed sieve. The earlier arithmetic engine is read-only."""
import sys
from pathlib import Path
from functools import lru_cache
import numpy as np

BASE = Path(__file__).resolve().parent.parent / 'wave16_1plus1_unconditional_sub55_centered'
sys.dont_write_bytecode = True
sys.path.insert(0, str(BASE))
import large_values as lv
import sieve
import arithmetic_search
import strip_recovery

D = 60000
HY = 10000
HW = 175000
original_ratio = lv.lower_ratio

def fixed_ratio(k, length, tau, lo, hi, use_gm=True):
    original = original_ratio(k, length, tau, lo, hi, use_gm)
    if not lo or not use_gm:
        return original
    p = k*length
    def edge(a, b, divisor):
        r = hi if b >= 0 else lo
        return lv.RATIO*(a*r+b)//(divisor*r)
    return max(original, min(lv.RATIO//(2*k), edge(2, 2*p-tau, 8*k), edge(5, 8*p-5*tau, 20*k)))

lv.lower_ratio = fixed_ratio
class Hybrid:
    mesh=75
    def __init__(self,s,mesh=75,step=50):
        self.time=D-s+8
        self.mesh=mesh
        h=np.arange(self.time,30010,step,dtype=np.int64)[:,None]
        H=np.minimum(h+step,30010)
        R=np.arange(0,30100,step,dtype=np.int64)[None,:]
        A=np.minimum(R+step,H)
        ok=R<H
        self.hh=np.broadcast_to(H,ok.shape)[ok];self.ll=np.broadcast_to(R,ok.shape)[ok]
        self.rr=np.broadcast_to(A,ok.shape)[ok]
        self.extra=np.minimum(lv.RATIO+1,((h-self.time)*lv.RATIO//(2*np.maximum(A,1)))[ok])
        self.mask=self.pack(np.full_like(self.ll,1<<19))
        self.pad=self.pack((1<<19)-lv.RATIO-1+self.extra)
        self.limit=D//self.mesh+1
        self.table=self.build()
    def pack(self,v):
        # Little-endian 32-bit lanes leave headroom for five sums.
        return int.from_bytes(v.astype('<u4').tobytes(),'little')
    @lru_cache(None)
    def vector(self,idx):
        m=idx*self.mesh;hh=self.hh;lo=self.ll;hi=self.rr
        ans=np.zeros_like(lo)
        for k in range(1,9):
            p=k*m
            def edge(A,b,d):
                r=np.where(b>=0,hi,np.maximum(lo,1))
                return lv.RATIO*(A*r+b)//(d*r)
            cap=lv.RATIO//(2*k)
            mv=edge(1,-np.maximum(0,hh-p),2*k)
            hx=np.minimum(cap,edge(1,2*p-hh,6*k))
            cg=np.minimum(np.minimum(cap,edge(2,2*p-hh,8*k)),edge(5,8*p-5*hh,20*k))
            val=np.maximum(mv,hx)
            val=np.where(3*p>2*hh,np.maximum(val,cg),val)
            ans=np.maximum(ans,np.where(lo==0,np.where(2*p>hh+2*hi,cap,0),val))
        return self.pack(ans)
    def passes(self,idx):
        return ((self.pad+sum(self.vector(i) for i in idx))&self.mask)==self.mask
    def build(self):
        L=self.limit
        table=np.full((L,L),L,dtype=np.int32); keys=[]
        # Componentwise monotonicity. Price only boxes with explicit witnesses.
        for i in range(1,L//3+1):
            for j in range(i,(L-i)//2+1):
                k=(L-1)-i-j
                if k<j or not self.passes((i,j,k)):continue
                # A few further lower knots cover mesh rounding and outer widths.
                for delta in (16,8,4,2,1):
                    if k-delta>=j and self.passes((i,j,k-delta)):k-=delta
                table[i,j]=k
                keys.append((i,j,k))
        self.keys=keys
        return np.minimum.accumulate(np.minimum.accumulate(table,axis=0),axis=1).tolist()
    def triple(self,xs):
        lo,hi=arithmetic_search.combine(xs)
        full=len(lo)-1
        for i,j in arithmetic_search.partitions(full):
            k=full-i-j
            if i<j or j<k:continue
            x,y,z=sorted((max(0,lo[m])//self.mesh for m in (i,j,k)))
            if self.table[x][y]<=z:
                return (i,j)
        return None
    @lru_cache(40000)
    def exactmulti(self,knots):
        return self.passes(knots)

Original=arithmetic_search.Search
class Search(Original):
    def find(self,xs,top,wide=False):
        # On positive/negative ordinary terms every displayed factor is prime;
        # the remaining rough coefficient is separated as in the parent policy.
        normal=super().find(xs,top,wide)
        if normal:return normal
        base=HW if wide else HY
        h=self.arc.hy
        hit=h.triple(xs)
        if hit:
            i,j=hit
            return base+64*i+j
        if len(xs)>=3:
            lo=[l//h.mesh for l,r in xs]+[max(0,D-sum(r for _,r in xs))//h.mesh]
            if h.exactmulti(tuple(sorted(lo))):return base
        return 0

class Arcs(sieve.Arcs):
    def test(self,xs,code,base):
        lo,hi=arithmetic_search.combine(xs)
        if code==base:
            return self.hy.exactmulti(tuple(sorted(l//self.hy.mesh for l in
                            [u for u,v in xs]+[max(0,D-sum(v for u,v in xs))])))
        i,j=divmod(code-base,64)
        k=len(lo)-1-i-j
        if not(0<i<len(lo) and 0<j<len(lo) and 0<k and not i&j):return False
        x,y,z=sorted(max(0,lo[g])//self.hy.mesh for g in (i,j,k))
        return self.hy.table[x][y]<=z
    def witness(self,xs,top,code,used=None):
        if HY<=code<16384:return self.test(xs,code,HY)
        return super().witness(xs,top,code,used)
    def five(self,xs,code,used=None):
        if code>=HW:return self.test(xs,code,HW)
        return super().five(xs,code,used)

def generate(numerator, cutoff, outer_side=64, inner_step=55, mesh=75, band=50):
    arc = Arcs(numerator,cutoff)
    arc.use_continuous = arc.average = True
    arc.hy = Hybrid(numerator,mesh,band)
    original = arithmetic_search.Search
    arithmetic_search.Search = Search
    try:
        tree, _, _ = arithmetic_search.search_tree(arc,outer_side,inner_step,30000)
        strip_recovery.improve(arc,tree,inner_step,2500000)
        return tree
    finally:
        arithmetic_search.Search = original
