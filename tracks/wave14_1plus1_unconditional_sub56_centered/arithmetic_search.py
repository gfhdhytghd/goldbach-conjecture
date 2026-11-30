"""Deterministic standard-library search for signed sifts on closed boxes."""
from functools import lru_cache
from collections import Counter
import sieve as sv
from sieve import D, ROOT, FREE, STEER, FIVE, EXACT_NEG, UNIT, up


def search_tail(a,b,w,c,ch,z,lo,hi):
    # Search may prefer a more expensive quadrature. The certificate uses the
    # independent antiderivative and rectangle bounds in sieve.tail_cost.
    area=UNIT*w*w*D
    n,d=(4,7) if c>=4*hi else (1,1)
    coarse=up(area*(hi-lo)*(lo*hi-z*z)*n,2*a*b*z*z*lo*hi*d)
    total=0
    for r,t in sv.pieces(lo,hi,4):
        for v,u in sv.pieces(z,min(t,(ch-r+1)//2),4):
            om=sv.omega.bounds(max(0,c-t-u),u,ch-r-v,v,1)[1]
            total+=up(area*(t-r)*(u-v)*om,a*b*r*v*u*sv.omega.Q)
    return min(coarse,total)


def combine(xs):
    low=[0]
    high=[0]
    for a,b in xs:
        low += [v+a for v in low]
        high += [v+b for v in high]
    return low+[D-v for v in reversed(high)],high+[D-v for v in reversed(low)]


class Search:
    def __init__(self,arc,inner):
        self.arc=arc
        self.inner=inner

    def find(self,xs,top,wide=False):
        a=self.arc
        low,high=combine(xs)
        full=len(low)-1
        half=full//2
        f=next((j for j in range(1,half+1) if a.t<low[j] and high[j]<a.s),0)
        def valid(i,j):
            return a.narrow((low[i],high[i]),(low[j],high[j]),high[full-i-j])
        if f:
            for i,j in partitions(full):
                if valid(i,j):
                    return FIVE+f+32*i+1024*j if wide else f+16*i+256*j
            if not wide and len(xs)==3 and a.level4(xs) is not None:return f+288
        if wide:return 0
        if f:
            free=(0 if high[half]<a.s else next((j for j in range(1,half)
                   if a.fourth(high[j],high[half-j])),-1))
            if free>=0:
                for mask in range(1,half+1):
                    fl,fh=low[mask],high[mask]
                    if a.t<fl and fh<a.s and all(a.narrow((fl,fh),(D-fh-up((j+1)*top,4),D-fl-j*top//4),
                                                         up((j+1)*top,4)) for j in range(4)):
                        return FREE+16*free+mask
        if top<2*a.s-D and (high[half]<a.s or f):
            for i,(_,r) in enumerate(xs):
                if r<a.gamma and 2*high[half-(1<<i)]+r<2*a.s and a.fourth(a.t,r):
                    return STEER+16*i+(0 if high[half]<a.s else f)
        return 0

    def slabs(self,lo,hi,test,split=True):
        if hi<=lo:return []
        code=test(lo,hi)
        if code or hi-lo<=self.inner or not split:return [[hi,code]]
        middle=(lo+hi)//2
        return self.slabs(lo,middle,test)+self.slabs(middle,hi,test)

    def expand(self,a,b,w):
        xs=[(a,a+w),(b,b+w)]
        arc=self.arc
        z=arc.z
        if not (2*(a+b+2*w)<D or a+w+3*(b+w)<D):return None
        initial=0 if 2*(a+b+2*w)<D else self.find(xs,z)
        if initial==0 and 2*(a+b+2*w)>=D:return None
        def neg(lo,hi):
            if 2*(a+b+2*w+hi)<D:return -1
            return self.find(xs+[(lo,hi)],z)
        negs=self.slabs(z,b+w,neg)
        if any(code==0 for _,code in negs):return None
        for slab in negs:
            if slab[1]==-1:slab[1]=0
        stop=max(z,min(b+w,D-a-b-2*z))
        def positive(lo,hi):
            test=self.find(xs+[(lo,hi)],hi)
            if test:return EXACT_NEG+test
            return self.find(xs+[(lo,hi),(z,hi)],0,True)
        tail=self.slabs(z,stop,positive)
        return ['e',negs,initial,tail]

    def recover(self,a,b,w):
        xs=[(a,a+w),(b,b+w)]
        ch=D-a-b
        def test(lo,hi):
            tri=xs+[(lo,hi)]
            tag=self.find(tri,hi)
            if tag:return tag
            if 3*lo<ch:
                return self.find(tri+[(lo,(ch-lo+1)//2)],0,True)
            return 0
        slabs=self.slabs(b,max(b,(ch+1)//2),test)
        merged=[]
        for hi,t in slabs:
            if merged and merged[-1][1]==t==0 and hi-merged[-1][0]<=self.inner:merged[-1][0]=hi
            else:merged.append([hi,t])
        return ['s',merged]

    def choose(self,a,b,w,inherited=None):
        arc=self.arc
        if sv.outside(a,b,w):return ['o'],0
        xs=[(a,a+w),(b,b+w)]
        direct=self.find(xs,b+w)
        if direct:return ['d',direct],0
        options=[['p']]
        if inherited is not None and inherited[0] in ('s','e'):
            options.append(inherited)
        new=self.expand(a,b,w)
        if new is not None:options.append(new)
        charge,node=min((sv.local_cost(arc,v,a,b,w,search_tail),v) for v in options)
        if charge:
            split=self.recover(a,b,w)
            other=sv.local_cost(arc,split,a,b,w,search_tail)
            if other<charge:return split,other
        return node,charge


@lru_cache(None)
def partitions(full):
    return [(i,j) for i in range(1,full) for j in range(1,i) if i&j==0 and i+j<full]


def inspect_shape(search,tree):
    def walk(node,a,b,w):
        if node[0]!='f':return search.choose(a,b,w,node)
        h=w//2
        out=[walk(t,a+i,b+j,h) for t,(i,j) in zip(node[1:],((0,0),(0,h),(h,0),(h,h)))]
        return ['f',*(v for v,c in out)],sum(c for v,c in out)
    return walk(tree,search.arc.z,search.arc.z,ROOT)


def search_tree(arc,side,inner,penalty):
    search=Search(arc,inner)
    def box(a,b,w):
        if sv.outside(a,b,w):return ['o'],0,1
        pick=None
        if w<=512:
            node,cost=search.choose(a,b,w)
            pick=node,cost,1
            if not cost or w<=side:return pick
        h=w//2
        sub=[box(a+i,b+j,h) for i,j in ((0,0),(0,h),(h,0),(h,h))]
        total=sum(v for _,v,_ in sub)
        count=sum(n for _,_,n in sub)
        if pick is not None and pick[1]+penalty<=total+count*penalty:return pick
        return ['f',*(v for v,_,_ in sub)],total,count
    return box(arc.z,arc.z,ROOT)
