"""Independent, uncompressed endpoint arithmetic for every accepted large-value profile.

One band is one entry of an int64 vector. All affine forms are tested at BOTH
endpoints. The search uses a sign-selected endpoint and binary packed-lane
addition. Neither mechanism is used here.
"""
from functools import lru_cache
import numpy as np

D = 60000
K = 120000

class Bands:
    def __init__(self,t,hybrid,step):
        self.hybrid=hybrid
        hs=range(t,30010,step) if hybrid else [t]
        cells=[(h,min(30010,h+step) if hybrid else h,r,
                min((min(30010,h+step) if hybrid else h),r+step))
               for h in hs for r in range(0,(min(30010,h+step) if hybrid else h),step)]
        self.low,self.high,self.start,self.stop=np.array(cells,dtype=np.int64).T
        self.bonus=np.minimum(K+1,K*(self.low-t)//(2*self.stop))
        self.min_surplus=K

    @lru_cache(None)
    def values(self,m):
        h=self.high
        ends=(np.maximum(1,self.start),self.stop)
        best=np.zeros_like(h)
        for k in range(1,9 if self.hybrid else 13):
            p=k*m
            long=K//(2*k)
            def edge(a,b,c):
                return np.minimum(*(K*(a*r+b)//(c*k*r) for r in ends))
            mv=np.minimum(long,edge(1,p-h,2))
            hx=np.minimum(long,edge(1,2*p-h,6))
            cv=np.minimum(np.minimum(long,edge(2,2*p-h,8)),edge(5,8*p-5*h,20))
            if self.hybrid:
                cv=np.where(3*p>2*h,cv,0)
                bound=np.maximum(np.maximum(mv,hx),cv)
            else:
                gm=np.minimum(np.minimum(long,edge(5,2*p,20)),edge(5,8*p-5*h,20))
                bound=np.maximum.reduce([mv,hx,cv,gm])
            small=np.where(2*p>h+2*self.stop,long,0)
            best=np.maximum(best,np.where(self.start==0,small,bound))
        return best

    def simple(self,rows,mesh,cap=None):
        for row in rows:
            total=sum(self.values(min(k*mesh,cap) if cap else k*mesh) for k in row)+self.bonus
            surplus=int(total.min())-K
            if surplus<=0:
                raise ValueError(f'unpaid level cell for {row}, deficit {surplus}')
            self.min_surplus=min(self.min_surplus,surplus)

    def fractional(self,rows,cap):
        # Independent enumeration of the incidence-balanced duals of AJ3.
        from itertools import combinations
        for row in rows:
            n=len(row); singles=[1<<i for i in range(n)]
            laws=[(1,singles)]
            for size in range(2,n-1):
                for group in combinations(singles,size):
                    laws.append((1,[sum(group),*(x for x in singles if x not in group)]))
            if n==5:
                for x in singles:
                    rest=[y for y in singles if y!=x]
                    for y in rest[1:]:
                        laws.append((1,[x,rest[0]+y,sum(rest)-rest[0]-y]))
            for a,b,c in combinations(singles,3):
                rest=[x for x in singles if x not in (a,b,c)]
                laws.append((2,[a+b,a+c,b+c,*rest,*rest]))
            good=np.zeros_like(self.start,dtype=bool)
            for den,groups in laws:
                assert all(sum(bool(g&bit) for g in groups)==den for bit in singles)
                parts=[min(cap,240*sum(k for i,k in enumerate(row) if (mask>>i)&1)) for mask in groups]
                good |= sum(self.values(p) for p in parts)>den*K
                if good.all():break
            if not good.all():raise ValueError(f'invalid fractional cover {row}')

def audit(payload):
    s=payload['numerator'];keys=payload['catalogues']
    assert set(keys)=={'scalar','oldMulti','hybridThree','hybridMulti'}
    narrow=Bands(D-s+2,False,120)
    cap=((D-s+2)//60+1)*60
    narrow.simple(keys['scalar'],60,cap)
    narrow.fractional(keys['oldMulti'],cap)
    hybrid=Bands(D-s+8,True,payload['h_band'])
    hybrid.simple(keys['hybridThree'],payload['mesh'])
    hybrid.simple(keys['hybridMulti'],payload['mesh'])
    return len(hybrid.start),narrow.min_surplus,hybrid.min_surplus
