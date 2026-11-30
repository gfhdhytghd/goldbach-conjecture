"""Disjoint five- and six-prime credits on previously omitted residuals."""
from itertools import product
from arithmetic_search import combine, partitions
from sieve import D, ROOT, UNIT


def omitted(steps,b,r,t):
    if steps is None:return True
    pos=b
    for end,code in steps:
        if pos<=r<t<=end:return code in (0,1)
        pos=end
    return False


def verify(arc,a,b,w,steps,extras,used):
    assert extras and b+w<=a and 2*(a+w)<D and a+w+2*(b+w)<D
    total=0
    prev=[]
    for item in extras:
        xs=[(a,a+w),(b,b+w)]+[tuple(p) for p in item[:-1]]
        inner=xs[2:]
        assert len(inner) in (2,3) and all(l<h for l,h in inner)
        assert b+w<=inner[0][0] and all(h<=j for (_,h),(j,_) in zip(inner,inner[1:]))
        assert sum(h for l,h in xs)+inner[-1][1]<D
        assert omitted(steps,b,*inner[0])
        assert arc.ordinary(xs,64,item[-1],used)
        assert all(len(old)!=len(inner) or any(h<=v or u<=l for (l,h),(v,u) in zip(inner,old)) for old in prev)
        prev.append(inner)
        num=UNIT*D
        den=D-sum(l for l,h in xs)
        for l,h in xs:
            num*=h-l
            den*=h
        total+=num//den
    return total


def add_boxes(arc,tree,limit=48):
    candidates=[]
    def scan(node,a,b,w):
        if node[0]=='f':
            h=w//2
            for t,(i,j) in zip(node[1:],((0,0),(0,h),(h,0),(h,h))):
                scan(t,a+i,b+j,h)
        elif node[0] in ('s','p') and b+w<=a and 2*(a+w)<D and a+w+2*(b+w)<D:
            steps=node[1] if node[0]=='s' else None
            pos=b
            best=0
            intervals=[]
            for end,code in steps if steps is not None else [(D,0)]:
                lo=max(b+w,pos); hi=min(end,(D-a-b-2*w)//3)
                if code<=1 and lo+30<hi:
                    intervals.append((lo,hi))
                    best=max(best,w*w*(hi-lo))
                pos=end
            if intervals:candidates.append((-best,a,b,w,node,steps,intervals))
    scan(tree,arc.z,arc.z,ROOT)
    chosen=sorted(candidates,key=lambda x:x[:4])[:limit]
    def six_size(entry):
        _,a,b,w,_,_,intervals=entry
        upper=(D-a-b-2*w-1)//4
        return max((max(0,min(hi,upper)-lo)*w*w for lo,hi in intervals),default=0)
    selected={tuple(v[1:4]):v for v in chosen}
    for v in sorted(candidates,key=lambda x:(-six_size(x),x[1:4]))[:limit]:
        if six_size(v)>0:selected[tuple(v[1:4])]=v
    for _,a,b,w,node,steps,intervals in selected.values():
        extras=[]
        c=D-a-b-2*w
        for depth in (2,3):
            count=0
            for lo,hi in intervals:
                for r,t in subdiv(lo,min(hi,(c-1)//(depth+1)),4):
                    for v,u in subdiv(t,(c-t-1)//depth,4):
                        tails=[[(l,h)] for l,h in subdiv(u,(c-t-u-1)//2,3)] if depth==3 else [[]]
                        for tail in tails:
                            inner=[(r,t),(v,u)]+tail
                            xs=[(a,a+w),(b,b+w)]+inner
                            low,high=combine(xs)
                            full=len(low)-1
                            f=next((i for i in range(1,full//2+1) if arc.t<low[i] and high[i]<arc.s),0)
                            if not f:continue
                            pair=next(((m,n) for m,n in partitions(full)
                                  if arc.narrow((low[m],high[m]),(low[n],high[n]),high[full-m-n])),None)
                            if pair:
                                extras.append([*[list(p) for p in inner],f+64*pair[0]+4096*pair[1]])
                                count+=1
                            if count>=8:break
                        if count>=8:break
                    if count>=8:break
                if count>=8:break
        if extras and verify(arc,a,b,w,steps,extras,None)>0:node[:]=['b',steps,extras]
    return tree


def subdiv(lo,hi,n):
    if hi<=lo:return []
    return [(lo+(hi-lo)*i//n,lo+(hi-lo)*(i+1)//n) for i in range(n) if (hi-lo)*(i+1)//n>(hi-lo)*i//n]
