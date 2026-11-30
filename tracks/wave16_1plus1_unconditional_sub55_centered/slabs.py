"""Interior disjoint boxes in omitted Buchstab terms.

A paid box ends with a rough residual. Its earlier residual factors are removed
in least-prime order. The first two inner factors of an expanded cell are the
indexed r,v of its positive Buchstab sum (v<r), in that order.
"""
from functools import lru_cache
from math import prod
from collections import Counter
import arithmetic_search as search
import sieve as sv
from sieve import D, UNIT, ROOT


def gaps(steps, start, limit, rejected):
    end = start
    for stop, tag in steps:
        if not rejected(tag):
            if start < min(limit,end):
                yield start, min(limit,end)
            start = stop
        end = stop
    if start < min(limit,end):
        yield start, min(limit,end)


def prefix_gaps(node, b, ch, z):
    if node[0] == 'e':
        return gaps(node[3],z,min(b,ch-2*z),lambda tag: tag==0)
    if node[0] == 's':
        return gaps(node[1],b,(ch+1)//2,lambda tag: tag<=1)
    return [(b,(ch+1)//2)]


def ordinary(arc, xs):
    low,high=search.combine(xs)
    full=len(low)-1
    f=next((j for j in range(1,full//2+1) if arc.t<low[j] and high[j]<arc.s),0)
    if not f:
        return 0
    radix=1<<(len(xs)+1)
    for m,n in search.partitions(full):
        if arc.narrow((low[m],high[m]),(low[n],high[n]),high[full-m-n]):
            return f+radix*m+radix**2*n
    if arc.multi(xs):
        return f+2*radix+radix**2
    return 0


def credit(xs):
    # dr/r for every nonfinal index; the final dv/v^2 multiplies omega.
    last,end=xs[-1]
    ch=D-sum(lo for lo,hi in xs)
    c=D-sum(hi for lo,hi in xs)
    om=sv.omega.bounds(c,end,ch,last,1)[0]
    numerator=UNIT*D*prod(hi-lo for lo,hi in xs)
    denominator=prod(hi for lo,hi in xs)
    return max(numerator//(denominator*ch), numerator*om//(denominator*last*sv.omega.Q))


def verify(arc,node,a,b,w,boxes,used=None):
    assert node[0] in ('p','s','e') and boxes
    assert b+w<=a and 2*(a+w)<D and a+w+2*(b+w)<D
    outer=[(a,a+w),(b,b+w)]
    intervals=list(prefix_gaps(node,b,D-a-b,arc.z))
    earlier=[]
    total=0
    for item in boxes:
        inner=[tuple(pair) for pair in item[:-1]]
        assert 1<=len(inner)<=4 and all(l<h for l,h in inner)
        r,t=inner[0]
        assert any(l<=r<t<=h for l,h in intervals)
        if node[0]=='e':
            assert len(inner)>=2 and arc.z<=inner[1][0] and inner[1][1]<=r and t<=b
            chain=inner[1:]
        else:
            assert b+w<=r
            chain=inner
        assert all(h<=u for (_,h),(u,_) in zip(chain,chain[1:]))
        xs=outer+inner
        assert sum(h for l,h in xs)+inner[-1][1]<D
        assert arc.ordinary(xs,1<<(len(xs)+1),item[-1],used)
        assert all(any(h<=j or k<=l for (l,h),(j,k) in zip(inner,other)) for other in earlier)
        earlier.append(inner)
        total+=credit(xs)
    return total


def subdiv(lo,hi,scale,nmax=5):
    if lo>=hi:
        return ()
    return sv.pieces(lo,hi,min(nmax,(hi-lo+scale-1)//scale))


def find_boxes(arc,node,a,b,w,mesh=480,depth=4):
    expanded=node[0]=='e'
    outer=[(a,a+w),(b,b+w)]
    c=D-a-b-2*w
    boxes=[]
    def visit(inner):
        xs=outer+inner
        length=len(inner)
        if (not expanded or length>=2) and sum(h for l,h in xs)+inner[-1][1]<D:
            tag=ordinary(arc,xs)
            if tag:
                if credit(xs)>0:
                    boxes.append([*[list(p) for p in inner],tag])
                return
        if length==depth:
            return
        rem=D-sum(h for l,h in xs)
        lo=inner[-1][1]
        hi=(rem-1)//2
        if expanded and length==1:
            lo=arc.z
            hi=min(hi,inner[0][0])
        for piece in subdiv(lo,hi,mesh):
            visit(inner+[piece])
    for lo,hi in prefix_gaps(node,b,D-a-b,arc.z):
        if expanded:
            hi=min(hi,b,c-2*arc.z-1)
        else:
            lo=max(lo,b+w)
            hi=min(hi,(c-1)//2)
        for inner in subdiv(lo,hi,mesh,12):
            visit([inner])
    return boxes


def add_boxes(arc,tree,limit,mesh=480,depth=4,threshold=15000000):
    candidates=[]
    def scan(t,a,b,w):
        if t[0]=='f':
            h=w//2
            for child,(i,j) in zip(t[1:],((0,0),(0,h),(h,0),(h,h))):
                scan(child,a+i,b+j,h)
        elif t[0] in ('p','e','s') and b+w<=a and 2*(a+w)<D and a+w+2*(b+w)<D:
            base=sv.local_cost(arc,t,a,b,w,refine_above=threshold)
            if not base:return
            ch=D-a-b
            c=ch-2*w
            # Rank by available geometric volume of rejected r slabs.
            if t[0]=='e':
                vol=sum(max(0,min(hi,b)-max(lo,arc.z)) for lo,hi in prefix_gaps(t,b,ch,arc.z))
            else:
                vol=sum(max(0,min(hi,(c-1)//2)-max(lo,b+w)) for lo,hi in prefix_gaps(t,b,ch,arc.z))
            if vol:candidates.append((w*w*vol,a,b,w,t,base))
    scan(tree,arc.z,arc.z,ROOT)
    cts=Counter(); counts=Counter()
    for _,a,b,w,t,base in sorted(candidates,key=lambda v:(-v[0],v[1],v[2],v[3]))[:limit]:
        boxes=find_boxes(arc,t,a,b,w,mesh,depth)
        if boxes:
            # Proof checks all geometry during replay; avoid quadratic tests during ranking.
            raw=sum(credit([(a,a+w),(b,b+w)]+item[:-1]) for item in boxes)
            cts[t[0]]+=min(base,raw)
            for item in boxes:counts[(t[0],len(item)+2)]+=1
            t[:]=['x',t.copy(),boxes]
    return cts,counts


def retain_best(tree,z,cap):
    """Limit certificate size. All kept entries remain disjoint."""
    ranked=[]
    def scan(node,a,b,w):
        if node[0]=='f':
            half=w//2
            for t,(i,j) in zip(node[1:],((0,0),(0,half),(half,0),(half,half))):
                scan(t,a+i,b+j,half)
        if node[0]!='x':return
        for j,item in enumerate(node[2]):
            value=credit([(a,a+w),(b,b+w)]+item[:-1])
            ranked.append((value,a,b,w,j,node[1][0],len(item)+2))
    scan(tree,z,z,ROOT)
    ranked.sort(key=lambda v:(-v[0],*v[1:5]))
    keep={row[1:5] for row in ranked[:cap]}
    # Preserve an example of each arity and base policy in the numerical audit.
    kinds=set()
    for row in ranked:
        if row[5:] not in kinds:
            keep.add(row[1:5]);kinds.add(row[5:])
    def trim(node,a,b,w):
        if node[0]=='f':
            half=w//2
            for t,(i,j) in zip(node[1:],((0,0),(0,half),(half,0),(half,half))):
                trim(t,a+i,b+j,half)
        elif node[0]=='x':
            base=node[1]
            node[2]=[item for j,item in enumerate(node[2]) if (a,b,w,j) in keep]
            if not node[2]:
                node[:]=base
    trim(tree,z,z,ROOT)
