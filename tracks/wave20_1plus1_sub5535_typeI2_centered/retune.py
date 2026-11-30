"""Reticket a fixed outer subdivision at a new exponent and sieve cutoff."""
from functools import lru_cache
import policy_search as ps
from policy_search import D, HY, HW, sieve as sv, arithmetic_search as ar

class DirectLevels(ps.Hybrid):
    def build(self):
        return None

    @lru_cache(240000)
    def accept(self,row):
        return self.passes(row)

    def triple(self,xs):
        lo,_=ar.combine(xs);full=len(lo)-1
        for i,j in ar.partitions(full):
            k=full-i-j
            if j<k:continue
            knots=tuple(sorted(max(0,lo[g])//self.mesh for g in (i,j,k)))
            if self.accept(knots):return i,j
        return None

class Checked(ps.Arcs):
    def test(self,xs,code,base):
        if code==base:
            knots=[a for a,b in xs]+[max(0,D-sum(b for a,b in xs))]
        else:
            low,_=ar.combine(xs);full=len(low)-1
            i,j=divmod(code-base,64)
            if not (i and j and i+j<full and not i&j):return False
            knots=[max(0,low[m]) for m in (i,j,full-i-j)]
        return self.hy.accept(tuple(sorted(k//self.hy.mesh for k in knots)))

def retune(tree,origin,s,z,mesh,band):
    arc=Checked(s,z)
    arc.average=arc.use_continuous=True
    arc.hy=DirectLevels(s,mesh,band)
    search=ps.Search(arc,45)
    def stops(ss,old_lo,old_hi,lo,hi):
        if hi<=lo:return []
        if not ss:return [(lo,hi,0)]
        out=[];p=lo
        for old_stop,tag in ss:
            top=lo+(old_stop-old_lo)*(hi-lo)//(old_hi-old_lo)
            if p<top:out.append((p,top,tag))
            p=top
        assert p==hi
        return out
    def good(xs,top,code,wide=False):
        if code and (arc.five(xs,code) if wide else arc.witness(xs,top,code)):return code
        return search.find(xs,top,wide)
    def node(n,a,b,w):
        dx=origin-z;old_a,old_b=a+dx,b+dx
        ch=D-a-b;old_ch=D-old_a-old_b;c=ch-2*w
        if sv.outside(a,b,w):return ['o']
        if n[0]=='f' or c<=0:
            half=w//2;assert half>0
            children=n[1:] if n[0]=='f' else [['p']]*4
            return ['f',*(node(k,a+i//2*half,b+i%2*half,half) for i,k in enumerate(children))]
        xs=[(a,a+w),(b,b+w)]
        def try_recover(l,h,tag):
            if h>=c:return 0
            seq=xs+[(l,h)]
            if tag>=sv.FIVE:
                broad=seq+[(l,(ch-l+1)//2)]
                if arc.five(broad,tag):return tag
            elif tag>1 and arc.witness(seq,h,tag):return tag
            elif tag<=1:return int(tag==1 and 3*h<=c)
            ans=search.find(seq,h)
            if ans:return ans
            return search.find(seq+[(l,(ch-l+1)//2)],0,True) if 3*l<ch else 0
        if n[0]=='d':
            tag=good(xs,b+w,n[1])
            if tag:return ['d',tag]
        if n[0]=='s':
            ss=stops(n[1],old_b,max(old_b,(old_ch+1)//2),b,max(b,(ch+1)//2))
            if all(h<c for _,h,_ in ss):
                return ['s',[[h,try_recover(l,h,k)] for l,h,k in ss]]
        if n[0]=='e' and (2*(a+b+2*w)<D or a+w+3*(b+w)<D):
            init=0 if 2*(a+b+2*w)<D else good(xs,z,n[2])
            if init or 2*(a+b+2*w)<D:
                neg=[]
                for l,h,tag in stops(n[1],origin,old_b+w,z,b+w):
                    k=0 if 2*(a+b+2*w+h)<D else good(xs+[(l,h)],z,tag)
                    if not k and 2*(a+b+2*w+h)>=D:break
                    neg.append([h,k])
                else:
                    tail=[]
                    old_top=max(origin,min(old_b+w,old_ch-2*origin))
                    top=max(z,min(b+w,ch-2*z))
                    for l,h,tag in stops(n[3],origin,old_top,z,top):
                        seq=xs+[(l,h)]
                        if tag>=sv.EXACT_NEG:
                            k=good(seq,h,tag-sv.EXACT_NEG)
                            k=sv.EXACT_NEG+k if k else search.find(seq+[(z,h)],0,True)
                        elif tag:
                            k=good(seq+[(z,h)],0,tag,True)
                        else:k=0
                        tail.append([h,k])
                    return ['e',neg,init,tail]
        if n[0] in ('d','e','s') and w<=512:
            r=search.recover(a,b,w)
            if all(stop<c for stop,_ in r[1]):return r
        return ['p']
    return node(tree,z,z,sv.ROOT)
