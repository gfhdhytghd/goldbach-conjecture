"""Scalar certificate verifier. Coordinates are integer multiples of 1/60000."""
from collections import Counter
import buchstab as omega
import large_values as lv
import quadrature

D = lv.D
UNIT = 10**12
ROOT = 32768
FREE, STEER, FIVE = 4096, 8192, 16384
EXACT_NEG = 2**18
up = omega.ceildiv


def group(xs,mask):
    full=(2<<len(xs))-1
    if mask>(full//2):
        a,b=group(xs,full-mask)
        return D-b,D-a
    chosen=[box for i,box in enumerate(xs) if mask>>i & 1]
    return sum(a for a,b in chosen),sum(b for a,b in chosen)


class Arcs:
    def __init__(self,s,z):
        self.s,self.t,self.z=s,D-s,z
        assert 0<z<2*s-D and self.small(z)
        assert z+ROOT>D//2
        self.tri=lv.make_table(self.t+2)
        self.use_continuous=False
        self.average=False
        self.gamma_start,self.gamma=self.gamma_bounds()

    def small(self,r):
        s=self.s
        return r<4*s-2*D and 11*r<min(20*s-9*D,72*s-37*D)

    def balanced(self,b):
        return self.t<b[0]<=b[1]<self.s

    def fourth(self,m,n):
        return 6*max(m,self.t)+3*max(2*n,self.t)+4*self.t<6*D

    def legacy(self,m,n,l):
        s,t=self.s,self.t
        def mixed(x,y):
            return y[0]>t or (3*y[0]>2*t and (4*x[1]+y[1]<4*s or
                   5*x[1]<6*s-D or 12*x[1]+y[1]+4*l<12*s))
        return (max(m[1]-n[0],n[1]-m[0])<2*s-D and self.small(l)) or (
               (max(m[0],n[0])>t or (20*t<9*D and 7*l<7*D-12*t)) and mixed(m,n) and mixed(n,m))

    def level3(self,m,n):
        i,j,k=sorted((m[0]//lv.LENGTH_STEP,n[0]//lv.LENGTH_STEP,max(0,D-m[1]-n[1])//lv.LENGTH_STEP))
        return (i,j,self.tri[i][j]) if 0<=i<len(self.tri) and 0<=j<len(self.tri[i]) and k>=self.tri[i][j] else None

    def multi(self, xs, used=None):
        if len(xs) not in (3,4):
            return False
        lengths = [p for p, q in xs] + [D-sum(q for p,q in xs)]
        knots = tuple(sorted(max(0,m)//lv.MULTI_STEP for m in lengths))
        ticket = lv.coupled(knots,self.t+2)
        if ticket and used is not None:
            used[('coupled',*knots)]+=1
        return bool(ticket)

    def basic_narrow(self,m,n,l,used=None):
        if self.legacy(m,n,l):return True
        row=self.level3(m,n)
        if row is None:return False
        if used is not None:used[row]+=1
        return True

    def gamma_bounds(self,used=None):
        # Start strictly inside the classical strip, then cover its continuation.
        step=60
        s,t=self.s,self.t
        start=step*((min(4*s-2*D,(20*s-9*D)//11,(72*s-37*D)//11)-1)//step)
        for r in range(start,D//2,step):
            for m in range((2*t-r-step)//2,(D-r)//2+1,step):
                n=(D-m-2*step-r,D-m-r)
                if not self.basic_narrow((m,m+step),n,r+step):return start,r
            if used is not None:
                for m in range((2*t-r-step)//2,(D-r)//2+1,step):
                    assert self.basic_narrow((m,m+step),(D-m-2*step-r,D-m-r),r+step,used)
        return start,D//2

    def narrow(self,m,n,l,used=None):
        if max(m[1]-n[0],n[1]-m[0])<2*self.s-D and l<self.gamma:return True
        if (self.use_continuous and self.wide_length(D-m[1]-n[1],l) and
                max(m[1]-n[0],n[1]-m[0])<8400):
            if used is not None:used[('continuous',)]+=1
            return True
        return self.basic_narrow(m,n,l,used)

    def wide_length(self,lo,hi):
        return (26700<=self.t+2<=27060 and 10800<lo and
                3*hi+5*(self.t+2)<3*D)

    def steered(self,xs,top,i,f):
        full=(1<<len(xs))-1
        rlo,r=xs[i]
        g=group(xs,full-(1<<i))[1]
        gap=2*self.s-D
        if f:
            if not self.balanced(group(xs,f)):return False
        elif top>=gap or group(xs,full)[1]>=self.s:return False
        if not self.fourth(self.t,r):return False
        return (top<gap and r<self.gamma and 2*g+r<2*self.s) or (
            self.use_continuous and self.wide_length(rlo,r) and top<8400 and 2*g+r<D+8400)

    def ordinary(self,xs,radix,code,used=None):
        f,m,n=code%radix,code//radix%radix,code//(radix**2)
        full=(2<<len(xs))-1
        if not(0<f<full and 0<n<full and 0<m<full and not(m&n) and m+n<full and self.balanced(group(xs,f))):return False
        if self.narrow(group(xs,m),group(xs,n),group(xs,full-m-n)[1],used):return True
        return (m,n)==(2,1) and self.multi(xs,used)

    def witness(self,xs,top,code,used=None):
        full=(1<<len(xs))-1
        if code<FREE:return self.ordinary(xs,16,code,used)
        if code<STEER:
            g,f=divmod(code-FREE,16)
            if not(0<f<=full and g<full) or not self.balanced(group(xs,f)):return False
            if g==0:
                if group(xs,full)[1]>=self.s:return False
            elif not self.fourth(group(xs,g)[1],group(xs,full-g)[1]):return False
            a,b=group(xs,f)
            return all(self.narrow((a,b),(D-b-up((j+1)*top,4),D-a-j*top//4),up((j+1)*top,4),used) for j in range(4))
        if code>=FIVE:return False
        i,f=divmod(code-STEER,16)
        return i<len(xs) and f<=full and self.steered(xs,top,i,f)

    def five(self,xs,code,used=None):
        return len(xs)==4 and code>=FIVE and self.ordinary(xs,32,code-FIVE,used)


def four_area(a,b,w):
    span=min(w,max(0,D//2-a))
    d=D-a-2*b
    sq=lambda t:max(0,t)**2
    area=sq(d)-sq(d-span)-sq(d-2*w)+sq(d-span-2*w)
    if a==b:area=min(area,2*w*w)
    return area


def outside(a,b,w):
    return 2*a>=D or b>=a+w or a+2*b>=D


def pieces(lo,hi,count):
    return ((lo+(hi-lo)*j//count,lo+(hi-lo)*(j+1)//count) for j in range(count) if (hi-lo)*(j+1)//count>(hi-lo)*j//count)


def tail_cost(a,b,w,c,ch,z,lo,hi):
    """Independent upper rectangles, intersected with r>=v and residual>=v."""
    area=UNIT*w*w*D
    n,d=(4,7) if c>=4*hi else (1,1)
    classical=up(area*(hi-lo)*(lo*hi-z*z)*n,2*a*b*z*z*lo*hi*d)
    v=min(hi,(ch-lo+1)//2)
    if v<=z:return 0
    om=omega.bounds(max(0,c-hi-v),v,ch-lo-z,z,1)[1]
    shape=up(area*(hi-lo)*(hi+lo-2*z)*om,2*a*b*lo*lo*z*omega.Q)
    box=up(area*(hi-lo)*(v-z)*om,a*b*lo*v*z*omega.Q)
    split=0
    for v0,v1 in pieces(z,v,6):
        omv=omega.bounds(max(0,c-hi-v1),v1,ch-lo-v0,v0,1)[1]
        split+=up(area*(hi-lo)*(hi+lo)*(v1-v0)*omv,
                  2*a*b*lo*hi*v0*v1*omega.Q)
    return min(classical,shape,box,split)


def integral(node,a,b,w,z,tail_rule=tail_cost,average=False):
    """Upper charge on a quadrature square carrying an unchanged policy."""
    if outside(a,b,w):return 0
    area=UNIT*w*w*D
    c=D-a-b-2*w
    ch=c+2*w
    assert c>0
    rawprime=up(area,a*b*c) if c<=2*(b+w) else 0
    rawrough=0
    if 2*b<=ch:
        om=omega.bounds(c,b+w,ch,b)[1]
        rawrough=min(up(area*om,omega.Q*a*b*b),up(area*(ch-b),a*b*b*ch))
    raw=max(rawprime,rawrough)
    full=average and tail_rule is tail_cost and four_area(a,b,w)==4*w*w
    def avg(x):
        return up(x*(2*a+w)*(2*b+w),4*(a+w)*(b+w)) if full else x
    if full:
        if c>=2*(b+w):
            raw=up(rawrough*(2*a+w)*b,2*(a+w)*(b+w))
        elif ch<=2*b:
            raw=quadrature.integral_prime(area,a,b,w,c,ch)
        else:
            raw=avg(raw)
    kind=node[0]
    if kind=='e':
        pos=z
        loss=0
        for stop,code in node[3]:
            end=min(stop,b+w,ch-2*z)
            if code==0 and pos<end:loss+=tail_rule(a,b,w,c,ch,z,pos,end)
            pos=stop
        loss=avg(loss)
    elif kind=='s':
        prime=(quadrature.integral_prime(area,a,b,w,c,ch) if tail_rule is tail_cost and four_area(a,b,w)==4*w*w
               else up(area,a*b*c))
        extra=credit=0
        # The first stored slab starts at the lower edge of the policy cell.
        pos=node[2] if len(node)>2 else b
        for stop,code in node[1]:
            lo,hi=max(pos,b),min(stop,(ch+1)//2)
            pos=stop
            if hi<=lo:continue
            if code>=FIVE:
                extra+=(quadrature.terminal(area,a,b,c,lo,hi) if tail_rule is tail_cost
                        else up(area*(hi-lo),a*b*lo*(c-hi)))
            elif code>1:
                left,right=max(lo,b+w),min(hi,c//2)
                if left<right:
                    num=area*(right-left)
                    den=(a+w)*(b+w)*left*right
                    oc=omega.bounds(c-right,right,ch-left,left,1)[0]
                    credit+=max(num*oc//(omega.Q*den),num*left//(den*(ch-left)))
            else:
                prime_part=up(area*(hi-lo),a*b*lo*(c-hi)) if c<=3*hi else 0
                if ch<=3*lo and tail_rule is tail_cost:prime_part=quadrature.terminal(area,a,b,c,lo,hi)
                rough=0
                if ch>=3*lo:
                    om=omega.bounds(c-hi,hi,ch-lo,lo)[1]
                    rough=up(om*area*(hi-lo),omega.Q*a*b*lo*hi)
                extra+=max(prime_part,rough)
        loss=min(prime+avg(extra),raw-credit)
    else:
        assert kind=='p'
        loss=raw
    return up(max(0,loss)*four_area(a,b,w),4*w*w)


def check_leaf(arc,node,a,b,w,used):
    tag=node[0]
    if tag=='o':
        assert len(node)==1 and outside(a,b,w)
        return
    assert not outside(a,b,w)
    xs=[(a,a+w),(b,b+w)]
    ch=D-a-b
    c=ch-2*w
    if tag=='p':
        assert len(node)==1 and c>0
    elif tag=='d':
        assert len(node)==2 and arc.witness(xs,b+w,node[1],used)
    else:
        expand=tag=='e'
        assert (expand and len(node)==4) or (tag=='s' and len(node)==2)
        if expand:
            assert 2*(a+b+2*w)<D or a+w+3*(b+w)<D
            assert (2*(a+b+2*w)<D if node[2]==0 else arc.witness(xs,arc.z,node[2],used))
        pos,end=(arc.z,b+w) if expand else (b,max(b,(ch+1)//2))
        for stop,code in node[1]:
            assert pos<stop<=end and (expand or stop<c)
            tri=xs+[(pos,stop)]
            if expand and code==0:assert 2*(a+b+2*w+stop)<D
            elif code>=FIVE:assert not expand and arc.five(tri+[(pos,(ch-pos+1)//2)],code,used)
            elif code>1:assert arc.witness(tri,arc.z if expand else stop,code,used)
            else:assert not expand and (code==0 or (code==1 and c>=3*stop))
            pos=stop
        assert pos==end
        if expand:
            pos,end=arc.z,max(arc.z,min(b+w,ch-2*arc.z))
            for stop,code in node[3]:
                assert pos<stop<=end
                if code>=EXACT_NEG:
                    assert arc.witness(xs+[(pos,stop)],stop,code-EXACT_NEG,used)
                elif code:
                    assert arc.five(xs+[(pos,stop),(arc.z,stop)],code,used)
                pos=stop
            assert pos==end


def bisected_recovery(arc, steps, a, b, width):
    pos = b
    split = []
    for end, code in steps:
        mid = (pos + end) // 2
        if mid > pos:
            split.append([mid, code])
        split.append([end, code])
        pos = end
    assert width > 1 and width % 2 == 0
    half = width // 2
    # The r-slab indexing continues to refer to the parent lower edge b.
    return sum(integral(['s', split, b], a + dx, b + dy, half, arc.z,average=arc.average)
               for dx, dy in ((0, 0), (0, half), (half, 0), (half, half)))


def local_cost(arc,node,a,b,w,tail_rule=tail_cost,refine_above=None):
    if node[0] in ('d','o'):return 0
    data=[*node,b] if node[0]=='s' else node
    if node[0]!="p" and tail_rule is tail_cost:
        upper = integral(data,a,b,w,arc.z,tail_rule,arc.average)
        if node[0]=='e' and refine_above is not None and w>=64 and upper>=refine_above:
            h=w//2
            split=[]
            pos=arc.z
            for end,tag in node[3]:
                mid=(pos+end)//2
                if pos<mid:split.append([mid,tag])
                split.append([end,tag]);pos=end
            inner=node[:3]+[split]
            return min(upper,sum(integral(inner,a+i,b+j,h,arc.z,average=arc.average) for i,j in ((0,0),(0,h),(h,0),(h,h))))
        if node[0]=='s' and refine_above is not None and upper>=refine_above:
            return min(upper, bisected_recovery(arc, node[1], a, b, w))
        return upper
    # Refine quadrature independently of the arithmetic decision at this leaf.
    def calc(x,y,width):
        if width<=64:return integral(data,x,y,width,arc.z,tail_rule,arc.average)
        h=width//2
        return sum(calc(x+i,y+j,h) for i,j in ((0,0),(0,h),(h,0),(h,h)))
    return calc(a,b,w)


def replay(arc,tree,refine_above=None):
    counts=Counter()
    used=Counter()
    def visit(node,a,b,w):
        counts[node[0]]+=1
        if node[0]=='x':
            import slabs
            base,boxes=node[1:]
            check_leaf(arc,base,a,b,w,used)
            credit=slabs.verify(arc,base,a,b,w,boxes,used)
            counts['base_'+base[0]]+=1
            counts['credit']+=credit
            for item in boxes:counts[base[0]+'_boxes_'+str(len(item)+2)]+=1
            cap=local_cost(arc,base,a,b,w,refine_above=refine_above)
            counts['applied_credit']+=min(cap,credit)
            return max(0,cap-credit)
        if node[0]!='f':
            check_leaf(arc,node,a,b,w,used)
            return local_cost(arc,node,a,b,w,refine_above=refine_above)
        assert len(node)==5 and w>1 and w%2==0
        h=w//2
        return sum(visit(t,a+i,b+j,h) for t,(i,j) in zip(node[1:],((0,0),(0,h),(h,0),(h,h))))
    return visit(tree,arc.z,arc.z,ROOT),counts,used

