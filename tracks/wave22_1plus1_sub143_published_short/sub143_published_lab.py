"""Recompute the AP8 certificate using integers and rational arithmetic."""
import argparse
import itertools
import json
from collections import Counter
from fractions import Fraction as F
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAME = "Sub143PublishedShortGoldbach1Plus1"
LIB = HERE.parents[1] / "lean" / NAME / NAME
D, TICKS, N, V, Q = 4096, 1024, 384, 34, 10**9
TAU, AUDIT_TAU = F(22, 23), F(23, 24) - F(1, 100000)
M, OQ = 384, 10**9
PERMS = tuple(itertools.permutations(range(3)))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def ceil(n, d):
    return -(-n // d)


def mask(lo, hi):
    return ((1 << (hi-lo))-1) << lo if hi > lo else 0


def solve(matrix, rhs):
    rows = [[F(x) for x in (*row, b)] for row, b in zip(matrix, rhs)]
    for j in range(len(rows)):
        pivot = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i in range(len(rows)):
            if i != j:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    return [r[-1] for r in rows]


def decode(code, dim):
    require(code >= 0, "negative monomial code")
    k = [(code >> (4*j)) % 16 for j in range(4)]
    method = code >> 16
    require(not any(k[dim:]) and 0 <= method <= 8 and any(k), "bad monomial")
    return k[:dim], method


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def height(method, length, r, tau):
    """Lower bound on twice the line-one deficit, in common exponent units."""
    t = r-tau
    if method == 0:
        return F(0)
    if method == 1:
        return min(r, t+length)
    if method == 2:
        return min(r, (t+2*length)/3)
    if method == 3:
        return min(r, r/2+length/5, t/2+4*length/5)
    h = method-2
    return min(r, (t+2*length)/(3-F(1,h)), t/(4*h)+length/2)


def side(a, b, p):
    return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])


def parse_shape(row, dim):
    if dim == 3:
        n = row[0]
        xy = list(zip(row[1:2*n+1:2], row[2:2*n+1:2]))
        require(n >= 3 and len(set(xy)) == n, "polygon vertices")
        for a, b in zip(xy, xy[1:]+xy[:1]):
            values = [side(a,b,p) for p in xy]
            require(min(values) >= 0 and max(values) > 0, "convex polygon")
        vertices = [(*p,D-sum(p)) for p in xy]
        codes = row[2*n+1:]
        box = []
    else:
        require(row[0] == dim, "box dimension")
        box = row[1:1+2*(dim-1)]
        require(all(l < h for l,h in zip(box[::2],box[1::2])), "empty box")
        vertices = [(*a,D-sum(a)) for a in itertools.product(*zip(box[::2],box[1::2]))]
        codes = row[7:]
    require(all(min(p)>0 and sum(p)==D for p in vertices), "length simplex")
    return vertices, codes, box


def profile(row, dim, stats):
    vertices, codes, box = parse_shape(row, dim)
    bands = []
    lo = 0
    for pos in range(0,len(codes),dim+1):
        hi, *b = codes[pos:pos+dim+1]
        require(lo < hi <= TICKS and len(b)==dim, "time partition")
        mon, methods = zip(*(decode(c,dim) for c in b))
        weights = solve(list(zip(*mon)), [1]*dim)
        den = lcm(*(u.denominator for u in weights))
        w = [int(den*u) for u in weights]
        require(min(w)>=0 and all(dot(w,c)==den for c in zip(*mon)), "fractional cover")
        require(lo>0 or all(not a or m<=2 for a,m in zip(w,methods)), "small cardinalities")
        for p in vertices:
            lengths = [F(dot(k,p), D) for k in mon]
            for tick in (lo,hi):
                r = TAU*tick/TICKS
                delta = dot(weights, [height(m,l,r,TAU) for m,l in zip(methods,lengths)])-r
                require(delta>0 if tick else delta>=0, "invalid endpoint")
                if tick:
                    stats["slack"] = min(stats["slack"],delta/r)
                stats["endpoints"] += 1
        active = [(a,m,*k,*([0]*(4-dim))) for a,m,k in zip(w,methods,mon) if a]
        stats["methods"].update(m for _,m,*_ in active)
        if dim==4 and len(active)==4:
            stats["full_rank_four_bands"] += 1
        bands.append((hi,den,active))
        lo = hi
    require(lo==TICKS, "missing high endpoint")
    return vertices, bands, box


def obstruction(raw, shapes):
    index, vertex, tick, *basis = raw
    point = shapes[index][0][vertex]
    r = AUDIT_TAU*tick/TICKS
    mon, methods = zip(*(decode(c,3) for c in basis))
    deficits = solve(mon, [height(m,F(dot(k,point),D),r,AUDIT_TAU) for k,m in zip(mon,methods)])
    require(min(deficits)>=0 and sum(deficits)==r, "separating level")
    limit = [ceil(AUDIT_TAU.numerator*D, AUDIT_TAU.denominator*u) for u in point]
    tested = 0
    for k in itertools.product(*(range(z+1) for z in limit)):
        d = dot(k,deficits)
        if not any(k) or d>=r:
            continue
        l = F(dot(k,point),D)
        require(all(d>=height(m,l,r,AUDIT_TAU) for m in range(9)), "infeasible obstruction")
        tested += 1
    rel = [d/r for d in deficits]
    den = lcm(*(d.denominator for d in rel))
    return index,vertex,tick,den,[int(d*den) for d in rel],tested


def trapezoid_enclosure():
    upper, lower = [], []
    for i in range(M, 5*M+1):
        if i<=2*M:
            upper.append(ceil(M*OQ,i))
            lower.append(M*OQ//i)
            continue
        # Multiply the trapezoidal update for i*omega(i/M) by 6*M^2.
        for seq, sign in ((upper,1),(lower,-1)):
            num = 3*M*M*(2*(i-1)*seq[-1]+seq[i-2*M-1]+seq[i-2*M])+sign*OQ
            d = 6*M*M*i
            seq.append(ceil(num,d) if sign==1 else num//d)
    # Bins of width 1/8 on [2,3], one bin on [3,4], one invariant tail.
    ranges=[(2*M+j*M//8,2*M+(j+1)*M//8) for j in range(8)]
    ranges += [(3*M,4*M),(4*M,5*M)]
    caps=[]
    for a,b in ranges:
        cap=ceil((4*M*M*max(upper[a-M:b-M+1])+OQ)*10**5,4*M*M*OQ)
        caps.append(cap)
    require(max(caps[:8])<=56715 and caps[-2]<=56440 and caps[-1]<=56160, "Buchstab envelope")
    log2=(F(3*lower[2*M],OQ)-1,F(3*upper[2*M],OQ)-1)
    require(F(69314,100000)<log2[0]<=log2[1]<F(69316,100000), "log two")
    return caps,lower,upper,log2


def omega_cap(cl, cu, ql, qu, caps):
    """Upper bound over the actual ratios >=1 in [cl/qu,cu/ql]."""
    choices = [F(0)]
    if cl<2*qu:
        choices.append(min(F(1), F(qu,max(1,cl))))
    for j,cap in enumerate(caps[:8]):
        if 8*cu>=(16+j)*ql and 8*cl<=(17+j)*qu:
            choices.append(F(cap,10**5))
    if cu>=3*ql and cl<=4*qu:
        choices.append(F(caps[8],10**5))
    if cu>=4*ql:
        choices.append(F(caps[9],10**5))
    return max(choices)


def raster_span(poly, i):
    lo,hi=0,N
    for (a,b),(c,d) in zip(poly, poly[1:]+poly[:1]):
        dx,dy=c-a,d-b
        bound=dx*b*N+dy*((i+int(dy>0))*D-a*N)
        if dx>0:
            lo=max(lo,ceil(bound,dx*D))
        elif dx<0:
            hi=min(hi,bound//(dx*D))
        elif bound>0:
            return 0,0
    return max(V,lo),min(hi,N-i)


def raster(shapes):
    candidates=[[] for _ in range(N)]
    for idx,(verts,_,_) in shapes:
        for perm,(u,v,_) in enumerate(PERMS):
            poly=[(p[u],p[v]) for p in verts]
            if perm in (1,2,5):
                poly.reverse()
            for i in range(max(V, min(x for x,_ in poly)*N//D), max(x for x,_ in poly)*N//D):
                lo,hi=raster_span(poly,i)
                if hi>lo:
                    candidates[i].append((lo,hi,idx,perm))
    masks=[];reverse=[];spans=[]
    for i,segments in enumerate(candidates):
        row=[];end=0
        for lo,hi,idx,perm in sorted(segments,key=lambda s:(s[0],-s[1])):
            if hi<=end:
                continue
            while row and lo<=row[-1][0]:
                row.pop()
            if len(row)>1 and lo<=row[-2][1]:
                row.pop()
            row.append((lo,hi,idx,perm));end=hi
        m=mr=0
        for lo,hi,idx,perm in row:
            m |= mask(lo,hi)
            mr |= mask(N-hi,N-lo)
            spans.append((idx,perm,i,lo,hi))
        target=0
        for lo,hi,_,_ in segments:
            target |= mask(lo,hi)
        require(m==target, "raster compression")
        masks.append(m);reverse.append(mr)
    return masks,reverse,spans


def watt_slack(i, j, r2, mode, den):
    # The variables passed for p and q are the upper mesh endpoints.
    a,b,c=mode//9,mode//3%3,mode%3
    f=2*a*j+2*b*i+c*r2
    e=4*(j+i)+2*r2-f
    return 4*den*N-max(2*(den-1)*N,den*e)-max(2*(den-1)*N,2*den*f+(den-1)*N)


def prism_cells(prisms):
    return [(ceil(a*N,D),A*N//D,ceil(b*N,D),B*N//D,ceil(r*N,D),R*N//D)
            for _,_,(a,A,b,B,r,R) in prisms]


def good_mask(i,j,masks,reverse,prisms):
    mirror=reverse[i]|reverse[j]
    good=(masks[i] | masks[j] | (masks[i+j]&masks[i+j+1]) |
          ((mirror & (mirror>>1) & (mirror>>2))>>(i+j)))
    extra=0
    for a,A,b,B,r,R in prisms:
        if a<=i<A and b<=j<B:
            extra |= mask(r,R)
    return good|extra,extra&~good


def check_group_cells(masks, reverse, prisms):
    """Compare the packed masks with the direct four-coordinate geometry."""
    checked = 0
    for i in range(V, (N+2)//3):
        for j in range(i, min(N//2, N-2*i)):
            if (masks[i] >> j) & 1:
                continue
            packed, _ = good_mask(i, j, masks, reverse, prisms)
            boxes = [(r, R) for a,A,b,B,r,R in prisms if a<=i<A and b<=j<B]
            for k in range(V, ceil(N-i-j, 2)):
                short = (masks[i] >> k) & 1 or (masks[j] >> k) & 1
                merged = all((masks[u] >> k) & 1 for u in (i+j, i+j+1))
                residual = all((masks[i] >> u) & 1 or (masks[j] >> u) & 1
                               for u in range(N-i-j-k-3, N-i-j-k))
                prism = any(r<=k<R for r,R in boxes)
                require(bool((packed >> k) & 1) == bool(short or merged or residual or prism),
                        "four-group mask disagrees with individual cells")
                checked += 1
    return checked


def flat_cap(cl, _cu, ql, qu, _caps):
    """AO8 envelope, used only in the controlled cutoff/majorant comparison."""
    return min(F(1), max(F(71,125), F(qu,max(ql,cl))))


def outward(i,j,good,caps,cut,cap_fn):
    cu=N-i-j;cl=cu-2
    r2=min(2*(i+1),cu)
    end=ceil(r2,2)
    up=cap_fn(cl,cu,i,i+1,caps)
    drop=F(N,i*i*j)*up
    m=(~good & mask(i,ceil(cu,2))).bit_count()
    reverse=F(N,i*j*max(i,cl))
    if m:
        reverse+=F(N*m,i*i*j*(i+m))*cap_fn(cl-ceil(cu,2),cu-i,i,ceil(cu,2),caps)
    n=(~good & mask(cut,end)).bit_count()
    expand=F(N*n*n,2*cut*cut*(cut+n)*i*j)*cap_fn(cl-2*end,cu-2*cut,cut,max(cut,end),caps)
    watt=next((k for k in range(27) if watt_slack(i+1,j+1,r2,k,23)>0),None)
    actions=[(drop,0),(reverse,1)]
    if watt is not None:
        actions.append((expand,2+watt))
    cost,action=min(actions)
    return ceil(cost.numerator*Q,cost.denominator),action


def sweep(masks,reverse,prisms,caps,cut=V,cap_fn=omega_cap):
    cells=Counter();totals=Counter();columns=[];min_watt=None;new_positive=0;new_expanded=0
    for i in range(cut,(N+2)//3):
        runs=[]; subtotal=0
        for j in range(i,min(N//2,N-2*i)):
            if (masks[i]>>j)&1:
                action,cost=-1,0
            else:
                good,extra=good_mask(i,j,masks,reverse,prisms)
                cost,action=outward(i,j,good,caps,cut,cap_fn)
                cap=ceil(min(2*(i+1),N-i-j),2)
                if action==1:
                    new_positive+=(extra&mask(i,ceil(N-i-j,2))).bit_count()
                if action>=2:
                    new_expanded+=(extra&mask(cut,cap)).bit_count()
                    h=watt_slack(i+1,j+1,min(2*(i+1),N-i-j),action-2,23)
                    min_watt=h if min_watt is None else min(min_watt,h)
            key=('direct' if action<0 else 'drop' if action==0 else 'reverse' if action==1 else 'expand')
            cells[key]+=1;totals[key]+=cost;subtotal+=cost
            if runs and runs[-1][1]==action:
                runs[-1]=(j+1,action)
            else:
                runs.append((j+1,action))
        columns.append((i,subtotal,runs))
    return columns,dict(cells),dict(totals),min_watt,new_positive,new_expanded


def inward(survivors):
    masks,_,_=raster(survivors)
    rows=[];total=0
    for i in range(V,N//3):
        runs=[]
        for j in range(i+1,min(N//2,N-2*i-2)):
            cu=N-i-j
            if masks[i]>>j&1 or any(watt_slack(i+1,j+1,min(2*(i+1),cu),k,24)>0 for k in range(27)):
                continue
            if runs and runs[-1][1]==j and j-runs[-1][0]<16:
                a=runs[-1][0]
                if not any(watt_slack(i+1,a+1,min(2*(i+1),cu),k,24)>0 for k in range(27)):
                    runs[-1]=(a,j+1)
                    continue
            runs.append((j,j+1))
        for a,b in runs:
            total+=8*N*(b-a)*Q//((2*i+1)*(a+b)*(2*N-2*i-1-a-b))
        rows.append((i,runs))
    return total,rows


def lean_vec(xs):
    return "⟨"+",".join(str(x) for x in (*xs,*([0]*(4-len(xs)))))+"⟩"


def lean_list(xs):
    return "["+", ".join(xs)+"]"


def lean_bands(bs):
    rows=[]
    for hi,d,ws in bs:
        terms=lean_list("⟨%s,%s,%s⟩"%(w,m,lean_vec(k)) for w,m,*k in ws)
        rows.append(f"  ⟨{hi},{d},{terms}⟩")
    return "[\n"+",\n".join(rows)+"\n]"


def module(imports,lines):
    return ("".join(f"import {NAME}.{imp}\n" for imp in imports)
            +f"\nnamespace {NAME}.Cert\n\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0\n\n"
            +"\n\n".join(lines)+f"\n\nend {NAME}.Cert\n")


def outputs(data, polys, prisms, segs, duals, masks, mirror, spans, columns, inner, shadow, lo, up):
    files={}
    chart_names=[]
    for g in range(0,len(polys),15):
        lines=[]
        for j,(vertices,bands,_) in enumerate(polys[g:g+15],g):
            obs=duals.get(j)
            block="none" if obs is None else f"some ⟨{obs[1]},{obs[2]},{obs[3]},{lean_vec(obs[4])}⟩"
            lines.append(f"def poly{j} : Polygon :=\n  ⟨"+
                lean_list(f"tri {x} {y}" for x,y,_ in vertices)+",\n"+
                lean_bands(bands)+f", {block}, by decide +kernel⟩")
        fname=f"Polygons{g//15}"
        chart_names.append(fname);files[fname]=module(["Mesh"],lines)
    lines=[]
    for j,(_,bands,box) in enumerate(prisms):
        lines.append(f"def prism{j} : Prism :=\n  ⟨⟨"+",".join(map(str,box))+"⟩,\n"+
                     lean_bands(bands)+", by decide +kernel⟩")
    for j,(_,bands,(x,X)) in enumerate(segs):
        lines.append(f"def narrow{j} : List Band := "+lean_bands(bands))
        lines.append(f"theorem band{j}_checked : chartOK 2 (segment {x} {X}) narrow{j} = true := by decide +kernel")
    files["ExtraCharts"]=module(["Mesh"],lines)
    lines=["def catalogue : Array Polygon := #"+lean_list(f"poly{i}" for i in range(len(polys))),
           "def gridBoxes : List Box := "+lean_list(f"gridBox prism{i}.box" for i in range(len(prisms))),
           "def shadowFaces24 := shadowFaces catalogue"]
    for idx in range(len(polys)):
        lines.append(f"theorem registered{idx} : catalogue[{idx}]? = some poly{idx} := rfl")
    used={(idx,perm) for idx,perm,*_ in spans}
    shadow_lits=[]
    for idx,(verts,_,_) in enumerate(polys):
        for perm,(u,v,_) in enumerate(PERMS):
            if (idx,perm) not in used and idx in duals:
                continue
            poly=[(p[u],p[v]) for p in verts]
            if perm in (1,2,5):
                poly.reverse()
            edges=[]
            for (a,b),(c,d) in zip(poly,poly[1:]+poly[:1]):
                dx,dy=c-a,d-b
                edges.append(f"⟨{dx},{dy},{N*(dx*b-dy*a)}⟩")
            nm=f"face{idx}_{perm}"
            lines.append(f"def {nm} : Face catalogue :=\n  ⟨{idx},{perm},"+lean_list(edges)+
                         f", ⟨poly{idx},registered{idx},by decide,rfl⟩⟩")
            if idx not in duals:
                low=ceil(min(x for x,_ in poly)*N,D); high=max(x for x,_ in poly)*N//D
                shadow_lits.append(f"⟨{low},{high},{nm}.es⟩")
    lines.extend(["def auditFaces : List Shadow := "+lean_list(reversed(shadow_lits)),
                  "theorem auditFaces_eq : auditFaces = shadowFaces24 := by decide +kernel",
                  "structure CertifiedRow (i : Nat) where\n  raw : Stencil\n  spans : List (Span catalogue)\n"
                  "  ok : checkSpans i spans raw = true",
                  "def emptyRow (i : Nat) : CertifiedRow i := ⟨⟨0,0⟩,[],rfl⟩"])
    files["Catalogue"]=module([*chart_names,"ExtraCharts"],lines)
    by_row=[[] for _ in range(N)]
    for idx,perm,i,a,b in spans:
        by_row[i].append(f"⟨face{idx}_{perm},{a},{b}⟩")
    raster_names=[]
    for g in range(0,N,64):
        lines=[]
        for i,ss in enumerate(by_row[g:g+64],g):
            if ss:
                lines.append(f"def row{i} : CertifiedRow {i} :=\n  ⟨⟨{hex(masks[i])},{hex(mirror[i])}⟩,\n  "
                             +lean_list(ss)+", by decide +kernel⟩")
        if lines:
            fname=f"Raster{g//64}";raster_names.append(fname);files[fname]=module(["Catalogue"],lines)
    # The kernel reduces a small block lookup without constructing an array of
    # dependent witnesses for each of the four mask reads in every mesh cell.
    lines=[]
    for name,values in (("forwardBlock",masks),("reflectedBlock",mirror)):
        chunks=[sum(v<<(N*j) for j,v in enumerate(values[i:i+8])) for i in range(0,N,8)]
        def tree(low, high):
            if high-low==1:
                return hex(chunks[low])
            mid=(low+high)//2
            return f"(if i<{mid*8} then {tree(low,mid)} else {tree(mid,high)})"
        lines.append(f"def {name} (i : Nat) : Nat :=\n  ({tree(0,len(chunks))} / "
                     f"(2^({N}*(i%8)))) % (2^{N})")
    lines.append("def stencils (i : Nat) : Stencil := ⟨forwardBlock i,reflectedBlock i⟩")
    lines.append("def rasterRows : List (Sigma CertifiedRow) := "+lean_list(
        f"⟨{i},row{i}⟩" if by_row[i] else f"⟨{i},emptyRow {i}⟩" for i in range(N)))
    lines.append("theorem packed_rows : rasterRows.map Sigma.fst = List.range 384 ∧\n"
                 "    (rasterRows.all (fun p => p.2.raw == stencils p.1)) = true := by decide +kernel")
    boxes=prism_cells(prisms)
    lines.append("def compactPrisms : List Box := "+lean_list("⟨"+",".join(map(str,b))+"⟩" for b in boxes))
    lines.append("theorem compactPrisms_eq : compactPrisms = gridBoxes := rfl")
    lines.extend([
           "structure Entry (i : Nat) where\n  upper : Nat\n  lower : Nat\n  possible : Nat\n"
           "  plan : List Run\n  inward : List (Nat × Nat)\n"
           "  upper_ok : column stencils compactPrisms i plan = some upper\n"
           "  possible_ok : shadowMask auditFaces i = possible\n"
           "  lower_ok : lowerColumn possible i inward = some lower"])
    files["Tables"]=module(raster_names,lines)
    entries=[]
    for g in range(0,len(columns),12):
        lines=[]
        for i,upper,runs in columns[g:g+12]:
            k,lr=inner[i-V]
            require(k==i,"inward column order")
            lower=sum(8*N*(b-a)*Q//((2*i+1)*(a+b)*(2*N-2*i-1-a-b)) for a,b in lr)
            u=lean_list(f"⟨{b},{m+1}⟩" for b,m in runs)
            l=lean_list(f"({a},{b})" for a,b in lr)
            lines.append(f"def entry{i} : Entry {i} :=\n  ⟨{upper},{lower},{hex(shadow[i])},\n  "
                         +u+",\n  "+l+",\n  by decide +kernel, by decide +kernel, by decide +kernel⟩")
        fname=f"Columns{g//12}";entries.append(fname);files[fname]=module(["Tables"],lines)
    all_entries=lean_list(f"⟨{i},entry{i}⟩" for i,_,_ in columns)
    U=data["upper_units"]; L=data["inward_units"]
    lines=["def entries : List (Sigma Entry) := "+all_entries,
           "def upperUnits := (entries.map (fun e => e.2.upper)).sum",
           "def lowerUnits := (entries.map (fun e => e.2.lower)).sum",
           f"theorem complete_replay : entries.map Sigma.fst = List.range' 34 94 ∧\n"
           f"    upperUnits = {U} ∧ lowerUnits = {L} ∧ upperUnits < 990000000 ∧\n"
           "    1000000000 < lowerUnits := by decide +kernel"]
    files["Replay"]=module(entries,lines)
    pairs=[f"({a},{b})" for a,b in zip(lo,up)]
    lines=["def knots : List Knot := [\n"+",\n".join("  "+", ".join(pairs[i:i+8]) for i in range(0,len(pairs),8))+"\n]",
           "theorem knot_enclosure : envelopeOK knots = true := by decide +kernel"]
    files["Quadrature"]=module(["Envelope"],lines)
    return {LIB/(n+".lean"):s for n,s in files.items()}


def compute():
    source=json.loads((HERE/"witnesses.json").read_text())
    stats=dict(slack=F(1),endpoints=0,methods=Counter(),full_rank_four_bands=0)
    polys,prisms,segs=([profile(row,dim,stats) for row in source[key]]
                      for key,dim in (("polygons",3),("prisms",4),("intervals",2)))
    require(segs[0][2][0]*12<=D and segs[-1][2][1]*N>=V*D and
            all(a[2][1]==b[2][0] for a,b in zip(segs,segs[1:])), "small band gap")
    duals={r[0]:obstruction(r,polys) for r in source["obstructions"]}
    caps,lo,up,log2=trapezoid_enclosure()
    masks,mirror,spans=raster(enumerate(polys))
    survivors=[(i,p) for i,p in enumerate(polys) if i not in duals]
    shadow,_,_=raster(survivors)
    cells4=prism_cells(prisms)
    columns,cells,debits,watt,rev4,exp4=sweep(masks,mirror,cells4,caps)
    I,inner=inward(survivors)
    U=sum(debits.values())
    require(U<990000000 and I>Q and min(rev4,exp4)>0, "budget or prism recovery")
    theta,y,beta=F(229,10000),F(263,500),F(87,2000)
    require(F(21,40)*F(1,23)<theta<F(23,1000)<F(1,43) and y>F(21,40)
            and beta>F(1,23) and y*beta<theta,"strict transfer exponents")
    data=dict(short_endpoint=F(1,23),long_endpoint=F(21,40),theta_threshold=F(21,920),
              theta=theta,y=y,beta=beta,base_cutoff=F(V,N),mesh=F(1,N),quantum=Q,
              upper_units=U,inward_units=I,total_loss_upper=F(U,Q),retained_reference_lower=F(Q-U,Q),
              next_reciprocal=F(1,24),restricted_family_loss_lower=F(I,Q),
              analytic_estimates_in_kernel=False,polygons=len(polys),prisms=len(prisms),
              narrow_intervals=len(segs),heights=stats,blocked_whole_polygons=len(duals),
              obstruction_scalar_vectors=sum(x[-1] for x in duals.values()),
              generous_audit_time=AUDIT_TAU,outer_columns=len(columns),
              outer_runs=sum(len(r[-1]) for r in columns),raster_runs=len(spans),cells=cells,
              upper_units_by_mode=debits,negative_comparison_slack=F(watt,2*23*N),
              new_prism_cells=dict(reverse_composite=rev4,expanded=exp4),omega_caps_1e5=caps,
              independently_checked_four_group_cells=check_group_cells(masks,mirror,cells4),
              log_two_enclosure=log2,inward_rectangles=sum(len(r) for _,r in inner),
              cutoff_trials={str(F(c,N)):sum(sweep(masks,mirror,cells4,caps,c)[2].values()) for c in (32,33)})
    data["cutoff_trials"][str(F(V,N))]=U
    data["controlled_trials_upper_units"] = {
        "previous_flat_envelope": sum(sweep(masks,mirror,cells4,caps,cap_fn=flat_cap)[2].values()),
        "no_independent_four_factor_prisms": sum(sweep(masks,mirror,[],caps)[2].values()),
    }
    files=outputs(data,polys,prisms,segs,duals,masks,mirror,spans,columns,inner,shadow,lo,up)
    files[HERE/"results.json"]=json.dumps(data,sort_keys=True,indent=2,default=str)+"\n"
    return files,data


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verify",action="store_true",help="compare all recorded outputs without writing")
    args=p.parse_args()
    files,data=compute()
    for dest,content in files.items():
        if args.verify:
            require(dest.read_bytes()==content.encode(),f"mismatch in {dest.name}")
        elif not dest.exists() or dest.read_bytes()!=content.encode():
            dest.write_bytes(content.encode())
    print(f"1/23 loss <= {data['total_loss_upper']}; 1/24 fixed-family loss >= {data['restricted_family_loss_lower']}")


if __name__=="__main__":
    main()
