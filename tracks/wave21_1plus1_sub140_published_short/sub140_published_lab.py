"""AO8. Recompute the rational comparison-sieve certificate from its witness polygons."""

import argparse
import json
import re
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = HERE.parents[1] / "lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1"
N, Z, V, STEP, CSTEP, Q = 4096, 2, 391, 8, 32, 10**9
TAU, TICKS = F(21, 22), 512
INNER_SIZE = 82
MODES = 32


def require(condition, why):
    if not condition:
        raise ValueError(why)


def ceildiv(a, b):
    return -(-a // b)


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def decode(code):
    return (code//4096, code//256 % 16, code//16 % 16), code % 16


def value_bound(method, l, r):
    if method == 0:
        return F(0)
    if method == 1:
        return min(r, r-TAU+l)
    if method == 2:
        return min(r, (r-TAU+2*l)/3)
    if method == 3:
        return min(r, r/2+l/5, (r-TAU)/2+4*l/5)
    require(4 <= method <= 6, "unknown scalar estimate")
    h = method - 2
    return min(r, (r-TAU+2*l)/(3-F(1,h)), (r-TAU)/(4*h)+l/2)


def read_profiles():
    text = (LIB / "Polygons.lean").read_text()
    blocks = re.findall(r"def shape[0-9]+ : List \(List Nat\) :=\n(\[.*?\n\])", text, re.S)
    rows = [row for block in blocks for row in json.loads(block)]
    polygons, methods = [], Counter()
    endpoints = pieces = 0
    min_ratio = None
    for row in rows:
        size = row[0]
        coords = row[1:2*size+1]
        poly = list(zip(coords[::2], coords[1::2]))
        require(len(poly) >= 3 and all(min(x,y,N-x-y)>0 for x,y in poly), "length simplex")
        for (a,b),(c,d) in zip(poly, poly[1:]+poly[:1]):
            sides = [(c-a)*(y-b)-(d-b)*(x-a) for x,y in poly]
            require(min(sides)>=0 and max(sides)>0, "convex polygon orientation")
        proof = row[2*size+1:]
        old = 0
        for j in range(0, len(proof), 4):
            end, *codes = proof[j:j+4]
            require(old < end <= TICKS and len(codes)==3, "height interval")
            mon, use = zip(*(decode(code) for code in codes))
            A, B, C = mon
            cols = [cross(B,C),cross(C,A),cross(A,B)]
            det = dot(A,cols[0])
            require(det!=0, "singular basis")
            weights = [F(sum(col),det) for col in cols]
            require(min(weights)>=0 and all(dot(weights,col)==1 for col in zip(*mon)),
                    "fractional dual cover")
            if old==0:
                require(all(w==0 or m<=2 for w,m in zip(weights,use)), "small-R log losses")
            for x,y in poly:
                lengths = [F(dot(k,(x,y,N-x-y)),N) for k in mon]
                for tick in (old,end):
                    r = TAU*tick/TICKS
                    tot = dot(weights,[value_bound(m,l,r) for m,l in zip(use,lengths)])
                    require(tot>r if tick else tot>=0, "height endpoint at polygon vertex")
                    if tick:
                        ratio = (tot-r)/r
                        min_ratio = ratio if min_ratio is None else min(min_ratio, ratio)
                    endpoints += 1
            methods.update(m for m,w in zip(use,weights) if w)
            old=end
            pieces+=1
        require(old==TICKS, "missing high-frequency interval")
        polygons.append(poly)
    return polygons, dict(polygons=len(polygons),vertices=sum(map(len,polygons)),
                          time_intervals=pieces,vertex_endpoint_checks=endpoints,
                          min_positive_relative_slack=min_ratio,method_uses=dict(methods))


def vertical_span(poly, x):
    """Integer y at this x in the closed convex polygon. All vertices have mesh N."""
    lo, hi = 0, N
    for (a,b),(c,d) in zip(poly, poly[1:]+poly[:1]):
        dx, dy = c-a, d-b
        if dx>0:
            lo=max(lo,b+ceildiv(dy*(x-a),dx))
        elif dx<0:
            hi=min(hi,b+dy*(x-a)//dx)
        elif dy*(x-a)>0:
            return 1, 0
    return lo,hi


def density(cl, ql, qu):
    """Upper bound for omega(c/q) for c/q >= 1. Jia, proof of Lemma 20."""
    den = max(ql, cl)
    if qu >= den:
        return 1, 1
    if qu*125 <= 71*den:
        return 71, 125
    return qu, den


def inner_rows():
    rows = []
    count = 0
    for low in range(0, N+1, CSTEP):
        high = low+CSTEP+2*Z
        prefix = [0]
        for i in range(INNER_SIZE):
            r=V+i*STEP
            units=0
            for j in range(i+1):
                t=V+j*STEP
                if r+2*t >= high:
                    break
                num,den=density(low-r-t-2*STEP,t,t+STEP)
                units+=ceildiv(Q*STEP**2*N*num, r*t**2*den)
                count+=1
            prefix.append(prefix[-1]+units)
        rows.append(prefix)
    return rows,count


def sheet_bounds(x, y, end, sheet):
    # u and v are the lower/upper fixed prime lengths, c and C the rough residual.
    largest_min = N-x-Z-end
    largest_max = N-x-y
    if sheet==0:
        return y, end, largest_min, largest_max
    return largest_min, largest_max, y, end


def watt(mode, x, y, end, sheet):
    p,P,c,C=sheet_bounds(x,y,end,sheet)
    if mode==0:
        return True
    if mode==1:
        return p >= N//2
    i,j,k=(mode-2)//9,(mode-2)//3%3,(mode-2)%3
    if i>2:
        return False
    q=x+Z
    R=min(2*q,C)
    f=2*i*P+2*j*q+k*R
    e=4*(P+q)+2*R-f
    return max(42*N,22*e)+max(42*N,44*f+21*N)<88*N


def costs(table,x,y,sheet):
    p,_,c,C=sheet_bounds(x,y,y+Z,sheet)
    num,den=density(c,x,x+Z)
    outer=ceildiv(Q*Z**2*N*num, p*x*x*den)
    i=max(0,ceildiv(min(2*(x+Z),C)-2*V, 2*STEP))
    require(i<=INNER_SIZE, "four-step lookup exceeds map")
    four=ceildiv(Z*Z*table[c//CSTEP][i], p*x)
    return outer,four


def check_watt_runs(strips):
    """Recompute (6) directly in unscaled rational exponents for each run."""
    slacks = []
    for column, strip in enumerate(strips):
        x = V//Z*Z + Z*column
        low = x
        for high, code in zip(strip[::2], strip[1::2]):
            if code < 1024:
                for sheet, mode in enumerate(divmod(code, MODES)):
                    if mode < 2:
                        continue
                    _, p, _, c = sheet_bounds(x, low, high, sheet)
                    q = F(x+Z, N)
                    lengths = (F(p, N), q, min(q, F(c, 2*N)))
                    a, b = divmod(mode-2, 9)
                    j = (a, b//3, b%3)
                    f = dot(j, lengths)
                    e = dot([2-i for i in j], lengths)
                    slack = 2-max(TAU, e)-max(TAU, 2*f+TAU/2)
                    require(slack > 0, "Watt upper vertex")
                    slacks.append(slack)
            low = high
    min_slack = min(slacks)
    rho = min(min_slack/4, (1-TAU)/8)
    require(2*rho < min_slack and F(1,2)+rho < (2-TAU)/2,
            "common fundamental-lemma level")
    return dict(checked_run_sheets=len(slacks), minimum_slack=min_slack,
                available_level_exponent=rho)


def sweep(polygons, table):
    strips,totals,cells = [],Counter(),Counter()
    recovery = 0
    for x in range(V//Z*Z, N//3+1, Z):
        # Each listed interval covers both vertical faces of every selected cell.
        spans=[]
        for idx,poly in enumerate(polygons):
            a,b=vertical_span(poly,x)
            c,d=vertical_span(poly,x+Z)
            low=max(x,ceildiv(max(a,c),Z)*Z)
            high=min(b,d)
            if low+Z<=high:
                spans.append((low,high//Z*Z,idx))
        row=[]
        y=x
        while x+2*y<N:
            direct=max(((hi,idx) for lo,hi,idx in spans if lo<=y<hi), default=None)
            if direct:
                end,idx=direct
                end=min(end, x+Z*ceildiv(N-3*x,2*Z))
                row.extend((end,1024+idx))
                cells["direct_rectangles"]+=1
                cells["direct_mesh_cells"]+=(end-y)//Z
                for j in range(y,end,Z):
                    if x<V or x+Z>j or x+Z+2*(j+Z)>N:
                        continue
                    for sheet in (0,1):
                        p,P,c,C=sheet_bounds(x,j,j+Z,sheet)
                        if P<=N//2:
                            recovery+=Q*Z**2*N//((x+Z)*(j+Z)*(N-x-j))
                            cells["positive_sheet_lower_bounds"]+=1
                y=end
                continue
            actions=[]
            for sheet in (0,1):
                if watt(1,x,y,y+Z,sheet):
                    actions.append(1)
                    continue
                outer,four=costs(table,x,y,sheet)
                act=0
                if four<outer:
                    act=next((m for m in range(2,29) if watt(m,x,y,y+Z,sheet)),0)
                actions.append(act)
            mode=actions[0]*MODES+actions[1]
            # A run can share the same admissibility witness over its entire rectangle.
            if len(row)>=2 and row[-1]==mode:
                start=row[-4] if len(row)>=4 else x
                if all(watt(m,x,start,y+Z,s) for s,m in enumerate(actions)):
                    row[-2]=y+Z
                else:
                    row.extend((y+Z,mode))
            else:
                row.extend((y+Z,mode))
            for sheet,m in enumerate(actions):
                if m==1:
                    continue
                outer,four=costs(table,x,y,sheet)
                label="four_step" if m>=2 else "two_step"
                totals[label]+=four if m>=2 else outer
                cells[label]+=1
            y+=Z
        strips.append(row)
    return strips,totals,cells,recovery


def lean_lists(name,rows):
    """Small chunks keep elaboration and independent kernel replay bounded."""
    chunks=[]
    for i in range(0,len(rows),8):
        lines=[json.dumps(row,separators=(',',', ')) for row in rows[i:i+8]]
        chunks.append(f"def {name}{i//8} : List (List Nat) :=\n[\n  "+",\n  ".join(lines)+"\n]\n")
    return "\n".join(chunks)


def compute():
    polys, heights=read_profiles()
    inner,inner_n=inner_rows()
    strips,cost,counts,recovery=sweep(polys,inner)
    total=sum(cost.values())
    require(total<Q and F(Q-total,Q)>F(1,100), "positive density margin")
    s=F(1,22)
    require(F(V,N)<(1+18*s)/19 and F(21,40)*s==F(21,880)<F(26,1075)<F(1,40),
            "endpoints")
    # Lemmas 16 and 17 in BHP, locally at the proposed exponent.
    b=F(1049,2000)
    slack16=(3*b-1)/2-(F(1,3)-(2*b-1))
    slack17=(3*b-1)/2-((2-2*b)/3-(2*b-1))
    require(min(slack16,slack17)>0,"BHP local slacks")
    data=dict(short_endpoint=s, long_exponent=F(21,40), strict_product=F(21,880),
              example_theta=F(3,125), base_cutoff=F(V,N), typeII_cutoff=(1+18*s)/19,
              analytic_inputs_formalized=False, heights=heights, watt=check_watt_runs(strips),
              outer_mesh=F(Z,N),
              inner_mesh=F(STEP,N), inner_c_step=F(CSTEP,N), quantum=Q,
              inner_cell_bounds=inner_n, outer_strips=len(strips),
              strip_runs=sum(len(row)//2 for row in strips), cells=dict(counts),
              discarded_mass_upper={k:F(v,Q) for k,v in cost.items()},
              direct_prime_residual_mass_lower_already_retained=F(recovery,Q),
              total_loss_upper=F(total,Q), retained_reference_lower=F(Q-total,Q),
              bhp_local_only=dict(b=b,lemma16_slack=slack16,lemma17_slack=slack17,
                                  numerical_long_improvement_certified=False))
    lean="import Init\n\nnamespace Sub140PublishedShort1Plus1.Certificate\n\n"
    lean+=lean_lists("inner",inner)+"\n"+lean_lists("strips",strips)
    lean+="\nend Sub140PublishedShort1Plus1.Certificate\n"
    return data,lean


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify",action="store_true")
    args=parser.parse_args()
    data,lean=compute()
    outputs=[(HERE/"results.json",json.dumps(data,sort_keys=True,indent=2,default=str)+"\n"),
             (LIB/"LedgerData.lean",lean)]
    for dest,content in outputs:
        if args.verify:
            require(dest.read_bytes()==content.encode(),f"mismatch in {dest.name}")
        elif not dest.exists() or dest.read_bytes() != content.encode():
            dest.write_bytes(content.encode())
    print(f"Certified loss <= {data['total_loss_upper']}, threshold {data['strict_product']} (strict).")


if __name__=="__main__":
    main()
