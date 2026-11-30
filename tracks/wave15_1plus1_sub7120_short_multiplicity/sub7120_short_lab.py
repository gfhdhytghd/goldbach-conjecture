#!/usr/bin/env python3
"""Exact finite certificates for the short-interval 1+1 analysis."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from math import isqrt
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results.json"
ROOT = ((Q(3, 10), Q(3, 10)), (Q(1, 3), Q(1, 3)), (Q(3, 10), Q(7, 20)))
CANDIDATES = ((Q(1, 10), Q(9, 85)), (Q(2, 21), Q(13, 133)), (Q(1, 11), Q(20, 209)))


def check(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def midpoint(p, q):
    return tuple((a + b) / 2 for a, b in zip(p, q))


def area(triangle):
    (x, y), (a, b), (c, d) = triangle
    return ((a-x)*(d-y) - (b-y)*(c-x)) / 2


def subdivide(triangle):
    p, q, r = triangle
    x, y, z = midpoint(p, q), midpoint(q, r), midpoint(r, p)
    children = ((p, x, z), (x, q, y), (z, y, r), (x, y, z))
    check(all(area(s) == area(triangle)/4 > 0 for s in children), "orientation or child area")
    # Directed interior edges must cancel. The boundary consists of six half-sides.
    edges = Counter((a,b) for s in children for a,b in zip(s, s[1:]+s[:1]))
    boundary = edges - Counter({(b,a): n for (a,b),n in edges.items()})
    check(boundary == Counter(zip((p,x,q,y,r,z),(x,q,y,r,z,p))), "subdivision boundary")
    return children


def triangle_data():
    cells = [("", ROOT)]
    for _ in range(2):
        cells = [(path + str(j), s) for path,t in cells for j,s in enumerate(subdivide(t))]
    low = high = Q(0)
    leaves = []
    for path,t in cells:
        triples = [(u,v,1-u-v) for u,v in t]
        check(all(Q(3,10) <= u <= v <= w for u,v,w in triples), "order domain")
        us, vs, ws = zip(*triples)
        a, b = min(us), min(vs)
        integrand_upper = 1/(a*b*(1-a-b))
        integrand_lower = 1/(max(us)*max(vs)*max(ws))
        lower, upper = area(t)*integrand_lower, area(t)*integrand_upper
        check(0 < lower <= upper, "integral bracket")
        low += lower
        high += upper
        leaves.append({"path":path, "vertices":t, "area":area(t), "mass_lower":lower, "mass_upper":upper})
    check(sum(row['area'] for row in leaves) == Q(1,1200), "triangle area")
    check(Q(19,20) < Q(103,108) < 1-2*high < 1-2*low < 1, "mean lower bound")
    return {"leaves":leaves, "raw_mean_interval":[1-2*high,1-2*low],
            "normalized_global_mean":Q(19,20), "twisted_mean_square":"unproved"}


def prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))


def factors(n):
    divisors = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            divisors.append(d)
            n //= d
        d += 1
    if n > 1:
        divisors.append(n)
    return divisors


def prime_mask(n):
    a = [True]*(n+1)
    a[:2] = [False,False]
    for p in range(2,isqrt(n)+1):
        if a[p]:
            a[p*p::p] = [False]*((n-p*p)//p+1)
    return a


def cutoff(y):
    z = 1
    while z**10 < y**3:
        z += 1
    return z


def weight_examples():
    examples = []
    for y in (100,1000,2500,8192):
        z = cutoff(y)
        mask = prime_mask(2*y)
        raw = []
        for n in range(y+1,2*y+1):
            fs = factors(n)
            rough = all(p >= z for p in fs)
            # Literal truncated sum, with a separate test of roughness on the quotient.
            sub = sum(all(n//p % l for l in range(2,z) if mask[l])
                      for p in range(z,isqrt(n)+1) if mask[p] and n%p == 0)
            b = int(rough)-sub
            check(b <= int(prime(n)) and (rough or b == 0), "pointwise minorant")
            if len(fs) <= 3 and rough:
                expected = 1 if len(fs)==1 else 1-len({p for p in fs if p*p<=n})
                check(b == expected, "multiplicity of repeated prime divisors")
            raw.append(b)
        total = sum(raw)
        check(total > 0, "finite normalization denominator")
        k = Q(19*y,20*total)
        check(k*total == Q(19*y,20), "normalized global mass")
        examples.append({"Y":y,"z":z,"sum":total,"histogram":dict(sorted(Counter(raw).items())),
                         "normalized_coefficient":k})
    return examples


def power_slacks(k, u, a):
    return (2*k*a-(1-u), 2*k*u-(1-a), 1+2*(k-1)*a-(2*k-1)*u)


def profile(sigma, cap):
    a = sigma/2
    # k0 is the only reciprocal band above the general-tail threshold u <= 2a.
    k0 = 1//cap
    lo = Q(1,k0+1)
    slacks = [power_slacks(k0,u,a) for u in (lo,cap)]
    check(lo <= cap <= Q(1,k0) and min(min(s) for s in slacks) >= 0, "boundary band")
    k1 = k0+1
    check(2*k1*a >= 1 and Q(1,k1)<=2*a and k1>=1, "infinite reciprocal tail")
    # For k>=k1, (k+1)u>=1, ku<=1 imply 2ku>=1 and
    # (2k-1)u=ku+(k-1)u <= 1+2(k-1)a.
    return {"sigma":sigma, "half_exponent":a, "short_prime_cap":cap,
            "first_k":k0, "first_closed_band":[lo,cap], "endpoint_slacks":slacks,
            "all_k_at_least":k1,
            "conditional_published_long":Q(21,40)*sigma,
            "conditional_Li_long":Q(13,25)*sigma}


def large_values():
    e = Q(1,2000)
    rows = []
    for a in (Q(1,22),Q(1,18)):
        for r in (Q(0),a):
            for sm,sv,sw in product((-1,1),repeat=3):
                m,v,w = Q(3,4)+sm*e,Q(9,16)+sv*e,Q(7,40)+sw*e
                bounds = (r+2*m-2*v, r+Q(18,5)*m-4*v, 1-a+Q(12,5)*m-4*v)
                rows.append([t+2*(v+w) for t in bounds])
    extrema = [max(x) for x in zip(*rows)]
    check(max(extrema) <= 2-Q(1,100), "all-q high-value cell")
    # At the most favorable a,r, degree 1 still fails, and degree >=2 has j/4>=1/2.
    a = Q(1,18)
    balanced = {}
    for j in (1,2,3,4,5,6):
        mv = max(Q(j,4),1-a-Q(j,4))
        gm = max(Q(j,4),Q(3*j,10),1-a-Q(3*j,10))
        check(min(mv,gm) >= Q(1,2), "balanced critical profile")
        balanced[j] = [mv,gm]
    return {"corner_count":len(rows),"upper_exponents":extrema,
            "balanced_classical_and_per_character_GM":balanced,"j_ge_2_lower_bound":"j/4",
            "balanced_box_status":"uncovered by this menu"}


def block_example():
    y, m, c = 240, 8, Q(1,10)
    mask = prime_mask(2*y)
    def available(u):
        return sum(mask[u+1:u+m+1]) >= c*m
    offsets = [list(range(y+offset,2*y-m+1,m)) for offset in range(m)]
    blocks = min(offsets,key=lambda starts:sum(not available(u) for u in starts))
    nu = {}
    for u in blocks:
        primes = [p for p in range(u+1,u+m+1) if mask[p]]
        if not available(u):
            continue
        for n in range(u+1,u+m+1):
            nu[n] = c*m/len(primes) if mask[n] else Q(0)
    bad = y-len(nu)
    check(bad <= sum(not available(u) for u in range(y,2*y-m+1))+2*m, "bad-block offset")
    check(all(0 <= v <= int(mask[p]) for p,v in nu.items()), "prime-only weights")
    energies = []
    for h in (11,29,63):
        energy = Q(0)
        for t in range(y+1,2*y+h):
            ns = range(max(y+1,t-h+1),min(t,2*y)+1)
            d = sum(n not in nu for n in ns)
            defect = sum((nu.get(n,0)-c for n in ns),Q(0))
            check(abs(defect) <= c*(2*m+d), "block boundary inequality")
            energy += defect*defect
        cap = 8*c*c*(y+h)*m*m + 2*c*c*h*h*bad
        check(energy <= cap, "principal-character energy")
        energies.append([h,energy,cap])
    return {"Y":y,"m":m,"c":c,"offset":blocks[0]-y,"missing_sites":bad,"energies":energies}


def mod_three():
    m,n,h = 60,90,13
    aa = [a for a in range(m,11*m//10+1) if a%3==1]
    bb = [b for b in range(n,11*n//10+1) if b%3==1]
    coeff = Counter(a*b for a in aa for b in bb)
    check(all(v%3==1 for v in coeff), "nonprincipal twist")
    y = m*n
    vals = [sum(coeff[k] for k in range(t-h+1,t+1)) for t in range(y+1,2*y+h)]
    check(sum(vals)==h*len(aa)*len(bb) and sum(vals)**2<=len(vals)*sum(v*v for v in vals),
          "mod-three energy")
    return {"lengths":[m,n],"h":h,"pairs":len(aa)*len(bb),"energy":sum(v*v for v in vals)}


def prime_pair_example():
    x,h,y = 2100,140,70
    ns = [n for n in range(x+1,x+h+1) if n%2==0]
    mask = prime_mask(x+h)
    counts = [sum(mask[p] and mask[n-p] for p in range(y+1,2*y+1)) for n in ns]
    s1,s2 = sum(counts),sum(k*k for k in counts)
    t = s1//(2*len(ns))
    check(t>0, "finite threshold")
    B = (s2+len(ns)*t*t-1)//(len(ns)*t*t)
    rich = sum(k>=t for k in counts)
    check(2*t*len(ns)<=s1 and s2<=B*len(ns)*t*t and len(ns)<=B*rich,"finite two-moment implication")
    return {"X":x,"H":h,"Y":y,"even_targets":len(ns),"first":s1,"second":s2,"t":t,"B":B,"rich":rich}


def encode(x):
    if isinstance(x,Q):
        return str(x)
    if isinstance(x,(list,tuple)):
        return [encode(v) for v in x]
    if isinstance(x,dict):
        return {str(k):encode(v) for k,v in x.items()}
    return x


def calculate():
    return encode({"format":1,"target":"two genuine primes with Y < p <= 2Y",
        "all_but_oH_below_one_ninth":"not proved",
        "cubature":triangle_data(),"arithmetic_checks":weight_examples(),
        "prime_factor_profiles":[profile(s,c) for s,c in CANDIDATES],
        "large_values":large_values(),"principal_block_example":block_example(),
        "nonprincipal_twist_example":mod_three(),"prime_pair_example":prime_pair_example(),
        "positive_proportion_thresholds":{"published":Q(21,40)*Q(1,20),
            "Li_long_and_Jia_short":Q(13,25)*Q(1,20),"Li_long_and_Li_short":Q(13,25)*Q(2,43)}})


def verify_lean_inventory():
    """Compare the Std-only audit with the live declaration table by defining module."""
    name = "Sub7120ShortGoldbach1Plus1"
    package = HERE.parents[1] / "lean" / name
    audit = (package / "VerifyAxioms.lean").read_text()
    entries = [prefix+short.rstrip("*")
               for prefix,names in re.findall(r'^  trackRefs "([^"]+)" "([^"]+)"',audit,re.M)
               for short in names.split()]
    entries += re.findall(r'^diagnoseDecl "([^"]+)"',audit,re.M)
    check(len(entries) == len(set(entries)), "duplicate inventory entry")
    # This query uses the compiler frontend for introspection outside the package.
    query = """import Sub7120ShortGoldbach1Plus1
import Lean
open Lean in
run_cmd do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`Sub7120ShortGoldbach1Plus1).isPrefixOf m do continue
    for ax in ← collectAxioms n do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "{n} uses {ax}"
    IO.println s!"{n} {m}"
"""
    cmd = ["systemd-run","--user","--scope","-p","MemoryMax=12G","env",
           "PATH="+str(Path.home()/".elan/bin")+":"+os.environ["PATH"],
           "LEAN_NUM_THREADS=1","OPENBLAS_NUM_THREADS=1","lake","env","lean","--stdin"]
    run = subprocess.run(cmd,cwd=package,input=query,text=True,capture_output=True)
    check(run.returncode == 0,run.stderr+run.stdout if run.returncode else "")
    live = dict(line.split() for line in run.stdout.splitlines())
    check(set(entries)==live.keys(), "audit inventory differs from compiler environment")
    source_modules = {".".join(p.relative_to(package).with_suffix("").parts)
                      for p in (package/name).rglob("*.lean")}
    check(set(live.values())==source_modules,"source module missing from the audit")
    print(f"Audited {len(live)} declarations in {len(source_modules)} modules against the live kernel inventory.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--verify", action="store_true")
    group.add_argument("--write", action="store_true")
    group.add_argument("--verify-lean-inventory", action="store_true")
    args = parser.parse_args()
    if args.verify_lean_inventory:
        verify_lean_inventory()
        return
    result = calculate()
    if args.write:
        RESULTS.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    else:
        check(json.loads(RESULTS.read_text()) == result, "stored certificate differs from recomputation")
    print("Verified 16 rational leaves, 3 exponent profiles, 32 large-value corners and finite prime witnesses.")
    print("Raw mean lower bound:",result["cubature"]["raw_mean_interval"][0])
    print("All-modulus short-side minorant below 1/9: unproved.")


if __name__ == "__main__":
    main()
