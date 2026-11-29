#!/usr/bin/env python3
"""Rational certificates for prime detection in the Ford--Maynard comparison model.

Run with --verify to recompute all local results. The Track N endpoint is a cited
input; --replay-track-n also runs its original (much slower) certificate checker.
"""
import argparse
import itertools
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate
import json
from math import ceil, comb, factorial, floor
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TRACK_N = ROOT.parent / "wave3_critical_bilinear_threshold"
LEVELS = tuple(map(Q, ("1/2", "4/7", "3/5", "2/3", "3/4", "4/5", "9/10")))
HALF = Q(1, 2)


# Read-only imports. Bytecode stays out of the reference tracks.
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT.parent / "wave2_harman_lp_duality"))
from harman_lp_solver import FactorGrid, packing_lp

def require(test, message):
    if not test:
        raise ValueError(message)


def encode(x):
    if isinstance(x, Q):
        return str(x)
    if isinstance(x, dict):
        return {k: encode(v) for k, v in x.items()}
    if isinstance(x, (tuple, list)):
        return [encode(v) for v in x]
    return x


def fm_colours(delta, last_n):
    """Finite part of the exact ASYMPTOTIC (coefficient one) hitting criterion."""
    m = floor(1 / delta)
    yield {min(h * delta, 1 - h * delta) for h in range(1, m + 1) if h * delta < 1}
    for n in range(m + 1, last_n + 1):
        yield {Q(j, n) for j in range(1, n // 2 + 1)}


def shortest_cover(colours):
    """Minimum width on the real line; ties choose the smallest left endpoint."""
    marks = sorted((t, i) for i, colour in enumerate(colours) for t in colour)
    counts = Counter()
    first = 0
    best = (1, 0, 1)
    for right, i in marks:
        counts[i] += 1
        while len(counts) == len(colours):
            left, key = marks[first]
            best = min(best, (right - left, left, right))
            counts[key] -= 1
            if not counts[key]:
                del counts[key]
            first += 1
    return best


def full_phase(gamma):
    d = 1 - gamma
    m = floor(1 / d)
    odd = m + 1 + ((m + 1) % 2 == 0)
    end = min(Q(odd - 1, 2 * odd), max(next(fm_colours(d, m))))
    terminal = m + 1
    while True:
        colours = list(fm_colours(d, terminal))
        w, a, b = shortest_cover(colours)
        if w * (terminal + 1) >= 1:
            break
        terminal += 1
    # Independent exclusion: given any covering interval its left endpoint can
    # be tightened to the smallest retained mark. Check every such endpoint.
    for left in set.union(*colours):
        options = [min((v for v in colour if v >= left), default=2) for colour in colours]
        require(max(options) - left >= w, "shorter full-asymptotic window")
    representatives = [min(v for v in s if a <= v <= b) for s in colours]
    require(HALF - end <= d / 2, "anchored prefix bound")
    return {"anchored_a": end, "anchored_width": HALF - end,
            "optimal_window": [a, b], "optimal_width": w, "last_n": terminal,
            "representatives_delta_then_n": representatives}


@cache
def upper_cap(rank):
    """Largest possible negative part of the auxiliary composite density."""
    onto = [0] * (rank + 1)
    onto[0] = 1
    for k in range(1, rank + 1):
        for j in range(k, 0, -1):
            onto[j] = j * (onto[j] + onto[j-1])
        onto[0] = 0
    return max((2 ** (j - 3) - 1) * Q(onto[j], j**rank)
               for j in range(4, rank + 1, 2))


def cap_probability(k, c):
    """Exact volume fraction of a uniform simplex with every entry below c."""
    return sum(((-1)**j * comb(k, j) * max(0, 1 - j*c)**(k-1)
                for j in range(min(k, floor(1/c)) + 1)), Q(0))


def strip_slope(k):
    return (k - 1) * comb(k, k // 2)


def cycle_zero(gamma):
    """Construct one signed cycle mixture; its radius works at EVERY placement."""
    d = 1 - gamma
    options = []
    for h in range(max(4, floor(2 / d) + 1), ceil(8/d) + 5):
        scale = 1 / upper_cap(h)
        options.append((Q(3, 4) * scale * cap_probability(h, d/2), h, scale))
    aux_credit, h, scale = max(options)
    aux_slope = Q(3, 4) * scale * strip_slope(h)
    best = Q(0)
    k = 2
    while True:
        k += 1
        occupancy = 1 - 3*Q(2, 3)**k + 3*Q(1, 3)**k
        debit = cap_probability(k, d) / occupancy + aux_credit
        slope = Q(strip_slope(k)) / occupancy + aux_slope
        radius = (debit - 1) / slope
        if radius > best:
            best, base_rank = radius, k
        # Future occupancy increases and strip_slope increases.
        if best * strip_slope(k) > 1/occupancy + aux_credit - 1:
            break
    # Choose an interior dyadic value, leaving room to smooth *all* faces.
    exponent = max(1, best.denominator.bit_length() - best.numerator.bit_length())
    while Q(1, 2**exponent) >= best:
        exponent += 1
    w = Q(1, 2**exponent)
    k = base_rank
    occupancy = 1 - 3*Q(2, 3)**k + 3*Q(1, 3)**k
    margin = (cap_probability(k, d) - strip_slope(k)*w)/occupancy + (
        Q(3, 4)*scale*(cap_probability(h, d/2) - strip_slope(h)*w)) - 1
    def smoothing_loss(n):
        return 3*n*(n-1) + 2*strip_slope(n)
    loss = smoothing_loss(k)/occupancy + Q(3, 4)*scale*smoothing_loss(h)
    eta = min(d/8, margin/(2*loss))
    require(eta > 0 and margin - eta*loss > 0, "no room for smoothing")
    return {"base_rank": k, "aux_rank": h, "aux_scale": scale, "base_scale": 1/occupancy,
            "dyadic_exponent": exponent, "width": w, "rough_cutoff": eta,
            "prime_overshoot_lower": margin-eta*loss}


def triple_cover(mesh, steps):
    """Inner 3-simplex cells, uniformly over all placements of width steps/mesh."""
    scale = 10**14
    lost = [0] * (mesh//2 + 2)
    total = 0
    for r in (1, 2):
        for i in range(1, (mesh-r)//3+1):
            for j in range(max(i, mesh-r-i-mesh//2+1), (mesh-r-i)//2+1):
                k = mesh-r-i-j
                if k+1 > mesh//2:
                    continue
                mult = 6 if i == k else 2 if i == j or j == k else 1
                mass = scale*mesh // (2*mult*(i+1)*(j+1)*(k+1))
                total += mass
                last = -1
                # l=floor(mesh*a), so the window lies in [l,l+steps+1]/mesh.
                for v in (i, j, k):
                    lo = max(0, last+1, v-steps-1)
                    hi = min(mesh//2, v+1)
                    if lo <= hi:
                        lost[lo] += mass
                        lost[hi+1] -= mass
                    last = hi
    billed = list(accumulate(lost))[:mesh//2+1]
    bound = Q(total - max(billed), scale)
    require(2*bound > 1, "triple witness underfunded")
    return {"mesh": mesh, "width_steps": steps, "width": Q(steps, mesh),
            "mass_floor_scale": scale, "triple_mass_lower_all_placements": bound,
            "worst_left_bin": billed.index(max(billed))}


def track_n_inputs():
    d = json.loads((TRACK_N / "results.json").read_text())
    a, z = map(Q, d["threshold_bracket"])
    v = Q(d["positive"]["bound"]["C_lower"])
    require(v > 0 and Q(d["zero"]["bound"]["before_prime_clipping_upper"]) < 0,
            "Track N endpoint signs")
    return a, z, v


def kernel(rows,n):
    """Parameterize a homogeneous rational system by its free coordinates."""
    rows=[[Q(a) for a in row] for row in rows]
    pivot=[]
    for j in range(n):
        k=len(pivot)
        idx=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if idx is None: continue
        rows[k],rows[idx]=rows[idx],rows[k]
        a=rows[k][j]
        rows[k]=[t/a for t in rows[k]]
        for i,row in enumerate(rows):
            if i!=k and row[j]:
                v=row[j]
                rows[i]=[t-v*z for t,z in zip(row,rows[k])]
        pivot.append(j)
    free=[i for i in range(n) if i not in pivot]
    return [[(Q(i==j) if i in free else -rows[pivot.index(i)][j]) for j in free] for i in range(n)]

def joint(g,lev,t):
    """Optimize both directional moment systems in symmetric nullspace coordinates."""
    blind,marks =g.system(lev,t,t)
    K=kernel([[g.rows[i][j] for j in blind] for i in marks],len(blind))
    d=len(K[0]); ns=range(d); pairs=list(itertools.combinations_with_replacement(ns,2))
    ref=[g.reference[j] for j in blind]
    def feature(i,j):
        return [K[i][s]*K[j][t]+(K[i][t]*K[j][s] if s!=t else 0) for s,t in pairs]
    p=blind.index(g.atoms.index((g.length,)))
    feats=[]; c0=[]
    for i,j in itertools.combinations_with_replacement(range(len(blind)),2):
        f=feature(i,j)
        if any(f):
            feats.append(f);c0.append(ref[i]*ref[j])
    obj=feature(p,p)
    if not any(obj): return Q(1),d,{}
    z,lam=packing_lp([[-x for x in f]+f for f in feats],c0,[-x for x in obj]+obj)
    v=ref[p]**2-sum(l*x for l,x in zip(lam,c0))
    return v,d,{"z":[z[i]-z[i+len(pairs)] for i in range(len(pairs))],
                "lam":{str(i):x for i,x in enumerate(lam) if x}}


def partition_key(p):
    return " ".join(map(str,p))

def grid_certificates():
    grid = FactorGrid(10)
    samples = []
    for cutoff, split in ((5, 3), (6, 3), (5, 5), (6, 5)):
        cert = grid.solve(cutoff, split, split)
        samples.append({"cutoff":cutoff,"split":split,"minimum":cert["value"],
            "delta":{partition_key(grid.atoms[int(j)]):v for j,v in cert["delta"].items()},
            "price":{partition_key(grid.patterns[int(i)]):v for i,v in cert["y"].items()}})
    value, dim, symmetric_cert = joint(grid,5,3)
    # Compact independent joint certificate. The nonnegative surplus q has four terms.
    q = {(2,2,2,2,2):6, (2,2,2,4):1, (4,6):1, (5,5):1}
    blind, marks = grid.system(5,3,3)
    A = [[grid.rows[i][j] for j in blind] for i in marks]
    K = kernel(A,len(blind))
    c = [int(grid.atoms[j]==(10,)) for j in blind]
    slack = [q.get(grid.atoms[j],0) for j in blind]
    # Find y with A^T y=c+q by computing a relation ending in coefficient -1.
    eq = [[row[i] for row in A]+[v+w] for i,(v,w) in enumerate(zip(c,slack))]
    relations = kernel(eq,len(marks)+1)
    col = next(i for i,v in enumerate(relations[-1]) if v)
    prices = [-row[col]/relations[-1][col] for row in relations[:-1]]
    require(all(sum(y*row[i] for y,row in zip(prices,A))==v+w
                for i,(v,w) in enumerate(zip(c,slack))),"upper price on blind atoms")
    params = list(map(Q,("-211/640","-5/12","-1/5","219/320")))
    direction = [sum(x*y for x,y in zip(k,params,strict=True)) for k in K]
    ref = [grid.reference[j] for j in blind]
    require(all(abs(t)<=r for t,r in zip(direction,ref)), "signed capacity")
    require(all(sum(t*z for t,z in zip(direction,row))==0 for row in A),"kernel moments")
    margin = sum(v*r for v,r in zip(slack,ref))
    require(margin==direction[blind.index(grid.atoms.index((10,)))]==Q(219,320)
            and value==1-margin**2==Q(54439,102400),"joint price")
    return {"grid_size":10,"one_dimensional":samples,
            "joint_conditional": {"cutoff":5,"split":3,"nullity":dim,"minimum":value,
                "reference_prime_atom":1, "surplus_mass":margin,
                "surplus":{partition_key(p):v for p,v in q.items()},
                "upper_price":{partition_key(grid.patterns[i]):v for i,v in zip(marks,prices) if v},
                "signed_direction":{partition_key(grid.atoms[j]):v for j,v in zip(blind,direction) if v},
                "symmetric_lp":symmetric_cert}}

def solve():
    a_n, z_n, v_n = track_n_inputs()
    triples = triple_cover(2000, 43)
    rows = []
    for gamma in LEVELS:
        full = full_phase(gamma)
        cycle = cycle_zero(gamma)
        anchored = min((HALF-a_n, a_n, v_n, "Track N and Type I monotonicity"),
                       (full["anchored_width"], full["anchored_a"], Q(1), "FM 2.2"))
        candidates = [(anchored[0], anchored[1], HALF, anchored[3]),
                      (full["optimal_width"], *full["optimal_window"], "FM 2.2")]
        pos = min(candidates)
        universal = cycle["width"]
        if gamma == HALF:
            universal = max(universal, triples["width"])
        za = max(universal, HALF-z_n if gamma == HALF else Q(0))
        rows.append({"gamma": gamma, "fundamental_min_arity": floor(1/(1-gamma))+1,
                     "balanced_odd_seed_eligible_before_window":
                         {str(j): Q(1,j) < 1-gamma for j in (3,5,7)},
                     "coefficient_one_phase": full, "uniform_zero_cycle": cycle,
                     "anchored_positive_width_bounds": [za, anchored[0]],
                     "anchored_a_star_bounds": [anchored[1], HALF-za],
                     "anchored_positive_certificate": {"window": [anchored[1],HALF],
                         "coefficient_lower": anchored[2], "source": anchored[3]},
                     "free_positive_width_bounds": [universal, pos[0]],
                     "free_positive_certificate": {"window": pos[1:3], "source": pos[3]},
                     "exact_positive_threshold_determined": False})
    # Li's Theorem 1.4 concerns a specific Diophantine sequence. Its window
    # is a literature comparison, not a bound on the universal FM constant.
    application = {"gamma": Q(59, 87), "window": [Q(28, 87), Q(31, 87)],
                   "width": Q(1, 29), "source": "Li, Theorem 1.4, arXiv:2504.13195",
                   "scope": "primes satisfying the Diophantine approximation in Theorem 1.1"}
    return encode({"finite_partition_models":grid_certificates(),
                   "model": "FM arithmetic comparison; closed exponent windows, two true primes after specialization",
                   "uniform_triple_zero_at_half": triples, "levels": rows,
                   "cited_application": application})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verify", action="store_true")
    p.add_argument("--replay-track-n", action="store_true")
    args = p.parse_args()
    if args.replay_track_n:
        subprocess.run([sys.executable, "-B", str(TRACK_N/"critical_threshold.py"),
                        "--verify", str(TRACK_N/"results.json")], check=True)
    result = solve()
    path = ROOT / "results.json"
    if args.verify or args.replay_track_n:
        require(json.loads(path.read_text()) == result, "results.json mismatch")
    else:
        path.write_text(json.dumps(result, indent=2) + "\n")
    for row in result["levels"]:
        print(row["gamma"], row["anchored_positive_width_bounds"],
              row["free_positive_width_bounds"], "ranks",
              row["uniform_zero_cycle"]["base_rank"], row["uniform_zero_cycle"]["aux_rank"])


if __name__ == "__main__":
    main()
