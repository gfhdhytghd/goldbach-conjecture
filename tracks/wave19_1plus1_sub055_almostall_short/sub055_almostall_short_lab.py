"""Exact certificates for the five-factor sieve and short-window transfer.

Run with --verify to compare every field against the checked-in certificate.
With --write the verifier regenerates that file. No external libraries.
"""

import argparse
import json
import os
import re
import subprocess
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import ceil, comb, factorial, floor, isqrt, prod
from pathlib import Path


RESULT = Path(__file__).with_name("results.json")
ALPHA = F(9, 50)
RHO = 1 - 5 * ALPHA
MESH = 10
SCALE = 6000
ROUNDING = 10**15
VECTOR_ALPHA = F(1999, 10000)
VECTOR_RATIO = (1-5*VECTOR_ALPHA)/RHO
VECTOR_ROUNDING = 10**25
DEPTHS = (F(1, 24), F(1, 18))
DELTA = F(1, 10000)


def require(test, label):
    if not test:
        raise ValueError(label)


def coordinates(v):
    """Affine map from the order chamber 0 <= v1 <= ... <= v4 <= 10."""
    ends = (0, *v, MESH)
    t = ALPHA
    answer = []
    for j in range(5):
        t += RHO * F(ends[j + 1] - ends[j], MESH * (5 - j))
        answer.append(t)
    return tuple(answer)


def coordinate_hulls(bins):
    # Affinity and the order-simplex structure for each run of equal bins
    # imply that all polytope vertices are ordered corners of this box.
    corners = list(product(*[(i, i + 1) for i in bins]))
    exact = [coordinates(v) for v in corners if tuple(sorted(v)) == v]
    require(all(sum(t) == 1 and tuple(sorted(t)) == t for t in exact), "ordered factors")
    # Bound each affine coordinate on the ambient box, then impose t >= alpha.
    ambient = list(map(coordinates, corners))
    lower = tuple(max(ALPHA, min(vals)) for vals in zip(*ambient))
    upper = tuple(max(vals) for vals in zip(*ambient))
    require(all(0 < lo <= t[j] <= hi for t in exact
                for j, (lo, hi) in enumerate(zip(lower, upper))), "vertex enclosure")
    return lower, upper


def exponent_budgets(test, a, r, m, grouped, total):
    """Unnormalised raw heights. The returned exponent must be < 2."""
    if test == "GM":
        terms = (r + 2*m - 2*grouped, r + F(18, 5)*m - 4*grouped,
                 1 - a + F(12, 5)*m - 4*grouped)
    elif test == "CGL":
        require(3*m > 2*(1-a), "CGL length, with a strict margin")
        terms = (2*m - 2*grouped, (1-a)/2 + 3*m - 4*grouped,
                 1-a+r/3 + 2*m - 4*grouped, 1-a+F(12, 5)*m-4*grouped)
    elif test == "Jutila":
        gap = m - grouped
        terms = (2*gap, 2*(1-a+4*gap-2*m), 1-a+16*gap-4*m)
    else:
        raise ValueError(test)
    return tuple(term + 2*total for term in terms)


@lru_cache(None)
def region_bounds(test, count, lo, hi):
    slope = F(4, 5) if test == "Jutila" else F(3, 4)
    maxima = []
    for a in DEPTHS:
        rmax = F(1, 400) if test == "GM" else a
        for r, m, sg, sr in product((F(0), rmax), (lo, hi), (-1, 1), (-1, 1)):
            err = (count-1)*sg*DELTA
            terms = exponent_budgets(test, a, r, m, slope*m + err, slope+err+sr*DELTA)
            maxima.append(terms)
    result = tuple(map(max, zip(*maxima)))
    require(max(result) < 2, f"no strict {test} saving")
    return result


def geometry():
    cells = []
    upper_ticks = lower_ticks = permutations = 0
    vector_lo = vector_hi = 0
    for bins in combinations_with_replacement(range(MESH), 4):
        multiplicities = Counter(bins)
        weight = factorial(4) // prod(factorial(n) for n in multiplicities.values())
        permutations += weight
        volume = F(weight, factorial(4) * factorial(5)) * (RHO/MESH)**4
        lower, upper = coordinate_hulls(bins)
        scaled = [t*SCALE for t in (*lower, *upper)]
        require(all(v.denominator == 1 for v in scaled), "coordinate lattice")
        mass_lo, mass_hi = volume/prod(upper), volume/prod(lower)
        ticks_lo, ticks_hi = floor(ROUNDING*mass_lo), ceil(ROUNDING*mass_hi)
        lower_ticks += ticks_lo
        upper_ticks += ticks_hi
        # Same ordered chamber, contracted about the equal-factor point.
        vlow = tuple(F(1,5)+VECTOR_RATIO*(t-F(1,5)) for t in lower)
        vhigh = tuple(F(1,5)+VECTOR_RATIO*(t-F(1,5)) for t in upper)
        vvol = VECTOR_RATIO**4 * volume
        vlo = floor(VECTOR_ROUNDING*vvol/prod(vhigh))
        vhi = ceil(VECTOR_ROUNDING*vvol/prod(vlow))
        vector_lo += vlo
        vector_hi += vhi
        mlo, mhi = 1-upper[0], 1-lower[0]
        # On the final bin the order chamber still enforces t1 <= 1/5.
        mlo = max(F(4, 5), mlo)
        vml, vmh = max(F(4,5), 1-vhigh[0]), 1-vlow[0]
        cells.append({"bins": bins, "permutations": weight, "volume": volume,
                      "lower_numerators": [int(t*SCALE) for t in lower],
                      "upper_numerators": [int(t*SCALE) for t in upper],
                      "mass_exact": [mass_lo, mass_hi], "ticks": [ticks_lo, ticks_hi],
                      "vector_ticks": [vlo, vhi],
                      "vector_four_largest_length": [vml, vmh],
                      "vector_energy_budgets": {s: region_bounds(s, 5, vml, vmh)
                                                for s in ("GM", "CGL", "Jutila")},
                      "four_largest_length": [mlo, mhi],
                      "energy_budgets": {s: region_bounds(s, 5, mlo, mhi)
                                         for s in ("GM", "CGL", "Jutila")}})
    require(len(cells) == 715 and permutations == MESH**4, "chamber tiling")
    area = sum(c["volume"] for c in cells)
    require(area == RHO**4/(factorial(4)*factorial(5)), "total four-volume")
    mean_lo, mean_hi = 1-4*F(upper_ticks, ROUNDING), 1-4*F(lower_ticks, ROUNDING)
    require(F(1999, 2000) < mean_lo <= mean_hi < 1, "density margin")
    vector_loss = 4*F(vector_hi, VECTOR_ROUNDING)
    require(VECTOR_RATIO == F(1,200) and 400*vector_loss < F(1,10**9),
            "fixed vector first-moment budget")

    # The old two-step minorant has area 1/1200 and uvw <= (1/3)^3.
    # Even exact integration cannot give its density > .99.
    return {"ordered_cells": cells, "cell_count": len(cells), "total_volume": area,
            "total_permutations": permutations, "coordinate_scale": SCALE,
            "ticks_per_unit": ROUNDING, "integral_ticks": [lower_ticks, upper_ticks],
            "raw_mean": [mean_lo, mean_hi], "normalized_mean": F(1999, 2000),
            "vector_alpha": VECTOR_ALPHA, "vector_ratio": VECTOR_RATIO,
            "vector_ticks_per_unit": VECTOR_ROUNDING, "vector_integral_ticks": [vector_lo, vector_hi],
            "vector_raw_loss_upper": vector_loss, "vector_block_loss_upper": 400*vector_loss,
            "first_moment_constant": F(1,10**8),
            "old_weight_mean_upper": 1-2*F(27, 1200)}


def profiles():
    four_j = region_bounds("Jutila", 4, F(74, 100), F(76, 100))
    watt = []
    for a, m in product(DEPTHS, (F(19, 100), F(21, 100))):
        n = (1-m)/2
        watt.append([1-a-m-2*n, (1-a)/2+m-2*n, -F(1, 100)])
    watt_max = tuple(map(max, zip(*watt)))
    require(max(watt_max) <= -F(1, 100), "mixed fourth moment")
    bounds = {}
    for k in (2, 4, 5):
        m = F(k-1, k)
        classical = (1-m)/2
        # For equal length factors every monomial length below 1 is <= m.
        cgl = max(F(0), F(1, 2) - F(3, 5)*m, 1-F(3, 2)*m)
        bounds[str(k)] = {"published_full_modulus": classical,
                          "with_character_theorem": min(classical, cgl)}
    require([bounds[str(k)]["with_character_theorem"] for k in (2,4,5)] ==
            [F(1,4), F(1,20), F(1,50)], "balanced local barriers")
    return {"a_range": DEPTHS, "height_tolerance_per_factor": DELTA,
            "GM_modulus_exponent_max": F(1, 400), "four_prime_Jutila": four_j,
            "Watt_two_unrestricted_factors_polylog_moduli": watt_max,
            "balanced_local_infima_in_half_exponent": bounds}


def factorize(n):
    result = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            result.append(d)
            n //= d
        d += 1
    if n > 1:
        result.append(n)
    return result


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def weight_check():
    samples = [29, 29*31, 29*31*37, 29*31*37*41, 29*31*37*41*43,
               29*29*31*37*41, 29**5]
    rows = []
    for n in samples:
        fs = factorize(n)
        y = n-1
        ds = sorted({d for d in fs if d < n})
        rough = all(p**50 >= y**9 for p in fs)
        k = len(ds)
        b = 1-k+comb(k,2)-comb(k,3)+int(k == 4 and prod(ds) == n) if rough else 0
        require(rough and -4 <= b <= int(is_prime(n)), "pointwise minorant")
        rows.append({"n": n, "Y": y, "factors": fs, "weight": b})
    require([r["weight"] for r in rows] == [1,0,0,0,-4,-1,0], "terminal recovery")
    return rows


def finite_window():
    x, h, y = 2000, 128, 64
    counts = {n: [p for p in range(y+1, 2*y+1) if is_prime(p) and is_prime(n-p)]
              for n in range(x+1, x+h+1) if n%2 == 0}
    first, second = sum(map(len, counts.values())), sum(len(v)**2 for v in counts.values())
    threshold = 2
    rich = sum(len(v) >= threshold for v in counts.values())
    # Finite Cauchy, applied only to the rich rows.
    require(first > len(counts)*threshold and
            (first-len(counts)*threshold)**2 <= rich*second, "binary incidence moment")
    return {"X":x, "H":h, "Y":y, "even_targets":len(counts),
            "first":first, "second":second, "threshold":threshold, "rich":rich,
            "counts":list(map(len, counts.values()))}


def calibrated_example():
    """A rational prime-supported block weighting, including clipped end windows."""
    y, m, c = 2048, 32, F(1, 32)
    primes = {n for n in range(y+1, 2*y+1) if is_prime(n)}

    def selected(offset):
        return list(range(y+1+offset, 2*y-m+2, m))

    def good(start):
        return sum(n in primes for n in range(start, start+m)) >= c*m

    offset = min(range(m), key=lambda j: sum(not good(u) for u in selected(j)))
    weights, covered = {}, set()
    for u in selected(offset):
        if good(u):
            sites = range(u, u+m)
            ps = sorted(primes.intersection(sites))
            weights.update({p: c*m/len(ps) for p in ps})
            covered.update(sites)
    require(all(0 < w <= 1 and p in primes for p, w in weights.items()), "calibrated support")
    holes = y-len(covered)
    rows = []
    for ell in (39, 83, 163):
        energy = F(0)
        for t in range(y+1, 2*y+ell):
            sites = range(max(t-ell+1, y+1), min(t, 2*y)+1)
            drift = sum((weights.get(n, 0)-c for n in sites), F(0))
            missing = sum(n not in covered for n in sites)
            require(abs(drift) <= c*(2*m+missing), "partial calibrated block")
            energy += drift**2
        cap = 8*c*c*(y+ell)*m*m + 2*c*c*ell*ell*holes
        require(energy <= cap, "principal energy")
        rows.append({"ell": ell, "energy": energy, "upper": cap})
    return {"Y": y, "block_length": m, "calibrated_mass_per_site": c,
            "selected_offset": offset, "uncovered_sites": holes, "energies": rows}


def result():
    pub, pre = F(21, 40), F(13, 25)
    short = (("Jia_1996", F(1,20)), ("Li_I_v6", F(2,43)),
             ("Li_II_Thm_1_1", F(1,22)), ("Li_III_Thm_1_1", F(1,24)))
    pos = {name: [pub*s, pre*s] for name,s in short}
    require(pre/24 == F(13,600) < F(3,125) < F(26,1075), "sub-.024")
    coarse_density = 1-4*F(1,6)**4/(2880*F(1,6)**5)
    require(coarse_density == F(119,120) and
            coarse_density >= F(9,10)*F(101,100)**2, "principal logarithmic drift")
    return {"window": "(X,X+floor(X^theta)]", "dyadic_small_prime": "(Y,2Y]",
            "almost_all_strict_thresholds": {"published":pub/9, "with_preprints":pre/9},
            "positive_proportion_long_bases": [pub,pre],
            "positive_proportion_strict_thresholds": pos,
            "geometry":geometry(), "profiles":profiles(),
            "pointwise_samples":weight_check(), "finite_goldbach":finite_window(),
            "principal_drift": {"coarse_density_floor": coarse_density,
                                "log_scale_upper": F(101,100), "slope_floor": F(9,10),
                                "paired_argument_ratio_floor": F(8,5),
                                "log_ratio_floor": F(3,8)},
            "globally_normalized_weight": "fails the principal moving mean square",
            "locally_normalized_weight": "polylog moduli and polylog ordinates proved",
            "prime_supported_block_weight": {"published_principal_half_scale": F(1,20),
                                            "preprint_principal_half_scale": F(1,24),
                                            "limiting_preprint_output_scale_in_Y": F(1,12),
                                            "finite_example": calibrated_example()},
            "locally_normalized_full_character_mean_square": "unproved"}


def encode(obj):
    if isinstance(obj, F):
        return str(obj)
    raise TypeError(type(obj).__name__)


def verify_lean_inventory():
    """Audit every defining module and compare its public theorems with VerifyAxioms."""
    name = "Sub055AlmostAllShort1Plus1"
    package = RESULT.resolve().parents[2] / "lean" / name
    audit = (package / "VerifyAxioms.lean").read_text(encoding="utf-8")
    entries = re.findall(r"^#print axioms (.+)$", audit, re.M)
    require(len(set(entries)) == len(entries), "duplicate axiom guard")
    # Only this external compiler query imports the Lean frontend.
    query = """import Sub055AlmostAllShort1Plus1
import Lean
open Lean in
run_cmd do
  let env ← getEnv
  for (n, c) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`Sub055AlmostAllShort1Plus1).isPrefixOf m do continue
    for ax in ← collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do throwError "{n} uses {ax}"
    let k := if c matches .thmInfo _ then "thm" else "decl"
    IO.println s!"{k} {n} {m}"
"""
    cmd = ["systemd-run", "--user", "--scope", "-p", "MemoryMax=10G", "env",
           "PATH="+str(Path.home()/".elan/bin")+":"+os.environ["PATH"],
           "LEAN_NUM_THREADS=1", "OPENBLAS_NUM_THREADS=1", "lake", "env", "lean", "--stdin"]
    proc = subprocess.run(cmd, cwd=package, input=query, text=True, capture_output=True)
    require(proc.returncode == 0, proc.stderr+proc.stdout if proc.returncode else "")
    rows = [line.split() for line in proc.stdout.splitlines()]
    public = {n for kind, n, _ in rows if kind == "thm" and
              all(not part.startswith("_") for part in n.split("."))}
    require(public == set(entries), "guarded public theorem inventory differs")
    files = {".".join(p.relative_to(package).with_suffix("").parts)
             for p in (package/name).rglob("*.lean")}
    require(files == {m for _, _, m in rows}, "module omitted from root import")
    print(f"{len(rows)} kernel declarations, {len(public)} public theorem guards, {len(files)} modules")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--verify", action="store_true")
    action.add_argument("--write", action="store_true")
    action.add_argument("--verify-lean-inventory", action="store_true")
    args = parser.parse_args()
    if args.verify_lean_inventory:
        verify_lean_inventory()
        return
    data = result()
    serialized = json.dumps(data, default=encode, indent=2) + "\n"
    if args.write:
        RESULT.write_text(serialized, encoding="utf-8")
    else:
        require(RESULT.read_text(encoding="utf-8") == serialized, "stored certificate differs")
    g = data["geometry"]
    print(f'{g["cell_count"]} cells; integral ticks {g["integral_ticks"]}; mean {g["raw_mean"]}')
    print("AA: 7/120, 13/225; positive proportion: 21/800, 13/600 (strict)")


if __name__ == "__main__":
    main()
