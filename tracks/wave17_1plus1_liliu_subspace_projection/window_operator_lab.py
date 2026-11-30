"""Directed enclosures of the window Hilbert--Schmidt norm (not eigenvalue samples).

Use --verify to recompute the entire JSON. Only the elementary directed primitives
and exact integer prime sieve are imported from the adjacent AJ1 laboratory.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import json
import math
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "wave16_1plus1_liliu_hardy_operator"))
import numpy as np
from physical_certificate import Interval, PI, box, down, exact_fraction, exp_small, log_exact, reduce_bounds, up
from prime_arithmetic import factors, mangoldt, prime_mask


def enclosing_log(x):
    return Interval(log_exact(x.lo).lo, log_exact(x.hi).hi)


def exponential(x):
    v = exp_small(x / 32)
    for _ in range(5):
        v = v.sq()
    return v


@lru_cache(maxsize=1)
def twin():
    limit = 1_000_000
    primes = np.flatnonzero(prime_mask(limit))[1:]
    product = reduce_bounds(1 - box(1) / box(primes - 1).sq(), product=True)
    # prod(1-a_i) >= 1-sum a_i, sum_{j>=limit} j^-2 <= 1/(limit-1).
    return product * Interval((1 - box(1) / (limit-1)).lo, 1)


def density(n):
    result = 2 * twin()
    for p in factors(n):
        if p > 2:
            result = result * (box(p - 1) / (p - 2))
    return result


def prefix(x):
    """All inclusive prefix sums with outward rounding, also for signed terms."""
    lo, hi = x.lo.copy(), x.hi.copy()
    step = 1
    while step < len(lo):
        lo[step:] = down(lo[step:] + lo[:-step])
        hi[step:] = up(hi[step:] + hi[:-step])
        step *= 2
    return Interval(lo, hi)


def previous(x):
    y = prefix(x)
    return Interval(np.r_[0, y.lo[:-1]], np.r_[0, y.hi[:-1]])


def primitive(t):
    """Integral from 1/2 to t of sqrt(s(1-s)). On this window |2t-1|<=1/3."""
    z = 2*t-1
    # sqrt(1-v)=sum binom(1/2,k)(-v)^k, integrated at v=z^2.
    coeff = Fraction(1)
    terms = [coeff]
    for k in range(1, 14):
        coeff *= Fraction(2*k-3, 2*k)
        terms.append(coeff / (2*k+1))
    acc = exact_fraction(terms[-1])
    for term in reversed(terms[:-1]):
        acc = acc * z.sq() + exact_fraction(term)
    # The exact tail in the bracket is <= (1/9)^14/(1-1/9).
    return z * acc.inflate(exact_fraction(Fraction(9, 8*9**14)).hi) / 4


def atom_weights(n):
    base = mangoldt(2*n//3, n)
    points = np.arange((n+2)//3, 2*n//3+1, dtype=np.int64)
    points = points[(base[points] > 0) & (base[n-points] > 0)]
    weights = (log_exact(base[points]) * log_exact(base[n-points])
               * box(points*(n-points)).sqrt() / box(n).sq())
    return points, weights


def finite_energy(width, mean, second, diff, left_weight, right_weight):
    """Integrate the square of a piecewise affine increment on a triangular mesh."""
    left = width * left_weight
    right = width * right_weight
    off_diag = right * (second * previous(left) + previous(left * second)
                        - 2 * mean * previous(left * mean))
    diagonal = left * right * diff.sq() / 12
    return reduce_bounds(off_diag + diagonal)


def norm_ratio(n, cells):
    assert n % 2 == 0 and n > 22026 and n*n < 2**53
    points, weights = atom_weights(n)
    density_n = density(n)
    denom = 3 * cells * n
    assert denom < 2**53
    # Insert *every* jump. Coordinates are exact integer ticks, including both endpoints.
    ticks = np.unique(np.r_[n * np.arange(cells, 2*cells+1), 3*cells*points])
    t = box(ticks) / denom
    h = box(np.diff(ticks)) / denom
    count = np.searchsorted(3*cells*points, ticks[:-1], side="right")
    if len(points):
        csum = prefix(weights)
        local_sum = Interval(np.r_[0, csum.lo][count], np.r_[0, csum.hi][count])
    else:
        local_sum = box(np.zeros(len(count)))
    model = density_n * (primitive(t) - primitive(box(1)/3))
    start, end = local_sum - model[:-1], local_sum - model[1:]
    mean = (start + end) / 2
    diff = end - start
    second = mean.sq() + diff.sq() / 12

    log_n = log_exact(n)
    def weight(t):
        log_x = enclosing_log(n*t)
        return (exponential(-2*log_x/log_n) + exponential(-log_x/4)) / (t.sq()*t)

    # Symmetric endpoints are exact, including the reflected arithmetic knots.
    assert np.array_equal(ticks, denom - ticks[::-1])
    w = weight(t)
    e_lo = finite_energy(h, mean, second, diff, box(w.lo[1:][::-1]), box(w.lo[1:]))
    e_hi = finite_energy(h, mean, second, diff, box(w.hi[:-1][::-1]), box(w.hi[:-1]))
    affine_norm = Interval(max(0, e_lo.lo), e_hi.hi).sqrt()
    # |J''| <= 1 on the window. Two interpolated endpoints give S*h_max^2/4.
    # The weighted L² norm of 1 on the triangle is <= max(w)/3.
    error = density_n * (box(1)/(3*cells)).sq() * box(w.hi[0]) / 12
    hs = 2 * PI * affine_norm.inflate(error.hi)
    scale = (density_n * log_n.sq() * log_n / n).sqrt()
    return hs / scale, hs, scale, len(points), len(h.lo)


def display(v, places=9):
    d = 10**places
    def rounded(b, lower):
        a = Fraction.from_float(float(b))*d
        k = math.floor(a) if lower else math.ceil(a)
        return f"{k//d}.{k%d:0{places}d}"
    return [rounded(v.lo, True), rounded(v.hi, False)]


def variational():
    # Even solution of ((1+z^2)y')'+lambda*y=0 at z=1/3.
    def sign(lam):
        term = value = Fraction(1)
        for k in range(40):
            j = 2*k
            term *= -(j*(j+1)+lam) / (9*(j+1)*(j+2))
            value += term
        assert Fraction(21) < lam < 26
        # From k=40 the absolute term ratios are < 1/8.
        assert abs(value) > abs(term)/7
        return 1 if value > 0 else -1

    lo, hi = Fraction(23), Fraction(25)
    assert sign(lo) == 1 and sign(hi) == -1
    for _ in range(40):
        mid = (lo+hi)/2
        if sign(mid)>0:
            lo = mid
        else:
            hi = mid
    eig = Interval(exact_fraction(lo).lo, exact_fraction(hi).hi)
    constant = 2*PI/(exponential(box(2))*(eig+box(3)/4))
    return {"symmetric_first_eigenvalue_before_potential": display(eig),
            "symmetric_ratio_limit": display(constant),
            "unrestricted_ratio_limit": display(2*PI/(exponential(box(2))*(1+PI.sq()/log_exact(2).sq())))}


def calculate():
    rows = []
    targets = sorted(set([2**k for k in range(15, 21)] +
                         [22028, 23100, 30030, 33646, 510510, 2*510510,
                          100_000, 300_000, 1_000_000, 999_998, 2*999983]))
    for n in targets:
        cells = 32768 if n in (32768, 33646) else 2048
        ratio, hs, scale, atoms, segments = norm_ratio(n,cells)
        assert ratio.hi < 1
        rows.append({"N": n, "uniform_cells_before_jumps": cells, "atom_count": atoms,
                     "final_segments": segments, "HS_over_delta": display(ratio),
                     "HS": display(hs), "delta": display(scale)})
    return {"method": "outward dyadic intervals; all jumps split; affine integration on the ordered triangle",
            "variational": variational(), "moduli": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result = calculate()
    output = HERE / "results.json"
    if args.verify:
        if json.loads(output.read_text()) != result:
            raise SystemExit("certificate differs from results.json")
        print(f"Verified {len(result['moduli'])} norm enclosures and both variational constants.")
    else:
        output.write_text(json.dumps(result,indent=2)+"\n")
    for row in result["moduli"]:
        if row["N"] in (32768,33646):
            print(row["N"], row["HS_over_delta"])


if __name__ == "__main__":
    main()
