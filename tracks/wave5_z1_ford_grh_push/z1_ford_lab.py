#!/usr/bin/env python3
"""Finite Track T checks. Run from any directory. Writes results.json beside this file."""
import importlib.util
import json
import math
import random
import sys
from bisect import bisect_left, bisect_right
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "wave2_spectral_large_sieve" / "spectral_sieve_lab.py"
# The Track F FFT, bump, and arithmetic routines are read-only shared inputs.
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("track_f", SOURCE)
f = importlib.util.module_from_spec(spec)
spec.loader.exec_module(f)
import numpy as np


def tilt():
    c = math.log(2)
    a = 1 / c
    delta = 1 - (1 + math.log(c)) / c

    def branches(alpha, r, u, v):
        return 2*r-alpha*math.log(r), 0.5+u/2+v-alpha*math.log(u*v)/2

    rows = []
    for alpha in [0.5, 1, 1.4, math.sqrt(2), 1.43, a, 1.46, 1.6, 2, 2.5]:
        r = min(1, alpha/2)
        u = max(math.sqrt(2), alpha)
        low, high = branches(alpha, r, u, u/2)
        rows.append(dict(alpha=alpha, r=r, u=u, v=u/2, low=low, high=high,
                         objective=max(low, high)))
    assert abs(rows[5]["objective"] - (2-delta)) < 1e-14
    rng = random.Random(529)
    best = None
    for _ in range(160000):
        alpha = rng.uniform(0.5, 2.5)
        r = rng.uniform(0.35, 1)
        u = rng.uniform(0.7, 2.5)
        v = math.exp(rng.uniform(0, 1)) / u
        low, high = branches(alpha, r, u, v)
        candidate = (max(low, high), alpha, r, u, v)
        assert candidate[0] >= 2-delta-1e-14
        best = candidate if best is None else min(best, candidate)
    return dict(delta=delta, exponent=2-delta, constrained_minima_at_fixed_alpha=rows,
                feasible_random_points=160000, seed=529,
                random_minimum=dict(zip(("value", "alpha", "r", "u", "v"), best)))


def smooth_part(n, z):
    return math.prod(power for p, power in f.prime_factors(n) if p <= z)


def multiplicative(n, ell):
    return Fraction(f.mu(n)*n, f.phi(n)) if math.gcd(n, ell) == 1 else Fraction()


def reallocation():
    checks = noncoprime = 0
    witness = None
    for n in range(1, 301):
        for z in (1, 2, 5, 13):
            h = smooth_part(n, z)
            m = n//h
            assert math.gcd(h, m) == 1
            for ell in (1, 6):
                def weight(b, k):
                    return Fraction(b-3*k, k+1)
                lhs = sum(multiplicative(b, ell)*weight(b, n//b) for b in f.divisors(n))
                rhs = Fraction()
                for b0 in f.divisors(m):
                    inner = Fraction()
                    for s in f.divisors(h):
                        t = h//s
                        assert math.gcd(s, b0) == 1
                        if math.gcd(s, t) > 1:
                            noncoprime += 1
                            if witness is None and b0 > 1 and multiplicative(s*b0, ell):
                                witness = dict(n=n, z=z, s=s, t=t, b0=b0, k0=m//b0, ell=ell)
                        inner += multiplicative(s, ell)*weight(s*b0, t*(m//b0))
                    rhs += multiplicative(b0, ell)*inner
                assert lhs == rhs
                checks += 1
    assert witness is not None
    return dict(exact_fraction_identities=checks, assignments_with_noncoprime_s_t=noncoprime,
                nonzero_weight_witness=witness)


def true_projection(N, bandwidth, sample_compensation=True):
    """Evaluate the actual smooth projection using Track F's period-two Fourier convention."""
    Q = math.sqrt(N)
    top = math.isqrt(N)
    r = np.arange(1, top+1)
    norm = float(Q / f.omega(r/Q).sum())
    const = np.r_[0., f.omega(r/Q)*Q/r]
    precision = f.ContinuousPairing(N, bandwidth, 256)
    lam, base = f.prime_power_data(N)
    all_n = np.arange(N//4, 3*N//4+1)
    primes = all_n[(base[all_n] == all_n) & (lam[all_n] > 0)]
    index = ((primes - N//2)*precision.grid_multiple) % precision.eval_size
    w = f.bump(4*(primes/N-0.5))
    theta = np.log(primes)
    direct, progression, full = [], [], []
    linear = np.zeros(len(primes))
    for q in range(1, top+1):
        if not f.mu(q) or q*q == N:
            continue
        lead = f.mu(q)/f.phi(q)
        a0 = float(const[q::q].sum())
        h = -precision.coeff[q::q].sum(axis=0)
        h[0] += a0
        at_n = np.fft.irfft(precision.integrals[0]*h, n=precision.eval_size)*precision.eval_size
        g = w*at_n[index]
        M = N*float(precision.fourier_products[0, 0] @ h)
        cq = f.ramanujan(q)
        direct.append(norm*(lead**2*cq[N % q]*M - lead*(g*theta @ cq[(primes-N) % q])))
        linear -= norm*lead*g*cq[(primes-N) % q]
        for b in f.divisors(q):
            ell = q//b
            if not f.mu(b) or not f.mu(ell) or math.gcd(b, ell) != 1:
                continue
            err = float((g*theta)[(primes-N) % b == 0].sum())
            if math.gcd(b, N) == 1:
                err -= M/f.phi(b)
            progression.append(-norm*f.mu(ell)**2/f.phi(ell)*f.mu(b)*b/f.phi(b)*err)
        powers = all_n[lam[all_n] > 0]
        mass = lam[powers]*f.bump(4*(powers/N-0.5))
        for p, pk in f.prime_factors(q):
            mass[base[powers] == p] *= -1/(p-1) if p == pk else 0
        terms, _ = precision.pair(q, a0, np.array([0, 0, 1, -1]), mass, powers, lead, norm/N)
        pp, pt, _, pd, _ = terms
        full.append(pp-pt-pd)
    direct, progression, full = map(math.fsum, (direct, progression, full))
    assert abs(direct-progression) < 1e-8
    result = dict(N=N, fourier_bandwidth=bandwidth, c_Q=norm, actual_Z1=full,
                  theta_centered_by_q=direct, F5_theta_by_b_ell=progression,
                  absolute_regrouping_error=abs(direct-progression),
                  actual_minus_centered_theta=full-progression)
    if not sample_compensation:
        return result
    lookup = {int(p): float(t*c) for p, t, c in zip(primes, theta, linear)}
    coeff = [c-lookup[N-p] for p, c in lookup.items() if p < N-p and N-p in lookup]
    midpoint = -lookup.get(N//2, 0.)
    rng = random.Random(1301+N)
    samples = [midpoint+math.fsum(c*rng.choice((-1, 1)) for c in coeff) for _ in range(512)]
    result['compensated_pairs'] = dict(
        pairs=len(coeff), midpoint_change=midpoint,
        exact_conditional_sd=math.sqrt(math.fsum(c*c for c in coeff)),
        sample_mean=math.fsum(samples)/len(samples), samples=len(samples),
        seed=1301+N, largest_absolute_sample=max(map(abs, samples)))
    return result


def dyadic_projection(X):
    """All even targets in (X,2X], with the normalization 1/X from (T8)."""
    squares = []
    max_abs = peak_N = regrouping = refinement = 0
    for N in range(X+2, 2*X+1, 2):
        coarse = true_projection(N, 192, sample_compensation=False)
        fine = true_projection(N, 384, sample_compensation=False)
        value = fine["actual_Z1"]
        squares.append(value*value)
        if abs(value) > max_abs:
            peak_N, max_abs = N, abs(value)
        regrouping = max(regrouping, fine["absolute_regrouping_error"])
        refinement = max(refinement, abs(coarse["actual_Z1"]-value))
    return dict(X=X, even_targets=len(squares), fine_bandwidth=384, coarse_bandwidth=192,
                norm_T8=math.sqrt(math.fsum(squares)/X),
                rms_per_even_target=math.sqrt(math.fsum(squares)/len(squares)),
                max_abs=max_abs, target_at_max=peak_N, max_F5_regrouping_error=regrouping,
                max_bandwidth_change=refinement)


def bump_scalar(t):
    return math.exp(1-1/(1-t*t)) if abs(t) < 1 else 0.


def rough_sign_block(N, fixed_z=None):
    """One smooth F6 test block, ell=1 and D=.68Q. All divisor assignments are included."""
    U = math.log(N)
    z = math.exp(U/math.log(U)**2) if fixed_z is None else fixed_z
    D = .68*math.sqrt(N)
    lam, base = f.prime_power_data(N)
    bvals = range(math.ceil(D*math.exp(-.32)), math.floor(D*math.exp(.32))+1)
    groups = {}
    original = []
    for b in bvals:
        if not f.mu(b):
            continue
        s = smooth_part(b, z)
        b0 = b//s
        wb = bump_scalar(math.log(b/D)/.32)
        for k in range((N+4*b-1)//(4*b), 3*N//(4*b)+1):
            p = N-b*k
            if base[p] != p or not lam[p]:
                continue
            t = smooth_part(k, z)
            key = (s*t, b0, k//t)
            w = wb*bump_scalar(4*(p/N-.5))*float(lam[p])
            g = float(multiplicative(s, 1))*w
            groups.setdefault(key, []).append(g)
            original.append(float(multiplicative(b, 1))*w)
    signed, unsigned_outer, full_variation, minus = [], [], [], 0
    for (_, b0, _), inner in groups.items():
        fb = float(multiplicative(b0, 1))
        val = math.fsum(inner)
        signed.append(fb*val)
        unsigned_outer.append(abs(fb)*val)
        full_variation.append(abs(fb)*math.fsum(map(abs, inner)))
        minus += fb < 0
    a, b = math.fsum(original), math.fsum(signed)
    assert abs(a-b) < 1e-8
    return dict(N=N, D=D, z=z, cutoff="Track F" if fixed_z is None else "sensitivity", ell=1, assignments=len(original), fibers=len(groups),
                negative_rough_fibers=minus, direct=a, F7=b, unsigned_b0_only=math.fsum(unsigned_outer),
                absolute_after_F7=math.fsum(map(abs, signed)), fully_unsigned=math.fsum(full_variation))


def tent_profile(z, H, width=.4):
    """Exact real breakpoint algorithm for the tent shape, evaluated in float64."""
    supremum_sum = isolated = 0.
    occupied_sum = grouping_sum = 0.
    count = 0
    for h in range(1, H+1):
        primes = sorted(p for p, _ in f.prime_factors(h))
        if any(p > z for p in primes):
            continue
        count += 1
        d = sorted(x for x in small_divisors(h) if f.mu(x))
        x = [math.log(v) for v in d]
        weights = [float(multiplicative(v, 1)) for v in d]
        centres = sorted(set(xi+t for xi in x for t in (-width, 0, width)))
        bins = {}
        for t in sorted(set(centres + [float(i) for i in range(math.floor(centres[0]),
                                                                  math.ceil(centres[-1])+1)])):
            lo, hi = bisect_left(x, t-width), bisect_right(x, t+width)
            val = abs(math.fsum(weights[j]*max(0., 1-abs(x[j]-t)/width) for j in range(lo, hi)))
            i = math.floor(t)
            bins[i] = max(bins.get(i, 0.), val)
            if t == i:
                bins[i-1] = max(bins.get(i-1, 0.), val)
        mass = math.fsum(bins.values())
        iso = sum(abs(weights[i]) for i, t in enumerate(x)
                  if (not i or t-x[i-1] > 1) and (i+1 == len(x) or x[i+1]-t > 1))
        assert iso <= mass+1e-8
        occupied = set()
        for center in x:
            occupied.update(range(math.floor(center-width), math.ceil(center+width)))
        # Group divisors by the chosen subset of the last k-i prime sites.
        cumulative = 0.
        grouped = 2**len(primes)*(1+math.ceil(2*width))
        for i, p in enumerate(primes, start=1):
            cumulative += math.log(p)
            grouped = min(grouped, 2**(len(primes)-i)*(1+math.ceil(cumulative+2*width)))
        assert len(occupied) <= grouped
        occupied_sum += len(occupied)/h
        grouping_sum += grouped/h
        supremum_sum += mass/h
        isolated += iso/h
    return dict(z=z, h_max=H, smooth_h=count, kappa="max(0,1-|t|/0.4)", j=0,
                F9_tent=supremum_sum, isolated_lower=isolated,
                harmonic_occupied_cells=occupied_sum, harmonic_grouping_bound=grouping_sum)


def small_divisors(n):
    values = [1]
    for p, pk in f.prime_factors(n):
        old = values.copy()
        power = p
        while power <= pk:
            values.extend(s*power for s in old)
            power *= p
    return values


def harmonic_checks():
    """Identity of the coefficients of arbitrary kernels G(b*ell), including squareful b."""
    def correction(d, e):
        value = Fraction(1)
        for p, pk in f.prime_factors(e):
            if d % p == 0:
                value *= Fraction(-1, p) if pk == p else 0
            elif pk == p or pk == p*p:
                value *= Fraction(1 if pk == p else -1, p*(p-1))
            else:
                return Fraction()
        return value

    checks = 0
    for b in range(1, 201):
        for ell in range(1, 1001//b+1):
            direct = multiplicative(b, ell)*Fraction(f.mu(ell)**2, f.phi(ell))
            expanded = Fraction()
            for d in small_divisors(math.gcd(b, ell)):
                factor = Fraction(f.mu(d)**2*d, f.phi(d)**2)*multiplicative(b//d, d)
                if factor:
                    c = ell//d
                    expanded += factor*sum(correction(d, e)/ (c//e) for e in small_divisors(c))
            assert direct == expanded, (b, ell, direct, expanded)
            checks += 1
    return dict(exact_coefficient_checks=checks, max_b=200, max_product=1001)


def main():
    spectra = []
    for N in (512, 4096, 32768):
        a, b = (true_projection(N, k) for k in (384, 768))
        variation = max(abs(a[key]-b[key]) for key in ("actual_Z1", "F5_theta_by_b_ell"))
        assert variation < 1e-6
        b.update(coarse_bandwidth=384, max_bandwidth_change=variation)
        spectra.append(b)
    result = dict(tilt=tilt(), F7_exact=reallocation(), harmonic_convolution=harmonic_checks(),
                  finite_spectra=spectra, dyadic_target_average=[dyadic_projection(X) for X in (128, 256)],
                  rough_sign_blocks=[rough_sign_block(n) for n in (8192, 32768, 131072, 262144)]
                  + [rough_sign_block(262144, 29)],
                  localized_profile=[tent_profile(z, 10000) for z in (5, 13, 31, 97)])
    (HERE/"results.json").write_text(json.dumps(result, indent=2, allow_nan=False)+"\n")


if __name__ == "__main__":
    main()
