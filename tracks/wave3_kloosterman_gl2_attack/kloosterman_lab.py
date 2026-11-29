#!/usr/bin/env python3
"""Finite checks of the Fourier transform, Vaughan's identity and Track F (F18)."""

import argparse
from collections import Counter
from functools import cache
import hashlib
import json
import math
import os
from pathlib import Path

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                 "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np


TARGETS = (256, 512, 1024, 2046, 2048, 4096, 8192, 16384)
OUTPUT = Path(__file__).with_name("results.json")
PARTS = ("small_lambda", "I_log", "I_correction_short", "I_correction_tail", "II")


def check(error, tolerance, label):
    if not (0 <= error <= tolerance):
        raise ArithmeticError(f"{label}: {error!r} exceeds {tolerance:g}")


def bump(t):
    t = np.asarray(t, dtype=float)
    value = np.zeros_like(t)
    inside = abs(t) < 1
    value[inside] = np.exp(1 - 1 / (1 - t[inside] ** 2))
    return value


def window(x):
    return bump(4 * (x - 0.5))


@cache
def omega_mass():
    return float(bump(4 * (np.arange(16384) / 16384 - 0.75)).mean())


def omega(x):
    return bump(4 * (x - 0.75)) / omega_mass()


@cache
def divisors(m):
    return tuple(d for d in range(1, m + 1) if m % d == 0)


class Arithmetic:
    def __init__(self, limit):
        self.factors = [[] for _ in range(limit + 1)]
        self.mu = np.ones(limit + 1, dtype=int)
        self.mu[0] = 0
        self.base = np.zeros(limit + 1, dtype=int)
        self.lam = np.zeros(limit + 1)
        self.primes = []
        for p in range(2, limit + 1):
            if self.factors[p]:
                continue
            self.primes.append(p)
            self.mu[p::p] *= -1
            self.mu[p*p::p*p] = 0
            power = p
            while power <= limit:
                self.base[power] = p
                self.lam[power] = math.log(p)
                for multiple in range(power, limit + 1, power):
                    self.factors[multiple].append(p)
                power *= p
        self.powers = list(map(int, np.flatnonzero(self.base)))

    @cache
    def ramanujan(self, q):
        residues = np.arange(q)
        return sum(d * self.mu[q // d] * (residues % d == 0) for d in divisors(q))


def floor_root(value, degree):
    # Verify the integer cutoff, including at perfect powers.
    root = round(value ** (1 / degree))
    while (root + 1) ** degree <= value:
        root += 1
    while root ** degree > value:
        root -= 1
    return root


def vaughan_arrays(n, u_max, v_max, short_limit, ar):
    """Numerical Type II uses mu_{>U} * (Lambda_{>V} * 1)."""
    parts = {key: np.zeros(n + 1) for key in PARTS}
    parts["small_lambda"][:v_max + 1] = ar.lam[:v_max + 1]
    logs = np.log(np.arange(1, n + 1))
    for u in range(1, u_max + 1):
        sign = ar.mu[u]
        if not sign:
            continue
        parts["I_log"][u::u] += sign * logs[:n // u]
        for d in ar.powers:
            if d > v_max or d * u > n:
                break
            step = d * u
            key = "I_correction_short" if step <= short_limit else "I_correction_tail"
            parts[key][step::step] -= sign * ar.lam[d]

    cofactor = np.zeros(n + 1)
    for d in ar.powers:
        if v_max < d <= n // (u_max + 1):
            cofactor[d::d] += ar.lam[d]
    for u in range(u_max + 1, n // (v_max + 1) + 1):
        if ar.mu[u]:
            parts["II"][u::u] += ar.mu[u] * cofactor[1:n // u + 1]
    return parts


def exact_log_check(n, u_max, v_max, ar):
    """Check integer coefficients of every log(p), independently of floating logs."""
    coeffs = [Counter() for _ in range(n + 1)]
    for d in ar.powers:
        if d > v_max:
            break
        coeffs[d][int(ar.base[d])] += 1
    for u in range(1, n + 1):
        sign = int(ar.mu[u])
        if not sign:
            continue
        if u <= u_max:
            for v in range(2, n // u + 1):
                for p in ar.factors[v]:
                    coeffs[u * v][p] += sign
        for d in ar.powers:
            step = u * d
            if step > n:
                break
            if (u <= u_max) != (d <= v_max):
                continue
            amount = -sign if u <= u_max else sign
            p = int(ar.base[d])
            for m in range(step, n + 1, step):
                coeffs[m][p] += amount
    for m in range(1, n + 1):
        actual = {p: a for p, a in coeffs[m].items() if a}
        expected = {int(ar.base[m]): 1} if ar.base[m] else {}
        if actual != expected:
            raise ArithmeticError(f"formal log coefficients at m={m}: {actual}, {expected}")
    return n


def panel_rule(left, right, panels=20, order=32):
    x, weights = np.polynomial.legendre.leggauss(order)
    width = (right - left) / panels
    nodes = left + width * (np.arange(panels)[:, None] + (x + 1) / 2)
    return nodes.ravel(), np.tile(weights * width / 2, panels)


def kernel_grid(total, denominator):
    """Return the constant and subtracted bumps indexed by r=q*j, at |y|=k/denominator."""
    Q = math.sqrt(total)
    r = np.arange(1, math.isqrt(total) + 1)
    constants = np.r_[0., omega(r / Q) * Q / r]
    offsets = np.arange(denominator // 2 + 1)
    bumps = [None]
    for index in r:
        z = index / Q
        bumps.append(omega(offsets / (denominator * z)) / z)
    return constants, bumps


def grid_kernel(q, constants, bumps):
    kernel = np.full_like(bumps[1], constants[q::q].sum())
    for r in range(q, len(bumps), q):
        kernel -= bumps[r]
    return kernel


def pole_integrals(n, constants):
    # With W(y)=integral w(x)w(1+y-x)dx even, integrate each narrow kernel bump
    # after y=(r/Q)t. The Gauss nodes never need to resolve a shrinking feature.
    x, dx = panel_rule(0.25, 0.75)
    t, dt = panel_rule(0.5, 1.)
    wx = window(x) * dx
    wt = omega(t) * dt
    terms = [0.]
    for r in range(1, math.isqrt(n) + 1):
        shift = r / math.sqrt(n) * t
        folded = window(1 + shift[:, None] - x) @ wx
        terms.append(2 * float(wt @ folded))
    terms = np.array(terms)
    return [0.] + [float(constants[q::q].sum() * wx.sum() ** 2 - terms[q::q].sum())
                   for q in range(1, len(constants))]


def fft_convolution(left, right):
    size = len(left) + len(right) - 1
    padded = 1 << (size - 1).bit_length()
    return np.fft.irfft(np.fft.rfft(left, n=padded) * np.fft.rfft(right, n=padded),
                        n=padded)[:size]


def block_ranges(total):
    scale = 1
    while scale * scale <= total:
        first = math.isqrt(total // (4 * scale * scale)) + 1
        last = math.isqrt(total // (scale * scale))
        if first <= last:
            yield scale, first, last
        scale *= 2


def centered_blocks(n, ar):
    Q = math.sqrt(n)
    qmax = math.isqrt(n)
    constants, bumps = kernel_grid(n, n)
    normalizer = Q / float(omega(np.arange(1, qmax + 1) / Q).sum())
    scale = normalizer / n
    gauss_pole = pole_integrals(n, constants)

    # Independent continuous pairing on an equally spaced grid, with a linear convolution.
    density_grid = 1 << (math.ceil(1024 * Q) - 1).bit_length()
    x = np.arange(density_grid + 1) / density_grid
    grid_pole_mass = fft_convolution(window(x), window(x)) / density_grid ** 2
    grid_offsets = np.arange(-density_grid // 2, density_grid // 2 + 1)
    grid_pole_mass = grid_pole_mass[grid_offsets + density_grid]
    constants2, bumps2 = kernel_grid(n, density_grid)

    sample_window = window(np.arange(n + 1) / n)
    direct_mass = ar.lam[:n + 1] * sample_window
    offsets = np.arange(-n // 2, n // 2 + 1)
    direct_conv = fft_convolution(direct_mass, direct_mass)[offsets + n]
    short_limit = floor_root(n ** 7, 16)
    cutoffs = {"cube_root": floor_root(n, 3), "below_transition": floor_root(n ** 7, 32)}
    formal_checks = {}
    convs = {}
    vmax_error = 0.
    for name, cutoff in cutoffs.items():
        arrays = vaughan_arrays(n, cutoff, cutoff, short_limit, ar)
        formal_checks[name] = exact_log_check(n, cutoff, cutoff, ar)
        vmax_error = max(vmax_error, float(max(abs(sum(arrays.values()) - ar.lam[:n + 1]))))
        convs[name] = np.stack([fft_convolution(arrays[key] * sample_window, direct_mass)[offsets + n]
                                for key in PARTS])
    check(vmax_error, 5e-12, "Vaughan numerical coefficients")

    fields = ["raw", "pole", "centered", "diagonal", "second_endpoint_higher_power"]
    values = {key: np.zeros(qmax + 1) for key in fields}
    piece_rows = {name: np.zeros((qmax + 1, len(PARTS))) for name in cutoffs}
    nodes = np.arange(n + 1)
    higher = (ar.base[:n + 1] > 0) & (ar.base[:n + 1] != nodes)
    higher_conv = fft_convolution(direct_mass, direct_mass * higher)[offsets + n]
    goldbach = float(direct_mass @ direct_mass[::-1])
    delta = np.zeros(n // 2 + 1)
    checks = {"max_abs_float_vaughan": vmax_error, "max_abs_pole_quadratures": 0.,
              "max_abs_centered_modulus_closure": 0., "max_abs_centered_block_closure": 0.,
              "max_abs_direct_double_sum": 0.}
    # Sparse prime-power pairs, evaluated without FFT for one interior modulus per N.
    nonzero = np.flatnonzero(direct_mass)
    spot_q = max(1, 3 * qmax // 4)
    for q in range(1, qmax + 1):
        cq = ar.ramanujan(q)
        kernel = grid_kernel(q, constants, bumps)
        delta += scale * kernel * cq[np.arange(len(delta)) % q]
        signed_kernel = scale * kernel[abs(offsets)] * cq[offsets % q]
        values["raw"][q] = direct_conv @ signed_kernel
        values["diagonal"][q] = goldbach * signed_kernel[n // 2]
        values["second_endpoint_higher_power"][q] = higher_conv @ signed_kernel
        principal = ar.mu[q] / int(cq[0])
        pf = normalizer * n * int(cq[n % q]) * principal ** 2
        pole = pf * gauss_pole[q]
        reference_pole = pf * (grid_pole_mass @ grid_kernel(q, constants2, bumps2)[abs(grid_offsets)])
        values["pole"][q] = pole
        values["centered"][q] = values["raw"][q] - pole
        checks["max_abs_pole_quadratures"] = max(checks["max_abs_pole_quadratures"],
                                                 abs(reference_pole - pole))
        for name, data in convs.items():
            terms = data @ signed_kernel
            piece_rows[name][q] = terms
            err = abs(math.fsum(terms) - reference_pole - values["centered"][q])
            checks["max_abs_centered_modulus_closure"] = max(checks["max_abs_centered_modulus_closure"], err)
        if q == spot_q:
            direct = math.fsum(direct_mass[m] *
                               float(direct_mass[nonzero] @ signed_kernel[m + nonzero - n // 2])
                               for m in nonzero)
            checks["max_abs_direct_double_sum"] = abs(direct - values["raw"][q])
    delta[0] -= 1
    checks["max_abs_kernel_delta"] = float(max(abs(delta)))
    checks["abs_direct_goldbach_minus_sum_raw"] = abs(goldbach - math.fsum(values["raw"]))
    blocks = []
    for divisor, first, last in block_ranges(n):
        interval = slice(first, last + 1)
        totals = {key: math.fsum(column[interval]) for key, column in values.items()}
        pieces = {}
        for name, rows in piece_rows.items():
            components = {key: math.fsum(rows[interval, j]) for j, key in enumerate(PARTS)}
            error = abs(math.fsum(components.values()) - totals["pole"] - totals["centered"])
            checks["max_abs_centered_block_closure"] = max(checks["max_abs_centered_block_closure"], error)
            pieces[name] = components
        blocks.append(dict(divide_Q_by=divisor, q_first=first, q_last=last, terms=totals,
                           signed_vaughan_terms=pieces))
    for key, value in checks.items():
        check(value, 2e-8, key)
    return dict(N=n, U_equals_V=cutoffs, short_product_at_most=short_limit, exact_log_checks=formal_checks,
                ordered_weighted_goldbach=goldbach, independent_double_sum_q=spot_q, checks=checks,
                blocks=blocks)


def relative_fourier(n, u, mismatch, size):
    t = 0.25 + 0.5 * (np.arange(size) + 0.5) / size
    amplitude = np.log(n * t / u) * window(t)
    # The removed constant phase has absolute value one.
    return float(abs(amplitude @ np.exp(-2j * np.pi * mismatch * (t - 0.5))) / amplitude.sum())


def frequency_samples(n, ar):
    Q = math.sqrt(n)
    q = max(p for p in ar.primes if p <= 7 * Q / 8)
    limit = Q / q
    u_values = {1, floor_root(n, 4), math.isqrt(n) - 1}
    for ratio in (1/16, 1/8, 1/4, 1/2, 3/4, 1, 3/2, 2, 4):
        u = max(1, round(ratio * Q))
        if math.gcd(u, q) > 1:
            u += 1
        u_values.add(u)
    worst = 0.

    def row(u, h):
        nonlocal worst
        center = h * n / (u * q)
        nearest = min(limit, max(-limit, center))
        ratios = []
        for beta in (0., nearest):
            delta = center - beta
            coarse = relative_fourier(n, u, delta, 2048)
            fine = relative_fourier(n, u, delta, 4096)
            worst = max(worst, abs(fine - coarse))
            ratios.append(fine)
        return dict(u=u, h=h, u_over_Q=u/Q, beta_nearest=nearest, mismatch_nearest=center-nearest,
                    ratio_beta_zero=ratios[0], ratio_beta_nearest=ratios[1])

    scan = [row(u, 1) for u in sorted(u_values) if math.gcd(u, q) == 1]
    middle = math.isqrt(n)
    if math.gcd(q, middle) > 1:
        middle += 1
    sweep = [row(middle, h) for h in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512)]
    check(worst, 8e-13, "Fourier quadrature refinement")
    if n == max(TARGETS):
        by_u = {item["u"]: item for item in scan}
        check(by_u[1]["ratio_beta_nearest"], 2e-8, "separated first harmonic")
        check(abs(1 - by_u[127]["ratio_beta_nearest"]), 2e-5, "transition below sqrt(N)")
        check(abs(1 - by_u[256]["ratio_beta_nearest"]), 1e-13, "matched first harmonic")
    return dict(N=n, q=q, beta_limit=limit, u_scan=scan, harmonic_scan=sweep,
                max_relative_to_zero_mass_refinement=worst)


def lift_value(q, u, h, shift, ar):
    """Mobius expansion of the unit lifts; shift=N-n and r=q/g."""
    g = math.gcd(q, u)
    r = q // g
    if math.gcd(h, r) != 1:
        return 0j
    terms = []
    for d in divisors(g):
        t = g // d
        if math.gcd(d, r) == 1 and shift % t == 0 and ar.mu[d]:
            index = (h * (shift // t) * pow(d * (u // g), -1, r)) % r
            terms.append(ar.mu[d] * t * np.exp(2j * np.pi * index / r))
    return sum(terms)


def poisson_checks(ar):
    n = 512
    samples = [(1, 1, 0.), (19, 1, -1.), (19, 20, 1.25), (18, 33, -0.75),
               (12, 16, 1.5), (21, 126, 0.25), (16, 128, -1.), (15, 21, 0.)]
    worst_lift = worst_poisson = worst_completion = 0.
    count = 0
    rows = []
    for q, u, beta in samples:
        g = math.gcd(q, u)
        r = q // g
        units = [a for a in range(q) if math.gcd(a, q) == 1]
        r_units = [a for a in range(r) if math.gcd(a, r) == 1]
        hmax = math.ceil((1024 + abs(beta)) * u * r / n)
        size = 1 << (max(256, 4*hmax + 1) - 1).bit_length()
        step = r / size
        j = np.arange(max(1, math.floor(n / (4*u*step))), math.ceil(3*n / (4*u*step)) + 1)
        v = j * step
        def amplitude(v):
            z = u * v / n
            return np.log(v) * window(z) * np.exp(2j * np.pi * beta * z)
        # Trapezoid on the real line. Fold sampled v, not the output frequencies.
        period = np.zeros(size, dtype=complex)
        np.add.at(period, j % size, amplitude(v) * step)
        transform = np.fft.fft(period)
        frequencies = np.arange(-hmax, hmax + 1)
        integers = np.arange(1, 3*n // (4*u) + 1)
        for shift in sorted({0, 1, 2*g, q, 210, 255}):
            lifts = np.zeros(r, dtype=complex)
            for h in range(r):
                direct = sum(np.exp(-2j*np.pi*((a*shift) % q)/q) for a in units
                             if (a*(u//g) + h) % r == 0)
                lifts[h] = lift_value(q, u, h, shift, ar)
                worst_lift = max(worst_lift, abs(direct - lifts[h]))
                if g == 1 and math.gcd(h, r) == 1:
                    t = h*shift
                    completed = sum(
                        np.exp(-2j*np.pi*((s*u) % r)/r) *
                        sum(np.exp(2j*np.pi*((s*a + t*pow(a, -1, r)) % r)/r) for a in r_units)
                        for s in range(r)) / r
                    worst_completion = max(worst_completion, abs(completed - lifts[h]))
                count += 1
            transformed = transform[frequencies % size] @ lifts[frequencies % r]
            direct = amplitude(integers) @ ar.ramanujan(q)[(u*integers - shift) % q]
            worst_poisson = max(worst_poisson, abs(direct - transformed))
        rows.append(dict(q=q, u=u, g=g, reduced_modulus=r, beta=beta, abs_h_at_most=hmax))
    check(worst_lift, 2e-12, "unit lift")
    check(worst_completion, 2e-12, "Kloosterman completion")
    check(worst_poisson, 5e-10, "Poisson Fourier sum")
    return dict(N=n, samples=rows, residue_lift_cases=count, max_abs_lift_error=worst_lift,
                max_abs_unit_completion_error=worst_completion, max_abs_poisson_error=worst_poisson)


def modulus_samples(n, ar):
    Q = math.sqrt(n)
    endpoints = np.array([m for m in ar.powers if n < 4*m < 3*n])
    shifts = n - endpoints
    rows = []
    trial_pairs = [(max(p for p in ar.primes if p <= cap), h)
                   for cap, h in ((Q, 1), (2*Q, 1), (1.5*Q, 2))]
    doubled = 2 * trial_pairs[0][0]
    for u, h in [*trial_pairs, (doubled, 1), (doubled, 2)]:
        moduli = [q for q in range(math.isqrt(n)+1) if n < 4*q*q and math.gcd(q, h*u) == 1]
        total = np.zeros(len(endpoints), dtype=complex)
        reciprocal = np.zeros_like(total)
        for q in moduli:
            residue = h * shifts * pow(u, -1, q) % q
            total += np.exp(2j * np.pi * residue / q)
            inverse_residue = -h * shifts * pow(q, -1, u) % u
            reciprocal += np.exp(2j*np.pi*(h*shifts/(u*q) + inverse_residue/u))
        error = float(max(abs(total - reciprocal)))
        check(error, 1e-10, "additive reciprocity")
        stats = {}
        conductor = u // np.gcd(h*shifts, u)
        diagonal = conductor == 1
        for tag, selected in (("all", np.ones(len(shifts), dtype=bool)),
                              ("u_divides_h_shift", diagonal), ("remaining", ~diagonal),
                              ("reduced_denominator_2", conductor == 2),
                              ("reduced_denominator_above_2", conductor > 2)):
            where = np.flatnonzero(selected)
            record = {"count": len(where)}
            if len(where):
                ratios = abs(total[where]) / len(moduli)
                j = where[int(np.argmax(ratios))]
                record.update(min_ratio=float(min(ratios)), median_ratio=float(np.median(ratios)),
                              rms_ratio=float(np.sqrt(np.mean(ratios ** 2))), max_ratio=float(max(ratios)),
                              max_example=dict(n=int(endpoints[j]), real=float(total[j].real),
                                               imag=float(total[j].imag)))
            stats[tag] = record
        if n == max(TARGETS) and u == 251 and h == 1:
            check(stats["remaining"]["median_ratio"], 0.12, "finite nonresonant median")
            check(1 - stats["u_divides_h_shift"]["median_ratio"], 0.12, "finite coherent median")
        rows.append(dict(u=u, h=h, q_first=moduli[0], q_last=moduli[-1], modulus_count=len(moduli),
                         max_abs_reciprocity_error=error, statistics=stats))
    return dict(N=n, rows=rows)


def geometric_trace_check(n, cutoff, ar):
    """Reconstruct a full top Type II block on the geometric side of Kuznetsov.

    Aliasing h mod r is exact by Poisson; the transform below is a finite DFT
    of the original samples of the free cofactor. No eigenfunctions are sampled.
    """
    Q = math.sqrt(n)
    normalizer = Q / float(omega(np.arange(1, math.isqrt(n) + 1) / Q).sum())
    constants, bumps = kernel_grid(n, n)
    endpoints = np.flatnonzero(ar.lam[:n + 1] * window(np.arange(n + 1) / n))
    shifts = n - endpoints
    right = ar.lam[endpoints] * window(endpoints / n)
    terms = vaughan_arrays(n, cutoff, cutoff, floor_root(n ** 7, 16), ar)
    left = terms["II"] * window(np.arange(n + 1) / n)
    left_nodes = np.flatnonzero(left)
    offsets = left_nodes[:, None] - shifts
    multipliers = np.zeros(3*n // 4 + 1)
    for a in range(cutoff + 1, len(multipliers)):
        for d in ar.powers:
            if a*d >= len(multipliers):
                break
            if d > cutoff:
                multipliers[a*d] += ar.mu[a] * ar.lam[d]

    @cache
    def kl_table(r):
        indices = np.arange(r)
        units = [a for a in range(r) if math.gcd(a, r) == 1]
        inv = [pow(a, -1, r) for a in units]
        phase = np.exp(2j * np.pi * indices / r)
        table = phase[np.outer(indices, units) % r] @ phase[np.outer(inv, indices) % r]
        return phase, table

    rows = []
    maximum = 0.
    for q in range(math.isqrt(n // 4) + 1, math.isqrt(n) + 1):
        kernel = grid_kernel(q, constants, bumps)
        raw = left[left_nodes] @ (kernel[abs(offsets)] * ar.ramanujan(q)[offsets % q]) @ right
        trace = np.zeros(3, dtype=complex)
        for ell in map(int, np.flatnonzero(multipliers)):
            g = math.gcd(ell, q)
            r = q // g
            b = ell // g
            free = np.arange(n // (4*ell) + 1, (3*n - 1) // (4*ell) + 1)
            samples = window(ell*free/n)[:, None] * kernel[abs(ell*free[:, None] - shifts)]
            folded = np.zeros((r, len(right)))
            np.add.at(folded, free % r, samples)
            aliases = np.fft.fft(folded, axis=0) * right[None, :] * multipliers[ell]
            if r == 1:
                trace[0] += aliases[0] @ ar.ramanujan(q)[shifts % q]
                continue
            h = np.arange(r)
            phase, kl = kl_table(r)
            for d in divisors(g):
                t = g // d
                valid = shifts % t == 0
                # Mobius sum over levels k|r, k|h*d*b, as on the geometric side of (M19).
                primitive = sum(ar.mu[k] * ((h*d*b) % k == 0) for k in divisors(r))
                coeff = aliases[:, valid] * (ar.mu[d] * t / r * primitive[:, None])
                T = np.outer(h, shifts[valid] // t) % r
                trace[1] += np.sum(coeff * kl[0, T])
                nonzero = phase[(-h[1:]*d*b) % r] @ kl[1:, :]
                trace[2] += np.sum(coeff * nonzero[T])
        factor = normalizer / n
        trace *= factor
        raw *= factor
        maximum = max(maximum, abs(sum(trace) - raw), float(max(abs(trace.imag))))
        rows.append(dict(q=q, raw_type_II=float(raw), reduced_modulus_one=float(trace[0].real),
                         s_zero=float(trace[1].real), s_nonzero=float(trace[2].real)))
    check(maximum, 2e-9, "complete geometric trace reconstruction")
    return dict(N=n, U_equals_V=cutoff, top_moduli=rows, max_abs_residual=float(maximum))


def compute():
    largest = max(TARGETS)
    ar = Arithmetic(largest)
    every_cutoff = range(1, floor_root(largest, 3) + 1)
    formal_total = sum(exact_log_check(largest, k, k, ar) for k in every_cutoff)
    return dict(format_version=1, targets=list(TARGETS),
                all_cutoffs_formal_check=dict(U_equals_V=list(every_cutoff), m_min=1,
                                              m_max=largest, integer_rows=formal_total),
                conventions=dict(
                    centered="F18, sharp dyadic J, all q and prime powers, pole subtracted once",
                    cutoff_margin="delta=1/16; balanced exponent (1/2-delta)/2 = 7/32",
                    fourier_ratio="abs(Fhat_{u,beta}(h/q))/Fhat_{u,0}(0), with the log(v) weight",
                    phase_ratio="abs(sum over admissible q of e_q(h*(N-n)*inverse(u)))/modulus_count",
                    phase_sample="all prime powers N/4<n<3N/4; unweighted q in (sqrt(N)/2,sqrt(N)]",
                    pole="tensor Gauss quadrature; independent power-of-two lattice with at least 1024 samples per narrowest kernel scale",
                    formal_logs="integer coefficient comparison in the basis log(p), all 1<=m<=N"),
                centered_blocks=[centered_blocks(n, ar) for n in TARGETS],
                fourier=[frequency_samples(n, ar) for n in TARGETS],
                cross_modulus=[modulus_samples(n, ar) for n in TARGETS],
                geometric_trace=[geometric_trace_check(n, u, ar) for n, u in ((256, 3), (256, 6), (512, 3))],
                poisson_and_lifts=poisson_checks(ar))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="recompute and compare every output byte")
    args = parser.parse_args()
    data = (json.dumps(compute(), indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    digest = hashlib.sha256(data).hexdigest()
    if args.verify:
        if not OUTPUT.exists() or OUTPUT.read_bytes() != data:
            raise SystemExit(f"verification failed against {OUTPUT.name}; recomputed SHA-256 {digest}")
        print(f"Verified {OUTPUT.name} byte for byte, SHA-256 {digest}")
    else:
        temporary = OUTPUT.with_name(f".{OUTPUT.name}.{os.getpid()}.tmp")
        try:
            temporary.write_bytes(data)
            temporary.replace(OUTPUT)
        finally:
            temporary.unlink(missing_ok=True)
        print(f"Wrote {OUTPUT.name}, SHA-256 {digest}")


if __name__ == "__main__":
    main()
