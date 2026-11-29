#!/usr/bin/env python3
"""Track F. Finite prime-side reconstruction of the smooth Goldbach spectrum."""
import os
for thread_setting in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                       "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[thread_setting] = "1"

import argparse
import hashlib
import json
import math
from functools import cache
from pathlib import Path
import numpy as np


@cache
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


@cache
def prime_factors(n):
    factors = []
    p = 2
    while p * p <= n:
        power = 1
        while n % p == 0:
            n //= p
            power *= p
        if power > 1:
            factors.append((p, power))
        p += 1
    if n > 1:
        factors.append((n, n))
    return tuple(factors)


@cache
def mu(n):
    factors = prime_factors(n)
    return 0 if any(p != power for p, power in factors) else (-1) ** len(factors)


@cache
def phi(n):
    return math.prod(power - power // p for p, power in prime_factors(n))


@cache
def ramanujan(q):
    k = np.arange(q)
    return sum(d * mu(q // d) * (k % d == 0) for d in divisors(q))


def bump(t):
    t = np.asarray(t)
    vals = np.zeros_like(t, dtype=float)
    mask = abs(t) < 1
    vals[mask] = np.exp(1 - 1 / (1 - t[mask] ** 2))
    return vals


@cache
def omega_mass():
    # Periodic trapezoid on the bump's full compact support.
    return float(bump(4 * (np.arange(8192) / 8192 - 0.75)).sum() / 8192)


def omega(t):
    return bump(4 * (np.asarray(t) - 0.75)) / omega_mass()


def unit_characters(q):
    """Independently enumerate the dual of each local unit group by CRT."""
    if q == 1:
        return np.ones((1, 1), dtype=complex)
    residues = np.arange(q)
    tables = []
    for p, modulus in prime_factors(q):
        size = phi(modulus)
        local = np.zeros((size, modulus), dtype=complex)
        if p == 2 and modulus >= 8:
            length = size // 2
            for k in range(length):
                phase = np.exp(2j * np.pi * np.arange(length) * k / length)
                a = pow(5, k, modulus)
                local[:, a] = np.tile(phase, 2)
                local[:, -a % modulus] = np.r_[phase, -phase]
        else:
            for gen in range(1, modulus):
                if math.gcd(gen, modulus) == 1 and all(
                    pow(gen, size // f, modulus) != 1 for f, _ in prime_factors(size)
                ):
                    break
            for k in range(size):
                local[:, pow(gen, k, modulus)] = np.exp(2j * np.pi * k * np.arange(size) / size)
        tables.append(local[:, residues % modulus])
    table = np.ones((1, q), dtype=complex)
    for local in tables:
        table = (table[:, None, :] * local[None, :, :]).reshape(-1, q)
    return table


@cache
def primitive(q):
    units = np.array([a for a in range(q) if math.gcd(a, q) == 1])
    proper = []
    for p, _ in prime_factors(q):
        modulus = q // p
        _, groups = np.unique(units % modulus, return_inverse=True)
        first = [np.flatnonzero(groups == i)[0] for i in range(max(groups) + 1)]
        proper.append(units[np.array(first)[groups]])
    return [row for row in unit_characters(q)
            if all(np.max(abs(row[units] - row[lifts])) > 1e-9 for lifts in proper)]


def conductor_checks():
    """Direct three-Gauss-sum definition versus conductor and product formulas."""
    worst = dict(mixed=0., pair=0., product_gauss=0., additive_inverse=0., orthogonality=0.)
    pair_count = 0
    moduli = list(range(1, 37)) + [40, 45, 60, 72]
    for q in moduli:
        a = np.array([v for v in range(q) if math.gcd(v, q) == 1])
        chars = [(d, v) for d in divisors(q) for v in primitive(d)]
        assert len(chars) == phi(q)
        X = np.array([v[a % d] for d, v in chars])
        worst["orthogonality"] = max(worst["orthogonality"],
                                     float(np.max(abs(X @ X.conj().T / phi(q) - np.eye(phi(q))))))
        tau_q = X.conj() @ np.exp(2j * np.pi * a / q)
        taus = [np.dot(np.conj(v), np.exp(2j * np.pi * np.arange(d) / d)) for d, v in chars]
        # Cache the primitive character inducing each product on its lcm.
        pairs = []
        for i, (d, v) in enumerate(chars):
            for j, (e, z) in enumerate(chars):
                mod = math.lcm(d, e)
                ell = q // mod
                units = np.array([u for u in range(mod) if math.gcd(u, mod) == 1])
                product = v[units % d] * z[units % e]
                for f in divisors(mod):
                    found = next((c for c in primitive(f)
                                  if np.max(abs(c[units % f] - product)) < 1e-9), None)
                    if found is not None:
                        break
                assert found is not None
                ftau = np.dot(found, np.exp(2j * np.pi * np.arange(f) / f))
                r, s = mod // d, mod // e
                base = (mu(r) * mu(s) * np.conj(v[r % d] * z[s % e]) *
                        taus[i] * taus[j] / phi(mod) ** 2)
                pairs.append((i, j, mod, ell, units, product, f, found, ftau, base))
        for n in sorted({0, 1, 2, 6, 12, 30, 512, q, q + 2}):
            twist = np.exp(-2j * np.pi * n * a / q)
            direct = np.outer(tau_q, tau_q) * ((X * twist) @ X.T) / phi(q) ** 2
            for i, (d, v) in enumerate(chars):
                ell = q // d
                val = (mu(d) * d * np.conj(v[n % d]) * ramanujan(ell)[(-n) % ell]
                       / (phi(d) * phi(ell)) ** 2) if mu(q) else 0.
                worst["mixed"] = max(worst["mixed"], abs(val - direct[0, i]))
            for i, j, mod, ell, units, product, f, c, ftau, base in pairs:
                t = mod // f
                g = ftau * sum(h * mu(t // h) * c[(t // h) % f] * np.conj(c[(-n // h) % f])
                               for h in divisors(t) if n % h == 0)
                actual_g = np.dot(product, np.exp(-2j * np.pi * (n % mod) * units / mod))
                worst["product_gauss"] = max(worst["product_gauss"], abs(actual_g - g))
                val = 0j
                if mu(ell) and math.gcd(ell, mod) == 1:
                    val = base * g * ramanujan(ell)[(-n) % ell] / phi(ell) ** 2
                worst["pair"] = max(worst["pair"], abs(val - direct[i, j]))
            inverse = X.T @ direct @ X
            expected = ramanujan(q)[(a[:, None] + a - n) % q]
            worst["additive_inverse"] = max(worst["additive_inverse"], float(np.max(abs(inverse - expected))))
            pair_count += len(pairs)
    assert max(worst.values()) < 3e-10, worst
    return dict(moduli=moduli, pair_target_tests=pair_count, maximum_absolute_errors=worst,
                mixed_sign_witness=dict(q=3, d=1, N=512, definition=-0.25, extra_mu_ell=0.25))


def prime_power_data(n):
    lam = np.zeros(n + 1)
    base = np.zeros(n + 1, dtype=int)
    prime = np.ones(n + 1, dtype=bool)
    prime[:2] = False
    for p in range(2, math.isqrt(n) + 1):
        if prime[p]:
            prime[p*p::p] = False
    for p in map(int, np.flatnonzero(prime)):
        m = p
        while m <= n:
            lam[m] = math.log(p)
            base[m] = p
            m *= p
    return lam, base


def divisor_regrouping_checks(lam, base):
    """Finite checks of the signed small-divisor regrouping and its Fourier symbol."""
    def smooth_part(value):
        return math.prod(power for p, power in prime_factors(value) if p <= 7)

    def coeff(b, ell):
        return mu(b) * b / phi(b) if math.gcd(b, ell) == 1 else 0.

    errors = []
    symbol_error = 0.
    for n, D, ell in [(512, 12, 1), (2046, 24, 2), (4096, 46, 5)]:
        direct = []
        triples = set()
        for b in range(D // 2, 2 * D + 1):
            for k in range(1, n // b + 1):
                p = n - b*k
                if not (n/4 < p < 3*n/4 and base[p] == p):
                    continue
                small_b, small_k = smooth_part(b), smooth_part(k)
                triples.add((small_b * small_k, b // small_b, k // small_k))
                direct.append(lam[p] * coeff(b, ell) * float(bump(math.log2(b/D))) *
                              float(bump(4 * (p/n - 0.5))))
        grouped = []
        for h, b0, k0 in sorted(triples):
            p = n - h*b0*k0
            inner = math.fsum(coeff(s, ell) * float(bump(math.log2(s*b0/D))) for s in divisors(h))
            grouped.append(lam[p] * float(bump(4 * (p/n - 0.5))) * coeff(b0, ell) * inner)
            for t in (0., 0.5, 11.25):
                left = sum(coeff(s, ell) * np.exp(1j*t*math.log(s)) for s in divisors(h))
                right = math.prod(1 + coeff(r, ell) * np.exp(1j*t*math.log(r)) for r, _ in prime_factors(h))
                symbol_error = max(symbol_error, abs(left - right))
        errors.append(abs(math.fsum(direct) - math.fsum(grouped)))
    assert max(errors + [symbol_error]) < 2e-11
    return dict(regrouping_errors=errors, max_divisor_symbol_error=symbol_error)


def completion_checks():
    """Compare the completed unit and nonunit terms to the original additive sum.

    The DFT at h mod q' gives the Poisson sum over the entire frequency class.
    """
    n_total = 128
    worst = {"unit_Kloosterman": 0., "nonunit": 0.}
    moduli = [1, 5, 8, 12, 15, 18, 25]
    for q in moduli:
        units = np.array([a for a in range(q) if math.gcd(a, q) == 1])
        e = np.exp(2j * np.pi * np.arange(q) / q)
        residues = np.arange(q)
        inv = np.array([pow(int(a), -1, q) for a in units])
        for n in (43, 64, n_total):
            original = [0j, 0j]
            nonunit = 0j
            coefficients = np.zeros((q, q), dtype=complex)
            for u in range(1, 3*n_total//4 + 1):
                if not mu(u):
                    continue
                v = np.arange(1, 3*n_total//(4*u) + 1)
                at = u*v/n_total
                weight = mu(u) * np.log(v) * bump(4 * (at - 0.5)) * np.exp(2j*np.pi*0.37*at)
                g = math.gcd(u, q)
                original[g != 1] += e[(units * (n - n_total)) % q] @ (e[(units[:, None] * u*v) % q] @ weight)
                qp = q // g
                ep = np.exp(2j*np.pi*np.arange(qp)/qp)
                modes = ep[(-np.arange(qp)[:, None] * v) % qp] @ weight
                if g == 1:
                    coefficients += modes[:, None] * e[(-residues*u) % q]
                else:
                    s = np.arange(qp)
                    for h in range(qp):
                        if math.gcd(h, qp) == 1:
                            lift = ep[(s * h * pow(u//g, -1, qp)) % qp] @ ramanujan(q)[(n-n_total+g*s) % q]
                            nonunit += modes[h] * lift / qp
            unit = 0j
            for h in units:
                kl = e[(residues[:, None] * units + h*(n_total-n)*inv) % q].sum(axis=1)
                unit += coefficients[h] @ kl / q
            worst["unit_Kloosterman"] = max(worst["unit_Kloosterman"], abs(unit - original[0]))
            worst["nonunit"] = max(worst["nonunit"], abs(nonunit - original[1]))
    assert max(worst.values()) < 2e-10, worst
    return dict(moduli=moduli, signed_frequency_shifts=[43-n_total, 64-n_total, 0],
                maximum_absolute_errors=worst)


def next_power_two(x):
    return 1 << (math.ceil(x) - 1).bit_length()


def density_samples(u, n):
    w = bump(4 * (u - 0.5))
    # Values of the rational density outside the support have no effect.
    z = np.clip(u, 0.25, 0.75)
    return np.stack((w, w / z, 0.5 * w / (z - 1 / n), 0.5 * w / (z + 1 / n)))


class ContinuousPairing:
    """Periodic Fourier integration of the continuous sides. Period is 2."""
    def __init__(self, n, bandwidth, samples_per_width):
        self.n = n
        self.bandwidth = bandwidth
        self.grid_multiple = max(1, (bandwidth + n) // n)
        self.eval_size = 2 * self.grid_multiple * n
        size = next_power_two(4 * (bandwidth + 1))
        s = 2 * np.fft.fftfreq(size)
        fields = density_samples(0.5 + s, n)
        self.integrals = (2 / size) * np.fft.rfft(fields).conj()[:, :bandwidth + 1]
        self.fourier_products = (self.integrals[:, None] * self.integrals[None, :]).real
        self.fourier_products[:, :, 1:] *= 2
        # Each row is the even bump omega(|y|/z)/z. On |y|<=1/2 only r<=Q matters.
        Q = math.sqrt(n)
        self.coeff = np.zeros((math.isqrt(n) + 1, bandwidth + 1))
        for r in range(1, math.isqrt(n) + 1):
            z = r / Q
            size = next_power_two(max(2 * (bandwidth + 1), 2 * samples_per_width / z))
            # On the half circle only indices in [size*z/4, size*z/2] need evaluation.
            lo = max(1, math.floor(size * z / 4))
            hi = min(size // 2, math.ceil(size * z / 2))
            idx = np.arange(lo, hi + 1)
            sampled = np.zeros(size)
            sampled[idx] = omega(2 * idx / (size * z)) / z
            sampled[-idx] = sampled[idx]
            self.coeff[r] = np.fft.rfft(sampled)[:bandwidth + 1].real / size

    def pair(self, q, a0, residues, discrete, m, principal, scale):
        n = self.n
        h = -self.coeff[q::q].sum(axis=0)
        h[0] += a0
        phase = ramanujan(q)
        gram = (self.fourier_products @ h) * (scale * phase[(residues[:, None] + residues - n) % q])
        # irfft uses the two conjugate frequencies for each positive k.
        at_m = np.fft.irfft(self.integrals * h, n=self.eval_size) * self.eval_size
        continuous_at_m = at_m[:, ((m - n // 2) * self.grid_multiple) % self.eval_size]
        cd = (continuous_at_m * phase[(residues[:, None] + m - n) % q]) @ discrete * scale
        pole = np.array([n * principal, 0., 0., 0.])
        trivial = np.array([0., -principal, 1., 1.])
        terms = [float(pole @ gram @ pole), float(pole @ gram @ trivial),
                 float(trivial @ gram @ trivial), float(pole @ cd), float(trivial @ cd)]
        # Independent AP projection. Include the ramified prime powers in the mass.
        projected_mass = continuous_at_m[0] * discrete
        ap = math.fsum(b * mu(q // b) * float(projected_mass[(m - n) % b == 0].sum())
                       for b in divisors(q))
        return terms, abs(scale * pole[0] * ap - terms[3])


@cache
def panel_rule(left, right):
    node, weight = np.polynomial.legendre.leggauss(32)
    edges = np.linspace(left, right, 13)
    half = (edges[1] - edges[0]) / 2
    return ((edges[:-1, None] + half * (1 + node)).ravel(), np.tile(half * weight, 12))


def check_continuous_in_real_space(n, q, a0, m, discrete, residues, scale, reference):
    """Independent quadrature after y = ±(r/Q)t. No Fourier coefficients or FFT."""
    v, dv = panel_rule(0.25, 0.75)
    nodes, dt = panel_rule(0.5, 1.)
    weights = dt * omega(nodes)
    fields = density_samples(v, n)
    points = np.r_[v, m / n]
    vals = np.tile((a0 * (fields @ dv))[:, None], (1, len(points)))
    for r in range(q, math.isqrt(n) + 1, q):
        shift = (r / math.sqrt(n)) * nodes
        for sign in (-1, 1):
            vals -= density_samples(1 - points[:, None] + sign * shift, n) @ weights
    principal = mu(q) / phi(q)
    pole = np.array([principal * n, 0., 0., 0.])
    trivial = np.array([0., -principal, 1., 1.])
    phase = ramanujan(q)
    gram = ((vals[:, :len(v)] * dv) @ fields.T) * scale * phase[(residues[:, None] + residues - n) % q]
    cd = (vals[:, len(v):] * phase[(residues[:, None] + m - n) % q]) @ discrete * scale
    values = np.array([pole @ gram @ pole, pole @ gram @ trivial, trivial @ gram @ trivial,
                       pole @ cd, trivial @ cd])
    return float(np.max(abs(values - reference)))


def normal_bumps(n, Q):
    """Samples of each scaled bump at nonnegative integer offsets k/N."""
    pieces = []
    for r in range(math.isqrt(n) + 1):
        if r == 0:
            pieces.append(None)
            continue
        lo = math.ceil(r * Q / 2)
        hi = min(n // 2, math.floor(r * Q))
        idx = np.arange(lo, hi + 1)
        pieces.append((slice(lo, hi + 1), Q / r * omega(idx / (r * Q))))
    return pieces


def summarize(rows):
    keys = ["pole_pole", "pole_zero", "zero_zero", "trivial", "local", "arithmetic"]
    signed = {key: math.fsum(row[key] for row in rows) for key in keys}
    absolute = {key: math.fsum(abs(row[key]) for row in rows) for key in ("pole_zero", "zero_zero")}
    return dict(signed=signed, sum_of_absolute=absolute)


def dyadic_blocks(n, rows):
    # Exact integer tests for the real cutoffs Q/2^j, including square endpoints.
    blocks = []
    scale = 1
    while scale * scale <= n:
        block = [r for r in rows if (scale * r["q"]) ** 2 <= n < (2 * scale * r["q"]) ** 2]
        if block:
            stats = summarize(block)
            total = stats["signed"]["zero_zero"]
            absolute = stats["sum_of_absolute"]["zero_zero"]
            ratio = abs(total) / absolute if absolute else None
            blocks.append(dict(divide_Q_by=scale, first=block[0]["q"], last=block[-1]["q"],
                               count=len(block), sum_Z1=stats["signed"]["pole_zero"],
                               sum_abs_Z1=stats["sum_of_absolute"]["pole_zero"],
                               sum_Z2=total, sum_abs_Z2=absolute, ratio=ratio,
                               ratio_times_sqrt_count=None if ratio is None else ratio * math.sqrt(len(block))))
        scale *= 2
    assert sum(b["count"] for b in blocks) == len(rows)
    return blocks


def one_target(n, lam, base, settings):
    Q = math.sqrt(n)
    qmax = math.isqrt(n)
    r = np.arange(1, qmax + 1)
    normalizer = float(Q / omega(r / Q).sum())
    scale = normalizer / n
    constant = np.r_[0., omega(r / Q) * Q / r]
    bumps = normal_bumps(n, Q)
    radius = n // 4
    grid = np.arange(n // 2 - radius, n // 2 + radius + 1)
    mass = lam[grid] * bump(4 * (grid / n - 0.5))
    indices = np.flatnonzero(mass)
    m = grid[indices]
    reference = float(mass @ mass[::-1])
    size = next_power_two(2 * len(grid) - 1)
    base_convolution = np.fft.irfft(np.fft.rfft(mass, n=size) ** 2, n=size)[:2 * len(grid) - 1]
    assert abs(base_convolution[2 * radius] - reference) < 1e-9
    integers = np.arange(-2 * radius, 2 * radius + 1)
    positive_k = np.arange(n // 2 + 1)
    delta = np.zeros(len(positive_k))
    continuous = [ContinuousPairing(n, *parameters) for parameters in settings]
    residues = np.array([0, 0, 1, -1])
    rows = []
    checks = dict(max_abs_pairing_refinement=0., max_abs_row_closure=0., max_abs_PD_divisor=0.,
                  max_abs_sparse_vs_fft=0., max_abs_Z1_refinement=0., max_abs_Z2_refinement=0.)
    direct_quadrature = {}
    for q in range(1, qmax + 1):
        a0 = float(constant[q::q].sum())
        h = np.full(len(positive_k), a0)
        for j in range(q, qmax + 1, q):
            interval, values = bumps[j]
            h[interval] -= values
        kernel = h * ramanujan(q)[positive_k % q] * scale
        delta += kernel
        discrete = mass[indices].copy()
        for p, power in prime_factors(q):
            discrete[base[m] == p] *= -1 / (p - 1) if p == power else 0
        diff = discrete - mass[indices]
        changed = np.flatnonzero(diff)
        full_kernel = kernel[abs(integers)]
        raw = float(base_convolution @ full_kernel)
        dd = raw
        for j in changed:
            dd += 2 * diff[j] * (mass @ kernel[abs(grid + m[j] - n)])
        if len(changed):
            dd += diff[changed] @ kernel[abs(m[changed, None] + m[changed] - n)] @ diff[changed]
        if q in {1, 6, qmax // 2, qmax}:
            dense = np.zeros_like(mass)
            dense[indices] = discrete
            conv = np.fft.irfft(np.fft.rfft(dense, n=size) ** 2, n=size)[:len(integers)]
            checks["max_abs_sparse_vs_fft"] = max(checks["max_abs_sparse_vs_fft"],
                                                  abs(float(conv @ full_kernel) - dd))
        estimates = []
        for precision in continuous:
            # q=Q has identically zero kernel throughout the support.
            if q*q == n:
                pair, ap_error = [0.] * 5, 0.
            else:
                pair, ap_error = precision.pair(q, a0, residues, discrete, m, mu(q) / phi(q), scale)
            checks["max_abs_PD_divisor"] = max(checks["max_abs_PD_divisor"], ap_error)
            pp, pt, tt, pd, td = pair
            pz = pp - pt - pd
            zz = pp - 2 * pt + tt - 2 * pd + 2 * td + dd
            estimates.append(np.array([*pair, pz, zz]))
        changes = abs(estimates[0] - estimates[-1])
        checks["max_abs_pairing_refinement"] = max(checks["max_abs_pairing_refinement"], max(changes[:5]))
        checks["max_abs_Z1_refinement"] = max(checks["max_abs_Z1_refinement"], changes[5])
        checks["max_abs_Z2_refinement"] = max(checks["max_abs_Z2_refinement"], changes[6])
        pp, pt, tt, pd, td, pz, zz = estimates[-1]
        if (n, q) in {(512, 1), (512, 6), (4096, 31), (32768, 91), (32768, 121), (32768, 162)}:
            direct_quadrature[q] = check_continuous_in_real_space(
                n, q, a0, m, discrete, residues, scale, estimates[-1][:5])
            assert direct_quadrature[q] < 5e-8, (n, q, direct_quadrature[q])
        trivial_part = -2 * td - tt
        local = raw - dd
        checks["max_abs_row_closure"] = max(checks["max_abs_row_closure"],
                                            abs(pp - 2 * pz + zz + trivial_part + local - raw))
        assert mu(q) or (pp == 0 and pz == 0)
        rows.append(dict(q=q, pole_pole=pp, pole_zero=pz, zero_zero=zz,
                         trivial=trivial_part, local=local, arithmetic=raw))
    delta[0] -= 1.
    checks["max_abs_delta_error"] = float(max(abs(delta)))
    totals = summarize(rows)
    s = totals["signed"]
    checks["abs_direct_minus_arithmetic"] = abs(reference - s["arithmetic"])
    checks["abs_direct_minus_reconstruction"] = abs(reference - (s["pole_pole"] - 2*s["pole_zero"] +
                                                       s["zero_zero"] + s["trivial"] + s["local"]))
    assert checks["max_abs_delta_error"] < 3e-13, (n, checks)
    assert max(checks.values()) < 3e-7, (n, checks)
    return dict(N=n, floor_Q=qmax, c_Q=normalizer, R_direct=reference,
                totals=totals, dyadic=dyadic_blocks(n, rows), checks=checks,
                independent_real_quadrature_errors=direct_quadrature, by_q=rows)


def regression(xs, ys):
    points = [(math.log(x), math.log(y)) for x, y in zip(xs, ys) if x > 0 and y > 0]
    x, y = np.array(points).T
    xc, yc = x - x.mean(), y - y.mean()
    slope = float((xc @ yc) / (xc @ xc))
    residual = yc - slope * xc
    return dict(slope=slope, intercept=float(y.mean() - slope * x.mean()),
                R_squared=float(1 - residual @ residual / (yc @ yc)),
                included=len(points), excluded=len(xs) - len(points))


def fits(targets):
    n = [t["N"] for t in targets]
    out = {}
    for name in ["pole_zero", "zero_zero"]:
        out[name] = dict(absolute_of_sum=regression(n, [abs(t["totals"]["signed"][name]) for t in targets]),
                         sum_of_absolute=regression(n, [t["totals"]["sum_of_absolute"][name] for t in targets]))
    blocks = [t["dyadic"][0] for t in targets]
    count = [b["count"] for b in blocks]
    out["top_ratio_vs_count"] = regression(count, [b["ratio"] for b in blocks])
    out["top_ratio_range"] = [min(b["ratio"] for b in blocks), max(b["ratio"] for b in blocks)]
    out["top_ratio_times_sqrt_count_range"] = [min(b["ratio_times_sqrt_count"] for b in blocks),
                                               max(b["ratio_times_sqrt_count"] for b in blocks)]
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="regenerate in memory and compare every byte")
    args = parser.parse_args()
    # Six equal intervals per octave, nearest even integer, ties upward.
    ns = [2 * math.floor(256 * 2 ** (j / 6) + 0.5) for j in range(37)]
    assert len(set(ns)) == 37 and (ns[0], ns[-1]) == (512, 32768)
    settings = ((512, 768), (1024, 1536))
    lam, base = prime_power_data(max(ns))
    results = [one_target(n, lam, base, settings) for n in ns]
    # Wave 1's independent normal/tangent Gauss rules, values rounded in its published table.
    wave1 = {256: [81.215541, 6.558479, 3.394458, -1.206954, 3.099074],
             510: [419.743298, 4.474456, 49.866104, 0.634583, -17.060040]}
    previous = []
    for n, reference in wave1.items():
        rec = one_target(n, lam, base, settings)
        vals = [rec["totals"]["signed"][k] for k in ("pole_pole", "pole_zero", "zero_zero", "trivial", "local")]
        error = max(abs(a - b) for a, b in zip(vals, reference))
        assert error < 5.1e-7, (n, vals, error)
        previous.append(dict(N=n, reference=reference, computed=vals, max_abs_error=error))
    data = dict(
        specification=dict(target_rule="N_j=2*floor(256*2**(j/6)+1/2), j=0,...,36",
                           mixed="Z1=[P,Z], coefficient -2", double="Z2=[Z,Z], coefficient +1",
                           weighting="Track E bump weights, natural von Mangoldt, ordered pairs including prime powers",
                           continuous_settings=dict(period=2, frequency_cutoffs=[s[0] for s in settings],
                                                    minimum_samples_per_scaled_width=[s[1] for s in settings]),
                           dyadic="sqrt(N)/2^(j+1) < q <= sqrt(N)/2^j; count includes all integer q",
                           regression="unweighted OLS in natural logs, zeros excluded; deterministic descriptive sample"),
        algebra=conductor_checks(), divisor_regrouping=divisor_regrouping_checks(lam, base),
        Kloosterman_completion=completion_checks(),
        wave1_cross_check=previous,
        totals_checked=dict(targets=len(results), modulus_rows=sum(len(t["by_q"]) for t in results)),
        maximum_errors={k: max(t["checks"][k] for t in results) for k in results[0]["checks"]},
        fits=fits(results), fits_upper_half_by_log_range=fits([t for t in results if t["N"] >= 4096]),
        targets=results)
    payload = (json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()
    path = Path(__file__).resolve().with_name("results.json")
    if args.verify:
        if path.read_bytes() != payload:
            raise SystemExit("results.json differs from the regenerated bytes")
    else:
        path.write_bytes(payload)
    print(f"{'verified' if args.verify else 'wrote'} {len(payload)} bytes; SHA-256 {hashlib.sha256(payload).hexdigest()}")
    print(json.dumps({k: data[k] for k in ("totals_checked", "maximum_errors", "fits")}, indent=2))


if __name__ == "__main__":
    main()
