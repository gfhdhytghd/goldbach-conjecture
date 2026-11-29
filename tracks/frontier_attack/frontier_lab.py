"""Reproduce the two Goldbach reductions in THEOREMS.md. Python + NumPy only."""
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import cache
from math import factorial, gcd, isqrt, log, sqrt
from pathlib import Path
import json
import math
import os
import platform

# Small matrix products benefit from one thread and deterministic reduction order.
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np


@cache
def divisors(n):
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return tuple(small + [n // d for d in reversed(small) if d * d != n])


def arithmetic(limit):
    prime = np.ones(limit + 1, dtype=bool)
    prime[:2] = False
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = False
    mu = np.ones(limit + 1, dtype=np.int8)
    mu[0] = 0
    for p in np.flatnonzero(prime):
        mu[p::p] *= -1
        if p * p <= limit:
            mu[p * p::p * p] = 0
    return prime, mu


def prime_powers(n, prime):
    weight = np.zeros(n + 1)
    base = np.zeros(n + 1, dtype=int)
    for p in np.flatnonzero(prime[:n + 1]):
        k = int(p)
        while k <= n:
            weight[k], base[k] = log(p), p
            k *= int(p)
    return weight, base


@cache
def simplex(a, b):
    return Fraction(factorial(a) * factorial(b), factorial(a + b + 2))


@cache
def marginal_moment(a, b, c, d):
    return Fraction(factorial(b + d) * factorial(a + c + 2),
                    (a + 1) * (c + 1) * factorial(a + b + c + d + 3))


def exact_matrices(degree):
    basis = [(a, k - a) for k in range(degree + 1) for a in range(k + 1)]
    mass = [[simplex(a + c, b + d) for c, d in basis] for a, b in basis]
    energy = [[marginal_moment(a, b, c, d) + marginal_moment(b, a, d, c)
               for c, d in basis] for a, b in basis]
    return basis, mass, energy


def whiten_exact(mass, energy):
    """Congruence by rational elementary operations. Divide by norms only at the end."""
    size = len(mass)
    b = [row[:] for row in mass]
    a = [row[:] for row in energy]
    for j in range(size):
        assert b[j][j] > 0
        factors = [b[i][j] / b[j][j] for i in range(j + 1, size)]
        for i, f in enumerate(factors, j + 1):
            # b only needs its as yet unreduced lower triangle.
            for k in range(j + 1, i + 1):
                b[i][k] -= f * b[k][j]
            a[i] = [x - f * y for x, y in zip(a[i], a[j])]
        for row in a:
            for i, f in enumerate(factors, j + 1):
                row[i] -= f * row[j]
    assert all(a[i][j] == a[j][i] for i in range(size) for j in range(i))
    norms = np.sqrt([float(b[j][j]) for j in range(size)])
    return np.array(a, dtype=float) / np.outer(norms, norms)


def additive_blocks(basis, matrix, degree):
    index = {m: i for i, m in enumerate(basis)}
    blocks = []
    for sign in (1, -1):
        cols = [[(index[0, 0], 1)]] if sign == 1 else []
        cols += [[(index[j, 0], 1), (index[0, j], sign)] for j in range(1, degree + 1)]
        blocks.append([[sum(s * t * matrix[i][j] for i, s in a for j, t in b)
                        for b in cols] for a in cols])
    return blocks


def positive_definite(mass, energy, upper):
    """Exact Sylvester test on upper*B-A, by symmetric elimination."""
    h = [[upper * b - a for b, a in zip(br, ar)] for br, ar in zip(mass, energy)]
    for j, row in enumerate(h):
        if row[j] <= 0:
            return False
        for i in range(j + 1, len(h)):
            f = h[i][j] / row[j]
            for k in range(j + 1, i + 1):
                h[i][k] -= f * h[k][j]
    return True


def continuum_value():
    with localcontext() as ctx:
        ctx.prec = 65
        z = Decimal("0.28")
        for _ in range(9):
            z -= (z * z.exp() - (-Decimal(1)).exp()) / ((1 + z) * z.exp())
        return +(1 / (1 - z))


def as_decimal(value):
    return Decimal(value.numerator) / Decimal(value.denominator)


def variational():
    degree = 12
    basis, b, a = exact_matrices(degree)
    standard = whiten_exact(b, a)
    continuum = continuum_value()
    eig = float(continuum)
    nodes, weights = legendre(64)
    equation_error = 0.
    for x in np.linspace(0, 1, 33):
        y = (1 - x) * (nodes + 1) / 2
        integral = (1 - x) / 2 * (weights @ [extremal_marginal(t, eig) for t in y])
        equation_error = max(equation_error, abs(integral - (eig - 1 + x) * extremal_marginal(x, eig)))
    assert equation_error < 4e-15
    rows = []
    for k in range(degree + 1):
        n = (k + 1) * (k + 2) // 2
        op = standard[:n, :n]
        eigs, vecs = np.linalg.eigh(op)
        residual = np.linalg.norm(op @ vecs[:, -1] - eigs[-1] * vecs[:, -1])
        assert residual < 1e-13 and eigs[0] > -1e-13
        assert eigs[-1] <= float(continuum) + 3e-15
        rows.append(dict(degree=k, dimension=n, ritz=float(eigs[-1]),
                         positive_eigenvalues=int(sum(eigs > 1e-12)), residual=float(residual)))
    assert all(y["ritz"] >= x["ritz"] - 2e-15 for x, y in zip(rows, rows[1:]))
    assert abs(rows[0]["ritz"] - 4 / 3) < 1e-15
    # Range of the compressed operator is additive. Certify its largest
    # eigenvalue with small exact matrices in both exchange-symmetry sectors.
    blocks = list(zip(additive_blocks(basis, b, degree), additive_blocks(basis, a, degree)))
    lo, hi = Fraction(4, 3), Fraction(7, 5)
    for _ in range(76):
        mid = (lo + hi) / 2
        if all(positive_definite(bb, aa, mid) for bb, aa in blocks):
            hi = mid
        else:
            lo = mid
    assert not all(positive_definite(bb, aa, lo) for bb, aa in blocks)
    assert all(positive_definite(bb, aa, hi) for bb, aa in blocks)
    assert abs(rows[-1]["ritz"] - float(lo)) < 3e-15
    with localcontext() as ctx:
        ctx.prec = 60
        assert as_decimal(hi) < continuum
        return dict(continuum=str(continuum), eigenfunction_quadrature_error=float(equation_error), degree_rows=rows,
                    degree12_exact_bracket=[str(lo), str(hi)],
                    degree12_decimal_bracket=[str(as_decimal(x)) for x in (lo, hi)],
                    continuum_minus_degree12_bracket=[str(continuum - as_decimal(x)) for x in (hi, lo)],
                    limiting_prime_ratios={"BV_or_GRH":float(continuum / 4), "EH":float(continuum / 2)})


def bump(z):
    z = np.asarray(z, dtype=float)
    val = np.zeros_like(z)
    inside = abs(z) < 1
    val[inside] = np.exp(1 - 1 / (1 - z[inside] ** 2))
    return val


@cache
def quadrature(n):
    nodes, weights = np.polynomial.legendre.leggauss(n)
    return 0.5 + 0.25 * nodes, 0.25 * weights


@cache
def omega_mass():
    u, weights = quadrature(160)
    return float(weights @ bump(4 * (u - 0.5)))


def omega(t):
    return bump(4 * (t - 0.75)) / omega_mass()


def hb_kernel(x, y):
    y_abs = np.abs(y)
    j = np.arange(1, math.ceil(1 / x) + 1)
    first = np.sum(omega(x * j) / (x * j))
    h = np.full_like(y_abs, first, dtype=float)
    for j in range(1, math.ceil(2 * float(np.max(y_abs)) / x) + 1):
        h -= omega(y_abs / (x * j)) / (x * j)
    return h


def normalize(Q):
    return float(Q / omega(np.arange(1, math.floor(Q) + 1) / Q).sum())


def ramanujan(q, k, mu):
    k = np.asarray(k)
    return sum(d * int(mu[q // d]) * (k % d == 0) for d in divisors(q))


def delta_experiment(n, prime, mu):
    Q = sqrt(n)
    cq = normalize(Q)
    k = np.arange(-n // 2, n // 2 + 1)
    lam, _ = prime_powers(n, prime)
    f = lam * bump(4 * (np.arange(n + 1) / n - 0.5))
    reference = float(f @ f[::-1])
    convolution = np.convolve(f, f)[n + k]
    assert abs(convolution[n // 2] - reference) < 2e-12
    assert math.isclose(float(convolution.sum()), float(f.sum() ** 2), rel_tol=3e-15)
    smooth = np.zeros(len(k))
    sharp = np.zeros(len(k))
    rows = []
    caps = {max(1, int(Q * frac)) for frac in (0.25, 0.5, 0.75, 1)}
    for q in range(1, int(Q) + 1):
        r = ramanujan(q, k, mu)
        smooth += cq / n * r * hb_kernel(q / Q, k / n)
        sharp += r * np.sinc(k / (q * Q)) / (q * Q)
        if q in caps:
            sv, av = float(convolution @ smooth), float(convolution @ sharp)
            rows.append(dict(cap=q, hb=sv, hb_relative_signed_error=sv / reference - 1,
                             sharp=av, sharp_relative_signed_error=av / reference - 1,
                             sharp_arc_measure=float(sharp[n // 2])))
    error = float(np.max(abs(smooth - (k == 0))))
    assert error < 8e-14 and abs(rows[-1]["hb_relative_signed_error"]) < 2e-12
    # Independent complex exponential integral, summed over the reduced fractions.
    for freq in (0, 1, 7, n // 2):
        val = sum(np.exp(2j * np.pi * freq * a / q) * np.sinc(freq / (q * Q)) / (q * Q)
                  for q in range(1, int(Q) + 1) for a in range(q) if gcd(a, q) == 1)
        assert abs(val - sharp[freq + n // 2]) < 2e-12
    return dict(N=n, Q=Q, c_Q=cq, weighted_reference=reference, caps=rows,
                full_delta_uniform_error=error)


def local_multiplier(q, bases):
    out = np.ones(len(bases))
    for p in set(bases):
        if q % p:
            continue
        power = int(p)
        while q % (power * p) == 0:
            power *= int(p)
        out[bases == p] = -1 / (p - 1) if power == p else 0
    return out


# Positive ordinates, rounded to nine decimal places, from A. Odlyzko's zeros1.
# The program independently checks the residuals before using them.
ZETA_SEEDS = (14.134725142, 21.022039639, 25.010857580, 30.424876126,
              32.935061588, 37.586178159, 40.918719012, 43.327073281,
              48.005150881, 49.773832478, 52.970321478, 56.446247697,
              59.347044003, 60.831778525, 65.112544048, 67.079810529,
              69.546401711, 72.067157674, 75.704690699, 77.144840069,
              79.337375020, 82.910380854, 84.735492981, 87.425274613,
              88.809111208, 92.491899271, 94.651344041, 95.870634228,
              98.831194218, 101.317851006, 103.725538040, 105.446623052)


def zeta_residual(t):
    s = 0.5 + 1j * t
    k = 1024
    total = np.sum(np.arange(1, k, dtype=float) ** -s) + k ** (1 - s) / (s - 1) + k ** -s / 2
    poch = s
    for j, coef in enumerate((1 / 12, -1 / 720, 1 / 30240, -1 / 1209600), 1):
        total += coef * poch * k ** (-s - 2 * j + 1)
        poch *= (s + 2 * j - 1) * (s + 2 * j)
    return abs(total)


@cache
def legendre(order):
    return np.polynomial.legendre.leggauss(order)


def normal_grid(x, normal_order, tangent_order):
    # y = u+v-1. Every endpoint of every bump in h is a multiple of x/2.
    knots = sorted({-0.5, 0., 0.5} | {j * x / 2 for j in range(-math.ceil(1 / x), math.ceil(1 / x) + 1)
                                       if abs(j * x) < 1 - 1e-14})
    a, b = np.array(knots[:-1])[:, None], np.array(knots[1:])[:, None]
    ynodes, yweights = legendre(normal_order)
    y = ((b + a + (b - a) * ynodes) / 2).ravel()
    dyh = ((b - a) * yweights / 2).ravel() * hb_kernel(x, y)
    lo, hi = 0.25 + np.maximum(y, 0), 0.75 + np.minimum(y, 0)
    tnodes, tweights = legendre(tangent_order)
    u = ((hi + lo)[:, None] + (hi - lo)[:, None] * tnodes) / 2
    # v=1+y-u equals the reversed Gauss grid along each fixed y.
    w = bump(4 * (u - 0.5))
    volume = (dyh * (hi - lo) / 2)[:, None] * tweights * w * w[:, ::-1]
    return y, dyh, u, volume


def densities(u, n):
    return np.stack((np.ones_like(u), 1 / u, 0.5 / (u - 1 / n), 0.5 / (u + 1 / n)))


def spectral_rows(n, order, prime, mu):
    """All-character/all-zero sums via the inverse explicit formula, incl. ramified primes."""
    Q = sqrt(n)
    cq = normalize(Q)
    lam, base = prime_powers(n, prime)
    m = np.flatnonzero((lam > 0) & (np.arange(n + 1) > n / 4) & (np.arange(n + 1) < 3 * n / 4))
    mass = lam[m] * bump(4 * (m / n - 0.5))
    residues = np.array([0, 0, 1, -1])
    results, zeta_tests = [], []
    for q in range(1, int(Q) + 1):
        x = q / Q
        phi = int(ramanujan(q, 0, mu))
        principal = int(mu[q]) / phi
        discrete = mass * local_multiplier(q, base[m])
        y, dyh, u, volume = normal_grid(x, order, 2 * order + 64)
        fields = densities(u, n)
        gram = ((fields * volume).reshape(4, -1) @ fields[:, :, ::-1].reshape(4, -1).T)
        gram *= cq / n * ramanujan(q, residues[:, None] + residues - n, mu)
        node = 1 + y[:, None] - m / n
        integration_weight = dyh[:, None] * bump(4 * (node - 0.5))
        # Outside supp(w) its smooth product with each density is exactly zero.
        cd = np.sum(densities(np.clip(node, 0.25, 0.75), n) * integration_weight, axis=1)
        cd = (cd * ramanujan(q, residues[:, None] + m - n, mu)) @ discrete * (cq / n)
        hdd = hb_kernel(x, (m[:, None] + m - n) / n) * (cq / n)
        hdd *= ramanujan(q, m[:, None] + m - n, mu)
        pole = np.array([principal * n, 0., 0., 0.])
        trivial = np.array([0., -principal, 1., 1.])
        regular = pole - trivial
        dd = float(discrete @ hdd @ discrete)
        original = float(mass @ hdd @ mass)
        pp = float(pole @ gram @ pole)
        pz = float(pole @ gram @ regular - pole @ cd)
        zz = float(regular @ gram @ regular - 2 * regular @ cd + dd)
        trivial_part = float(-2 * trivial @ cd - trivial @ gram @ trivial)
        loc = original - dd
        assert abs(pp - 2 * pz + zz + trivial_part + loc - original) < 3e-10
        results.append(dict(q=q, pole_pole=pp, pole_zero=pz, zero_zero=zz,
                            trivial=trivial_part, local=loc, arithmetic=original))
        if q == 1:
            z = np.zeros_like(u)
            for count, g in enumerate(ZETA_SEEDS, 1):
                z += 2 * np.sqrt(n / u) * np.cos(g * np.log(n * u))
                if count in (4, 16, 32):
                    zeta_tests.append(dict(positive_zeros=count,
                                           partial_zero_zero=float(np.sum(volume * z * z[:, ::-1]) * cq / n),
                                           partial_pole_zero=float(np.sum(volume * z) * cq)))
    return results, zeta_tests


def spectral_experiment(n, prime, mu):
    low, _ = spectral_rows(n, 128, prime, mu)
    high, zeta_tests = spectral_rows(n, 192, prime, mu)
    columns = ["pole_pole", "pole_zero", "zero_zero", "trivial", "local", "arithmetic"]
    diffs = {k: max(abs(a[k] - b[k]) for a, b in zip(low, high)) for k in columns}
    assert max(diffs.values()) < 4e-8
    lam, _ = prime_powers(n, prime)
    f = lam * bump(4 * (np.arange(n + 1) / n - 0.5))
    ref = float(f @ f[::-1])
    totals = {k:sum(row[k] for row in high) for k in columns}
    assert abs(totals["arithmetic"] - ref) < 1e-10
    blocks = []
    d = 1
    while d <= isqrt(n):
        rows = high[d - 1:2 * d - 1]
        blocks.append(dict(first_q=d, last_q=rows[-1]["q"],
                           signed_pair=sum(r["zero_zero"] for r in rows),
                           absolute_modulus_pair=sum(abs(r["zero_zero"]) for r in rows),
                           signed_mixed=sum(r["pole_zero"] for r in rows)))
        d *= 2
    return dict(N=n, normal_orders=[128, 192], tangent_orders=[320, 448], max_order_changes=diffs, weighted_reference=ref,
                totals=totals, by_q=high, dyadic=blocks, independent_q1_partial_sums=zeta_tests)


def character_checks(mu):
    """Cyclic unit groups and CRT products, incl. genuinely induced characters."""
    worst = dict(primitive_completion=0., inverse_fourier_unitarity=0., gauss_product=0.)
    # Unit groups for these moduli decompose as cyclic factors. A tuple gives
    # (prime power modulus, generator, order); 2 has the trivial unit group.
    for factors in [[(1, 0, 1)], [(2, 1, 1)], [(3, 2, 2)], [(5, 2, 4)],
                    [(9, 2, 6)], [(4, 3, 2), (5, 2, 4)], [(2, 1, 1), (9, 2, 6)]]:
        q = math.prod(f[0] for f in factors)
        residues = np.array([u for u in range(q) if gcd(u, q) == 1])
        chars = list(np.ndindex(*(f[2] for f in factors)))
        logs = [{pow(g, j, mod):j for j in range(order)} for mod, g, order in factors]

        def char(index, value, primitive=False):
            phase = 0.
            for k, (mod, _, order), table in zip(index, factors, logs):
                if gcd(value, mod) > 1:
                    if primitive and k == 0:
                        continue
                    return 0j
                phase += k * table[value % mod] / order
            return np.exp(2j * np.pi * phase)

        X = np.array([[char(idx, int(a)) for a in residues] for idx in chars])
        tau = X.conj() @ np.exp(2j * np.pi * residues / q)
        phi = len(residues)
        for p in (2, 3, 5, 7):
            m = p
            while m <= q:
                m *= p
            vals = np.array([char(idx, m, primitive=True) for idx in chars])
            actual = (tau * vals) @ X / phi
            expect = local_multiplier(q, np.array([p]))[0] * np.exp(2j * np.pi * residues * m / q)
            worst["primitive_completion"] = max(worst["primitive_completion"], float(max(abs(actual - expect))))
        for n in (10, 21):
            twist = np.exp(-2j * np.pi * n * residues / q)
            U = (X * twist) @ X.T / phi
            worst["inverse_fourier_unitarity"] = max(worst["inverse_fourier_unitarity"],
                                                     float(np.linalg.norm(U @ U.conj().T - np.eye(phi))))
            coeff = U * np.outer(tau, tau) / phi
            u, v = int(residues[-1]), int(residues[0])
            actual = np.array([char(idx, u) for idx in chars]) @ coeff @ np.array([char(idx, v) for idx in chars])
            worst["gauss_product"] = max(worst["gauss_product"], float(abs(actual - ramanujan(q, u + v - n, mu))))
    assert max(worst.values()) < 1e-11
    return worst


def hardy_grid(times, conductor, terms):
    """Hardy values for zeta and the real primitive mod-3 character, root number +1."""
    parity = int(conductor == 3)
    residues = [(1, 1)] if conductor == 1 else [(1, 1), (2, -1)]
    n = np.arange(1, conductor * terms + 1)
    char = np.ones(len(n)) if conductor == 1 else np.choose(n % 3, [0., 1., -1.])
    nonzero = char != 0
    coeff, logs = char[nonzero] / np.sqrt(n[nonzero]), np.log(n[nonzero])
    output = []
    for start in range(0, len(times), 96):
        t = times[start:start + 96]
        s = 0.5 + 1j * t
        value = np.exp(-1j * t[:, None] * logs) @ coeff
        for a, sign in residues:
            k = conductor * terms + a
            tail = k ** (1 - s) / (conductor * (s - 1)) + k ** -s / 2
            poch = s.copy()
            for j, c in enumerate((1 / 12, -1 / 720, 1 / 30240, -1 / 1209600,
                                   1 / 47900160, -691 / 1307674368000), 1):
                tail += c * poch * conductor ** (2 * j - 1) * k ** (-s - 2 * j + 1)
                poch = poch * (s + 2 * j - 1) * (s + 2 * j)
            value += sign * tail
        z0 = (s + parity) / 2
        z = z0 + 12
        log_gamma = (z - 0.5) * np.log(z) - z
        for j, c in enumerate((1 / 12, -1 / 360, 1 / 1260, -1 / 1680, 1 / 1188), 1):
            log_gamma += c * z ** (1 - 2 * j)
        for j in range(12):
            log_gamma -= np.log(z0 + j)
        phase = log_gamma.imag + t / 2 * log(conductor / np.pi)
        output.extend(value * np.exp(1j * phase))
    return np.array(output)


def direct_spectral_check(references):
    """Independent critical-line sign-change samples. No completeness claim for the mesh."""
    cap = 512
    grid = np.arange(cap * 8 + 1) / 8
    zeros, diagnostics = [], []
    for conductor in (1, 3):
        terms = cap + 96
        values = hardy_grid(grid, conductor, terms)
        assert max(abs(values.imag)) < 3e-10
        changes = np.flatnonzero(np.signbit(values.real[:-1]) != np.signbit(values.real[1:]))
        low, high = grid[changes].copy(), grid[changes + 1].copy()
        signs = np.signbit(values.real[changes])
        for _ in range(33):
            mid = (low + high) / 2
            keep = np.signbit(hardy_grid(mid, conductor, terms).real) == signs
            low[keep], high[~keep] = mid[keep], mid[~keep]
        roots = (low + high) / 2
        residual = float(np.max(abs(hardy_grid(roots, conductor, terms + 128))))
        assert residual < 2e-9
        if conductor == 1:
            assert np.max(abs(roots[:len(ZETA_SEEDS)] - ZETA_SEEDS)) < 6e-10
        half_grid = np.signbit(values.real[::2])
        diagnostics.append(dict(conductor=conductor, sign_changes=len(roots),
                                sign_changes_step_quarter=int(np.sum(half_grid[:-1] != half_grid[1:])),
                                max_residual_with_longer_series=residual))
        zeros.append(roots)
    def compare(n, reference):
        q = 3
        phases = np.exp(2j * np.pi * np.array([1, 2]) / q)
        X = np.array([[1., 1.], [1., -1.]])
        tau = X @ phases
        C = np.outer(tau, tau) * ((X * np.exp(-2j * np.pi * (n % q) * np.array([1, 2]) / q)) @ X.T) / 4

        def integrate(order):
            u, du = quadrature(order)
            dw = du * bump(4 * (u - 0.5))
            kernel = hb_kernel(q / sqrt(n), u[:, None] + u - 1) * (normalize(sqrt(n)) / n)
            out = []
            for limit in (64, 128, 256, cap):
                z = np.array([2 * np.sqrt(n / u) * dw * np.cos(gs[gs <= limit, None] * np.log(n * u)).sum(axis=0)
                              for gs in zeros])
                zz = np.sum(C * ((z @ kernel) @ z.T))
                pz = C[0] @ (z @ kernel @ (n * dw))
                assert max(abs(zz.imag), abs(pz.imag)) < 1e-9
                out.append(dict(height=limit, zero_zero=float(zz.real), pole_zero=float(pz.real),
                                zero_zero_error=float(zz.real - reference["zero_zero"]),
                                pole_zero_error=float(pz.real - reference["pole_zero"])))
            return out

        low, high = integrate(640), integrate(896)
        err = max(abs(a[k] - b[k]) for a, b in zip(low, high) for k in ("zero_zero", "pole_zero"))
        assert err < 4e-6
        assert abs(high[-1]["pole_zero_error"]) < 2e-6
        pair_tolerance = 0.02 if n == 256 else 0.001
        assert abs(high[-1]["zero_zero_error"]) < pair_tolerance
        return dict(N=n, q=q, quadrature_orders=[640, 896], max_order_change=err,
                    reference_from_inverse_formula={k:reference[k] for k in ("zero_zero", "pole_zero")},
                    cumulative=high)
    return dict(grid_step=0.125, diagnostics=diagnostics,
                cases=[compare(n, reference) for n, reference in references])



def mellin_scan():
    heights = [0, 8, 16, 32, 64, 128, 256]
    def scan(normal_order, tangent_order):
        rows = []
        for x in (1 / 16, 1 / 4, 3 / 4):
            _, _, u, volume = normal_grid(x, normal_order, tangent_order)
            row = dict(x=x, same_sign=[], opposite_sign=[])
            for g in heights:
                wave = np.exp(1j * g * np.log(u)) / np.sqrt(u)
                dual = wave[:, ::-1]
                row["same_sign"].append(float(abs(np.sum(volume * wave * dual))))
                row["opposite_sign"].append(float(abs(np.sum(volume * wave * dual.conj()))))
            rows.append(row)
        return rows
    low, high = scan(80, 320), scan(128, 384)
    diff = max(np.max(np.abs(np.subtract(a[k], b[k]))) for a, b in zip(low, high)
               for k in ("same_sign", "opposite_sign"))
    assert diff < 5e-10
    return dict(heights=heights, rows=high, max_order_change=float(diff))


def phi_small(r, mu):
    return sum(d * int(mu[r // d]) for d in divisors(r))


def extremal_marginal(t, eig):
    return 1 / (eig - 1 + t) + log((eig - t) / (eig - 1 + t)) / (2 * eig - 1)


def amplitudes(n, R, m, mu, eig):
    """Invert the Maynard y-coordinates. Evaluate lambda with one CRT progression per pair."""
    allowed = [r for r in range(1, R + 1) if mu[r] and gcd(r, 30 * n) == 1]
    phi = {r:phi_small(r, mu) for r in allowed}
    coords = {r:log(r) / log(R) for r in allowed}
    marginal = {r:extremal_marginal(coords[r], eig) for r in allowed}
    probes = np.linspace(0, len(m) - 1, 11, dtype=int)
    def centered_products(values):
        products = {}
        for r in allowed:
            local = np.ones(len(values))
            for p in divisors(r):
                if p > 1 and len(divisors(p)) == 2:
                    local *= 1 - p * (values % p == 0)
            products[r] = local
        return products
    left, right = centered_products(m[probes]), centered_products(n - m[probes])
    direct_local = np.zeros((3, len(probes)))
    coeff = defaultdict(lambda: np.zeros(3))
    for r in allowed:
        for s in allowed:
            if r * s > R:
                break
            if gcd(r, s) != 1:
                continue
            f = (marginal[r] + marginal[s]) / (phi[r] * phi[s])
            vals = f * np.array([1., 1 + 0.8 * (coords[r] - coords[s]),
                                 float(max(coords[r], coords[s]) <= 2 / 3)])
            direct_local += vals[:, None] * (left[r] * right[s])
            for d in divisors(r):
                for e in divisors(s):
                    coeff[d, e] += vals * (int(mu[d]) * d * int(mu[e]) * e)
    trial = np.zeros((3, len(m)))
    for (d, e), val in coeff.items():
        mod = d * e
        residue = d * (n * pow(d, -1, e) % e)
        offset = int((residue - m[0]) % mod)
        trial[:, offset::mod] += val[:, None]
    assert np.max(abs(direct_local - trial[:, probes])) < 5e-10
    for j in probes:
        direct = sum((val for (d, e), val in coeff.items() if m[j] % d == (n - m[j]) % e == 0),
                     start=np.zeros(3))
        assert np.max(abs(direct - trial[:, j])) < 1e-10
    assert np.allclose(trial[0], trial[0, ::-1], atol=1e-10)
    return trial, len(coeff)


def type_ii(n, m, mu):
    U = math.floor(n ** (1 / 3))
    while (U + 1) ** 3 <= n:
        U += 1
    while U ** 3 > n:
        U -= 1
    b = np.zeros(len(m), dtype=int)
    for a in range(U + 1, 2 * U + 1):
        if mu[a]:
            start = int((-m[0]) % a)
            b[start::a] += int(mu[a]) * mu[m[start::a] // a]
    for j in np.linspace(0, len(m) - 1, 17, dtype=int):
        check = sum(int(mu[a]) * int(mu[m[j] // a]) for a in divisors(int(m[j])) if U < a <= 2 * U)
        assert check == b[j]
    return U, b + b[::-1]


def pencil_solution(energy, mass):
    chol = np.linalg.cholesky(mass)
    left = np.linalg.solve(chol, energy)
    standard = np.linalg.solve(chol, left.T).T
    eigs, vecs = np.linalg.eigh(standard)
    vec = np.linalg.solve(chol.T, vecs[:, -1])
    if vec[0] < 0:
        vec = -vec
    assert abs(vec @ energy @ vec / (vec @ mass @ vec) - eigs[-1]) < 2e-12
    return float(eigs[-1]), vec


def sieve_experiment(prime, mu, eig):
    training_n = 262144
    data = []
    trained = {}
    for n in (training_n, 262146, 510510, 1048576):
        lo = (n + 3) // 4
        m = np.arange(lo, n - lo + 1)
        domain = (np.gcd(m, n) == 1) & (np.gcd(m, 30) == 1) & (np.gcd(n - m, 30) == 1)
        label = prime[m[domain]].astype(int) + prime[n - m[domain]].astype(int)
        U, bilinear = type_ii(n, m, mu)
        for theta in (0.5, 1.0):
            R = int(n ** (theta / 2 - 0.01))
            trial, num_coeff = amplitudes(n, R, m, mu, eig)
            trial = trial[:, domain]
            weights = trial ** 2
            ratios = (weights @ label) / weights.sum(axis=1)
            features = np.vstack((trial[0], trial[0] * bilinear[domain]))
            mass = features @ features.T / len(label)
            energy = (features * label) @ features.T / len(label)
            top, vec = pencil_solution(energy, mass)
            if n == training_n:
                trained[theta] = vec / np.linalg.norm(vec)
            fixed = trained[theta]
            holdout = float(fixed @ energy @ fixed / (fixed @ mass @ fixed))
            direct_w = (fixed @ features) ** 2
            assert abs(holdout - direct_w @ label / direct_w.sum()) < 2e-12
            assert abs(ratios[0] - energy[0, 0] / mass[0, 0]) < 3e-12
            assert all(0 <= r <= 2 for r in (*ratios, top, holdout))
            assert top >= max(holdout, ratios[0]) - 3e-12
            contrast = energy - mass
            det = float(np.linalg.det(contrast))
            schur = None
            if contrast[0, 0] < 0:
                schur = float(contrast[1, 1] - contrast[0, 1] ** 2 / contrast[0, 0])
                assert (schur > 0) == (top > 1)
            data.append(dict(N=n, role="training" if n == training_n else "held_out", theta=theta,
                             R=R, U=U, sample_size=len(label), divisor_pairs=num_coeff,
                             presieved_unweighted=float(label.mean()),
                             symmetric=float(ratios[0]), asymmetric=float(ratios[1]),
                             restricted_shape=float(ratios[2]), type_II_fixed_training_vector=holdout,
                             fixed_gap_to_one=1 - holdout, type_II_in_sample_ceiling=top,
                             contrast_det=det, schur=schur, mass=mass.tolist(), energy=energy.tolist()))
    return dict(training_N=training_n, epsilon=0.01, presieve_primes=[2, 3, 5],
                fixed_vectors={str(k):v.tolist() for k, v in trained.items()}, rows=data)


def main():
    prime, mu = arithmetic(1048576)
    var = variational()
    zeta_error = max(float(zeta_residual(t)) for t in ZETA_SEEDS)
    assert zeta_error < 3e-9
    results = dict(schema=1, python=platform.python_version(), numpy=np.__version__,
                   regime_I="RH and all primitive Dirichlet GRH as input",
                   variational=var, character_tests=character_checks(mu),
                   delta_vs_sharp=[delta_experiment(n, prime, mu) for n in (512, 1024, 2046, 4096)],
                   mellin_window=mellin_scan(), zeta_seed_max_residual=zeta_error,
                   zero_spectra=[spectral_experiment(n, prime, mu) for n in (256, 510)],
                   finite_sieve=sieve_experiment(prime, mu, float(var["continuum"])))
    small_spectrum, _ = spectral_rows(30, 192, prime, mu)
    results["direct_dirichlet_zeros"] = direct_spectral_check(
        [(30, small_spectrum[2]), (256, results["zero_spectra"][0]["by_q"][2])])
    dest = Path(__file__).resolve().with_name("results.json")
    payload = json.dumps(results, indent=2, allow_nan=False) + "\n"
    assert json.loads(payload) == results
    dest.write_text(payload, encoding="utf-8")
    print(f"Verified D=0..12, 4 delta kernels, 2 full spectra, 2 direct mod-3 sums and 8 sieve settings. Wrote {dest.name}.")


if __name__ == "__main__":
    main()
