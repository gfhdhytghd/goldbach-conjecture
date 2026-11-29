#!/usr/bin/env python3
"""Exact finite circle identities and certified profiles. Run with python3 -B.

The survey uses NumPy object arrays of Python integers. Only the independent
complex DFT check uses floating point. Use --symbolic N Q for an exact
integer-coefficient polynomial in the logarithms of prime bases.
"""
from __future__ import annotations

import argparse
import cmath
import json
import math
from collections import Counter
from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from pathlib import Path

import numpy as np


BITS = 96
SCALE = 1 << BITS
CHANNELS = ("lambda", "prime_log", "prime_count")
DETAILED = (10, 100, 1000, 2048, 2310, 4000, 5000)
SURVEY_MAX = 4000


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def fixed(num, den=1, places=6):
    """Round an exact rational to decimal, ties away from zero."""
    unit = 10**places
    n = (abs(int(num)) * unit * 2 + int(den)) // (2 * int(den))
    sign = "-" if num < 0 and n else ""
    if places == 0:
        return f"{sign}{n}"
    return f"{sign}{n // unit}.{n % unit:0{places}d}"


class Arithmetic:
    def __init__(self, limit):
        self.mu = [1] * (limit + 1)
        self.phi = list(range(limit + 1))
        self.base = [0] * (limit + 1)
        self.log_floor = {}
        self.primes = []
        for p in range(2, limit + 1):
            if self.phi[p] != p:
                continue
            self.primes.append(p)
            for m in range(p, limit + 1, p):
                self.phi[m] -= self.phi[m] // p
                self.mu[m] *= -1
            for m in range(p*p, limit + 1, p*p):
                self.mu[m] = 0
            x = p
            while x <= limit:
                self.base[x] = p
                x *= p
        self.mu[0] = 0
        # Decimal.ln is correctly rounded. Both surrounding decimals give
        # the same dyadic floor under exact rational arithmetic.
        with localcontext() as ctx:
            ctx.prec = 85
            for p in self.primes:
                x = Decimal(p).ln()
                lo = int(Fraction(x.next_minus()) * SCALE)
                hi = int(Fraction(x.next_plus()) * SCALE)
                require(lo == hi, f"log({p}) straddles a dyadic endpoint")
                self.log_floor[p] = lo
        self.log_floor[0] = 0

    def ram(self, q, h):
        t = q // math.gcd(q, h)
        return self.mu[t] * (self.phi[q] // self.phi[t])

    def weights(self, n, kind):
        if kind == "lambda":
            return [self.log_floor[self.base[a]] for a in range(n)]
        prime = [int(a >= 2 and self.base[a] == a) for a in range(n)]
        if kind == "prime_count":
            return prime
        return [self.log_floor[a] if prime[a] else 0 for a in range(n)]


def check_prime_bases(ar, limit):
    for n in range(2, limit + 1):
        p = next((d for d in range(2, math.isqrt(n)+1) if n % d == 0), n)
        m = n
        while m % p == 0:
            m //= p
        require(ar.base[n] == (p if m == 1 else 0), f"trial division at {n}")


def cutoff(n):
    """Exact floor of N^(1/2-1/10)."""
    q = math.isqrt(n)
    while q**5 > n*n:
        q -= 1
    return q


def mass(n, h):
    return (h+1) * (2*n+h) // 2


def multiplicity(n, h, q):
    return (n+h) // q - (n-1) // q


def bands(n, h):
    edges = (0, cutoff(n), math.isqrt(n), n//2, n, n+h)
    return list(zip(edges, edges[1:]))


def square_coefficients(w):
    """Nonnegative polynomial square by carry-free Kronecker substitution."""
    n = len(w)
    width = max(1, ((n * max(w)**2).bit_length() + 7) // 8)
    packed = int.from_bytes(b"".join(v.to_bytes(width, "little") for v in w), "little")
    coeff = (packed*packed).to_bytes((2*n+1)*width, "little")
    return [int.from_bytes(coeff[i:i+width], "little") for i in range(0, len(coeff), width)]


def primitive_blocks(coeff, n, limit, mu):
    """B_q = sum_{d|q} mu(q/d) d sum_{h=0 mod d} coeff[N+h]."""
    require(coeff[0] == coeff[2*n] == 0, "nonzero at frequency ±N")
    pair = [0] + [coeff[n+j] + coeff[n-j] for j in range(1, n)]
    congruences = [0] + [d * (coeff[n] + sum(pair[d::d])) for d in range(1, limit+1)]
    blocks = congruences.copy()
    for ell in range(2, limit+1):
        if mu[ell]:
            for d in range(1, limit//ell+1):
                blocks[d*ell] += mu[ell] * congruences[d]
    return blocks


def check_symbolic_kernel(ar, n, h):
    """Transpose the transform. Test every frequency for arbitrary symbolic f,g."""
    limit = n+h
    weights = [0] + [multiplicity(n, h, q) for q in range(1, limit+1)]
    v = [0] * (limit+1)
    for d in range(1, limit+1):
        v[d] = d * sum(ar.mu[ell]*weights[d*ell] for ell in range(1, limit//d+1))
        require(v[d] == (d if n <= d <= limit else 0), f"Möbius inversion at d={d}")
    zero = sum(v)
    require(zero == mass(n, h), "zero mode")
    kernel = [0] * n
    for d in range(1, n):
        for j in range(d, n, d):
            kernel[j] += v[d]
    require(not any(kernel), "off-target coefficient in symbolic kernel")
    return {"zero_mode": zero, "max_abs_off_target": 0, "signed_modes_tested": 2*n-1}


def symbolic_terms(ar, n, q=None, h=None, kind="lambda"):
    """Exact ordered term coefficients. q=None means the direct target coefficient."""
    terms = Counter()
    support = [a for a in range(2, n) if ar.base[a] and (kind == "lambda" or ar.base[a] == a)]
    if q is None:
        pairs = ((a, n-a) for a in support if a <= n-a < n and ar.base[n-a]
                 and (kind == "lambda" or ar.base[n-a] == n-a))
    else:
        pairs = ((a, b) for i, a in enumerate(support) for b in support[i:])
    wq = multiplicity(n, h, q) if q is not None else 1
    for a, b in pairs:
        count = 1 if a == b else 2
        if q is not None:
            count *= wq * ar.ram(q, a+b-n)
        if count:
            terms[tuple(sorted((ar.base[a], ar.base[b])))] += count
    return [[p, t, v] for (p, t), v in sorted(terms.items()) if v]


def singular_model(ar, n, pmax):
    """Fourier coefficients of the translated Fejer kernels. One common integer denominator."""
    den = math.lcm(*(ar.phi[s]**2 for s in range(1, pmax+1) if ar.mu[s]))
    terms = [(s, den // ar.phi[s]**2) for s in range(1, pmax+1) if ar.mu[s]]
    coeff = [0] * (2*n+1)
    for s, factor in terms:
        residues = [factor * ar.ram(s, j) for j in range(s)]
        for m in range(1, 2*n):
            coeff[m] += residues[m % s]
    for m in range(1, 2*n):
        coeff[m] *= n - abs(m-n)
    return den, coeff, {s: factor * ar.ram(s, n) for s, factor in terms}


def dual_partition(n, h, block):
    """Disjoint weights for q<=Q, then q>Q and d<=floor(sqrt N), then the rest."""
    Q, D = cutoff(n), math.isqrt(n)
    pieces = [0, 0, 0]
    for q in range(1, n+h+1):
        w = multiplicity(n, h, q)
        if q <= Q:
            pieces[0] += w * block[q]
        else:
            dual = max(0, min(D, (n+h)//q) - (n-1)//q)
            pieces[1] += dual * block[q]
            pieces[2] += (w-dual) * block[q]
    return pieces


def primitive_dft(weights, n, q):
    residues = np.bincount(np.arange(n) % q, weights=weights, minlength=q)
    freq = np.fft.ifft(residues) * q
    a = np.arange(q, dtype=np.int64)
    units = a[np.gcd(a, q) == 1]
    twist = np.exp((-2j * math.pi / q) * ((n * units) % q))
    return complex(np.sum(freq[units]**2 * twist))


def dft_cross_checks(ar, n, blocks):
    # Use float log(p) of the original prime bases, independently of the dyadic floor.
    w = np.array([math.log(ar.base[a]) if ar.base[a] else 0.0 for a in range(n)])
    sampled = []
    err = 0.0
    imag = 0.0
    for q in range(1, 2*n+1):
        got = primitive_dft(w, n, q)
        sampled.append(got)
        err = max(err, abs(got.real - blocks[q]/SCALE**2))
        imag = max(imag, abs(got.imag))
        require(abs(got-blocks[q]/SCALE**2) <= 1e-10 * max(1, q*w.dot(w), w.sum()**2),
                f"complex DFT at N={n}, q={q}")
    target = sum(w[a]*w[n-a] for a in range(1, n))
    averaged_errors = {}
    for h in (0, 1, math.isqrt(n), n):
        W = [multiplicity(n,h,q) for q in range(1,n+h+1)]
        real = math.fsum(v*z.real for v,z in zip(W, sampled))
        imag_part = math.fsum(v*z.imag for v,z in zip(W, sampled))
        observed = complex(real, imag_part) / mass(n,h)
        averaged_errors[str(h)] = abs(observed-target)
        require(abs(observed-target) <= 1e-10*max(1, abs(target)), "all-q DFT average")
    shifted_err = 0.0
    for r in sorted({0, 1, math.isqrt(n), n}):
        m = n+r
        trans = np.fft.ifft(w, n=m) * m
        k = np.arange(m)
        phase = np.exp((2j*math.pi/m) * ((r*k) % m))
        got = sum(trans**2 * phase) / m
        shifted_err = max(shifted_err, abs(got-target))
        require(abs(got-target) <= 1e-9*max(1, abs(target)), "shifted-grid DFT sign")
    return {"all_denominators_inclusive": [1, 2*n], "max_abs_real_error": err, "max_abs_imag": imag,
            "all_q_averaged_abs_error_after_dividing_by_mass": averaged_errors,
            "max_abs_shifted_grid_error_after_dividing_by_M": shifted_err}


def twin_interval(y=100000):
    mark = bytearray(b"\x01") * (y+1)
    for p in range(2, math.isqrt(y)+1):
        if mark[p]:
            mark[p*p:y+1:p] = bytes((y-p*p)//p+1)
    odd = [p for p in range(3, y+1) if mark[p]]
    endpoints = []
    for rnd in (ROUND_FLOOR, ROUND_CEILING):
        with localcontext() as ctx:
            ctx.prec = 55
            ctx.rounding = rnd
            value = Decimal(1)
            for p in odd:
                value = value * (p*(p-2)) / ((p-1)**2)
            if rnd == ROUND_FLOOR:
                value = value * (y-2)/(y-1)
            endpoints.append(Fraction(value))
    return endpoints


def benchmark(ar, n, twin):
    norm = {k: (1 if k == "prime_count" else SCALE**2) for k in CHANNELS}
    seq = {k: ar.weights(n, k) for k in CHANNELS}
    coeff = {k: square_coefficients(seq[k]) for k in CHANNELS}
    block = {k: primitive_blocks(coeff[k], n, 2*n, ar.mu) for k in CHANNELS}
    terms = {k: symbolic_terms(ar, n, kind=k) for k in CHANNELS[:2]}
    for k in CHANNELS:
        require(coeff[k][n] == sum(seq[k][a]*seq[k][n-a] for a in range(1, n)),
                f"independent direct convolution for {k}, {n}")
        single = [0] * (2*n+1)
        for q in range(1, 2*n+1):
            for m in range(q, 2*n+1, q):
                single[m] += block[k][q]
        require(all(single[m] == m*coeff[k][n] for m in range(n-1, 2*n+1)),
                "every single modulus including the sharp endpoint")
    for k in terms:
        require(coeff[k][n] == sum(v*ar.log_floor[p]*ar.log_floor[t] for p,t,v in terms[k]),
                "symbolic term list")
    require(coeff["prime_count"][n] == sum(row[2] for row in terms["prime_log"]), "ordered count")
    Q = cutoff(n)
    den, model_coeff, center_factor = singular_model(ar, n, Q)
    model_blocks = primitive_blocks(model_coeff, n, 2*n, ar.mu)
    require(model_coeff[n] == n*sum(center_factor.values()), "Fejer target")
    local = Fraction(2*n if n % 2 == 0 else 0)
    for p in ar.primes:
        if p > 2 and n % p == 0:
            local *= Fraction(p-1, p-2)
    # Round the enclosing endpoints outwards.
    lower, upper = (v*local for v in twin)
    hl_interval = [math.floor(lower*10**6)/10**6, math.ceil(upper*10**6)/10**6]
    windows = {}
    for h in sorted({0, 1, math.isqrt(n), n}):
        A = mass(n, h)
        W = [0] + [multiplicity(n, h, q) for q in range(1, n+h+1)]
        if h == n:
            require(all(v == 1 for v in W[n+1:]), "upper half weight")
        data = {"mass": A, "symbolic_kernel": check_symbolic_kernel(ar, n, h)}
        for k in CHANNELS:
            ts = [b*w for b,w in zip(block[k], W)]
            require(sum(ts) == A*coeff[k][n], f"weighted identity at {n}, {h}, {k}")
            sums = [sum(ts[lo+1:hi+1]) for lo,hi in bands(n, h)]
            dual = dual_partition(n, h, block[k])
            require(sum(dual) == sum(sums) == sum(ts), "disjoint band totals")
            data[k] = {"band_sum_over_mass": [fixed(s, A*norm[k]) for s in sums],
                       "dual_sum_over_mass": [fixed(s, A*norm[k]) for s in dual],
                       "l1_over_mass": fixed(sum(map(abs, ts)), A*norm[k]),
                       "exact_scaled_identity_residual": 0}
            if h == n:
                data[k]["T_by_q"] = ts[1:] if k == "prime_count" else [fixed(t, norm[k]) for t in ts[1:]]
        model_total = sum(W[q]*model_blocks[q] for q in range(1,n+h+1))
        require(model_total == A * model_coeff[n], "discrete Fejer model mass")
        central = n*n*sum(W[s]*v for s,v in center_factor.items() if s <= n+h)
        model_dual = dual_partition(n,h,model_blocks)
        data["fejer"] = {"exact_centers_over_mass": fixed(central, A*den),
                         "off_centers_over_mass": fixed(model_total-central, A*den),
                         "dual_sum_over_mass": [fixed(s, A*den) for s in model_dual]}
        # True unit mass psi_q, including the loss from p|q, in the principal term.
        principal = Fraction()
        for q in range(1, Q+1):
            if not ar.mu[q]:
                continue
            psi = sum(v for a,v in enumerate(seq["lambda"]) if math.gcd(a, q) == 1)
            principal += Fraction(W[q]*ar.ram(q, n)*psi*psi, ar.phi[q]**2)
        data["small_q_principal_over_mass"] = fixed(principal.numerator, principal.denominator*A*SCALE**2)
        windows[str(h)] = data
    return {"N": n, "Q": Q, "D": math.isqrt(n),
            "R": {k: fixed(coeff[k][n], norm[k]) if k != "prime_count" else coeff[k][n]
                  for k in CHANNELS},
            "higher_power_pollution": fixed(coeff["lambda"][n]-coeff["prime_log"][n], SCALE**2),
            "single_moduli_checked_inclusive": [n-1, 2*n],
            "target_log_monomials": terms, "NS_Q_exact": str(Fraction(model_coeff[n], den)),
            "NS_interval": hl_interval, "dft": dft_cross_checks(ar, n, block["lambda"]),
            "windows": windows}


class DivisorPlan:
    """Segmented integer sums for all denominators up to twice a common window size."""

    def __init__(self, nmax, ar):
        self.limit = nmax
        rows = [[] for _ in range(2*nmax+1)]
        for ell in range(1, len(rows)):
            if ar.mu[ell]:
                for d in range(1, (2*nmax)//ell+1):
                    rows[d*ell].append((d, ar.mu[ell]))
        starts, indices, signs = [], [], []
        for row in rows[1:]:
            starts.append(len(indices))
            for d, sign in row:
                indices.append(d)
                signs.append(sign)
        self.block_starts = np.array(starts, dtype=np.intp)
        self.block_index = np.array(indices, dtype=np.intp)
        self.sign = np.array(signs, dtype=np.int8)
        # No empty rows. The last row for d=nmax uses h=nmax with coefficient zero.
        t_starts, t_index = [], []
        for d in range(1, nmax+1):
            t_starts.append(len(t_index))
            t_index.extend(range(d, nmax+1, d))
        self.tail_starts = np.array(t_starts, dtype=np.intp)
        self.tail_index = np.array(t_index, dtype=np.intp)
        self.d = np.arange(1, 2*nmax+1, dtype=np.int64)
        self.freq_pairs = np.zeros(nmax+1, dtype=object)

    def evaluate(self, coeff, n):
        center = coeff[n]
        tails = self.freq_pairs
        tails[1:n] = coeff[n+1:2*n] + coeff[n-1:0:-1]
        tails[n:] = 0
        U = np.full(2*n+1, center, dtype=object)
        U[1:n+1] += np.add.reduceat(tails[self.tail_index], self.tail_starts)[:n]
        U[1:] *= self.d[:2*n]
        count = 2*n
        stop = self.block_starts[count] if count < len(self.block_starts) else len(self.sign)
        signed = U[self.block_index[:stop]] * self.sign[:stop]
        return np.add.reduceat(signed, self.block_starts[:count])


def survey(ar, limit):
    # Move from support [1,N-1) to [1,N) by adjoining a single monomial.
    logs = np.array(ar.weights(limit+1, "lambda"), dtype=object)
    coeff = np.zeros(2*limit+1, dtype=object)
    prime_sums = square_coefficients(ar.weights(limit+1, "prime_log"))
    prime_counts = square_coefficients(ar.weights(limit+1, "prime_count"))
    plan = None
    rows = []
    for n in range(2, limit+1):
        a = n-1
        if logs[a]:
            coeff[a:2*a] += (2*logs[a]) * logs[:a]
            coeff[2*a] += logs[a]**2
        if plan is None or n > plan.limit:
            plan = DivisorPlan(min(limit, 1 << (n-1).bit_length()), ar)
        block = plan.evaluate(coeff, n)
        if n in DETAILED:
            independent = primitive_blocks(square_coefficients(ar.weights(n, "lambda")), n, 2*n, ar.mu)
            require(np.array_equal(block, independent[1:]), "independent complete denominator profile")
        q = plan.d[:2*n]
        values = []
        for h in (n, math.isqrt(n)):
            count = n+h
            W = (n+h)//q[:count] - (n-1)//q[:count]
            ts = block[:count] * W
            A = mass(n,h)
            sums = [sum(ts[lo:hi]) for lo,hi in bands(n,h)]
            require(sum(sums) == coeff[n]*A, f"survey profile at N={n}, H={h}")
            values.append([fixed(s, A*SCALE**2) for s in sums])
        rows.append([n, fixed(coeff[n], SCALE**2), *values, fixed(prime_sums[n], SCALE**2), prime_counts[n]])
    return rows


def profile(ar, n, h, q=None):
    """Compute any window, including H>N, and optionally return a single denominator."""
    result = {"N": n, "H": h, "mass": mass(n,h), "columns": ["q","W","T_lambda","T_prime_log","T_prime_count"]}
    ts = []
    for k in CHANNELS:
        coeff = square_coefficients(ar.weights(n, k))
        block = primitive_blocks(coeff, n, n+h, ar.mu)
        v = [0] + [multiplicity(n,h,d)*block[d] for d in range(1,n+h+1)]
        require(sum(v) == mass(n,h)*coeff[n], "requested profile")
        ts.append(v)
    result["rows"] = [[d, multiplicity(n,h,d), fixed(ts[0][d], SCALE**2),
                       fixed(ts[1][d], SCALE**2), ts[2][d]]
                      for d in (range(1,n+h+1) if q is None else (q,))]
    return result


def control_tests(ar):
    # Positive and negative offsets of size N-2 both alias at M=N-2.
    require((1+1-6) % 4 == 0 and (5+5-6) % 4 == 0, "sharp boundary M=N-2")
    for n in range(2, 21):
        for m in (n-1, n, n+1, 2*n+3):
            for a in range(1, n):
                for b in range(1, n):
                    require(((a+b-n) % m == 0) == (a+b == n), "no alias")
    # Deliberately use nonsymmetric weights: wrong sign and energy must fail.
    n, m, r = 10, 13, 3
    trans = [sum(cmath.exp(2j*math.pi*k*a/m) for a in (3,7)) for k in range(m)]
    signed = sum(z*z*cmath.exp(2j*math.pi*r*k/m) for k,z in enumerate(trans))/m
    wrong = sum(z*z*cmath.exp(-2j*math.pi*r*k/m) for k,z in enumerate(trans))/m
    energy = sum(abs(z)**2*cmath.exp(2j*math.pi*r*k/m) for k,z in enumerate(trans))/m
    require(abs(signed-2)<1e-12 and abs(wrong)<1e-12 and abs(energy)<1e-12, "sign/square controls")
    for q in range(1, 51):
        for h in range(-50, 51):
            direct = sum(d*ar.mu[q//d] for d in range(1,q+1) if q % d == 0 and h % d == 0)
            require(direct == ar.ram(q,h), "two integer Ramanujan formulas")
    # Independent direct polynomials certify the coefficient of every log(p)log(p') at a small N.
    for n in (2, 3, 10, 17):
        for h in (0, 1, math.isqrt(n), n):
            for k in CHANNELS[:2]:
                aggregate = Counter()
                for q in range(1,n+h+1):
                    for p,t,v in symbolic_terms(ar,n,q,h,k):
                        aggregate[p,t] += v
                target = {(p,t): mass(n,h)*v for p,t,v in symbolic_terms(ar,n,kind=k)}
                require(aggregate == Counter(target), "monomial-by-monomial identity")


def draw_figure(path):
    """Cumulative signed profiles, using the full integer blocks before plotting."""
    from matplotlib.backends.backend_agg import FigureCanvasAgg
    from matplotlib.figure import Figure
    from matplotlib.ticker import PercentFormatter

    ar = Arithmetic(8000)
    fig = Figure(figsize=(8, 5.1), layout="constrained", facecolor="white")
    FigureCanvasAgg(fig)
    axes = fig.subplots(2, 1, sharex=True)
    for ax,n in zip(axes, (2048, 4000)):
        coeff = square_coefficients(ar.weights(n, "lambda"))
        block = primitive_blocks(coeff, n, 2*n, ar.mu)
        ax.axhline(100, color="#859095", linestyle=":", linewidth=1)
        ax.axvline(1, color="#a6afb3", linestyle=":", linewidth=1)
        for h, color, style, label in ((n, "#005788", "-", "H = N"),
                                        (math.isqrt(n), "#aa4725", "--", "H = floor(√N)")):
            total = 0
            xs, ys = [0], [0]
            for q in range(1, n+h+1):
                total += multiplicity(n,h,q)*block[q]
                xs.append(q/n)
                ys.append(100*total/(mass(n,h)*coeff[n]))
            require(total == mass(n,h)*coeff[n], "plotted endpoint")
            ax.step(xs, ys, where="post", color=color, linestyle=style, label=label, linewidth=1.8)
            ax.plot(xs[-1], ys[-1], marker="o", markersize=4, color=color)
        ax.set_title(f"N = {n:,}", loc="left", weight="bold", fontsize=12)
        ax.set_ylim(-3, 127)
        ax.set_yticks([0, 50, 100])
        ax.yaxis.set_major_formatter(PercentFormatter(100, decimals=0))
        ax.grid(axis="y", color="#dfe5e7", linewidth=0.7)
        ax.spines[["right", "top"]].set_visible(False)
        ax.spines[["left", "bottom"]].set_color("#b2bdc1")
    axes[0].legend(loc="lower right", ncols=2, frameon=False)
    axes[1].set_xlim(0,2.02)
    axes[1].set_xlabel("Reduced denominator  q / N")
    fig.supylabel("Cumulative signed contribution / target", fontsize=11)
    fig.savefig(path, dpi=180)


def encode_table(value, level=0, field=""):
    """Keep each survey row on one line and wrap long denominator arrays."""
    compact = lambda v: json.dumps(v, ensure_ascii=False, separators=(",", ":"))
    indent = "  " * (level+1)
    end = "  " * level
    if isinstance(value, dict):
        lines = [compact(k)+": "+encode_table(v, level+1, k) for k,v in value.items()]
        return "{\n"+indent+(",\n"+indent).join(lines)+"\n"+end+"}"
    if isinstance(value, list):
        if field == "benchmarks":
            lines = [encode_table(v, level+1) for v in value]
        elif field == "rows":
            lines = [compact(row) for row in value]
        elif len(value) > 32:
            lines = [",".join(map(compact, value[i:i+32])) for i in range(0, len(value), 32)]
        else:
            return compact(value)
        return "[\n"+indent+(",\n"+indent).join(lines)+"\n"+end+"]"
    return compact(value)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--figure", action="store_true", help="render the cumulative profile figure (Matplotlib)")
    choice.add_argument("--profile", metavar="N", type=int, help="emit the T(q;N) profile as JSON")
    choice.add_argument("--symbolic", metavar=("N","Q"), type=int, nargs=2,
                        help="emit T(Q;N) as a polynomial in log(p)")
    parser.add_argument("--H", type=int, help="shift window 0..H (default H=N)")
    parser.add_argument("--q", type=int, help="one denominator in --profile mode")
    parser.add_argument("--weight", choices=CHANNELS[:2], default="lambda", help="for --symbolic")
    parser.add_argument("--output", type=Path, help="default results.json for a full run, stdout for a query")
    args = parser.parse_args()
    if args.figure:
        if args.q is not None or args.H is not None:
            parser.error("--figure uses the two documented windows")
        draw_figure(args.output or Path(__file__).with_name("denominator_profile.png"))
        return
    query = args.profile is not None or args.symbolic is not None
    if query:
        n = args.profile if args.symbolic is None else args.symbolic[0]
        h = n if args.H is None else args.H
        q = args.q if args.symbolic is None else args.symbolic[1]
        if n < 2 or h < 0 or (q is not None and not 1 <= q <= n+h) or (args.q is not None and args.symbolic):
            parser.error("require N>=2, H>=0 and 1<=q<=N+H; --q is for --profile only")
        ar = Arithmetic(n+h)
        if args.symbolic:
            result = {"N": n, "H": h, "q": q, "weight": args.weight,
                      "terms_p_pprime_integer_coefficient": symbolic_terms(ar,n,q,h,args.weight)}
        else:
            result = profile(ar,n,h,q)
    else:
        if args.q is not None or args.H is not None:
            parser.error("--q and --H require a query")
        ar = Arithmetic(2*max(DETAILED))
        check_prime_bases(ar, max(DETAILED))
        control_tests(ar)
        twin = twin_interval()
        cases = [benchmark(ar, n, twin) for n in DETAILED]
        rows = survey(ar, SURVEY_MAX)
        for case in cases:
            n = case["N"]
            if n <= SURVEY_MAX:
                survey_row = rows[n-2]
                require(survey_row[1] == case["R"]["lambda"] and survey_row[4] == case["R"]["prime_log"]
                        and survey_row[5] == case["R"]["prime_count"], "independent survey coefficients")
                for j,h in enumerate((n, math.isqrt(n)), 2):
                    require(survey_row[j] == case["windows"][str(h)]["lambda"]["band_sum_over_mass"],
                            "independent survey bands")
        ratio = Fraction(3, 4)
        for p in (3, 5, 7, 11, 13):
            ratio *= Fraction(p*(p-1)**2-1, p*((p-1)**2-1))
        require(ratio > 1, "proper lower product for the short-window overshoot")
        result = {
            "short_window_powers_of_two_model": {
                "ratio_to_full_HL_lower_product_through_p13": str(ratio),
                "all_remaining_local_ratios_exceed_one": True},
            "method": {
                "weights": "lambda=log(p) on every p^j; prime_log=log(p) on primes; prime_count=1 on primes. Ordered pairs.",
                "exact_symbolic": "target_log_monomials gives [p,t,c] for c*log(p)*log(t). --symbolic N Q expands T_Q identically.",
                "scale_bits": BITS,
                "log_decimal_precision": 85,
                "profile_precision": "Nearest to 6 decimal places on exact dyadic numerators, with additional input enclosure <= 2*(N-1)^2*bit_length(N)*phi(q)*W/2^96 per raw T_q. See THEOREMS.md.",
                "bins": ["1..Q","Q+1..isqrt(N)","isqrt(N)+1..floor(N/2)","floor(N/2)+1..N","N+1..N+H"],
                "dual_bins": ["q<=Q","q>Q and d<=D","q>Q and d>D"],
                "Q": "floor(N^(2/5))", "D": "isqrt(N)",
                "T_by_q": "index 0 corresponds to q=1; T includes W and has not been divided by mass",
                "band_sum_over_mass": "signed raw contributions divided by A=sum_{M=N}^{N+H}M",
                "l1_over_mass": "sum_q |T_q| / A",
                "NS_interval": "N times full singular series, outward decimal endpoints from Euler product through 100000 and rigorous tail",
                "fejer": "exact rational truncated model, including each center and its other grid nodes",
                "dft": "complex double precision, independently checked against original prime-base logarithms",
            },
            "exact_profile_encoding": {
                "coverage": "Every N from 2 to 5000. Select 1<=q<=N+H; supply mu and phi by their usual integer definitions.",
                "variables": "The first column of each row is p, representing the formal variable X_p=log(p).",
                "prime_rows_p_floor_2pow96_logp": [[p, str(ar.log_floor[p])] for p in ar.primes if p < max(DETAILED)],
                "decode_T": "For each ordered p,t and powers p^i,t^j<N (i,j>=1), add W*mu(u)*phi(q)/phi(u) to the coefficient of X_p X_t, where u=q/gcd(q,p^i+t^j-N). For prime_log set i=j=1. For prime_count also set X_p=1.",
            },
            "controls": {"prime_base_trial_division_through": max(DETAILED), "ramanujan_crosscheck_q_max": 50,
                         "monomial_checks_N": [2,3,10,17], "wrong_shift_and_energy_rejected": True},
            "benchmarks": cases,
            "survey": {"columns": ["N","R_lambda","H=N bands","H=isqrt(N) bands","R_prime_log","ordered_true_prime_count"],
                       "all_integer_N_inclusive": [2,SURVEY_MAX],
                       "long_window_denominators_evaluated": SURVEY_MAX*(SURVEY_MAX+1)-2,
                       "short_window_denominators_evaluated": sum(n+math.isqrt(n) for n in range(2,SURVEY_MAX+1)),
                       "rows": rows}
        }
    out = args.output or (None if query else Path(__file__).with_name("results.json"))
    if out is None:
        print(json.dumps(result, ensure_ascii=False))
    else:
        # Each row remains machine-readable without a several-hundred-thousand-line file.
        with out.open("w", encoding="utf-8") as fp:
            fp.write(encode_table(result))
            fp.write("\n")


if __name__ == "__main__":
    main()
