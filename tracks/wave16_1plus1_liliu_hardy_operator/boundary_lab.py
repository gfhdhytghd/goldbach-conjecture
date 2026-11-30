"""Independent finite boundary quadrature. Outputs are diagnostics, not enclosures."""

import cmath
import math
import numpy as np

from prime_arithmetic import delta, prime_mask, series


def hurwitz(v, x):
    """Euler--Maclaurin at 12, through B_12. Supports arrays of shifts."""
    y = x + 12
    ans = sum((x + j) ** (-v) for j in range(12))
    ans += y ** (1 - v) / (v - 1) + 0.5 * y ** (-v)
    poch = v
    for k, coef in enumerate(
        (1 / 12, -1 / 720, 1 / 30240, -1 / 1209600, 1 / 47900160, -691 / 1307674368000),
        start=1,
    ):
        ans += coef * poch * y ** (-v - 2 * k + 1)
        poch *= (v + 2 * k - 1) * (v + 2 * k)
    return ans


def log_gamma(z):
    # Lanczos g=7, accessed strictly in Re z > 1/2 here.
    a = (
        676.5203681218851,
        -1259.1392167224028,
        771.3234287776531,
        -176.61502916214059,
        12.507343278686905,
        -0.13857109526572012,
        9.984369578019572e-6,
        1.5056327351493116e-7,
    )
    u = z - 1
    v = 0.99999999999980993 + sum(c / (u + i) for i, c in enumerate(a, 1))
    t = u + 7.5
    return math.log(2 * math.pi) / 2 + (u + 0.5) * cmath.log(t) - t + cmath.log(v)


def boundary_spectrum(n, cutoff=32768, half_steps=14, height=1.75):
    if n & (n - 1) or n < 8:
        raise ValueError("dyadic character coordinates required")
    m = n // 4
    powers = [1]
    for _ in range(1, m):
        powers.append(5 * powers[-1] % n)
    x = np.array(powers) / n
    t = np.arange(-half_steps, half_steps + 1) * (height / half_steps)
    strips = (1 / math.log(n), 1 / 8)
    points = np.concatenate([u + 1j * t for u in strips])
    eps = 0.00008

    def odd_fft(v):
        return np.fft.fft(hurwitz(v, x) - hurwitz(v, 1 - x))

    rows = []
    for s in points:
        v = 0.5 + s
        d = (odd_fft(v + eps) - odd_fft(v - eps)) / (2 * eps)
        rows.append(d / odd_fft(v) - math.log(n))
    rows = np.array(rows)
    P = (rows @ rows.conj().T) / m
    D = np.zeros_like(P)
    K = np.zeros_like(P)
    primes = np.flatnonzero(prime_mask(cutoff))
    lp = np.log(primes)
    X = np.array(
        [cmath.exp(log_gamma((1.5 - s) / 2) - log_gamma((1.5 + s) / 2)) for s in points]
    )
    nt = len(t)
    for i, a in enumerate(strips):
        for j, b in enumerate(strips):
            ds, ks = [], []
            for h in range(1 - nt, nt):
                w = a + b + 1j * h * height / half_steps
                v = 1 + w
                z = hurwitz(v, 1.0)
                minus, plus = hurwitz(v - eps, 1.0), hurwitz(v + eps, 1.0)
                zz = (minus + plus - 2 * z) / (eps**2 * z) - (
                    (plus - minus) / (2 * eps * z)
                ) ** 2
                q = np.exp(-v * lp)
                ds.append(
                    zz
                    - np.sum((lp * q / (1 - q)) ** 2)
                    - lp[0] ** 2 * q[0] / (1 - q[0])
                )
                # Accelerated Euler product P_N(w)/zeta(1+w).
                ratios = (1 + np.exp(-w * lp[1:]) / (primes[1:] - 2)) * (1 - q[1:])
                H = (1 - q[0]) * np.prod(ratios)
                ks.append((math.pi / n) ** w * series(n) * H * z * hurwitz(1 - w, 1.0))
            pos = np.arange(nt)
            diff = pos[:, None] - pos + nt - 1
            sl = np.s_[i * nt : (i + 1) * nt, j * nt : (j + 1) * nt]
            D[sl] = np.asarray(ds)[diff]
            K[sl] = np.asarray(ks)[diff]
    K *= np.outer(X, X.conj())
    # Positive arc length on each boundary, with the trapezoid endpoint weights.
    weights = np.full(nt, height / half_steps)
    weights[[0, -1]] /= 2
    mult = np.sqrt(np.tile(weights, 2)) / (1 + points)
    factor = np.outer(mult, mult.conj())
    arrays = [A * factor for A in (P, D, K, P - D - K)]
    vals = [np.linalg.eigvalsh((A + A.conj().T) / 2) for A in arrays]
    return {
        "nodes_per_line": nt,
        "height": height,
        "prime_cutoff": cutoff,
        "step": height / half_steps,
        "component_norm_estimates": dict(
            zip(["P", "D", "K", "T"], [round(float(np.max(abs(v))), 7) for v in vals])
        ),
        "T_extremes_over_delta": [
            round(float(v / delta(n)), 7) for v in vals[-1][[0, -1]]
        ],
        "T_eigenvalues_over_delta": [round(float(v / delta(n)), 7) for v in vals[-1]],
    }
