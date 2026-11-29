"""Rebuild Track G's finite experiment. Requires Python 3 and NumPy."""
import argparse
import bisect
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np


TARGETS = (4096, 16384, 32768, 65536, 100000, 131042, 131070, 131072)
EXPONENTS = (("1/4", 1, 4), ("1/3", 1, 3), ("0.45", 9, 20))
WHEELS = (210, 30, 6, 1)
SEED = 20261129


def least_factors(limit):
    spf = np.zeros(limit, dtype=np.int32)
    for p in range(2, math.isqrt(limit - 1) + 1):
        if spf[p] == 0:
            multiples = spf[p*p::p]
            multiples[multiples == 0] = p
    free = np.flatnonzero(spf == 0)
    spf[free] = free
    return spf


def factorization(n, spf):
    factors = []
    while n > 1:
        p = int(spf[n])
        exponent = 0
        while n % p == 0:
            exponent += 1
            n //= p
        factors.append((p, exponent))
    return factors


def floor_power(n, a, b):
    low, high = 0, n + 1
    target = n**a
    while high - low > 1:
        mid = (high + low) // 2
        if mid**b <= target:
            low = mid
        else:
            high = mid
    return low


def character_table(q, spf):
    """Rows in mixed-radix Fourier order. Non-units get value zero."""
    residues = np.arange(q)
    units = np.gcd(residues, q) == 1
    table = units.astype(np.complex128)[None, :]
    for p, k in factorization(q, spf):
        modulus = p**k
        phi = (p - 1) * p**(k - 1)
        group_order = phi
        if p == 2 and k >= 3:
            sign = (residues % 4 == 3)
            table = np.concatenate((table, table * np.where(sign, -1, 1)))
            group_order = phi // 2
            generator = 5
        else:
            divisors = [r for r, _ in factorization(phi, spf)]
            generator = next(g for g in range(1, modulus)
                             if g % p and all(pow(g, phi//r, modulus) != 1
                                              for r in divisors))
        powers = np.zeros(modulus, dtype=np.int32)
        value = 1
        for e in range(group_order):
            powers[value] = e
            if p == 2 and k >= 3:
                powers[(-value) % modulus] = e
            value = value * generator % modulus
        assert value == 1
        phase = np.arange(group_order)[:, None] * powers[residues % modulus]
        roots = np.exp(2j * np.pi * np.arange(group_order) / group_order)
        local = roots[phase % group_order]
        table = (table[:, None, :] * local[None, :, :]).reshape(-1, q)
    count = int(units.sum())
    assert table.shape == (count, q)
    assert np.array_equal(table[0], units)
    sums = table.sum(axis=1)
    assert np.allclose(sums[1:], 0, atol=1e-10)
    dual_sums = np.zeros(q)
    dual_sums[1 % q] = count
    assert np.allclose(table.sum(axis=0), dual_sums, atol=1e-10)
    # Distinct characters, by orthogonality against all rows for small q.
    if q <= 32:
        assert np.allclose(table @ table.conj().T, np.eye(count) * count)
    # Check the homomorphism law, including the extension by zero.
    for a in (0, 2, 3, 5, 7, q - 1):
        assert np.allclose(table[:, (a * residues) % q],
                           table[:, [a % q]] * table)
    return table


def orientations(primes, n, rng):
    marked = np.flatnonzero(primes)
    paired = marked[primes[n - marked] & (2 * marked < n)]
    flip = rng.integers(0, 2, size=len(paired), dtype=np.int8)
    losers = np.where(flip, n - paired, paired)
    winners = n - losers
    if primes[n // 2]:
        losers = np.append(losers, n // 2)
    return losers, winners


def mod3(indices):
    return np.bincount(np.asarray(indices, dtype=int) % 3, minlength=3).tolist()


def compensate(n, primes, spf, semiprime, logs, alpha, losers):
    center = math.isqrt(n)
    values = np.arange(n)
    kept = primes & (values > center)
    kept[losers] = False
    deleted = np.flatnonzero(primes & ~kept)
    z = floor_power(n, *alpha)
    raw = np.flatnonzero(semiprime & (values > center) & (spf > z))
    candidates = raw[(2 * raw != n) & ~kept[n - raw]]
    capacity = len({min(m, n-m) for m in candidates})
    by_wheel = {w: [[] for _ in range(w)] for w in WHEELS}
    for m in candidates.tolist():
        for w, buckets in by_wheel.items():
            buckets[m % w].append(m)
    active = set(candidates.tolist())

    def retire(m):
        if m in active:
            active.remove(m)
            for w, buckets in by_wheel.items():
                bucket = buckets[m % w]
                i = bisect.bisect_left(bucket, m)
                assert bucket[i] == m
                bucket.pop(i)

    pending = np.random.default_rng(SEED + 2*n + 1).permutation(deleted).tolist()
    added, matched_by_wheel, distances = [], {}, []
    for w in WHEELS:
        unmatched = []
        for p in pending:
            bucket = by_wheel[w][p % w]
            if not bucket:
                unmatched.append(p)
                continue
            i = bisect.bisect_left(bucket, p)
            nearby = bucket[max(0, i-1):i+1]
            m = min(nearby, key=lambda v: (abs(v-p), v))
            retire(m)
            retire(n-m)
            added.append(m)
            distances.append(abs(m-p))
        matched_by_wheel[str(w)] = len(pending) - len(unmatched)
        pending = unmatched
    added = np.array(added, dtype=int)
    support = kept.copy()
    support[added] = True
    points = np.flatnonzero(support)
    assert not np.any(support[n-points])
    assert np.all((points > center) & (spf[points] > z))
    assert np.all(primes[points] | semiprime[points])
    assert len(added) == min(len(deleted), capacity)
    delta = (support.astype(np.int8) - primes.astype(np.int8)) * logs
    fourier = np.fft.rfft(delta) / n
    fourth = abs(fourier)**4
    u2 = (fourth[0] + fourth[-1] + 2*fourth[1:-1].sum())**0.25
    loss = float(logs[deleted].sum())
    gain = float(logs[added].sum())
    stats = {
        "floor_z": z, "floor_sqrt_N": center, "raw_P2": len(raw),
        "raw_P2_by_mod3": mod3(raw), "eligible_P2": len(candidates),
        "eligible_P2_by_mod3": mod3(candidates), "eligible_reflection_orbits": capacity,
        "lost_small_primes": int(primes[:center+1].sum()),
        "deleted_interior_pair_primes": len(losers),
        "deleted_interior_by_mod3": mod3(losers), "all_lost_by_mod3": mod3(deleted),
        "lost_total": len(deleted), "added_P2": len(added), "added_by_mod3": mod3(added),
        "unmatched_targets": len(pending), "matches_by_wheel": matched_by_wheel,
        "median_match_distance": float(np.median(distances)) if distances else None,
        "max_match_distance": max(distances, default=None),
        "lost_log_mass": loss, "added_log_mass": gain, "endpoint_delta": gain-loss,
        "ordered_model_pairs": int(support[n-points].sum()),
        "U1_delta": float(abs(delta.sum()) / n), "U2_delta": float(u2),
    }
    return delta, support, stats


def update(best, kind, value, q, coord, y, signed):
    if kind not in best or value > best[kind]["value"]:
        best[kind] = {"value": float(value), "q": q, "coordinate": int(coord),
                      "y": int(y), "real": float(np.real(signed)),
                      "imag": float(np.imag(signed))}


def discrepancy(n, delta, tables):
    """Every prefix. Between consecutive nonzero changes the sum is constant."""
    y = np.flatnonzero(delta)
    weights = delta[y]
    root = math.sqrt(n)
    ap, chars = {}, {}
    count_chars = 0
    for q in range(1, math.isqrt(n) + 1):
        residues = y % q
        denom = np.sqrt(y) * np.log(2.0*q*y)**2
        near = 2*q >= root
        order = np.argsort(residues, kind="stable")
        groups = residues[order]
        starts = np.r_[0, 1 + np.flatnonzero(np.diff(groups))]
        partial = weights[order].cumsum()
        initial = np.r_[0.0, partial[starts[1:]-1]]
        partial -= np.repeat(initial, np.diff(np.r_[starts, len(y)]))
        magnitude = np.abs(partial)
        peak = int(magnitude.argmax())
        i = order[peak]
        update(ap, "over_sqrt_N", magnitude[peak]/root, q, residues[i], y[i], partial[peak])
        if near:
            update(ap, "near_sqrt_N", magnitude[peak]/root, q, residues[i], y[i], partial[peak])
        scaled = magnitude / denom[order]
        k = int(scaled.argmax())
        i = order[k]
        update(ap, "over_GRH", scaled[k], q, residues[i], y[i], partial[k])

        table = tables[q]
        count_chars += len(table)
        for start in range(0, len(table), 32):
            block = np.take(table[start:start+32], residues, axis=1)
            block *= weights
            block.cumsum(axis=1, out=block)
            amp = np.abs(block)
            row, col = np.unravel_index(amp.argmax(), amp.shape)
            args = (amp[row, col]/root, q, start+row, y[col], block[row, col])
            update(chars, "over_sqrt_N", *args)
            if near:
                update(chars, "near_sqrt_N", *args)
            amp /= denom
            row, col = np.unravel_index(amp.argmax(), amp.shape)
            update(chars, "over_GRH", amp[row, col], q, start+row, y[col], block[row, col])
    # Re-evaluate each reported witness directly, without a prefix sum.
    for kind, best in (("ap", ap), ("char", chars)):
        for metric, rec in best.items():
            q, coord, end = rec["q"], rec["coordinate"], rec["y"]
            prefix = y[y <= end]
            coef = prefix % q == coord if kind == "ap" else tables[q][coord, prefix % q]
            val = (delta[prefix] * coef).sum()
            assert abs(val - complex(rec["real"], rec["imag"])) < 1e-7
            scale = math.sqrt(end)*math.log(2*q*end)**2 if metric == "over_GRH" else root
            assert abs(abs(val)/scale - rec["value"]) < 1e-8
    return {"max_modulus": math.isqrt(n), "characters": count_chars,
            "residue_classes": sum(range(1, math.isqrt(n)+1)), "AP": ap, "character": chars}


def check_selberg(limit, spf):
    """Compare both sides as integer coefficients of log(p_i) log(p_j)."""
    for n in range(1, limit):
        factors = factorization(n, spf)
        primes = [p for p, _ in factors]
        exps = [e for _, e in factors]
        pairs = list(itertools.combinations_with_replacement(range(len(exps)), 2))
        rhs = [0] * len(pairs)
        for bit in itertools.product((0, 1), repeat=len(exps)):
            signed = (-1)**sum(bit)
            e = [k-b for k, b in zip(exps, bit)]
            for h, (i, j) in enumerate(pairs):
                rhs[h] += signed * (1 if i == j else 2) * e[i]*e[j]
        lhs = dict.fromkeys(pairs, 0)
        if len(primes) == 1:
            lhs[0, 0] = exps[0]  # Lambda(n) log n
        for i, (p, a) in enumerate(factors):
            for k in range(1, a+1):
                other = n // p**k
                if other == 1:
                    continue
                r = int(spf[other])
                j = primes.index(r)
                if other == r**(exps[j] - (k if i == j else 0)):
                    lhs[min(i, j), max(i, j)] += 1
        assert list(lhs.values()) == rhs, (n, lhs, rhs)
    return {"n_min": 1, "n_max": limit-1, "integer_coefficient_mismatches": 0}


def histogram(values):
    keys, counts = np.unique(values, return_counts=True)
    return {str(int(v)): int(c) for v, c in zip(keys, counts)}


def check_p2_residual(weights, logs, m, p, r, expected):
    """Independent double-precision divisor convolution and Mobius sum on P2."""
    conv = np.zeros_like(weights)
    for d in np.flatnonzero(weights):
        stop = (len(weights) - 1) // d
        conv[d::d] += weights[d] * weights[1:stop+1]
    target = logs[m]**2 - logs[p]**2 - np.where(p != r, logs[r]**2, 0)
    residual = weights[m]*logs[m] + conv[m] - target
    error = float(np.max(np.abs(residual - expected)))
    assert error < 1e-9
    return error


def sieve_square_check():
    """Exact finite check of the independent-flags bound used in G1c."""
    n, factor, level = 2*3*4099, 13, 30
    small = (3, 5, 7, 11)
    modulus = math.prod(small)
    ga = {t: Fraction(1, t if n % t == 0 else t-1) for t in small}
    gb = {t: ga[t] for t in small if n % t}

    def square_values(densities):
        h, mu = {1: Fraction(1)}, {1: 1}
        for t, g in densities.items():
            for k in list(h):
                if k*t <= level:
                    h[k*t] = h[k]*g/(1-g)
                    mu[k*t] = -mu[k]
        total = sum(h.values())
        coeff = {}
        for d in h:
            a = sum(v for k, v in h.items() if d % k == 0)
            b = sum(v for k, v in h.items() if k*d <= level and math.gcd(k, d) == 1)
            coeff[d] = mu[d]*a*b/total
        assert coeff[1] == 1 and all(abs(c) <= 1 for c in coeff.values())
        flags_mean = Fraction(0)
        for bits in itertools.product((0, 1), repeat=len(densities)):
            active = math.prod(t for t, b in zip(densities, bits) if b)
            prob = math.prod(g if b else 1-g for g, b in zip(densities.values(), bits))
            flags_mean += prob * sum(c for d, c in coeff.items() if active % d == 0)**2
        assert flags_mean == 1/total
        values = [sum(c for d, c in coeff.items() if k % d == 0)**2 for k in range(modulus)]
        return values, flags_mean

    a, mean_a = square_values(ga)
    b, mean_b = square_values(gb)
    crt_mean = sum(a[j]*b[(n-factor*j) % modulus] for j in range(modulus)) / modulus
    bound = mean_a * mean_b * math.prod(1/(1-g*g) for g in gb.values())
    assert crt_mean <= bound
    return {"N": n, "factor": factor, "primes": list(small), "level": level,
            "complete_residue_period": modulus, "CRT_mean_exact": str(crt_mean),
            "independent_flags_upper_bound_exact": str(bound)}


def wave_one(n, primes, spf, semiprime, logs):
    rng = np.random.default_rng(SEED + 2*n)
    c = primes.astype(np.int8)
    losers, winners = orientations(primes, n, rng)
    c[losers], c[winners] = 0, 2
    active = np.flatnonzero(c)
    assert not np.any(c[n-active])
    m = np.flatnonzero(semiprime)
    p = spf[m]
    r = m//p
    distinct = p != r
    k = c[p]*c[r]-1
    expected = np.where(distinct, 2*k*logs[p]*logs[r], (c[p]**2-3)*logs[p]**2)
    rounding_error = check_p2_residual(c*logs, logs, m, p, r, expected)
    both = distinct & (k != 0)
    idx = np.flatnonzero(both)
    witness = None
    if len(idx):
        j = idx[np.argmax(np.abs(2*k[idx]*logs[p[idx]]*logs[r[idx]]))]
        u, v = int(p[j]), int(r[j])
        witness = {"m": u*v, "p": u, "r": v, "c_p": int(c[u]), "c_r": int(c[v]),
                   "coefficient_of_log_p_log_r": int(2*k[j]),
                   "residual": float(2*k[j]*logs[u]*logs[v])}
    return {
        "ordered_model_pairs": 0, "prime_multipliers": histogram(c[primes]),
        "distinct_P2_multiplier_minus_one": histogram(k[distinct]),
        "square_coefficient": histogram((c[p]**2 - 3)[~distinct]),
        "distinct_P2_violations": int(both.sum()), "distinct_P2_tested": int(distinct.sum()),
        "prime_square_tests": int((~distinct).sum()),
        "theta_baseline_distinct_P2_violations": 0,
        "direct_divisor_crosscheck_max_abs_error": rounding_error,
        "largest_abs_distinct_P2_witness": witness,
    }


def synthetic_selberg(support, spf, semiprime, logs):
    m = np.flatnonzero(semiprime)
    p, r = spf[m], m//spf[m]
    assert not np.any(support[p] & support[r])
    square = p == r
    distinct_value = np.where(support[m], logs[p]**2 + logs[r]**2, -2*logs[p]*logs[r])
    square_value = np.where(support[m], 1, -3)*logs[p]**2
    error = check_p2_residual(support*logs, logs, m, p, r,
                              np.where(square, square_value, distinct_value))
    out = {"direct_divisor_crosscheck_max_abs_error": error}
    for key, mask in (("distinct", ~square), ("square", square)):
        selected = support[m[mask]]
        out[key] = {"positive_residual": int(selected.sum()),
                    "negative_residual": int((~selected).sum()), "zero_residual": 0}
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--targets", nargs="+", type=int, default=TARGETS,
                        help="even targets >= 256, default is the published grid")
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("results.json"))
    args = parser.parse_args()
    if any(n < 256 or n % 2 for n in args.targets):
        parser.error("targets must be even and at least 256")
    limit = max(args.targets)
    spf = least_factors(limit)
    numbers = np.arange(limit)
    primes = (spf == numbers) & (numbers > 1)
    semiprime = (numbers >= 4) & primes[numbers // np.maximum(spf, 1)]
    logs = np.log(np.maximum(numbers, 1))
    reference = check_selberg(limit, spf)
    tables = {q: character_table(q, spf) for q in range(1, math.isqrt(limit)+1)}
    out = {
        "seed": SEED, "numpy_version": np.__version__, "theta_reference": "all primes 1 <= n < N",
        "method": "one seeded orientation per interior pair, lower primes removed; nearest available P2 in wheel rounds",
        "wheels": list(WHEELS), "character_order": "character_table(q), zero-based row",
        "prefix_range": "all integers 2 <= y < N, all residues and characters, 1 <= q <= floor(sqrt(N))",
        "over_GRH_denominator": "sqrt(y) * log(2*q*y)^2",
        "near_sqrt_N": "maximum divided by sqrt(N) restricted to sqrt(N)/2 <= q <= sqrt(N)",
        "selberg_true_Lambda_exact": reference, "sieve_square_exact": sieve_square_check(),
        "targets": [],
    }
    for n in args.targets:
        prime, p2, logw, factors = primes[:n], semiprime[:n], logs[:n], spf[:n]
        center = math.isqrt(n)
        interior = prime & (numbers[:n] > center)
        losers, _ = orientations(interior, n, np.random.default_rng(SEED + 2*n))
        endpoints = np.flatnonzero(prime)
        endpoints = endpoints[prime[n-endpoints]]
        missing = float(logw[:center+1][prime[:center+1]].sum())
        row = {
            "N": n, "ordered_true_pairs": len(endpoints),
            "true_pair_log_weight": float(np.sum(logw[endpoints]*logw[n-endpoints])),
            "prime_diagonal": bool(prime[n//2]),
            "q1_at_floor_sqrt_N": {"y": center, "delta": -missing,
                                    "over_GRH": missing/(math.sqrt(center)*math.log(2*center)**2)},
            "wave1_selberg_exact": wave_one(n, prime, factors, p2, logw), "models": [],
        }
        for label, a, b in EXPONENTS:
            delta, support, info = compensate(n, prime, factors, p2, logw, (a, b), losers)
            assert abs(delta[:center+1].sum() + missing) < 1e-8
            info["alpha"] = label
            info["discrepancy"] = discrepancy(n, delta, tables)
            info["selberg_P2_exact"] = synthetic_selberg(support, factors, p2, logw)
            row["models"].append(info)
        out["targets"].append(row)
        print(f"N={n}: 3 models checked", flush=True)
    args.output.write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
