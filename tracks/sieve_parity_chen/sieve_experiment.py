#!/usr/bin/env python3
"""Exhaustive finite audit for Track B. Run beside this file with Python 3 and NumPy."""

import json
import math
from fractions import Fraction
from pathlib import Path
from tempfile import NamedTemporaryFile

import numpy as np


LIMIT = 100_000
EVENS = np.arange(4, LIMIT + 1, 2, dtype=np.int32)
CHECKPOINTS = (4, 6, 8, 10, 100, 1_000, 10_000, 59_048, 59_050, LIMIT)
BANDS = ((4, 99), (100, 999), (1_000, 9_999), (10_000, 49_999), (50_000, LIMIT))


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def sieve_tables():
    integers = np.arange(LIMIT + 1, dtype=np.int32)
    spf = integers.copy()
    for p in range(2, math.isqrt(LIMIT) + 1):
        if spf[p] == p:
            segment = spf[p * p :: p]
            np.minimum(segment, p, out=segment)
    prime = (spf == integers) & (integers >= 2)
    primes = integers[prime]
    omega = np.zeros(LIMIT + 1, dtype=np.int8)  # Big Omega, with multiplicity.
    divisors = [[] for _ in range(len(EVENS))]
    for p_np in primes:
        p = int(p_np)
        power = p
        while power <= LIMIT:
            omega[power::power] += 1
            power *= p
        for n in range(max(4, 2 * p), LIMIT + 1, math.lcm(2, p)):
            divisors[(n - 4) // 2].append(p)
    # One column per position in the list of distinct prime divisors of N.
    columns = np.zeros((max(map(len, divisors)), len(EVENS)), dtype=np.int32)
    for i, factors in enumerate(divisors):
        columns[: len(factors), i] = factors
    raw = (2 * (omega % 2 == 0)).astype(np.int32)
    raw[0] = 0  # Sequence starts at n=1; raw[1] = 2.
    require(not raw[prime].any() and raw[1] == 2, "Liouville support")
    return spf, prime, primes, omega, raw, columns


def integer_root(values, power, ceiling):
    """Use exact integer comparisons, including perfect powers."""
    roots = []
    k = 0
    while k**power <= int(values[-1]):
        roots.append(k**power)
        k += 1
    roots.append(k**power)
    if ceiling:
        return np.searchsorted(roots, values, side="left")
    return np.searchsorted(roots, values, side="right") - 1


def ordered_goldbach(prime, primes):
    # Integer convolution: each p adds its possible second summands.
    total = np.zeros(LIMIT + 1, dtype=np.int32)
    for p in primes:
        total[p:] += prime[: LIMIT + 1 - p]
    return total


def weight_tables(z, y, primes, spf, omega):
    middle = np.zeros(LIMIT + 1, dtype=np.int8)
    distinct = np.zeros_like(middle)
    for p_np in primes[(primes >= z) & (primes < y)]:
        p = int(p_np)
        distinct[p::p] += 1
        power = p
        while power <= LIMIT:
            middle[power::power] += 1
            power *= p
    rough = (spf >= z) & (omega >= 1)
    triples = rough & (omega == 3) & (middle == 1)
    twice_weight = np.where(rough, 2 - middle - triples, 0)
    raw_distinct_weight = np.where(rough, 2 - distinct - triples, 0)
    return rough, middle, triples, twice_weight, raw_distinct_weight


def trial_factors(k):
    factors = []
    p = 2
    while p * p <= k:
        while k % p == 0:
            factors.append(p)
            k //= p
        p += 1
    if k > 1:
        factors.append(k)
    return factors


def check_chen_by_trial(n, candidates, computed):
    """Independent factor lists and integer-power comparisons at selected N."""
    counts = dict.fromkeys(computed, 0)
    for item in candidates:
        m = int(item)
        if m == 1:
            counts["unit"] += 1
            continue
        factors = trial_factors(m)
        if factors[0] ** 10 < n:
            counts["removed_below_z"] += 1
            continue
        size = len(factors)
        counts["rough"] += 1
        bucket = "P1" if size == 1 else "P2" if size == 2 else "P_ge_3"
        counts[bucket] += 1
        j = sum(q**3 < n for q in factors)
        triple = size == 3 and factors[0] ** 3 < n <= factors[1] ** 3
        w = 2 - j - triple
        counts["middle_factor_occurrences"] += j
        counts["switched_triples"] += int(triple)
        counts["twice_lower_weight"] += w
        j_distinct = sum(q**3 < n for q in set(factors))
        counts["extra_middle_multiplicities"] += j - j_distinct
        if size > 2 and 2 - j_distinct - triple > 0:
            counts["false_positive_distinct_weight"] += 1
        if size == 2:
            inside = sum(n <= q**3 <= n * n for q in factors)
            counts[f"P2_with_{inside}_factors_in_window"] += 1
        require(w <= 2 * int(size <= 2), f"pointwise trial weight at {(n, m)}")
    require(counts == computed, f"trial factor reconstruction at {n}")


def check_switched_direction(prime, primes, z, y, expected):
    """Enumerate q1*q2*q3 first, then ask whether its complement is an eligible prime."""
    boundaries = np.flatnonzero((z[1:] != z[:-1]) | (y[1:] != y[:-1])) + 1
    for indices in np.split(np.arange(len(EVENS)), boundaries):
        first = indices[0]
        ymax = int(EVENS[indices[-1]]) - 1
        lower = int(y[first])
        products = []
        for q1_np in primes[(z[first] <= primes) & (primes < lower)]:
            q1 = int(q1_np)
            q2_stop = math.isqrt(ymax // q1)
            for q2_np in primes[(lower <= primes) & (primes <= q2_stop)]:
                q2 = int(q2_np)
                q3_stop = ymax // (q1 * q2)
                a = primes.searchsorted(q2)
                b = primes.searchsorted(q3_stop, side="right")
                products.extend(q1 * q2 * primes[a:b])
        products = np.sort(np.asarray(products, dtype=np.int32))
        require(not np.any(products[:-1] == products[1:]), "unique switched factorization")
        for i in indices:
            n = int(EVENS[i])
            ps = n - products[: products.searchsorted(n)]
            count = np.count_nonzero(prime[ps] & (n % ps != 0))
            require(count == expected[i], f"switching from the triple side at {n}")


def chen_and_prime_audit(spf, prime, primes, omega, raw, mass, ordered):
    z = integer_root(EVENS, 10, True)
    y = integer_root(EVENS, 3, True)
    upper = integer_root(EVENS.astype(np.int64) ** 2, 3, False)
    pi = np.cumsum(prime)
    current = None
    metrics = None
    big_prime_counts = np.zeros(len(EVENS), dtype=np.int32)
    for i, n_np in enumerate(EVENS):
        n = int(n_np)
        if current != (z[i], y[i]):
            current = z[i], y[i]
            rough, middle, triples, weights, distinct_weights = weight_tables(
                *current, primes, spf, omega
            )
        ps = primes[: pi[n - 1]]
        m = n - ps[n % ps != 0]
        require(len(m) == mass[i], f"A_N mass at {n}")
        unit = int(np.count_nonzero(m == 1))
        q = m[rough[m]]
        sizes = omega[q]
        hist = np.bincount(sizes, minlength=3)
        p1, p2 = int(hist[1]), int(hist[2])
        semi = q[sizes == 2]
        small = spf[semi]
        large = semi // small
        in_window = (small >= y[i]).astype(np.int8)
        in_window += (large >= y[i]) & (large <= upper[i])
        # small <= sqrt(N) < N^(2/3) for every semiprime in this loop.
        window = np.bincount(in_window, minlength=3)
        count_y_rough = np.count_nonzero(spf[m] >= y[i])
        count_y_prime = np.count_nonzero(prime[m] & (m >= y[i]))
        require(count_y_rough == count_y_prime + window[2], f"balanced semiprime identity at {n}")
        sum_weight = int(weights[q].sum())
        distinct_w = distinct_weights[q]
        data = {
            "unit": unit,
            "removed_below_z": len(m) - unit - len(q),
            "rough": len(q),
            "P1": p1,
            "P2": p2,
            "P_ge_3": len(q) - p1 - p2,
            "P2_with_0_factors_in_window": int(window[0]),
            "P2_with_1_factors_in_window": int(window[1]),
            "P2_with_2_factors_in_window": int(window[2]),
            "middle_factor_occurrences": int(middle[q].sum()),
            "switched_triples": int(np.count_nonzero(triples[q])),
            "twice_lower_weight": sum_weight,
            "extra_middle_multiplicities": int(distinct_w.sum()) - sum_weight,
            "false_positive_distinct_weight": int(np.count_nonzero((sizes >= 3) & (distinct_w > 0))),
        }
        require(sum_weight == 2 * len(q) - data["middle_factor_occurrences"] - data["switched_triples"],
                f"switching identity at {n}")
        require(np.all(weights[q] <= 2 * (sizes <= 2)), f"pointwise weight at {n}")
        if n <= 100 or n in CHECKPOINTS:
            check_chen_by_trial(n, m, data)
        if metrics is None:
            metrics = {key: np.zeros(len(EVENS), dtype=np.int32) for key in data}
        for key, value in data.items():
            metrics[key][i] = value
        mask = prime[m]
        require(int(mask.sum()) + int(prime[n // 2]) == ordered[n], f"diagonal correction at {n}")
        root = math.isqrt(n)
        big_prime_counts[i] = np.count_nonzero(mask & (m > root))
        survivors = m[(m > 1) & (spf[m] > root)]
        require(np.all(prime[survivors]) and len(survivors) == big_prime_counts[i],
                f"sifting at sqrt(N) at {n}")
    check_switched_direction(prime, primes, z, y, metrics["switched_triples"])
    require(not raw[prime].any(), "raw prime mass")
    require(np.array_equal(EVENS[big_prime_counts == 0], [4, 6]), "restricted sift exceptions")

    def summary(indices):
        row = {key: int(value[indices].sum()) for key, value in metrics.items()}
        pairs = row["P2"]
        balanced = row["P2_with_2_factors_in_window"]
        occurrences = row["P2_with_1_factors_in_window"] + 2 * balanced
        row["balanced_pair_fraction"] = balanced / pairs if pairs else None
        row["window_factor_fraction"] = occurrences / (2 * pairs) if pairs else None
        return row

    chen = {
        "total": summary(slice(None)),
        "even_N_with_positive_weight": int(np.count_nonzero(metrics["twice_lower_weight"] > 0)),
        "even_N_with_zero_weight": int(np.count_nonzero(metrics["twice_lower_weight"] == 0)),
        "even_N_with_negative_weight": int(np.count_nonzero(metrics["twice_lower_weight"] < 0)),
        "checkpoints": {str(n): summary((n - 4) // 2) for n in CHECKPOINTS},
    }
    sift = {
        "ordered_unrestricted_prime_pairs": int(ordered[EVENS].sum()),
        "ordered_unrestricted_min_per_even_N": int(ordered[EVENS].min()),
        "restricted_post_sift_prime_count": int(big_prime_counts.sum()),
        "restricted_post_sift_zero_N": EVENS[big_prime_counts == 0].tolist(),
        "raw_post_sift_prime_weight_for_each_N": 0,
        "raw_post_sift_unit_weight_for_each_N": int(raw[1]),
        "checkpoint_post_sift_counts": {str(n): int(big_prime_counts[(n - 4) // 2]) for n in CHECKPOINTS},
    }
    return chen, sift


class MaxDiscrepancy:
    """Max over moduli for each N. The stored residue is that of m=N-p or raw m."""

    def __init__(self):
        self.value = np.zeros(len(EVENS))
        self.modulus = np.ones(len(EVENS), dtype=np.int32)
        self.residue = np.zeros(len(EVENS), dtype=np.int32)

    def update(self, span, numerators, denom, d, residues):
        value = numerators / denom
        changed = value > self.value[span]
        self.value[span][changed] = value[changed]
        self.modulus[span][changed] = d
        self.residue[span][changed] = residues[changed]

    def report(self):
        norm = self.value / np.sqrt(EVENS)

        def record(i):
            return {"N": int(EVENS[i]), "d": int(self.modulus[i]), "a": int(self.residue[i]),
                    "abs_error": float(self.value[i]), "abs_error_over_sqrt_N": float(norm[i])}

        bands = []
        for lo, hi in BANDS:
            ii = np.flatnonzero((EVENS >= lo) & (EVENS <= hi))
            bands.append({"range": [int(EVENS[ii[0]]), int(EVENS[ii[-1]])],
                          "peak_normalized": record(ii[norm[ii].argmax()])})
        return {"peak_absolute": record(self.value.argmax()), "peak_normalized": record(norm.argmax()),
                "bands": bands, "checkpoints": {str(n): record((n - 4) // 2) for n in CHECKPOINTS}}


def residue_blocks(values, d):
    padded = np.pad(values.astype(np.int32, copy=False), (0, (-len(values)) % d))
    blocks = padded.reshape(-1, d)
    earlier = blocks.cumsum(axis=0, dtype=np.int32) - blocks
    return blocks, earlier


def progression_audit(prime, primes, raw, columns, mass):
    maxima = {name: MaxDiscrepancy() for name in
              ("goldbach_all_classes", "goldbach_divisibility", "raw_all_classes", "raw_divisibility")}
    probes = sorted(set(range(4, 101, 2)).union(CHECKPOINTS))
    direct_inputs = {}
    for n in probes:
        ps = primes[primes < n]
        direct_inputs[n] = ps[n % ps != 0]
    raw_positions = np.arange(LIMIT + 1, dtype=np.int32)
    pairs = classes = direct_histograms = 0
    for d in range(1, math.isqrt(LIMIT) + 1):
        residues = np.arange(d, dtype=np.int32)
        reduced = np.gcd(residues, d) == 1
        phi = int(reduced.sum())
        prime_blocks, prime_before = residue_blocks(prime, d)
        raw_blocks, raw_before = residue_blocks(raw, d)
        first = int(EVENS.searchsorted(d * d))
        pairs += len(EVENS) - first
        classes += (len(EVENS) - first) * d
        eligible_probes = [n for n in probes if n >= d * d]
        for begin in range(first, len(EVENS), 1024):
            end = min(begin + 1024, len(EVENS))
            span = slice(begin, end)
            ns = EVENS[span]
            block, stop = np.divmod(ns, d)
            active = residues < stop[:, None]
            # Residues b for p, residues a for raw m. Translate b to a=N-b below.
            pc = prime_before[block] + active * prime_blocks[block]
            wc = raw_before[block] + active * raw_blocks[block]
            for col in columns[:, span]:
                rows = np.flatnonzero(col)
                pc[rows, col[rows] % d] -= 1
            for n in eligible_probes:
                if ns[0] <= n <= ns[-1]:
                    local = (n - int(ns[0])) // 2
                    p_hist = np.bincount(direct_inputs[n] % d, minlength=d)
                    w_hist = 2 * np.bincount(raw_positions[:n][raw[:n] == 2] % d, minlength=d)
                    require(np.array_equal(pc[local], p_hist) and np.array_equal(wc[local], w_hist),
                            f"independent residue histograms at {(n, d)}")
                    direct_histograms += 1
            pe = np.abs(pc * phi - mass[span, None] * reduced)
            we = np.abs(wc * d - (ns - 1)[:, None])
            rr = np.arange(len(ns))
            bp = pe.argmax(axis=1)
            aw = we.argmax(axis=1)
            zeros = np.zeros(len(ns), dtype=np.int32)
            maxima["goldbach_all_classes"].update(span, pe[rr, bp], phi, d, (stop - bp) % d)
            maxima["goldbach_divisibility"].update(span, pe[rr, stop], phi, d, zeros)
            maxima["raw_all_classes"].update(span, we[rr, aw], d, d, aw)
            maxima["raw_divisibility"].update(span, we[:, 0], d, d, zeros)
    roots = [math.isqrt(int(n)) for n in EVENS]
    require(pairs == sum(roots) and classes == sum(t * (t + 1) // 2 for t in roots), "moduli coverage")
    require(direct_histograms == sum(math.isqrt(n) for n in probes), "direct histogram coverage")
    return {
        "N_d_pairs_per_model": pairs,
        "N_d_a_triples_per_model": classes,
        "directly_reconstructed_histograms_per_model": direct_histograms,
        "main_term_goldbach": "|A_N|/phi(d) if gcd(N-a,d)=1, else 0; includes m=1 when present",
        "main_term_raw": "(N-1)/d; n=1,...,N-1; includes w(1)=2",
        **{name: result.report() for name, result in maxima.items()},
    }


def linnik_audit(ordered):
    available = ordered > 0
    require(available[EVENS].all(), "unrestricted binary Goldbach in range")
    possible = np.zeros(len(EVENS), dtype=np.int32)
    by_k = {}
    for k in range(1, (LIMIT - 4).bit_length()):
        shift = 1 << k
        feasible = EVENS >= shift + 4
        residuals = EVENS[feasible] - shift
        valid = available[residuals]
        possible[feasible] += valid
        by_k[str(k)] = {"feasible_N": len(residuals), "represented_N": int(valid.sum()),
                        "ordered_shifted_prime_pairs": int(ordered[residuals].sum())}
        require(valid.all(), f"shift 2^{k}")
    require(np.array_equal(EVENS[possible == 0], [4]), "one-power boundary")
    return {
        "positive_exponents_only": True, "primes_may_equal_two": True,
        "minimum_number_of_powers_histogram": {"0": int(available[EVENS].sum())},
        "minimum_if_a_power_is_required": {"1": int(np.count_nonzero(possible)),
                                           "no_representation_N": EVENS[possible == 0].tolist()},
        "feasible_N_k_pairs": sum(row["feasible_N"] for row in by_k.values()),
        "represented_N_k_pairs": int(possible.sum()), "per_exponent": by_k,
    }


def corrected_model_checkpoints(prime, primes, raw, mass):
    """Numerical weights for (11) after exact-total normalization, at five targets."""
    rows = {}
    for n in (100, 1_000, 10_000, 30_030, LIMIT):
        weights = raw[:n].astype(np.float64)
        weights[1] = 0
        for p_np in primes[primes < n]:
            p = int(p_np)
            if n % p == 0:
                weights[p::p] = 0
            else:
                weights[p::p] *= (p - 1) / (p - 2)
        total = int(mass[(n - 4) // 2])
        weights *= total / math.fsum(weights)
        require(abs(math.fsum(weights) - total) <= 1e-10, f"corrected total at {n}")
        require(not weights[prime[:n]].any(), f"corrected prime support at {n}")
        max_error = -1.0
        witness = 0
        for d in range(1, math.isqrt(n) + 1):
            observed = math.fsum(weights[d::d])
            factors = set(trial_factors(d))
            phi = d
            for p in factors:
                phi -= phi // p
            if math.gcd(d, n) > 1:
                require(observed == 0, f"forbidden divisor in corrected model at {(n, d)}")
                expected = 0
            else:
                expected = total / phi
                # The Euler-factor identity is tested in exact rational arithmetic.
                ratio = Fraction(1, d)
                for p in factors:
                    ratio *= Fraction(p - 1, p - 2) / (1 + Fraction(1, p * (p - 2)))
                require(ratio == Fraction(1, phi), f"corrected Euler factors at {(n, d)}")
            error = abs(observed - expected)
            if error > max_error:
                max_error, witness = error, d
        ps = primes[primes < n]
        actual = n - ps[n % ps != 0]
        rows[str(n)] = {
            "mass": total, "prime_mass": 0, "peak_abs_divisibility_error": max_error,
            "peak_modulus": witness, "peak_error_over_sqrt_N": max_error / math.sqrt(n),
            "fraction_divisible_by_3_goldbach": np.count_nonzero(actual % 3 == 0) / total,
            "fraction_divisible_by_3_raw": int(raw[3:n:3].sum()) / int(raw[:n].sum()),
            "fraction_divisible_by_3_corrected": math.fsum(weights[3::3]) / total,
        }
    return {"mode": "binary64 diagnostic; rational local Euler factors checked exactly",
            "checkpoints": rows}


def analytic_constant_checks():
    # Strict rational upper bounds on the limiting variances in the cited criterion.
    f = Fraction
    a_bounds = {2: f("0.05549"), 3: f("0.013598"), 4: f("0.003992")}
    cases = (("historical_unconditional_8", "7.8342", "0.7894009", f(4, 9), 4, 4),
             ("historical_GRH_7", "7.8342", "0.7163436", f(1, 2), 4, 3),
             ("updated_GRH_6", "6.7814", "0.7163436", f(1, 2), 3, 3))
    results = {}
    for name, c1, decay, theta, i, j in cases:
        coefficient = ((f(c1) - 2) * f("1.279") + (1 - theta) * f("0.694")) / 2
        vi = a_bounds[i] + coefficient * f(decay) ** (2 * i - 2)
        vj = a_bounds[j] + coefficient * f(decay) ** (2 * j - 2)
        squared = vi * vj
        require(squared < 1, f"two-power moment criterion: {name}")
        results[name] = {"squared_criterion_rational_upper": str(squared),
                         "criterion_upper_display": math.sqrt(float(squared))}
    c_upper = (15 - f(756, 47)) / 17 + f(21, 34)
    chen_margin = f(4, 3) - f(5, 24) - 2 * c_upper
    require(chen_margin == f(111, 6392), "Chen integral margin")
    return {"Chen_limiting_margin_strict_lower": str(chen_margin), "linnik": results}


def main():
    spf, prime, primes, omega, raw, columns = sieve_tables()
    mass = (np.cumsum(prime)[EVENS - 1] - np.count_nonzero(columns, axis=0)).astype(np.int32)
    ordered = ordered_goldbach(prime, primes)
    chen, sift = chen_and_prime_audit(spf, prime, primes, omega, raw, mass, ordered)
    progressions = progression_audit(prime, primes, raw, columns, mass)
    linnik = linnik_audit(ordered)
    corrected = corrected_model_checkpoints(prime, primes, raw, mass)
    require(ordered[2] == 0 and not np.any(primes < 2), "lower boundary N=2")
    result = {
        "lower_boundary": {"N": 2, "in_goldbach_domain": False, "A_N_count": 0,
                           "ordered_prime_pairs": int(ordered[2]), "raw_unit_weight": int(raw[1]),
                           "sole_modulus": 1, "raw_error_from_X_over_d": int(raw[1]) - 1,
                           "one_power_feasible": False},
        "scope": {"first_even": 4, "last_even": LIMIT, "even_N_count": len(EVENS),
                  "p_restriction_for_sieve": "p < N, p prime, p does not divide N",
                  "z": "N^(1/10), remove prime factors strictly below z",
                  "y": "N^(1/3), middle interval [z,y)",
                  "P2_window": "[N^(1/3),N^(2/3)], both endpoints inclusive, factors with multiplicity",
                  "weight": "2W = 2 - middle_factor_occurrences - switched_triple_indicator",
                  "counting": "one occurrence per (N,p); prime pairs ordered; integer counts; corrected-model weights are binary64"},
        "progressions": progressions, "sifted_primes": sift, "chen": chen, "linnik": linnik,
        "corrected_divisor_model": corrected, "analytic_constants": analytic_constant_checks(),
        "checks": {"passed": True, "trial_factor_checks_N": sorted(set(range(4, 101, 2)).union(CHECKPOINTS)),
                   "independent_unrestricted_integer_convolution": True,
                   "independent_switched_triple_enumeration_all_even_N": True,
                   "balanced_semiprime_identity_all_even_N": True,
                   "all_pointwise_weights_checked_on_A": True, "all_even_N_and_moduli_checked": True},
    }
    output = Path(__file__).resolve().with_name("results.json")
    payload = json.dumps(result, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    fp = NamedTemporaryFile(mode="w", dir=output.parent, encoding="utf-8", delete=False)
    temporary = Path(fp.name)
    try:
        with fp:
            fp.write(payload)
        temporary.chmod(0o644)
        temporary.replace(output)
    finally:
        temporary.unlink(missing_ok=True)
    print(f"PASS: {len(EVENS)} even targets, {progressions['N_d_a_triples_per_model']} residue classes per model.")


if __name__ == "__main__":
    main()
