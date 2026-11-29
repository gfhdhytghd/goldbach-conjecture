#!/usr/bin/env python3
"""Exact finite identities for the reflected rough substitute and a separate thinning experiment."""

import argparse
import json
import math
import random
from collections import Counter, defaultdict
from pathlib import Path

LIMIT = 4096
DMAX = 32
CERTIFICATE = Path(__file__).with_name("results.json")


def fundamental(d):
    def squarefree(k):
        return all(k % (i*i) for i in range(2, math.isqrt(abs(k))+1))
    return d not in (0, 1) and (
        (d % 4 == 1 and squarefree(d)) or
        (d % 4 == 0 and d//4 % 4 in (2, 3) and squarefree(d//4))
    )


def tables():
    """Factor lists retain multiplicity. Divisors enumerate the actual convolution."""
    factors = [()] * (LIMIT+1)
    divisors = [[] for _ in factors]
    for p in range(2, LIMIT+1):
        if not factors[p]:
            for m in range(p, LIMIT+1, p):
                k = m
                while k % p == 0:
                    factors[m] += (p,)
                    k //= p
    for i in range(1, LIMIT+1):
        for m in range(i, LIMIT+1, i):
            divisors[m].append(i)
    return factors, divisors


def symbol(d, p):
    if d % p == 0:
        return 0
    if p == 2:
        return 1 if d % 8 in (1, 7) else -1
    return 1 if pow(d, (p-1)//2, p) == 1 else -1


def cube_cutoff(n):
    """Smallest positive integer z with z^8 >= n^3, using only integers."""
    lo, hi = 1, n
    while lo < hi:
        mid = (lo+hi)//2
        if mid**8 < n**3:
            lo = mid+1
        else:
            hi = mid
    return lo


def cancellation(d, n, primes):
    r = abs(d)
    u = 4 if r % 8 == 0 else 2 if r % 4 == 0 else 1
    return (all(n % p == 0 for p in primes if p >= 5 and r % p == 0)
            and n % u == 0 and ((d < 0) + (r % 3 == 0 and n % 3 != 0) + n//u) % 2 == 1)


def character_weights(d, factors, divisors, primes):
    signs = {p: symbol(d, p) for p in primes}
    chi = [0] + [math.prod(signs[p] for p in fs) for fs in factors[1:]]
    lam = [sum(chi[k] for k in ds) for ds in divisors]
    coeffs, weights = [{}], [0.0]
    vanished = 0
    for n in range(1, LIMIT+1):
        # log(n) is a vector indexed by genuine prime bases. Zero is exact.
        lhs, rhs = Counter(), Counter()
        for k in divisors[n]:
            fs = factors[n//k]
            for p in fs:
                lhs[p] += chi[k]
            if fs and fs[0] == fs[-1]:
                rhs[fs[0]] += lam[k]
        assert lam[n] >= 0 and lhs == rhs and all(v >= 0 for v in lhs.values())
        nonzero = {p: v for p, v in lhs.items() if v}
        fs = factors[n]
        if len(fs) == 1:
            assert nonzero == {n: 1}
        if len(fs) == 2:
            p, q = fs
            if p == q:
                assert nonzero == {p: 2+chi[p]}
            else:
                expected = {p: 1+chi[q], q: 1+chi[p]}
                assert nonzero == {k: v for k, v in expected.items() if v}
                if chi[p] == chi[q] == -1:
                    assert not nonzero
                    vanished += 1
        coeffs.append(nonzero)
        weights.append(sum(v*math.log(p) for p, v in nonzero.items()))
    return chi, coeffs, weights, vanished


def thinning(groups, split, inert):
    """Retain each distinct split prime independently. Inert primes are always retained."""
    trials, seed = 192, 11412
    rng = random.Random(seed)
    rows = []
    base = sum(split.values()) + inert
    probabilities = (1, 0.75, 0.5, 0.25, 0.125, 0.0625, 0)
    accum = {prob: [0.0]*4 for prob in probabilities}
    # Cache the largest mark required by an entire pair. Repeated prime factors
    # receive the same mark in every target and every occurrence of this trial.
    atoms = [(kind, key, mass) for (kind,key), mass in groups.items()]
    for _ in range(trials):
        marks = {p: rng.random() for p in split}
        thresholds = [(kind, max(marks[p] for p in key), mass, len(key))
                      for kind, key, mass in atoms]
        for prob in probabilities:
            row = accum[prob]
            row[0] += sum(freq for p, freq in split.items() if marks[p] < prob) / base
            for kind, threshold, mass, distinct in thresholds:
                if threshold < prob:
                    row[1 if kind == 'prime' else 2] += mass
                    if kind == 'composite' and distinct == 1:
                        row[3] += mass
    for prob in probabilities:
        row = accum[prob]
        rows.append(dict(retention=prob, measured_split_fraction_of_baseline=round(row[0]/trials, 8),
                         true_weight=round(row[1]/trials, 6),
                         composite_weight=round(row[2]/trials, 6),
                         shared_single_split_composite_weight=round(row[3]/trials, 6),
                         expected_true_weight=round(sum(m*prob**len(k) for (t,k), m in groups.items()
                                                        if t == 'prime'), 6),
                         expected_composite_weight=round(sum(m*prob**len(k) for (t,k), m in groups.items()
                                                             if t == 'composite'), 6)))
    polynomial = defaultdict(float)
    for (kind,key), mass in groups.items():
        polynomial[f"{kind}_degree_{len(key)}"] += mass
    return dict(discriminant=-7, target_range=[LIMIT//2, LIMIT], trials=trials, seed=seed,
                unit="pooled ordered log weight per trial; squares removed",
                density_denominator="all eligible prime exposures (one per prime per target) before thinning",
                baseline_split_fraction=round(sum(split.values()) / base, 8),
                expected_polynomial_coefficients={k: round(v,6) for k,v in sorted(polynomial.items())},
                rows=rows)


def certify():
    factors, divisors = tables()
    primes = [n for n in range(2, LIMIT+1) if factors[n] == (n,)]
    cuts = [0, 1] + [cube_cutoff(n) for n in range(2,LIMIT+1)]
    summary, per_d, examples = Counter(), [], {}
    arithmetic_densities = []
    groups, exposures, inert = defaultdict(float), Counter(), 0
    for d in range(-DMAX, DMAX+1):
        if not fundamental(d):
            continue
        r = abs(d)
        chi, coeffs, weights, vanished = character_weights(d, factors, divisors, primes)
        direct = {}
        for t in range(r):
            admissible = [chi[a or r]*chi[(t-a) % r or r] for a in range(r)
                          if math.gcd(a*(t-a),r) == 1]
            direct[t] = bool(admissible) and max(admissible) == -1
        stats = Counter(inert_inert_integers=vanished)
        density_targets = split_exposures = prime_exposures = 0
        prime_weight = composite_weight = 0.0
        for n in range(4, LIMIT+1, 2):
            bad = cancellation(d, n, factors[r])
            assert bad == direct[n % r]
            if not bad:
                continue
            stats['targets'] += 1
            z = max(r+1, cuts[n])
            assert z**3 > n
            measure_density = n >= LIMIT//2
            experiment = d == -7 and measure_density
            if measure_density:
                density_targets += 1
                for p in primes:
                    if p > n-z:
                        break
                    if p < z:
                        continue
                    prime_exposures += 1
                    if chi[p] == 1:
                        split_exposures += 1
                        if experiment:
                            exposures[p] += 1
                    elif experiment:
                        inert += 1
            # Reflection preserves all tests. Counting both orientations below
            # also covers the diagonal, whose unit signs cannot be opposite.
            for a in range(z, n//2+1):
                b = n-a
                fa, fb = factors[a], factors[b]
                if min(fa[0], fb[0]) < z:
                    continue
                assert chi[a]*chi[b] == -1 and a != b and max(len(fa),len(fb)) <= 2
                stats['ordered_rough_pairs'] += 2
                if not coeffs[a] or not coeffs[b]:
                    stats['zero_weight'] += 2
                    continue
                if ((len(fa) == 2 and fa[0] == fa[1]) or (len(fb) == 2 and fb[0] == fb[1])):
                    stats['stripped_square'] += 2
                    continue
                split_factors = [p for p in fa+fb if chi[p] == 1]
                count = len(split_factors)
                c = (len(fa) != 1) + (len(fb) != 1)
                assert count == 1+c and ((count == 1) == (len(fa) == len(fb) == 1))
                stats[f'split_{count}'] += 2
                key = tuple(sorted(set(split_factors)))
                if len(key) < count:
                    stats['repeated_split_across_endpoints'] += 2
                    assert n % math.gcd(a,b) == 0 and math.gcd(a,b) >= z
                    if count == 2 and len(key) == 1:
                        examples.setdefault('two_occurrences_one_prime',
                                            dict(D=d,N=n,z=z,a=a,b=b,factors=[fa,fb],split=key))
                if measure_density:
                    mass = 2*weights[a]*weights[b]
                    if c == 0:
                        prime_weight += mass
                    else:
                        composite_weight += mass
                    if experiment:
                        groups[('prime' if c == 0 else 'composite',key)] += mass
        assert stats['ordered_rough_pairs'] == sum(stats[k] for k in
                ('zero_weight','stripped_square','split_1','split_2','split_3'))
        per_d.append(dict(D=d,**stats))
        summary.update(stats)
        if density_targets:
            assert 0 < split_exposures < prime_exposures
            arithmetic_densities.append(dict(
                D=d, targets=density_targets, split_exposures=split_exposures,
                prime_exposures=prime_exposures, split_fraction=round(split_exposures/prime_exposures, 8),
                true_weight_per_target=round(prime_weight/density_targets, 6),
                composite_weight_per_target=round(composite_weight/density_targets, 6)))
    for d in (-7,21,28):
        s = next(s for s in per_d if s['D'] == d)
        assert all(s.get(k,0) for k in ('targets','split_1','split_2','split_3','stripped_square'))
    assert 'two_occurrences_one_prime' in examples
    return dict(domain=dict(max_abs_fundamental_D=DMAX, exclude=[0,1], even_target_range=[4,LIMIT],
                            cutoff="max(|D|+1, ceil(N^(3/8)))",
                            weight_check="exact coefficients of prime logarithms"),
                discriminants=len(per_d), totals=dict(summary), by_discriminant=per_d,
                examples=examples, arithmetic_density=dict(
                    target_range=[LIMIT//2, LIMIT],
                    domain="cancellation targets; original Kronecker characters with no thinning",
                    density="one exposure per eligible prime per target; z <= p <= N-z",
                    weight="mean ordered log weight per target; squares removed",
                    by_discriminant=arithmetic_densities),
                independent_thinning=thinning(groups,exposures,inert))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument('--write', action='store_true')
    modes.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Use Python without -O to enable the arithmetic checks.')
    data = certify()
    encoded = json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + '\n'
    if args.write:
        CERTIFICATE.write_text(encoded, encoding='utf-8')
    elif CERTIFICATE.read_text(encoding='utf-8') != encoded:
        raise SystemExit('Certificate differs from recomputation.')
    print(f"{data['discriminants']} discriminants, {data['totals']['targets']} cancellation targets, "
          f"{data['totals']['ordered_rough_pairs']} ordered rough pairs.")


if __name__ == '__main__':
    main()
