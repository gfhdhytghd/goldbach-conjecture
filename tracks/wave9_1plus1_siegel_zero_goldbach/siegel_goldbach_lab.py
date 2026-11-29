"""Exact finite checks for the pointwise binary Goldbach correction."""

import argparse
import hashlib
import json
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path


MAX_D = 200
MAX_N = 2000
CERTIFICATE = Path(__file__).with_name("results.json")


@cache
def factors(n):
    """Prime powers of a positive integer, in ascending prime order."""
    assert n >= 1
    result = []
    p = 2
    while p * p <= n:
        exponent = 0
        while n % p == 0:
            exponent += 1
            n //= p
        if exponent:
            result.append((p, exponent))
        p += 1
    if n > 1:
        result.append((n, 1))
    return tuple(result)


def squarefree(n):
    return n != 0 and all(e == 1 for _, e in factors(abs(n)))


def fundamental(d):
    return (d % 4 == 1 and squarefree(d)) or (
        d % 4 == 0 and d // 4 % 4 in (2, 3) and squarefree(d // 4)
    )


def kronecker(a, n):
    """Binary Jacobi iteration after extracting the sign and the 2-part."""
    if n == 0:
        return int(abs(a) == 1)
    sign = -1 if n < 0 and a < 0 else 1
    n = abs(n)
    while n % 2 == 0:
        if a % 2 == 0:
            return 0
        if a % 8 in (3, 5):
            sign = -sign
        n //= 2
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def local_character(d, a):
    """Independent evaluation from the prime discriminants and Euler's criterion."""
    remaining = d
    value = 1
    for p, _ in factors(abs(d)):
        if p == 2:
            continue
        remaining //= p if p % 4 == 1 else -p
        legendre = pow(a % p, (p - 1) // 2, p)
        value *= -1 if legendre == p - 1 else legendre
    assert remaining in (1, -4, 8, -8)
    if remaining != 1:
        if a % 2 == 0:
            return 0
        if remaining < 0 and a % 4 == 3:
            value = -value
        if abs(remaining) == 8 and a % 8 in (3, 5):
            value = -value
    return value


def divmod_monic(polynomial, divisor):
    """Coefficient lists in increasing order, with zero represented by []."""
    assert divisor[-1] == 1
    remainder = list(polynomial)
    quotient = [0] * max(0, len(remainder) - len(divisor) + 1)
    while remainder:
        if remainder[-1] == 0:
            remainder.pop()
            continue
        offset = len(remainder) - len(divisor)
        if offset < 0:
            break
        top = remainder[-1]
        quotient[offset] = top
        for i, c in enumerate(divisor):
            remainder[offset + i] -= top * c
    return quotient, remainder


@cache
def cyclotomic(n):
    polynomial = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            polynomial, remainder = divmod_monic(polynomial, cyclotomic(d))
            assert not remainder
    return polynomial


def gauss_square(chi):
    """Square sum chi(a) X^a in Z[X]/(X^q-1), then reduce modulo Phi_q."""
    q = len(chi)
    square = [0] * q
    for a, left in enumerate(chi):
        for b, right in enumerate(chi):
            square[(a + b) % q] += left * right
    _, remainder = divmod_monic(square, cyclotomic(q))
    assert len(remainder) == 1
    return remainder[0]


def mobius(n):
    return (-1) ** len(factors(n)) if squarefree(n) else 0


def ramanujan_from_divisors(q, n):
    g = gcd(q, n)
    return sum(d * mobius(q // d) for d in range(1, g + 1) if g % d == 0)


def ramanujan_at_root(q, n, units):
    polynomial = [0] * q
    for a in units:
        polynomial[(a * n) % q] += 1
    _, remainder = divmod_monic(polynomial, cyclotomic(q))
    assert len(remainder) <= 1
    return remainder[0] if remainder else 0


def local_data(d, n):
    sign = 1 if d > 0 else -1
    odd = [p for p, _ in factors(abs(d)) if p != 2]
    two = abs(d) // prod(odd)
    half = {1: 1, 4: 2, 8: 4}[two]
    b2 = 0 if n % half else (-1) ** ((n // half) % 2)
    b3 = -1 if 3 in odd and n % 3 else 1
    missing = [p for p in odd if p >= 5 and n % p]
    small = sign * b2 * b3
    ratio = Fraction(small * (-1) ** len(missing), prod(p - 2 for p in missing))
    cancellation = not missing and small == -1
    if b2 == 0:
        case = "zero_correction"
    elif missing:
        case = "attenuated"
    elif cancellation:
        case = "cancellation"
    else:
        case = "doubling"
    proposed = sign < 0 and not missing and b2 != 0
    return ratio, case, cancellation, proposed


def audit_discriminant(d, digest, totals, failures):
    q = abs(d)
    chi = [kronecker(d, a) for a in range(q)]
    sign = kronecker(d, -1)
    assert sign == (1 if d > 0 else -1)
    assert all(kronecker(d, a) == local_character(d, a) == chi[a % q]
               for a in range(-q, 2 * q + 1))
    square = gauss_square(chi)
    assert square == sign * q
    units = [a for a in range(q) if gcd(a, q) == 1]
    rows = {}
    cases = Counter()
    wrong = Counter()
    for n in range(4, MAX_N + 1, 2):
        residue = n % q
        if residue not in rows:
            plus = ramanujan_at_root(q, residue, units)
            minus = ramanujan_at_root(q, -residue, units)
            admissible = [a for a in units if gcd(n - a, q) == 1]
            twist = sum(chi[a] * chi[(n - a) % q] for a in admissible)
            assert admissible
            local_count = prod(p ** (e - 1) * (p - (2 if n % p else 1))
                               for p, e in factors(q))
            assert len(admissible) == local_count
            rows[residue] = plus, minus, twist, len(admissible)
        plus, minus, twist, count = rows[residue]
        assert plus == minus == ramanujan_from_divisors(q, n)
        assert square * minus == sign * q * plus == q * twist
        ratio, case, cancellation, proposed = local_data(d, n)
        assert ratio == Fraction(twist, count)
        assert -1 <= ratio <= 1
        assert (ratio >= Fraction(-1, 3)) == (not cancellation)
        assert (ratio == -1) == (case == "cancellation")
        assert (ratio == 1) == (case == "doubling")
        assert (ratio == 0) == (q % 8 == 0 and n % 4 == 2)
        if case == "attenuated":
            assert 0 < abs(ratio) <= Fraction(1, 3)
        if n % q == 0:
            assert ratio == sign
        if proposed != cancellation:
            which = "false_cancellation" if proposed else "missed_cancellation"
            wrong[which] += 1
            if 24 % q:
                failures[which] += 1
        cases[case] += 1
        digest.update(f"{d},{n},{square},{plus},{twist},{count},{ratio},{case}\n".encode())
    totals.update(cases)
    return {
        "D": d, "gauss_square": square, "target_residues": len(rows),
        "cases": dict(cases), "errors_in_proposed_locus": dict(wrong),
    }


def prime_table(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((limit - p * p) // p + 1)
    return sieve


def prime_simulation(d, sieve):
    """All ordered two-prime pairs with q|N, including a prime midpoint once."""
    q = abs(d)
    sign = 1 if d > 0 else -1
    chi = [kronecker(d, a) for a in range(q)]
    units = [a for a in range(q) if gcd(a, q) == 1]
    residue_mean = Fraction(sum((1 - chi[a]) * (1 - chi[-a % q]) for a in units),
                            len(units))
    assert q > 1 and residue_mean == 1 + sign
    pairs = mass = unit_pairs = unit_mass = targets = 0
    for n in range(4, MAX_N + 1, 2):
        if n % q:
            continue
        targets += 1
        for p in range(2, n - 1):
            other = n - p
            if not (sieve[p] and sieve[other]):
                continue
            left, right = chi[p % q], chi[other % q]
            weight = (1 - left) * (1 - right)
            assert right == sign * left
            pairs += 1
            mass += weight
            if left:
                assert weight == (0 if sign < 0 or left == 1 else 4)
                unit_pairs += 1
                unit_mass += weight
            else:
                assert p == other and q % p == 0 and weight == 1
    return {
        "D": d, "targets": targets, "ordered_prime_pairs": pairs, "weight": mass,
        "unit_prime_pairs": unit_pairs, "unit_weight": unit_mass,
        "observed_unit_ratio": str(Fraction(unit_mass, unit_pairs)),
        "raw_ratio": str(Fraction(mass, pairs)), "uniform_unit_residue_mean": str(residue_mean),
    }


def build_certificate():
    totals, failures = Counter(), Counter()
    discriminants = [d for d in range(-MAX_D, MAX_D + 1) if fundamental(d)]
    digest = hashlib.sha256()
    details = [audit_discriminant(d, digest, totals, failures) for d in discriminants]
    samples = []
    for d, n in [(28, 14), (-20, 10), (21, 14), (-15, 10), (40, 20),
                 (40, 10), (5, 4), (5, 10), (-7, 14)]:
        ratio, case, cancellation, proposed = local_data(d, n)
        samples.append({"D": d, "N": n, "signed_ratio": str(ratio), "case": case,
                        "cancellation": cancellation, "proposed_cancellation": proposed})
    assert all(failures[key] > 0 for key in ("false_cancellation", "missed_cancellation"))
    sieve = prime_table(MAX_N)
    assert all(bool(sieve[n]) == (n >= 2 and all(n % p for p in range(2, isqrt(n) + 1)))
               for n in range(MAX_N + 1))
    return {
        "domain": {"min_even_N": 4, "max_even_N": MAX_N, "max_abs_D": MAX_D,
                   "includes_trivial_D_1_for_arithmetic_only": True},
        "discriminants": len(discriminants), "even_targets_each": len(range(4, MAX_N + 1, 2)),
        "rows": sum(totals.values()), "case_counts": dict(totals),
        "proposed_locus_errors_for_conductors_not_dividing_24": dict(failures),
        "ordered_exact_rows_sha256": digest.hexdigest(), "examples": samples,
        "weighted_prime_pair_samples": [prime_simulation(d, sieve) for d in (5, -7, 28, -20, 21, -15)],
        "by_discriminant": details,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--verify", action="store_true", help="recompute and compare with results.json")
    action.add_argument("--write", action="store_true", help="regenerate results.json")
    options = parser.parse_args()
    if not __debug__:
        parser.error("run without -O so that the exact checks execute")
    result = build_certificate()
    if options.write:
        CERTIFICATE.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    elif result != json.loads(CERTIFICATE.read_text()):
        raise SystemExit("certificate differs from the independently recomputed result")
    print(f"{result['rows']} rows, {result['discriminants']} discriminants, "
          f"SHA-256 {result['ordered_exact_rows_sha256']}")


if __name__ == "__main__":
    main()
