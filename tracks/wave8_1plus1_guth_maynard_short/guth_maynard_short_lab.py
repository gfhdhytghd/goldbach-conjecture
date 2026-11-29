#!/usr/bin/env python3
"""Exact density-envelope arithmetic and a census of unordered pairs of primes."""

import argparse
import json
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

LAST_START = 200_000
CENTER = F(17, 30)
WINDOW_EXPONENTS = (F(68, 495), F(17, 90), F(7, 36), F(8, 33), F(11, 20), CENTER, F(7, 12))
SAMPLE_STARTS = (4, 100, 1_000, 10_000, 50_000, 100_000, 150_000, LAST_START)
RESULTS = Path(__file__).with_name("results.json")


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def rational_certificate():
    # For a branch u/(b+c*s), compare u to the proposed maximum times its denominator.
    # This difference is affine. Endpoint signs prove the comparison on the entire branch.
    def branch(lo, hi, u, b, c, maximum):
        ds = [b + c * s for s in (lo, hi)]
        gaps = [maximum * d - u for d in ds]
        require(min(ds) > 0 and min(gaps) >= 0, "invalid interval bound")
        require(max(gaps) > 0, "constant branch at the maximum")
        return {
            "sigma": [str(lo), str(hi)], "numerator": u, "denominator_coefficients": [b, c],
            "cap_times_denominator_minus_numerator_at_endpoints": [str(g) for g in gaps],
            "equality_endpoints": [str(s) for s, g in zip((lo, hi), gaps) if g == 0],
        }

    old, new = F(12, 5), F(30, 13)
    oj, nj, top, plateau = F(3, 4), F(7, 10), F(4, 5), F(5, 6)
    rows = {}
    for name, cap, junction, ranges in (
        ("Ingham_Huxley", old, oj, [
            (F(1, 2), oj, 3, 2, -1), (oj, plateau, 3, -1, 3), (plateau, F(1), 2, 1, 0)]),
        ("Ingham_Guth_Maynard_Huxley", new, nj, [
            (F(1, 2), nj, 3, 2, -1), (nj, top, 15, 3, 5),
            (top, plateau, 3, -1, 3), (plateau, F(1), 2, 1, 0)]),
    ):
        pieces = [branch(*bounds, cap) for bounds in ranges]
        zeros = {s for piece in pieces for s in piece["equality_endpoints"]}
        require(zeros == {str(junction)}, name)
        for left, right in zip(ranges, ranges[1:]):
            s = left[1]
            require(s == right[0] and left[2] / (left[3] + left[4]*s) ==
                    right[2] / (right[3] + right[4]*s), "branches do not join")
        rows[name] = {"cap": str(cap), "unique_argmax": str(junction), "branches": pieces}

    c_old, c_new = 1 - 1/old, 1 - 1/new
    require(c_old == F(7, 12) and c_new == CENTER, "PNT threshold")
    require((c_old/3, c_new/3, c_new*F(8, 33)) == (F(7, 36), F(17, 90), F(68, 495)),
            "two different length scales")
    require(F(11, 20) < CENTER < F(29, 50) < c_old < F(3, 5), "centered thresholds")
    require(F(68, 495) < F(17, 90) < F(7, 36) < F(8, 33), "window ordering")
    # After clearing positive denominators, the change to the classical mean-value
    # estimate requires this quadratic to be nonnegative on the middle interval.
    # Evaluate at three distinct rationals to certify the quadratic identity.
    mid, remainder = F(3, 4), F(3, 8)
    for s in (nj, mid, top):
        gap = 15*(1-s)*(13-10*s) - (18-20*s)*(3+5*s)
        require(gap == 250*(s-mid)**2 + remainder, "detector length transition")
    rows["class_I_switch_cleared_quadratic"] = {
        "coefficients_ascending": [141, -375, 250],
        "completed_square": {"multiplier": 250, "center": str(mid), "minimum": str(remainder)},
        "applies_on": [str(nj), str(top)],
    }
    rows["exponents"] = {
        "old_all_interval_PNT": str(c_old), "new_all_interval_PNT": str(c_new),
        "old_PP_restricted": str(c_old/3), "updated_PP_restricted": str(c_new/3),
        "updated_restricted_with_MRT_local_minor": str(c_new*F(8, 33)),
        "unrestricted_full_asymptotic_MRT_1_3_iv": "8/33",
        "unrestricted_full_asymptotic_inferred_from_density_substitution": None,
        "centered_raw_minor_at_17_over_30_established_here": False,
    }
    return rows


def floor_powers(limit, exponent):
    """Integers floor(n**(a/b)); only two positive integer powers are compared."""
    a, b = exponent.numerator, exponent.denominator
    root = 0
    next_power = 1
    floors = []
    for n in range(limit + 1):
        target = n**a
        while next_power <= target:
            root += 1
            next_power = (root+1)**b
        floors.append(root)
    return floors


def sieve(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            start = p*p
            flags[start::p] = bytes(1 + (limit-start)//p)
    return flags


def pair_counts(limit):
    flags = sieve(limit)
    primes = [p for p, flag in enumerate(flags) if flag]
    # Base 256**width exceeds every possible coefficient, so the square has no carries.
    width = max(1, ((limit+1).bit_length()+7)//8)
    packed = bytearray(width*(limit+1))
    packed[::width] = flags
    product = int.from_bytes(packed, "little")**2
    digits = product.to_bytes((product.bit_length()+7)//8, "little")
    all_pairs = [0]*(limit//2+1)
    near_pairs = [0]*(limit//2+1)
    for n in range(4, limit+1, 2):
        ordered = int.from_bytes(digits[width*n:width*(n+1)], "little")
        diagonal = flags[n//2]
        require((ordered + diagonal) % 2 == 0, f"diagonal parity at {n}")
        all_pairs[n//2] = (ordered + diagonal)//2

    radius = floor_powers(limit, CENTER)
    # Enumerate p <= q once. For an even sum the two midpoint distances both equal (q-p)/2.
    for i, p in enumerate(primes):
        if 2*p > limit:
            break
        last = bisect_right(primes, min(limit-p, p+2*radius[-1]), lo=i)
        for q in primes[i:last]:
            n = p+q
            if n % 2 == 0 and q-p <= 2*radius[n]:
                near_pairs[n//2] += 1
    require(all(0 <= c <= t for c, t in zip(near_pairs, all_pairs)), "centered subset")
    # Independent reflected-summand search, trial division for the low endpoint and sieve audit.
    missing = tuple(2*i for i in range(2, limit//2+1) if near_pairs[i] == 0)
    audit = tuple(range(4, 402, 2)) + tuple(range(500, limit+1, 1994)) + (limit//2*2,) + missing
    for n in audit:
        ps = primes[:bisect_right(primes, n//2)]
        direct = sum(flags[n-p] for p in ps)
        central = sum(flags[n-p] for p in ps[bisect_left(ps, n//2-radius[n]):])
        require((direct, central) == (all_pairs[n//2], near_pairs[n//2]), f"brute comparison at {n}")
        require(radius[n]**30 <= n**17 < (radius[n]+1)**30, f"radius at {n}")
    for n in range(2, min(2000, limit)+1):
        require(bool(flags[n]) == all(n % d for d in range(2, isqrt(n)+1)), f"sieve at {n}")
    return all_pairs, near_pairs, missing, len(set(audit))


def prefix(values):
    out = [0]
    for v in values:
        out.append(out[-1]+v)
    return out


def census():
    heights = {θ: floor_powers(LAST_START, θ) for θ in WINDOW_EXPONENTS}
    limit = LAST_START + max(h[-1] for h in heights.values())
    unrestricted, centered, missing, checked = pair_counts(limit)
    counts = [unrestricted, centered]
    sums = [prefix(a) for a in counts]
    zeros = [prefix([int(v == 0) for v in a]) for a in counts]

    def summary(lo, hi):
        first, stop = (lo+1)//2, hi//2+1
        result = {"interval_closed": [lo, hi], "even_targets": stop-first}
        for tag, a, s, z in zip(("unrestricted", "centered"), counts, sums, zeros):
            result[tag] = {"representations": s[stop]-s[first], "exceptions": z[stop]-z[first],
                           "least_representations_per_target": min(a[first:stop])}
        return result

    windows = []
    for θ, lengths in heights.items():
        worst = [0, 0]
        # Every integer left endpoint is included. The seven families overlap.
        for x in range(4, LAST_START+1):
            first, stop = (x+1)//2, (x+lengths[x])//2+1
            for j, z in enumerate(zeros):
                worst[j] = max(worst[j], z[stop]-z[first])
        windows.append({"theta": str(θ), "number_of_window_starts": LAST_START-3,
                        "maximum_exceptions_unrestricted": worst[0],
                        "maximum_exceptions_centered": worst[1],
                        "samples": [summary(x, x+lengths[x]) for x in SAMPLE_STARTS]})
    return {"interval_convention": "[X, X + floor(X^theta)]",
            "representation_convention": "unordered pairs p<=q; two prime summands; equality allowed",
            "centered_radius_per_even_target_n": "floor(n^(17/30))",
            "largest_left_endpoint": LAST_START, "largest_upper_endpoint": limit,
            "distinct_even_targets_up_to_last_start": summary(4, LAST_START),
            "centered_exceptions_through_largest_upper_endpoint": list(missing),
            "all_distinct_even_targets_including_last_window": summary(4, limit),
            "independent_exact_pair_counts_audited": checked, "windows": windows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify", action="store_true", help="recompute and compare the checked-in JSON")
    mode.add_argument("--write", action="store_true", help="regenerate the checked-in JSON")
    args = parser.parse_args()
    result = {"density": rational_certificate(), "census": census()}
    canonical = (json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode()
    require(len(canonical) < 300_000, "results file exceeds its size limit")
    if args.write:
        RESULTS.write_bytes(canonical)
    else:
        require(RESULTS.read_bytes() == canonical, "results.json differs from exact recomputation")
    main_census = result["census"]["distinct_even_targets_up_to_last_start"]
    print(f"{'verified' if args.verify else 'wrote'} {len(canonical)} bytes; "
          f"{main_census['even_targets']} distinct even targets through {LAST_START}; "
          f"exceptions unrestricted={main_census['unrestricted']['exceptions']}, "
          f"centered={main_census['centered']['exceptions']}")


if __name__ == "__main__":
    main()
