"""Exact certificates for AN8. Run without an option to rebuild results.json."""

import argparse
import itertools
import json
from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path

RESULT = Path(__file__).with_name("results.json")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cubature():
    mesh, quantum = 120, 10_000_000
    rows, exact = [], F(0)
    for j in range(24, 41):
        units = count = 0
        for i in range(j, min(60, mesh - 2 * j) + 1):
            extra = max(0, mesh - i - 3 * j)
            lower_residual = mesh - i - j - 2
            cell = F(mesh * (j + extra), i * j**2 * lower_residual)
            bound = (quantum * cell).__floor__() + 1
            require(0 < cell <= F(bound, quantum), "cell did not round up")
            units += bound
            exact += cell
            count += 1
        rows.append(dict(j=j, cells=count, units=units))
    total = sum(row["units"] for row in rows)
    count = sum(row["cells"] for row in rows)
    require((count, total) == (383, 9_180_223), "outer Buchstab debit")
    return dict(mesh=mesh, denominator=quantum, rows=rows, cells=count,
                exact_envelope=exact, upper=F(total, quantum),
                retained_lower=1-F(total, quantum))


def box(bounds, denominator):
    return [(F(left, denominator), F(right, denominator)) for left, right in bounds]


def product_leaf(bounds):
    residual = (1 - sum(right for _, right in bounds),
                1 - sum(left for left, _ in bounds))
    require(0 < residual[0], "empty residual factor")
    volume = prod(right-left for left, right in bounds)
    lower_mass = volume / (prod(right for _, right in bounds) * residual[1])
    return dict(free=bounds, residual=residual, volume=volume, lower_mass=lower_mass)


def leaves():
    short = product_leaf(box([(478, 479), (201, 202)], 1000))
    for a, q in itertools.product(*short["free"]):
        c = 1 - a - q
        require(F(1, 5) < q < c < a < F(1, 2), "short sieve path")
        require(min(2*a, 3*c, 5*q) > F(21, 22), "short Holder powers")
    require(short["lower_mass"] > F(1, 32000), "short credit")

    deep = product_leaf(box([(509, 511), (459, 461), (385, 387),
                             (321, 323), (59, 61)], 2000))
    for a, b, c, d, r in itertools.product(*deep["free"]):
        e = 1 - a - b - c - d - r
        require(F(1, 40) < r < e < d < c < F(1, 5) < b < a, "deep path")
        require(min(a+b, c+d+e) > F(481, 1000) and r < F(1, 22), "deep groups")
    balanced = product_leaf(box([(33362, 33366), (33285, 33290)], 100000))
    for a, q in itertools.product(*balanced["free"]):
        c = 1 - a - q
        require(q < c < a and max(abs(l-F(1, 3)) for l in (a, c, q)) < F(1, 1000),
                "balanced family location")
    return dict(short_outer=short, common_inner=deep, balanced=balanced)


def gm_cost(t, a, v):
    return max(2*a - 2*v, 18*a/5 - 4*v, t + 12*a/5 - 4*v)


def value_cells():
    out = {}
    settings = [
        ("short", [(7495, 7505), (5620, 5630), (1745, 1755)], F(21, 22), 2, F(199, 100)),
        ("long", [(3998, 4002), (2998, 3002), (4498, 4502)], F(481, 1000), 1, F(199, 200)),
    ]
    for side, bounds, t, power, cap in settings:
        corners = itertools.product(*box(bounds, 10000))
        cost = max(gm_cost(t, a, v) + power*(v+w) for a, v, w in corners)
        require(cost < cap < power, "insufficient large-value saving")
        out[side] = dict(height=t, raw_box=box(bounds, 10000), maximum=cost, cap=cap)

    for side, t, jmax, target in [
            ("short", F(41, 43), 2, F(1, 2)), ("long", F(12, 25), 1, F(1, 4))]:
        checks = []
        for j in range(1, jmax+1):
            l = j*(F(1, 3)+F(1, 1000))
            time_terms = [t-l+F(j, 6), t-2*l+F(j, 2), t-8*l/5+F(j, 3)]
            require(min(time_terms) > target, "a balanced time term saved a power")
            checks.append(dict(degree=j, time_terms_lower=time_terms))
        require(F(jmax+1, 6) >= target, "high-degree diagonal")
        out[side]["balanced_budget"] = dict(low_degrees=checks, target=target,
                                             first_diagonal_degree=jmax+1)
    return out


def exponents():
    out = []
    for b, s, status in [
        (F(21, 40), F(1, 20), "published prime inputs"),
        (F(13, 25), F(1, 20), "requires improved long input"),
        (F(21, 40), F(2, 43), "requires improved short input"),
        (F(13, 25), F(2, 43), "requires both improved inputs"),
        (F(13, 25), F(9, 194), "requires both improved inputs"),
        (F(519, 1000), F(1, 22), "requires both improved inputs"),
    ]:
        out.append(dict(b=b, s=s, product=b*s, status=status))
    require(out[0]["product"] == F(21, 800) > F(1, 40), "baseline")
    require(out[3]["product"] == F(26, 1075), "strict target comparison")
    require(out[-1]["product"] < F(3, 125) < F(26, 1075), "interior target")
    return out


def bands():
    data = []
    for s in [F(1, 22), F(9, 194), F(2, 43)]:
        cut = (1 + 18*s)/19
        for k in [10, 11, 12, 100, 1000]:
            for h in [F(1, k+1), min(cut, F(1, k))]:
                require(max((1-h)/(2*k), 1-2*k*h,
                            1-(2*k-1)*(1-h)/(2*(k-1))) <= s,
                        "Jia four-case comparison")
        data.append(dict(s=s, cutoff=cut, type_I=(1+s)/2, watt_amplifier=(1-s)/8))
    b = F(13, 25)
    long = dict(
        lemma16_excess=F(1, 3)-(2*b-1)-(3*b-1)/2,
        lemma17_excess=(2-2*b)/3-(2*b-1)-(3*b-1)/2,
        repaired_strict_upper=(7*b-3)/2)
    require(long == dict(lemma16_excess=F(1, 75), lemma17_excess=0,
                         repaired_strict_upper=F(8, 25)), "BHP inequalities at 13/25")
    return dict(short=data, long_at_13_over_25=long)


def published_slack():
    # An affine expression is encoded by its constant and its coefficient of d.
    long = (F(21, 40), F(-1))
    product = tuple(coefficient / 20 for coefficient in long)
    witness = (product[0], product[1] / 2)
    cap = F(1, 1000)
    require(product == (F(21, 800), F(-1, 20)), "qualitative product")
    require(product[1] < witness[1] < 0 and F(1, 40) < product[0]+cap*product[1],
            "strict improvement with unspecified long slack")
    return dict(source="Pintz (2009), section 14, page 389, condition (a)",
                numerical_d=None, choose_d_positive_below=cap, long_affine=long,
                product_affine=product, interior_theta_affine=witness,
                explicit_admissible_theta=F(21, 800))


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def rough(n, z):
    return int(all(n % p for p in range(2, z) if prime(p)))


def buchstab_tests():
    count = 0
    for n in range(2, 600):
        top = isqrt(n)+1
        require(rough(n, top) == int(prime(n)), "square boundary")
        for z in range(2, top+1):
            ps = [p for p in range(z, top) if prime(p) and n % p == 0]
            debit = sum(rough(n//p, z) for p in ps)
            pairs = sum(rough(n//(p*q), q) for p in ps for q in range(z, p)
                        if prime(q) and n//p % q == 0)
            require(int(prime(n))+debit == rough(n, z)+pairs, "pointwise branch count")
            count += 1
    return count


def signed_tile_test():
    X, H, Y = 4096, 32, 192
    long_z, short_z = 6, 3
    long_end, short_end = isqrt(X)+1, isqrt(2*Y)+1
    # No integer in the second exponent band of the outer triple credit.
    require(2**1000 < Y**201 < Y**202 < 3**1000, "finite outer band")

    def weight(n, z, end):
        return rough(n, z) - sum(rough(n//p, z) for p in range(z, end)
                                 if prime(p) and n%p == 0)

    candidates = range(X-3*Y//2+1, X-5*Y//4+1)
    targets = range(X+1, X+H+1)
    long_sum = sum(weight(q, long_z, long_end) for q in candidates)
    rows = {q: sum(weight(n-q, short_z, short_end) for n in targets if Y < n-q <= 2*Y)
            for q in candidates if prime(q)}
    row_floor = 1
    exceptions = {X-q for q, total in rows.items() if total < row_floor}
    shift_floor = long_sum - sum(X-q in exceptions for q in candidates)
    permitted = [q for q in rows if X-q not in exceptions]
    hits = sum(prime(n-q) and Y < n-q <= 2*Y and n%2 == 0
               for n in targets for q in permitted)
    full_mass = sum(prime(p) and prime(n-p) and n%2 == 0 for n in targets
                    for p in range(Y+1, 2*Y+1))
    require(any(v < 0 for v in rows.values()) and exceptions, "signed exception example")
    require(0 < shift_floor <= len(permitted) and shift_floor*row_floor <= hits <= full_mass,
            "signed first moment")
    return dict(X=X, H=H, Y=Y, long_cutoffs=[long_z, long_end],
                short_cutoffs=[short_z, short_end], long_sum=long_sum,
                short_sums=[[q, total] for q, total in rows.items()],
                exceptions=sorted(exceptions), shift_floor=shift_floor, row_floor=row_floor,
                retained_hits=hits, full_mass=full_mass)


def sliding_min(points, left, right, width):
    return min(sum(start < p <= start+width for p in points)
               for start in range(left, right-width+1))


def shift_test():
    U, Y, T, H = 16384, 256, 32, 4
    small = [p for p in range(Y+1, 2*Y+1) if prime(p)]
    lo, hi = U-2*Y, U+H-Y
    large = [q for q in range(lo, hi+1) if prime(q)]
    red = [p for p in small if p%T >= H and p//T%2 == 0]
    blue = [q for q in large if (U-q)//T%2 == 1]
    original = [sum(n-p in large for p in small) for n in range(U+1, U+H+1)]
    kept = [sum(n-p in blue for p in red) for n in range(U+1, U+H+1)]
    minima = [sliding_min(red, Y, 2*Y, 128), sliding_min(blue, lo, hi, 128)]
    require(all(m > 0 for m in minima) and sum(original) > 0 and sum(kept) == 0,
            "reflected prime subsets")
    return dict(U=U, Y=Y, T=T, H=H, original=original, marked=kept,
                marked_prime_counts=[len(red), len(blue)], minima_in_128=minima)


def unrestricted_test():
    U, M, T, H = 16384, 256, 32, 4
    primes = {p for p in range(2, U+H+1) if prime(p)}

    def survives(p):
        if p+M > U:
            return False
        if p <= M:
            return True
        if 2*p <= U:
            return p % T >= H and (p//T) % 2 == 0
        return 2*p > U+2*H and ((U-p)//T) % 2 == 1

    kept = {p for p in primes if survives(p)}

    def counts(points):
        return [sum(n-p in points for p in points if 2*p <= n)
                for n in range(U+1, U+H+1)]

    before, after = counts(primes), counts(kept)
    require(sum(before) > 0 and sum(after) == 0, "unrestricted stage")
    return dict(U=U, M=M, T=T, H=H, primes=len(primes), retained=len(kept),
                original_unordered_pairs=before, retained_unordered_pairs=after)


def moment_test():
    U, H, Y = 512, 32, 96
    counts = [sum(prime(p) and prime(n-p) for p in range(Y+1, 2*Y+1)) if n%2 == 0 else 0
              for n in range(U+1, U+H+1)]
    D = sum(counts)//(2*H)
    require(D > 0, "empty multiplicity threshold")
    sq = sum(r*r for r in counts)
    B = (sq + H*D*D - 1)//(H*D*D)
    rich = sum(r >= D for r in counts)
    require(2*D*H <= sum(counts) and sq <= B*D*D*H and H <= B*rich, "second moment")
    return dict(U=U, H=H, Y=Y, counts=counts, first=sum(counts), second=sq,
                D=D, B=B, rich=rich)


def build():
    return dict(scope="Published qualitative exponent improvement; signed comparison mean and partial distribution",
                products=exponents(), windows_verified_below_one_fortieth=False,
                published_unquantified_slack=published_slack(),
                positive_comparison_mean=cubature(), leaf_boxes=leaves(), bands=bands(),
                large_values=value_cells(), finite_buchstab_cases=buchstab_tests(),
                finite_signed_tile=signed_tile_test(),
                finite_prime_shift=shift_test(), finite_unrestricted_shift=unrestricted_test(),
                finite_prime_moment=moment_test())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="recompute and check stored bytes")
    options = parser.parse_args()
    content = json.dumps(build(), indent=2, sort_keys=True, default=str) + "\n"
    if options.verify:
        require(RESULT.read_bytes() == content.encode(), "results.json differs from computation")
        print("Verified 383 cells, exact exponent and branch bounds, and finite prime counts.")
    else:
        RESULT.write_bytes(content.encode())


if __name__ == "__main__":
    main()
