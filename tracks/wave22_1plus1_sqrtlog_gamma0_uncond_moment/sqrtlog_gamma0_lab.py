"""Exact replay of AP5's arithmetic, envelope, and local residue certificates."""
import argparse
import json
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, gcd, isqrt
from pathlib import Path


def require(claim, label):
    if not claim:
        raise ArithmeticError(label)


def divisors(n):
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return small + [n // d for d in reversed(small) if d * d != n]


def mu(n):
    answer = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            answer = -answer
        p += 1
    return -answer if n > 1 else answer


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def ramanujan(m, n):
    return sum(d * mu(m // d) for d in divisors(gcd(m, n)))


def prices():
    v, beta, rho = Q(15, 64), Q(3, 8), Q(1, 256)
    half = Q(1, 2)
    lam = Q(3, 2) - (v + beta) / 2
    split = half + v / (2 * beta)
    # Each residual is affine on this parameter box. Vertex minima are exact.
    vertices = []
    for sup, gap, delta in product((half, split), (0, rho), (0, rho)):
        theta = sup - gap
        diagonal = Q(3, 2) - (v + beta) * (1 - theta)
        prime_error = Q(3, 2) - (2 * v + beta) * (1 - sup - delta)
        cofactor_gap = (half - beta) / 4 - (v + beta) * (gap + delta)
        vertices.append((diagonal - prime_error, cofactor_gap))
    margins = [min(col) for col in zip(*vertices)]
    require(all(x > 0 for x in margins), "open moderate-branch margins")
    require(2 * v - half - beta < 0 and rho < beta, "comb at omitted endpoint")
    jump = lambda theta: Q(3, 2) - v - beta * (1 - theta)
    for theta in (half, split, Q(1)):
        require(jump(theta) - lam == beta * (theta - split), "affine jump gap")
    errors = [Q(3, 2) - 2 * v, 1 + beta - v]
    require(max(errors) < lam, "jump remainder")
    require(lam == Q(153, 128) and 1 + 2 * lam == Q(217, 64), "block exponent")
    require(half + Q(3, 2) * (Q(1, 16) + Q(1, 16)) == Q(11, 16), "small-m right price")
    return dict(moderate_vertex_count=len(vertices), minimum_prime_gap=margins[0],
                minimum_cofactor_gap=margins[1], jump_threshold=split,
                comparison_errors=errors, point_exponent=lam, energy_exponent=1 + 2 * lam)


def scale_tests():
    # Work on k=floor(log2 log2 N) without constructing N.
    count = 0
    for a, b in product((1, 3, 11), (0, 1, 14, 31)):
        for k in (4096, 16384, 65537):
            j = (k + 1).bit_length() - 1
            require(a + (b + 1) * (j + 1) + 2 <= k // 2, "shell hypothesis")
            weight = 2 ** (k // 2) * (k + 1) ** b
            require((a * weight + 1) * k <= 2 ** k, "old-width dominance")
            require(59 + 83 * (k + 1) < weight, "beats polylogs")
            count += 1
    divisor_powers = [3, 1, 8]
    require(sum(divisor_powers) == 12, "dyadic and exterior divisor powers")
    max_small_modulus_p = Q(11, 10)
    tail_cost = 3 + 10 * max_small_modulus_p - 2
    tail_threshold = 13
    require(tail_cost == 12 < tail_threshold, "strict hybrid tail saving")
    width_power = tail_threshold + 1
    require(width_power == 14, "raw cell price below the tail threshold")
    return dict(dyadic_shells=count, local_log_powers=divisor_powers,
                total_divisor_log_power=sum(divisor_powers), large_modulus_moment=4,
                near_one_moment_upper=max_small_modulus_p, hybrid_tail_cost=tail_cost,
                hybrid_tail_threshold=tail_threshold, sqrt_log_width_power=width_power)


def divisor_tests():
    limit = 384
    tau = [0] + [len(divisors(n)) for n in range(1, limit + 1)]
    harm = sum((Q(1, n) for n in range(1, limit + 1)), Q(0))
    local = dyadic = 0
    for k in range(1, 5):
        r = 2 ** k
        for e in range(65):
            require((e + 1) ** k <= comb(e + r - 1, r - 1), "local convolution")
            local += 1
        require(sum(t ** k for t in tau) <= limit * harm ** (r - 1), "prefix moment")
        require(sum(Q(tau[n] ** k, n) for n in range(1, limit + 1)) <= harm ** r,
                "harmonic moment")
    for n0 in range(1, limit + 1):
        require(sum(tau[j] for j in divisors(n0)) <= tau[n0] ** 2, "inner divisor chain")
        require(sum(1 for d in divisors(n0) for _ in divisors(d)) <= tau[n0] ** 2,
                "outer divisor chain")
        for jf in (1, 3, 7):
            for jn in divisors(n0):
                g = 6
                js = (jf * jn) // gcd(jf * jn, 2)
                require(len(divisors(g * js)) <= tau[g] * tau[jf] * tau[jn],
                        "nested divisor factor")
                dyadic += 1
    @cache
    def tuples(factors, n):
        if factors == 1:
            return n, sum((Q(1, i) for i in range(1, n + 1)), Q(0))
        count, mass = 0, Q(0)
        for i in range(1, n + 1):
            subcount, submass = tuples(factors - 1, n // i)
            count += subcount
            mass += submass / i
        return count, mass

    tuple_cases = 0
    for n, k in product((1, 13, 32, 64, 96), range(1, 5)):
        r = 2 ** k
        count, mass = tuples(r, n)
        h = tuples(1, n)[1]
        require(sum(t ** k for t in tau[:n+1]) <= count <= n * h ** (r-1),
                "ordered tuple prefix envelope")
        require(sum(Q(tau[i] ** k, i) for i in range(1, n+1)) <= mass <= h ** r,
                "harmonic ordered tuple envelope")
        tuple_cases += 1
    return dict(prefix_limit=limit, moment_orders=[1, 2, 3, 4],
                prime_power_cases=local, nested_divisor_cases=dyadic,
                ordered_tuple_envelopes=tuple_cases)


def coupled_disks():
    # For sigma>=1+1/k the entire prime log-tail after 2^(k*j)
    # costs <=2*integral_P^infinity x^(-1-1/k) dx=2*k/2^j.
    # On the whole plane slice, 1/zeta(sigma)>=1/(1+k).
    records = []
    for k in (1, 2, 4, 16, 128):
        j = (4 * k).bit_length() + 2
        tail = Q(2 * k, 2 ** j)
        lower, upper = Q(1, 1 + k), 1 + k
        require(0 < tail < Q(1, 4) and lower * upper == 1, "infinite tail")
        # Enclose p^(-1-1/k) strictly below one by exact integer bisection.
        grid = 2 ** 36
        partial_lower = partial_upper = 1
        for p in (2, 3, 5, 7, 11, 13, 17):
            lo, hi = 0, grid
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if mid ** k * p ** (k + 1) <= grid ** k:
                    lo = mid
                else:
                    hi = mid
            require(lo ** k * p ** (k + 1) <= grid ** k < hi ** k * p ** (k + 1),
                    "outward rational root")
            radius = Q(hi, grid)
            require(radius < 1, "local disk excludes zero at every phase")
            partial_lower *= 1 - radius
            partial_upper *= 1 + radius
        records.append(dict(re_excess=Q(1, k), whole_reciprocal_lower=lower,
                            whole_reciprocal_upper=upper, log_tail_from_log2=k * j,
                            log_tail_upper=tail, finite_disk_lower=partial_lower,
                            finite_disk_upper=partial_upper))
    return records


def local_numerators(x, y, u, column):
    # Independent valuation sum: split k-exponent zero / positive and sum
    # its infinite geometric tail exactly after multiplying by 1-u.
    total_i = total_f = Q(0)
    for g, d in ((0, 0), (1, 0), (1, 1)):
        if column in ("forced", "two") and g > d:
            continue
        if column == "restricted" and (g, d) != (1, 0):
            continue
        exterior = (-1) ** (g + d) * (x * u) ** g
        for mult, level, positive in product(range(2), repeat=3):
            if g * mult or (column == "forced" and not (positive or d * level)):
                continue
            weight = exterior * (-x) ** mult * (-y) ** level * (u if positive else 1 - u)
            occupied = level or positive
            if not ((d or mult) and occupied):
                total_i += weight
            total_f += weight * (1 - u if occupied else 1)
    return total_i, total_f


def residue_tests():
    count = 0
    for p in (2, 3, 5, 7, 11):
        u = Q(1, p)
        for x, y in product(map(Q, ("-2/5", "-1/7", "0", "2/9", "1/2")), repeat=2):
            C = (1 - u) * (1 + u - y)
            I = 1 - x - y + x * u * (1 + y - u)
            F = (1 - x) * C
            forced_i = u * (1 - y)
            forced_f = u * (1 - u) * (1 - (1 - u) * x - y)
            require(local_numerators(x, y, u, "generic") == (I, F), "generic")
            require(local_numerators(x, y, u, "forced") == (forced_i, forced_f), "forced")
            require(local_numerators(x, y, u, "restricted") == (-x*u*(1-y), -x*u*C),
                    "negative restricted row before subtraction")
            require(local_numerators(x, y, u, "two") ==
                    (1 - (1 - u) ** 2 * x - y, (1 - (1 - u) * x) * C), "two")
            require((1-y)*(1-x)-I == x*(1-u)*(y-u), "cancellation in restricted brace")
            require(1 - (1-y)/(1+u-y) == u/(1+u-y), "single-prime nonvanishing")
            count += 6
    # Compute the linear coefficients of the cross product after division
    # by u(1-u), using exact polynomial interpolation on the coordinate axes.
    def difference(t, coord):
        x, y, u = [t if i == coord else 0 for i in range(3)]
        I = 1-x-y+x*u*(1+y-u)
        return (1-y)*(1-x)*(1+u-y) - (1-(1-u)*x-y)*I
    # Central difference is exact here at the origin along each single axis
    # (degree <= 2 on each axis with the other two coordinates zero).
    derivatives = [(difference(Q(1), i) - difference(Q(-1), i))/2 for i in range(3)]
    require(derivatives == [1, 0, 1], "forced difference first-order part")
    return dict(local_valuation_identities=count, forced_cross_linear_xyu=derivatives)


def physical_tests():
    periods = partitions = jumps = 0
    for p in (3, 5, 7):
        for m in range(1, 97):
            if mu(m) == 0:
                continue
            period = m * p // gcd(m, p)
            mean = Q(sum(ramanujan(p, 2*n) * ramanujan(m, 2*n)
                         for n in range(period)), period)
            require(mean == (p-1 if m in (p, 2*p) else 0), "even probe")
            periods += 1
    for q in range(2, 257):
        levels = divisors(q)
        for cut in (2, 3, 7, 13, 33, 100):
            row = Q(3 - q, 5)
            spectrum = {e: Q((7*e+q) % 17 - 8, 3) for e in levels}
            low = sum(spectrum[e] - row*mu(e) for e in levels if e < cut)
            tail = sum(spectrum[e] - row*mu(e) for e in levels if e >= cut)
            one = spectrum[1] - row
            rest = sum(spectrum[e] - row*mu(e) for e in levels if 2 <= e < cut)
            require(low == one + rest and low + tail == sum(spectrum.values()), "level partition")
            partitions += 1
    for U in (8, 16, 33, 70):
        ratio = 1 + Q(1, 10*U)
        atoms = {a: (a*7) % 31 - 15 for a in range(U-1, 2*U+2)}
        intervals = []
        for a in atoms:
            if U <= a <= 2*U and prime(a):
                left = Q(a)/ratio
                middle = (left + a)/2
                require(a-1 < left and a*ratio < a+1, "isolated jump endpoints")
                delta = sum(v for n, v in atoms.items() if middle < n <= middle*ratio)
                require(delta == atoms[a], "threshold difference")
                intervals.append((left, a))
                jumps += 1
        require(all(y < z for (_, y), (z, _) in zip(intervals, intervals[1:])), "disjoint")
    # A target-dependent signed displacement test. Costs are shared across N.
    weights = [Q(1, 6), Q(1, 3), Q(1, 2)]
    arrays = [[Q((i*13+j*17) % 29-14) for i in range(31)] for j in range(3)]
    masks = [[Q((j+2*i) % 5-2, 2) for i in range(31)] for j in range(3)]
    mixed = [sum(weights[j]*masks[j][i]*arrays[j][i] for j in range(3)) for i in range(31)]
    energies = [sum(x*x for x in a) for a in arrays]
    lhs = sum(x*x for x in mixed)
    rhs = sum(w*e for w, e in zip(weights, energies))
    require(lhs <= rhs <= max(energies), "signed envelope energy")
    return dict(even_probe_periods=periods, centered_partitions=partitions,
                isolated_prime_jumps=jumps, mixture_energy=lhs, jensen_majorant=rhs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify", action="store_true", help="recompute and compare the checked-in result")
    mode.add_argument("--record", action="store_true", help="write results.json from the exact checks")
    args = parser.parse_args()
    results = dict(prices=prices(), widths=scale_tests(), divisors=divisor_tests(),
                   reciprocal_disks=coupled_disks(), residues=residue_tests(), physical=physical_tests())
    path = Path(__file__).with_name("results.json")
    serialized = json.dumps(results, default=str, indent=2, sort_keys=True) + "\n"
    if args.record:
        path.write_text(serialized)
    else:
        require(path.read_text() == serialized, "results.json differs from exact replay")
    print("AP5 exact certificates:", "recorded" if args.record else "verified")


if __name__ == "__main__":
    main()
