#!/usr/bin/env python3
"""Exact AI2 checks. All amplitudes use integers, rationals or cyclotomic residues."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path


@cache
def divisors(n):
    return tuple(j for j in range(1, n + 1) if n % j == 0)


@cache
def primes_of(n):
    return tuple(p for p in divisors(n) if len(divisors(p)) == 2)


@cache
def mu(n):
    primes = primes_of(n)
    return 0 if any(n % (p * p) == 0 for p in primes) else (-1) ** len(primes)


@cache
def units(n):
    return tuple(a for a in range(n) if gcd(a, n) == 1)


def phi(n):
    return len(units(n))


@cache
def ram(m, v):
    return sum(j * mu(m // j) for j in divisors(gcd(m, abs(v))))


@cache
def principal(q):
    return F(mu(q), phi(q))


def endpoint(t, m, n):
    return sum(principal(t * m // w) * ram(t * m // w, n)
               for w in divisors(t) if gcd(w, m) == 1)


def small_endpoint(t, n):
    return F(t, phi(t)) if gcd(t, n) == 1 else F(0)


def left_weight(x):
    if 3 < 8 * x < 5:
        return ((8 * x - 3) * (5 - 8 * x)) ** 2
    return F(0)


# The test is C¹ at the endpoints. Its forward Fourier series converges
# absolutely. This is an exact test of periodization, without a floating FFT.
ZERO_MODE = F(2, 15)


@cache
def samples(n, u):
    return tuple((k, F(u, n) * left_weight(F(u * k, n)))
                 for k in range(1, 5 * n // (8 * u) + 1) if 3 * n < 8 * u * k < 5 * n)


def strip_primes(n, base):
    while (common := gcd(n, base)) > 1:
        n //= common
    return n


def exact_div_poly(poly, divisor):
    """Exact polynomial division over Z, with a monic denominator."""
    poly = list(poly)
    degree = len(divisor) - 1
    quotient = [0] * (len(poly) - degree)
    for i in reversed(range(len(quotient))):
        quotient[i] = poly[degree + i]
        for j, a in enumerate(divisor):
            poly[i + j] -= quotient[i] * a
    assert not any(poly)
    return quotient


@cache
def cyclotomic(n):
    poly = [-1] + [0] * (n - 1) + [1]
    for d in divisors(n)[:-1]:
        poly = exact_div_poly(poly, cyclotomic(d))
    return tuple(poly)


def constant_in_field(n, terms):
    """Evaluate at a primitive nth root, requiring a rational result."""
    modulus = cyclotomic(n)
    deg = len(modulus) - 1
    coeff = [F(0)] * n
    for freq, v in terms.items():
        coeff[freq % n] += v
    for i in reversed(range(deg, n)):
        if coeff[i]:
            for j in range(deg):
                coeff[i - deg + j] -= coeff[i] * modulus[j]
    assert not any(coeff[1:deg]), (n, coeff[:deg])
    return coeff[0]


def support_checks():
    tested = single = below = multiple_divisors = 0
    for n in range(4, 101, 2):
        for u in range(1, n + 1):
            positions = dict(samples(n, u))
            if 3 * n < 8 * u < 5 * n:
                assert set(positions) == {1}
            elif 8 * u >= 5 * n or 5 * n <= 16 * u <= 6 * n:
                assert not positions
            elif 16 * u < 5 * n:
                assert positions
            for m in range(1, 15):
                terms = []
                for d in divisors(m):
                    b = m // d
                    for z in range(0, 1 + 5 * n // (8 * u * b)):
                        if 3 * n < 8 * u * z * b < 5 * n:
                            terms.append((d, z, b * mu(d) * positions[b * z]))
                comb = sum(v for _, _, v in terms)
                dual = sum(weight * ram(m, k) for k, weight in positions.items())
                assert comb == dual
                if 3 * n < 8 * u < 5 * n:
                    assert [(d, z) for d, z, _ in terms] == [(m, 1)]
                    assert dual == positions[1] * mu(m)
                    single += 1
                if 8 * u <= 3 * n and dual:
                    below += 1
                if len({d for d, _, v in terms if v}) > 1:
                    multiple_divisors += 1
                tested += 1
    return dict(cases=tested, singleton=single, nonzero_below_window=below,
                several_nonzero_divisor_terms=multiple_divisors)


def selector_checks():
    unit_tests = selector_tests = complement_tests = floor_tests = 0
    for m in range(1, 27):
        for h in units(m):
            for db in range(2 * m):
                count = sum((a * db - h) % m == 0 for a in units(m))
                assert count == int(gcd(db, m) == 1)
                unit_tests += 1
    for n0 in range(1, 25):
        for f in (1, 2, 3, 5, 6, 10):
            for m in range(1, 7):
                away = strip_primes(n0, f * m)
                divs = tuple(j for j in divisors(n0) if gcd(j, f * m) == 1)
                for jf in divisors(f):
                    if gcd(jf, m) != 1:
                        continue
                    for db in (1, 2, 3, 6, 10, 12, 30, 47):
                        for hit in (0, 1):
                            raw = sum(mu(j) * (int(db % (jf * j) == 0) * hit
                                               - F(1, jf * j * m)) for j in divs)
                            closed = (int(db % jf == 0 and gcd(away, db // jf) == 1) * hit
                                      - F(phi(away), jf * m * away))
                            assert raw == closed
                            selector_tests += 1
    for n in range(2, 141):
        for L in range(1, n + 2):
            assert (sum(mu(j) for j in divisors(n) if j >= L)
                    == -sum(mu(j) for j in divisors(n) if j < L))
            complement_tests += 1
    for lo, hi in ((1, 21), (8, 37), (17, 51)):
        for e, m, f in ((1, 1, 1), (6, 2, 5), (3, 4, 2), (2, 3, 3)):
            step = e // gcd(e, m)

            def multiples(j):
                stride = lcm(j, step)
                return hi // stride - (lo - 1) // stride

            actual = [strip_primes(n, f * m) for n in range(lo, hi + 1) if n % step == 0]
            for B in (1, 3, 8, 10, 30, 35):
                assert (sum(gcd(a, B) == 1 for a in actual)
                        == sum(mu(j) * multiples(j) for j in divisors(B) if gcd(j, f*m) == 1))
                assert (sum(F(phi(a), a) for a in actual)
                        == sum(F(mu(j), j) * multiples(j)
                               for j in range(1, hi + 1) if gcd(j, f*m) == 1))
                floor_tests += 1
    return dict(numerator_counts=unit_tests, closed_selectors=selector_tests,
                complements=complement_tests, interval_pairs=floor_tests)


def endpoint_checks():
    count = 0
    for t in range(1, 10):
        for m in range(1, 13):
            mod = t * m
            for n in range(-4, 2 * t + 6):
                terms = defaultdict(F)
                for v in range(mod):
                    if gcd(v, m) == 1:
                        terms[v * n % mod] += principal(mod // gcd(v, mod))
                literal = constant_in_field(mod, terms)
                factored = (small_endpoint(t, n) * principal(m) * ram(m, n)
                            if gcd(t, m) == 1 else F(0))
                assert literal == endpoint(t, m, n) == factored
                count += 1
    norms = {}
    for t in (1, 2, 3, 5, 9, 15):
        even = [small_endpoint(t, 2 * n) for n in range(t)]
        ms = sum(v * v for v in even) / t
        assert ms == (F(0) if t % 2 == 0 else F(t, phi(t)))
        norms[str(t)] = str(ms)
    return dict(cyclotomic_lifts=count, m1_mean_square_over_even_period=norms)


def literal_projection(n, u, g, d, r, selected):
    """Completed s in physical unit v. Build the numerator vector at each h.
    h=0 names the entire period class. Subtract the actual single zero mode there.
    No divisor fiber formula, unit density or Ramanujan evaluator is used here.
    """
    db = d * (u // g)
    t = g // d
    tr = t * r
    out = [defaultdict(F), defaultdict(F)]
    for h in range(r):
        l = gcd(h, r)
        m = r // l
        level = sum(mu(ell) for ell in divisors(gcd(h * d, r)) if selected(ell))
        if not level:
            continue
        vector = dict.fromkeys(units(m), F(0))
        for v in units(r):
            a = (h // l) * pow(v, -1, r) % m
            vector[a] += int(v == db % r) - F(1, r)
        mean = sum(vector.values()) / len(vector)
        band = list(samples(n, u))
        if h == 0:
            band.append((0, -ZERO_MODE))
        for a, left in vector.items():
            for c in range(t):
                numerator = (a + c * m) * l
                coeff = level * principal(tr // gcd(numerator, tr))
                for k, weight in band:
                    index = (numerator * n - t * h * k) % tr
                    out[0][index] += left * coeff * weight
                    out[1][index] += mean * coeff * weight
    return tuple(constant_in_field(tr, v) for v in out)


def resolved_row(n, u, g, d, l, m):
    r = l * m
    t = g // d
    db = d * (u // g)
    indicator = int(gcd(db, r) == 1)
    mean = (indicator - F(phi(r), r)) / phi(m)
    right = endpoint(t, m, n)
    packet = sum(weight * ram(m, k) for k, weight in samples(n, u))
    if m == 1:
        packet -= ZERO_MODE
    double = mean * right * packet
    perp = indicator * sum(weight * (endpoint(t, m, n - u * k)
                                    - right * F(ram(m, k), phi(m)))
                           for k, weight in samples(n, u))
    return double + perp, double


def by_l(n, u, g, d, r, selected):
    p = double = F(0)
    for l in divisors(r):
        m = r // l
        L = sum(mu(e) for e in divisors(l * gcd(d, m)) if selected(e))
        right, mean = resolved_row(n, u, g, d, l, m)
        p += L * right
        double += L * mean
    return p, double


def by_euler_products(n, u, g, d, r, selected):
    double = perp = F(0)
    db, t = d * (u // g), g // d
    indicator = int(gcd(db, r) == 1)
    density = indicator - F(phi(r), r)
    for ell in divisors(r):
        if not selected(ell) or mu(ell) == 0:
            continue
        f = ell // gcd(ell, d)
        primes = [p for p in primes_of(r // f) if t % p]
        mean = -ZERO_MODE
        centered = F(0)
        for k, weight in samples(n, u):
            diagonal = prod(1 - F(ram(p, n) * ram(p, k), (p - 1)**2) for p in primes)
            physical = prod(1 - F(ram(p, n - u * k), p - 1) for p in primes)
            mean += weight * diagonal
            centered += weight * (physical - diagonal)
        right = mu(ell) * small_endpoint(t, n)
        double += right * density * mean
        perp += right * indicator * centered
    return double + perp, double


def projection_and_gram_checks():
    # Fields of different orders meet only after exact descent to the rationals.
    # Each tuple uses a genuine prime 5. Divide out the common log(5).
    tuples = [(2, 5, 1, 1, 6), (3, 5, 3, 1, 10), (5, 5, 1, 1, 12),
              (6, 5, 2, 2, 9), (7, 5, 1, 1, 15), (6, 5, 6, 2, 8),
              (10, 5, 2, 1, 15), (3, 5, 3, 3, 12), (11, 5, 1, 1, 21)]
    columns = defaultdict(list)
    count = 0
    for n in range(60, 121, 2):
        components = defaultdict(F)
        for a, prime, g, d, r in tuples:
            u = a * prime
            assert len(divisors(prime)) == 2 and u % g == g % d == 0
            scalar = F(mu(a) * mu(d) * n, u)
            for label, selected in (('low', lambda e: e < 4), ('high', lambda e: e >= 4)):
                values = literal_projection(n, u, g, d, r, selected)
                assert values == by_l(n, u, g, d, r, selected)
                assert values == by_euler_products(n, u, g, d, r, selected)
                p, double = values
                components[label + '_D'] += scalar * double
                components[label + '_perp'] += scalar * (p - double)
                count += 1
            full = by_l(n, u, g, d, r, lambda e: True)
            assert full == tuple(x + y for x, y in zip(
                by_l(n, u, g, d, r, lambda e: e < 4),
                by_l(n, u, g, d, r, lambda e: e >= 4)))
        for label, value in components.items():
            columns[label].append(value)
    labels = sorted(columns)
    gram = [[sum(x * y for x, y in zip(columns[j], columns[k])) for k in labels] for j in labels]
    total = sum(sum(line) for line in gram)
    arrays = list(zip(*(columns[j] for j in labels)))
    assert total == sum(sum(row)**2 for row in arrays)
    assert all(gram[i][i] > 0 for i in range(4)), dict(zip(labels, (gram[i][i] for i in range(4))))
    assert any(gram[i][j] != 0 for i in range(4) for j in range(i))
    return dict(triple_constructions=count, even_targets=len(arrays), labels=labels,
                gram=[[str(v) for v in row] for row in gram], total_energy=str(total))


def counterexamples():
    cases = []
    for n, u, a, p, l, m in ((572, 143, 11, 13, 11, 2),
                             (836, 209, 11, 19, 13, 2),
                             (20806, 10403, 101, 103, 47, 3),
                             (20806, 10403, 101, 103, 139, 1)):
        r = l * m
        assert a * p == u and mu(a) != 0 and len(divisors(p)) == 2
        assert min(a, p)**64 > n**15 and r * r <= n and l**8 >= n**3
        assert u * u > 4*n
        pval, double = resolved_row(n, u, 1, 1, l, m)
        sign = sum(mu(e) for e in divisors(l) if e**8 >= n**3)
        assert sign and double != 0
        if n != 572:
            assert gcd(u, r) == 1
        cases.append(dict(N=n, u=u, a=a, prime=p, l=l, m=m,
                          lattice=list(dict(samples(n, u))), level_weight=sign,
                          signed_D=str(sign*double), signed_perp=str(sign*(pval-double))))
    assert [row['signed_D'] for row in cases] == ['-5/44', '7/52', '49/1128', '-11/4170']
    assert cases[2]['signed_perp'] == '-3/8'
    return cases


def powers():
    v, cut = F(15, 64), F(3, 8)
    priced = unpriced = locally_removed = 0
    high_pt = high_rms = F(0)
    for ix in range(33):
        x = F(ix, 64)
        for iz in range(ix + 1):
            z = F(iz, 64)
            for ia in range(15, 18 + ix):
                a = F(ia, 64)
                pt = max(1-z/2, F(1, 2)+2*x-(a+z)/2)
                rms = max(F(1, 2)+x-z/2, F(1, 2)+2*x-(a+z)/2, F(3, 4)-z)
                oldp = max(1+x/2-z, 1+x-a/2-3*z/2, F(1, 2)+2*x-(a+z)/2)
                oldr = max(F(1, 2)+x-z/2, F(1, 2)+2*x-(a+z)/2, F(3, 4)+x/2-3*z/2)
                assert pt <= oldp and rms <= oldr
                assert (pt < 1) == (z > 0 and a+z > 4*x-1)
                assert (rms < F(3, 4)) == (z > 0 and z > 2*x-F(1, 2) and a+z > 4*x-F(1, 2))
                if z < cut:
                    continue
                high_pt, high_rms = max(high_pt, pt), max(high_rms, rms)
                for ib in range(32 - ix, 33 - iz):
                    b = F(ib, 64)
                    d = F(3, 2)-2*b-(a+z)/2
                    rp = max(1-z/2, d)
                    rm = max(1-b-z/2, d, F(3, 4)-z)
                    assert F(3, 2)-2*b-(F(1, 2)+x+z)/2 <= 1-b-z/2
                    assert rp <= pt and rm <= rms
                    assert (rp < 1) == (4*b > 1-a-z)
                    assert (rm < F(3, 4)) == (b > F(1, 4)-z/2 and 4*b > F(3, 2)-a-z)
                    if rp < 1:
                        priced += 1
                        locally_removed += pt >= 1
                    else:
                        unpriced += 1
    assert high_pt == high_rms == F(153, 128)
    return dict(max_point=str(high_pt), max_rms=str(high_rms), high_point_priced=priced,
                high_point_unpriced=unpriced, removed_by_denominator_resolution=locally_removed,
                point_m_cut=str((1-v-cut)/4), perp_rms_m_cut=str(F(1, 4)-cut/2))


def free_prime_intervals():
    """Compare quartic quadrature in u to the physical antiderivative in y."""
    def primitive(y):
        x = 8 * y - 3
        return (4 * x**3 / 3 - x**4 + x**5 / 5) / 8

    count = nonzero = 0
    for n in (52, 74, 96):
        for lo, hi in ((3, 11), (9, 20), (17, 32), (30, 47)):
            for m in range(1, 10):
                direct = transformed = F(0)
                for k in range(1, 5 * n // (8 * lo) + 1):
                    left = max(F(lo), F(3*n, 8*k))
                    right = min(F(hi), F(5*n, 8*k))
                    if right <= left:
                        continue
                    values = [left_weight(k * (left + (right-left)*i/4) / n) for i in range(5)]
                    direct += (ram(m, k) * (right-left) / (90*n)
                               * sum(w*v for w, v in zip((7, 32, 12, 32, 7), values)))
                    transformed += F(ram(m, k), k) * (primitive(k*right/n)-primitive(k*left/n))
                # Both sides have the same separate logarithmic zero-mode term at m=1.
                assert direct == transformed
                count += 1
                nonzero += int(direct != 0)
    return dict(intervals=count, nonzero_sample_integrals=nonzero)


def is_prime(n):
    return n >= 2 and all(n % p != 0 for p in range(2, isqrt(n) + 1))


def verify_pairs(limit):
    last = None
    for n in range(4, limit + 1, 2):
        p = next(p for p in range(2, n // 2 + 1) if is_prime(p) and is_prime(n - p))
        last = [p, n - p]
    return dict(limit=limit, checked=limit // 2 - 1, last_pair=last)


def run():
    return dict(support=support_checks(), selectors=selector_checks(), endpoints=endpoint_checks(),
                projections=projection_and_gram_checks(), witnesses=counterexamples(),
                free_prime_integrals=free_prime_intervals(), exponents=powers(), genuine_prime_pairs=verify_pairs(1024))


def render_regions(output):
    """Optional publication figure. The exact verifier uses only the standard library."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.patches import Patch

    lower, upper = 15/64, 49/64
    grid = [i/2048 for i in range(257)]
    fig, axes = plt.subplots(1, 2, figsize=(8.4, 3.75), sharey=True)
    residual, saved, ink = "#f3e5c9", "#8bcac4", "#183638"
    for ax, intercept, title in zip(axes, (5/8, 9/8), ("Pointwise", "Target RMS")):
        boundary = [intercept - 4*b for b in grid]
        ax.set_facecolor(residual)
        ax.fill_between(grid, [min(upper, max(lower, v)) for v in boundary], upper,
                        color=saved, linewidth=0)
        ax.plot(grid, boundary, color=ink, linewidth=1.8)
        ax.set(xlim=(0, 1/8), ylim=(lower, upper), title=title,
               xlabel=r"Reduced denominator exponent $b=\log_N M$")
        ax.set_xticks([0, 1/32, 1/16, 3/32, 1/8], ["0", "1/32", "1/16", "3/32", "1/8"])
        ax.set_yticks([lower, 3/8, 1/2, 5/8, upper], ["15/64", "3/8", "1/2", "5/8", "49/64"])
        ax.tick_params(labelsize=9)
    axes[0].set_ylabel(r"Multiplier exponent $\alpha=\log_N A$")
    axes[0].plot(grid, [5/8 - 2*b for b in grid], color="#645a52", ls="--", lw=1.2)
    axes[0].text(0.067, 0.508, "AH4 bound", fontsize=8, color="#544a42", rotation=-16)
    axes[1].axvline(1/16, ls=":", color="#71624e", lw=1.2)
    axes[1].text(1/16+0.002, lower+0.018, "Nonconstant cutoff", rotation=90,
                 fontsize=8, color="#544a42")
    fig.legend(handles=[Patch(facecolor=saved, label="Strict saving"),
                        Patch(facecolor=residual, label="Unpriced by this bound")],
               loc="lower center", frameon=False, ncol=2, fontsize=10)
    fig.subplots_adjust(left=0.105, right=0.98, top=0.91, bottom=0.27, wspace=0.12)
    fig.savefig(output, dpi=220, bbox_inches="tight", pad_inches=0.1)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--verify', action='store_true', help='recompute and compare the exact records')
    mode.add_argument('--record', action='store_true', help='write the exact records')
    mode.add_argument("--figure", action="store_true", help="render the canonical power diagram")
    options = parser.parse_args()
    if options.figure:
        render_regions(Path(__file__).with_name("power_regions.png"))
        return
    if not __debug__:
        parser.error('assertions must be enabled')
    output = Path(__file__).with_name('results.json')
    results = run()
    if options.record:
        output.write_text(json.dumps(results, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    elif json.loads(output.read_text(encoding='utf-8')) != results:
        raise SystemExit('exact results differ from results.json')
    print('Exact verification passed.')


if __name__ == '__main__':
    main()
