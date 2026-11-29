#!/usr/bin/env python3
"""Reproduce Track P. Exact counting/certificates use integers and fractions.
NumPy is used only for the finite Fourier diagnostics and to select trial weights.
"""
from array import array
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, factorial, gcd, isqrt, lcm, prod
from pathlib import Path
import json

import numpy as np


C1 = F("6.7814")
C2R0 = F("1.279")
LOG2_UP = F("0.694")
B = ((C1 - 2) * C2R0 + LOG2_UP / 2) / 2
RADIAL = F("0.7163436")
A_UP = (F("0.27926"), F("0.05549"), F("0.013598"))
ENTRIES = ((1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3))


def display(x, digits=16):
    with localcontext() as ctx:
        ctx.prec = digits + 12
        return f"{Decimal(x.numerator) / Decimal(x.denominator):.{digits}f}"


def directed(x, digits=16, upper=False):
    scale = 10**digits
    n = -((-x * scale).__floor__()) if upper else (x * scale).__floor__()
    return display(F(n, scale), digits)


def sqrt_up(x, digits=15):
    """Outward rational grid rounding, including when x is a perfect square."""
    scale = 10**digits
    s = isqrt((x * scale**2).__floor__())
    return F(s + (s*s*x.denominator < x.numerator * scale**2), scale)


def decimal_sqrt(x):
    with localcontext() as ctx:
        ctx.prec = 40
        return f"{(Decimal(x.numerator) / Decimal(x.denominator)).sqrt():.16f}"


@cache
def carry_shapes(m):
    """Remove empty, zero-carry self loops. Count all labelled paths in the DAG."""
    @cache
    def visit(left, right, carry):
        if left == right == m:
            return {(0, 1): 1} if carry == 0 else {}
        shapes = Counter()
        for a in range(m - left + 1):
            for b in range(m - right + 1):
                if a == b == carry == 0:
                    continue
                difference = carry + a - b
                if difference % 2:
                    continue
                ways = comb(m-left, a) * comb(m-right, b)
                for (steps, slots), paths in visit(left+a, right+b, difference//2).items():
                    shapes[steps+1, slots+(carry == 0)] += ways * paths
        return shapes
    return visit(0, 0, 0)


def dyadic_moment(m, length):
    return sum(ways * comb(length-steps+slots-1, slots-1)
               for (steps, slots), ways in carry_shapes(m).items() if steps <= length)


def tuple_sums(m, length):
    counts = Counter()
    for indices in combinations_with_replacement(range(1, length+1), m):
        ways = factorial(m) // prod(factorial(v) for v in Counter(indices).values())
        counts[sum(2**i for i in indices)] += ways
    assert sum(counts.values()) == length**m
    return counts


def moment_report():
    rows = {}
    for m in range(1, 5):
        shapes = carry_shapes(m)
        # The leading term arises only from m identical single pairs at distinct bits.
        assert [(steps, ways) for (steps, slots), ways in shapes.items() if slots == m+1] == [(m, factorial(m)**2)]
        assert all(slots <= m+1 for steps, slots in shapes)
        for length in range(13):
            exact = sum(v*v for v in tuple_sums(m, length).values())
            assert dyadic_moment(m, length) == exact
        start = max(steps for steps, slots in shapes)
        differences = [dyadic_moment(m, start+j) for j in range(m+1)]
        coefficients = []
        while differences:
            coefficients.append(differences[0])
            differences = [b-a for a, b in zip(differences, differences[1:])]
        polynomial = [F(0)]*(m+1)
        basis = [F(1)]
        for j, coefficient in enumerate(coefficients):
            for i, term in enumerate(basis):
                polynomial[i] += coefficient*term
            nxt = [F(0)]*(len(basis)+1)
            for i, term in enumerate(basis):
                nxt[i] -= term*(start+j)/(j+1)
                nxt[i+1] += term/(j+1)
            basis = nxt
        assert all(h.denominator == 1 for h in polynomial)
        for L in (start, start+1, 32, 256):
            assert dyadic_moment(m,L) == sum(h*L**i for i,h in enumerate(polynomial))
        rows[2*m] = {"power_basis_coefficients_ascending":list(map(int,polynomial)),
                     "binomial_basis_origin": start, "binomial_basis_coefficients": coefficients,
                     "paths_steps_loop_slots_multiplicity": [[s,h,v] for (s,h),v in sorted(shapes.items())],
                     "exact_by_L": {L: dyadic_moment(m, L) for L in (1, 2, 3, 4, 8, 16, 32, 64, 128, 256)}}
    return rows


def prime_factors(n):
    factors = []
    p = 3  # All moduli entering here are odd.
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors.append((p, e))
        p += 2
    if n != 1:
        factors.append((n, 1))
    return factors


def divisors(primes):
    result = [1]
    for p in primes:
        result += [d*p for d in result]
    return result


def dense_counts(q, subgroup):
    """Exact cyclic convolutions. Each base-256**width digit is one count."""
    width = (len(subgroup)**3).bit_length() // 8 + 1
    bits = 8 * width * q
    packed = bytearray(width*q)
    for t in subgroup:
        packed[width*t] = 1
    v = int.from_bytes(packed, 'little')
    mask = (1 << bits) - 1
    arrays = []
    for k in range(1, 4):
        # Fold powers of X^q back to 1. The sum in any digit is < 256^width.
        n = v**k
        folded = 0
        while n:
            folded += n & mask
            n >>= bits
        data = folded.to_bytes(width*q, 'little')
        arr = [int.from_bytes(data[j:j+width], 'little') for j in range(0, len(data), width)]
        assert sum(arr) == len(subgroup)**k
        arrays.append(arr)
    return [sum(x*y for x, y in zip(arrays[i-1], arrays[j-1])) for i, j in ENTRIES]


def sparse_counts(q, subgroup):
    arrays = [{t: 1 for t in subgroup}]
    for k in (2, 3):
        counts = defaultdict(int)
        for r, count in arrays[-1].items():
            for t in subgroup:
                counts[(r+t) % q] += count
        assert sum(counts.values()) == len(subgroup)**k
        arrays.append(counts)
    return [sum(x * arrays[j-1].get(r, 0) for r,x in arrays[i-1].items()) for i,j in ENTRIES]


def gram_sum(limit=2047, period_limit=40):
    """A divisor-closed set: odd squarefree q<=limit or ord_q(2)<=period_limit."""
    moduli = {}
    for q in range(3, limit+1, 2):
        factors = prime_factors(q)
        if all(e == 1 for _, e in factors):
            moduli[q] = [p for p, _ in factors]
    for order in range(2, period_limit+1):
        primes = [p for p,_ in prime_factors(2**order-1)]
        for q in divisors(primes):
            if q > 1 and q not in moduli:
                moduli[q] = [p for p in primes if q % p == 0]

    # num[q] is the primitive sum using the UNnormalized orbit polynomial.
    num = {1: [1]*len(ENTRIES)}
    orders = {1: 1}
    sums = [F(0)] * len(ENTRIES)
    checkpoints = {}
    for q, primes in sorted(moduli.items()):
        phi = prod(p-1 for p in primes)
        subgroup = [1]
        t = 2 % q
        while t != 1:
            subgroup.append(t)
            t = 2*t % q
        order = orders[q] = len(subgroup)
        if order == phi:
            # For primitive numerators, the complete unit orbit sums to mu(q).
            primitive = [phi*(-1)**(len(primes)*(i+j)) for i,j in ENTRIES]
        else:
            dots = dense_counts(q, subgroup) if q <= limit else sparse_counts(q, subgroup)
            primitive = [q*dot for dot in dots]
            for d in divisors(primes):
                if d == q:
                    continue
                ratio, rem = divmod(order, orders[d])
                assert rem == 0
                for n, (i,j) in enumerate(ENTRIES):
                    primitive[n] -= ratio**(i+j) * num[d][n]
        num[q] = primitive
        for n, (i,j) in enumerate(ENTRIES):
            entry = F(primitive[n], phi**2 * order**(i+j))
            if i == j:
                assert entry >= 0
            sums[n] += entry
        if q in (31, 255, limit):
            checkpoints[q] = [directed(sums[n]) for n in (0,3,5)]

    matrix = [[F(0)]*3 for _ in range(3)]
    for (i,j), entry in zip(ENTRIES, sums):
        matrix[i-1][j-1] = matrix[j-1][i-1] = entry
    # Every omitted orbit has |z|<=1: tail_kk <= tail_11 for all k>=1.
    upper = [min(A_UP[k], matrix[k][k]+A_UP[0]-matrix[0][0]) for k in range(3)]
    assert all(top > matrix[k][k] for k, top in enumerate(upper))
    assert num[3][0] == 2 and num[7][3] == 24
    result = {"q_limit": limit, "additional_order_limit": period_limit, "moduli_count": len(moduli),
              "largest_modulus": max(moduli), "partial_diagonal_by_q_cutoff_floor": checkpoints,
              "partial_gram_nearest": [[display(x, 20) for x in row] for row in matrix],
              "A_intervals_outward": [[directed(matrix[k][k]), directed(upper[k], upper=True)] for k in range(3)],
              }
    return matrix, set(moduli), result


def factor_table(limit):
    spf = list(range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if spf[p] == p:
            for m in range(p*p, limit+1, p):
                if spf[m] == m:
                    spf[m] = p
    return spf


def distinct(n, spf):
    factors = []
    while n > 1:
        p = spf[n]
        factors.append(p)
        while n % p == 0:
            n //= p
    return factors


def fixed_last_collisions(q, order, triples):
    # Dividing every residue by the last right-hand power fixes it to 1.
    h = np.fromiter((pow(2,j,q) for j in range(order)), np.int64, order)
    pair_sums = ((h[:,None]+h[None,:]) % q).ravel()
    counts = np.bincount(pair_sums, minlength=q)
    two = int(counts[(h+1) % q].sum())
    if not triples:
        return two, 0
    residues = np.flatnonzero(counts)
    shifts = (residues[:,None]+h[None,:]-1) % q
    three = int(np.dot(counts[residues], counts[shifts].sum(axis=1)))
    assert two <= order**3 and three <= order**5 < 2**63
    return two, three


def diagonal_bounds(matrix, exact_moduli, limit, spf, a1_upper):
    """Large-q enclosure from first moments on cosets; all rounding is outward."""
    orders = [0]*(limit+1)
    orders[1] = 1
    scale = 10**24
    lows, highs = [0]*3, [0]*3
    pairs, triples = {1:1}, {1:1}
    count = 0
    for q in range(3, limit+1, 2):
        p = spf[q]
        cofactor = q//p
        if cofactor % p == 0 or orders[cofactor] == 0:
            continue
        if cofactor == 1:
            order = p-1
            for ell in distinct(p-1, spf):
                while order % ell == 0 and pow(2, order//ell, p) == 1:
                    order //= ell
        else:
            order = lcm(orders[p], orders[cofactor])
        orders[q] = order
        if order <= 160:
            p2, p3 = fixed_last_collisions(q, order, order <= 80)
            pairs[q] = p2
            if order <= 80:
                triples[q] = p3
        if q in exact_moduli:
            continue
        count += 1
        primes = distinct(q, spf)
        phi = prod(p-1 for p in primes)
        # W = sum_primitive |z|^2, by Moebius inversion of d / ord_d.
        signed = [(1, (-1)**len(primes))]
        for p in primes:
            signed += [(p*d,-s) for d,s in signed]
        numerator = sum(s*d*(order//orders[d]) for d,s in signed)
        W = F(numerator, order)
        mean = W/phi
        orbit = order if order%2 == 0 and pow(2, order//2, q) == q-1 else 2*order
        peak = min(1, W/orbit)
        assert 0 <= mean <= peak <= 1
        W2lo, W2hi = W*mean, W*peak
        if q in pairs:
            W2lo = W2hi = F(sum(s*d*pairs[d]*(order//orders[d])**3 for d,s in signed), order**3)
            peak = min(peak, sqrt_up(W2hi/orbit))
        W3lo = W2lo**2/W if W else F(0)
        W3hi = W2hi*peak
        if q in triples:
            W3lo = W3hi = F(sum(s*d*triples[d]*(order//orders[d])**5 for d,s in signed), order**5)
        for k, (low, high) in enumerate(((W,W),(W2lo,W2hi),(W3lo,W3hi))):
            assert 0 <= low <= high <= W
            lows[k] += (low*scale/phi**2).__floor__()
            highs[k] += (high*scale/phi**2).__ceil__()

    lower = [matrix[k][k] + F(lows[k], scale) for k in range(3)]
    first_tail = a1_upper - lower[0]
    assert first_tail > 0
    upper = [min(A_UP[k], matrix[k][k] + F(highs[k],scale) + first_tail) for k in range(3)]
    upper[0] = min(upper[0], a1_upper)
    # The two lists enclose A, including every remaining denominator.
    return lower, upper, {"additional_q_limit": limit, "additional_moduli_count": count,
                          "exact_additional_moment_order_caps":{"fourth":160, "sixth":80},
                          "remaining_A1_mass_upper": directed(first_tail, upper=True),
                          "A_intervals_outward": [[directed(lo), directed(hi, upper=True)]
                                                   for lo,hi in zip(lower, upper)]}


def finite_singular_series(spf):
    """Use literal h != 0 differences and enclose the twin-prime Euler product."""
    cutoff = len(spf)-1
    scale = 10**24
    lo = hi = scale
    for p in range(3, cutoff+1, 2):
        if spf[p] == p:
            d = (p-1)**2
            lo = lo*(d-1)//d
            hi = (hi*(d-1)+d-1)//d
    c0low = F(lo,scale) * (1-F(1,cutoff-1))
    c0high = F(hi,scale)

    @cache
    def local_factor(h):
        return prod((F(p-1,p-2) for p in distinct(h,spf) if p != 2), start=F(1))

    samples = []
    for L in (4, 8, 12):
        row = {}
        for k in (1,2,3):
            counts = sorted(tuple_sums(k,L).items())
            by_h = Counter()  # Both signs contribute the same local product.
            for i,(s,a) in enumerate(counts):
                for t,b in counts[:i]:
                    by_h[s-t] += 2*a*b
            assert sum(by_h.values()) + dyadic_moment(k,L) == L**(2*k)
            avg = sum(n*local_factor(h) for h,n in by_h.items()) / L**(2*k)
            row[k] = [directed(c0low*avg-1, 12), directed(c0high*avg-1, 12, upper=True)]
        samples.append({"L":L, "finite_A_intervals":row})
    return c0low, c0high, {"prime_product_cutoff":cutoff,
                           "C2_interval":[directed(c0low), directed(c0high,upper=True)],
                           "samples":samples}


def lean_certificate_values():
    A = {3:F("0.013598"),4:F("0.003992")}
    rows = []
    for name,C,theta,b,i,j,threshold in (
            ("unconditional_eight",F("7.8342"),F(4,9),F("0.7894009"),4,4,F("0.954")),
            ("classical_GRH_seven",F("7.8342"),F(1,2),RADIAL,4,3,F("0.745")),
            ("Lichtman_GRH_six",C1,F(1,2),RADIAL,3,3,F("0.865"))):
        coeff = ((C-2)*C2R0+(1-theta)*LOG2_UP)/2
        vi = A[i]+coeff*b**(2*i-2)
        vj = A[j]+coeff*b**(2*j-2)
        assert 0 <= vi*vj < threshold**2 < 1
        rows.append({"regime":name,"i":i,"j":j,"B":str(coeff),"V_i":str(vi),"V_j":str(vj),
                     "product":str(vi*vj),"root_product_display":decimal_sqrt(vi*vj),
                     "threshold":str(threshold)})
    return rows


def cutoff_bracket(a2, a3, coeff):
    lo, hi = F(0), F(1)
    for _ in range(90):
        mid = (lo+hi)/2
        if (a2+coeff*mid**2)*(a3+coeff*mid**4) < 1:
            lo = mid
        else:
            hi = mid
    return [directed(lo), directed(hi, upper=True)]


def unweighted_report(lower, upper):
    # Keep the Track B rational envelopes separate from estimates of the true constants.
    def evaluate(a2, a3, coeff):
        v2, v3 = a2+coeff*RADIAL**2, a3+coeff*RADIAL**4
        return {"B":display(coeff), "B_b2":display(coeff*RADIAL**2), "V2":display(v2),
                "V3":display(v3), "V2_V3":display(v2*v3), "sqrt_product":decimal_sqrt(v2*v3),
                "common_cutoff_for_equality":cutoff_bracket(a2,a3,coeff),
                "max_weighted_mean_u2_if_V3_unchanged":display((1/v3-a2)/coeff),
                "max_effective_b2_if_V3_unchanged":decimal_sqrt((1/v3-a2)/coeff)}
    coarse = evaluate(A_UP[1], A_UP[2], B)
    # 0.693 < log 2 < 0.694 by the atanh(1/3) series.
    b_lo = ((C1-2)*(1+lower[0])+F("0.693")/2)/2
    b_hi = ((C1-2)*(1+upper[0])+LOG2_UP/2)/2
    floor = (lower[1]+b_lo*RADIAL**2)*(lower[2]+b_lo*RADIAL**4)
    ceiling = (upper[1]+b_hi*RADIAL**2)*(upper[2]+b_hi*RADIAL**4)
    assert floor > 1
    return {"track_B_envelopes":coarse, "sharpened_upper_envelopes":evaluate(upper[1],upper[2],b_hi),
            "actual_Eq21_product_interval_at_fixed_C1_theta_b":
                [directed(floor),directed(ceiling, upper=True)],
            "even_zero_A2_A3_floor_using_lower_B":directed(b_lo**2*RADIAL**6)}


def markov_layers(length, bins=64):
    """Optimize the finite-bin upper LP using its nested tail capacity constraints.
    Unit prefactor in |S|^2<=N^(3/2) is a deliberate optimistic toy cap.
    """
    assert length % 2 == 0
    root_n = 2**(length//2)
    edges = [RADIAL*i/bins for i in range(bins+1)]
    moments = [F(dyadic_moment(m,length), length**(2*m)) for m in range(1,5)]
    def capacity(t):
        caps = [B, F(root_n,2)*moments[0], RADIAL**2*length*LOG2_UP/2]
        if t:
            caps += [root_n * moments[m-1] / (2*t**(2*m-2)) for m in range(2,5)]
        return min(caps)
    mass_cap = [capacity(t) for t in edges]
    output = {"L":length, "bins":bins, "cap_at_b_over_B":display(mass_cap[-1]/B)}
    for k in (2,3):
        power = 2*k-2
        value = mass_cap[0]*edges[1]**power
        for i in range(1,bins):
            value += mass_cap[i]*(edges[i+1]**power-edges[i]**power)
        output[f"max_integral_u{power}_dnu_over_B"] = display(value/B)
    # Hoelder with q=m/k, and interpolation of |S|^2 between L1 and Linfinity.
    for k in (2,3):
        powered = {}
        for m in range(k,5):
            powered[m] = (length*LOG2_UP)**(m-k)*(root_n*moments[m-1])**k / 2**m
        order = min(powered, key=lambda m: float(powered[m])**(1/m))
        with localcontext() as ctx:
            ctx.prec = 35
            value = powered[order]
            bound = (Decimal(value.numerator)/Decimal(value.denominator))**(Decimal(1)/order)
            output[f"holder_T{k}_best"] = {"bare_moment_order":2*order, "upper_display":f"{bound:.10g}"}
    return output


def lagrange_weights(nodes, moments):
    """Integrate the cardinal interpolation polynomials against the given moments."""
    result = []
    for j,x in enumerate(nodes):
        poly, den = [F(1)], F(1)
        for k,y in enumerate(nodes):
            if k == j:
                continue
            nxt = [F(0)]*(len(poly)+1)
            for m,h in enumerate(poly):
                nxt[m] -= y*h
                nxt[m+1] += h
            poly, den = nxt, den*(x-y)
        result.append(sum(h*v for h,v in zip(poly,moments)) / den)
    return result


def marginal_countermodel():
    """Match ALL four bare moment equalities; saturate both weighted bounds."""
    nodes = (F(0),F(1,2),F(3,2),F(2),F(5))
    limiting = lagrange_weights(nodes,[F(factorial(m)) for m in range(5)])
    assert min(limiting) > 0
    checks = []
    for L in (256,512,1024,2048):
        n, root_n = 2**L, 2**(L//2)
        for radius in (RADIAL, RADIAL*(1-F(1,L))):
            atom = 2*B/(radius**2*root_n)
            endpoint = L*radius**2
            moments = [F(1)] + [F(dyadic_moment(m,L), L**m) for m in range(1,5)]
            residual = [moment-atom*endpoint**m for m,moment in enumerate(moments)]
            weights = lagrange_weights(nodes,residual)
            assert min(weights) > 0 and max(nodes) < endpoint
            for m in range(5):
                assert sum(w*y**m for w,y in zip(weights,nodes)) + atom*endpoint**m == moments[m]
            # Restore any chosen Parseval mass in [atom*N^(3/2), (w0+atom)*N^(3/2)]
            # at u=0. This rational Parseval mass is asymptotic to N*log(N).
            log2_approx = sum(F(2, (2*j+1)*3**(2*j+1)) for j in range(L.bit_length()))
            parseval = n*L*log2_approx
            density_at_zero = (parseval-atom*n*root_n)/weights[0]
            assert 0 <= density_at_zero <= n*root_n
            for k in (1,2,3):
                assert atom*root_n*radius**(2*k)/2 == B*radius**(2*k-2)
            checks.append({"L":L, "radius":str(radius), "endpoint_mass":str(atom), "least_residual_atom":display(min(weights))})
    return {"rescaled_variable":"Y = L (|G|/L)^2", "nodes":list(map(str,nodes)),
            "limiting_weights":list(map(str,limiting)), "exact_rational_checks":checks}


def romanoff_enclosure(c0_low, c0_high):
    """Bound both tails of the positive Romanoff series. See THEOREMS, Section 2."""
    Y, K = 40_000_000, 100_000
    scale = 10**28
    # Index j represents 2j+1. A composite <=Y has a prime factor <=sqrt(Y).
    sp = factor_table(K)
    least = np.zeros(Y//2, dtype=np.uint16)
    for p in reversed(range(3, isqrt(Y)+1, 2)):
        if sp[p] == p:
            least[p*p//2::p] = p

    low = [scale]*(K+1)
    high = low.copy()
    n_used = 0
    for index in np.flatnonzero(least == 0)[1:]:
        p = 2*int(index)+1
        r = n = p-1
        while n % 2 == 0:
            n //= 2
        while r % 2 == 0 and pow(2, r//2, p) == 1:
            r //= 2
        while n > 1:
            ell = int(least[n//2]) or n
            while r % ell == 0 and pow(2, r//ell, p) == 1:
                r //= ell
            while n % ell == 0:
                n //= ell
        if r <= K:
            n_used += 1
            for k in range(r, K+1, r):
                low[k] += low[k]//(p-2)
                high[k] += (high[k]+p-3)//(p-2)
    sum_products_hi = F(sum(high[1:]),scale)

    # Subtract the periods dividing n/p in descending n: exact Moebius inversion.
    for p in range(2,K+1):
        if sp[p] == p:
            for n in range(K//p*p, 0, -p):
                low[n], high[n] = low[n]-high[n//p], high[n]-low[n//p]
    assert all(h >= 0 for h in high[1:])
    low = [max(0,l) for l in low]
    part_lo = F(sum(low[k]//k for k in range(1,K+1)),scale)
    part_hi = F(sum((high[k]+k-1)//k for k in range(1,K+1)),scale)
    mass_lo = F(sum(low[1:]),scale)

    # log(2)/log(Y) < 1/24; log(K) < 12. See the product bound in the text.
    alpha = F(1,24*(Y-2))
    large_prime_tail = alpha*sum_products_hi/(1-K*alpha)
    large_order_tail = (F(16,5)*13-mass_lo)/K
    assert large_order_tail > 0
    R_hi = part_hi + large_prime_tail + large_order_tail
    c_low, c_high = c0_low*part_lo, c0_high*R_hi
    assert F("1.2784421041") < c_low < c_high < C2R0
    return c_low, c_high, {"prime_cutoff":Y, "period_cutoff":K, "included_primes":n_used,
              "small_prime_and_period_R0_interval":[directed(part_lo),directed(part_hi,upper=True)],
              "sum_F_Y_upper":directed(sum_products_hi,upper=True),
              "unweighted_period_mass_lower":directed(mass_lo),
              "large_prime_small_order_tail_upper":directed(large_prime_tail,upper=True),
              "large_order_tail_upper":directed(large_order_tail,upper=True),
              "R0_interval":[directed(part_lo), directed(R_hi,upper=True)],
              "C2R0_interval":[directed(c_low),directed(c_high,upper=True)],
              "published_tighter_upper_contradicted":"1.2784421041"}


def gram_form(v, matrix, tail):
    gram = sum(v[i]*v[j]*matrix[i][j] for i in range(3) for j in range(3))
    return gram + sum(abs(x)*s for x,s in zip(v,tail))**2


def polynomial_envelope(a,b,c,tau, boxes=4096):
    """Exact upper bound on H over Li-Liu's D_(25/32)."""
    r = F(25,32)**2/2
    assert F(3,4)**2 > r*(1+F(3,4))
    maximum = F(0)
    for i in range(boxes):
        left = -F(3,4) + F(3*i,2*boxes)
        right = left + F(3,2*boxes)
        low_sq = 0 if left <= 0 <= right else min(left**2,right**2)
        u = r/(1+r-right)
        if low_sq > u:
            continue
        # At fixed x the expression is increasing in u>=x^2.
        second = u*u + (a*a+2*b-2*a*left)*u-4*b*low_sq+2*a*b*right+b*b
        maximum = max(maximum, u-2*c*left+c*c + tau*tau*second)
    return maximum


def signed_certificate(a,b,c,tau,matrix,tail):
    assert min(a,b,c) >= 0 and a+b < 1 and c < 1 and tau > 0
    v, w = (-b,-a,F(1)), (-c,F(1),F(0))
    mixed = gram_form(w,matrix,tail)+tau**2*gram_form(v,matrix,tail)
    H = polynomial_envelope(a,b,c,tau)
    diag = c*c + tau**2*b*b
    lhs = mixed+diag*LOG2_UP/4+B*H
    rhs = 2*tau*(1-c)*(1-a-b)
    assert lhs < rhs
    return {"a_b_c_tau":list(map(str,(a,b,c,tau))), "boxes":4096,
            "gram_upper":directed(mixed, upper=True), "H_upper":directed(H,upper=True),
            "D":str(diag), "lhs_upper":directed(lhs,upper=True), "rhs":str(rhs),
            "lhs_over_rhs_upper":directed(lhs/rhs,upper=True),
            "lower_coefficient_of_NL5_before_o1":directed((rhs-lhs)/tau)}


def signed_search(matrix, upper):
    tail = [sqrt_up(upper[i]-matrix[i][i]) for i in range(3)]
    original = (F(1,4),F(1,16),F(1,8),F(2))
    published = signed_certificate(*original,matrix,tail)
    assert F(published["H_upper"]) < F(41,60)
    # Select only. Certify the selected rational parameters afresh on the whole domain.
    r = (25/32)**2/2
    root = np.sqrt(r*r+4*r)
    x = np.linspace((r-root)/2,(r+root)/2,1025)
    u = r/(1+r-x)
    mat = np.array(matrix,dtype=float)
    tails = np.array(tail,dtype=float)
    def approximate_form(v):
        return v@mat@v + (np.abs(v)@tails)**2
    best, choice, tested = np.inf, None, 0
    for ai,bi in product(range(3,14),range(0,9)):
        a, b = ai/32, bi/64
        u3 = u*u+(a*a+2*b-2*a*x)*u-4*b*x*x+2*a*b*x+b*b
        g3 = approximate_form(np.array([-b,-a,1.]))
        for ci in range(1,10):
            c = ci/32
            u2 = u-2*c*x+c*c
            g2 = approximate_form(np.array([-c,1.,0.]))
            for ti in range(8,25):
                tau = ti/8
                H = (u2+tau*tau*u3).max()
                D = c*c+tau*tau*b*b
                ratio = (g2+tau*tau*g3 + D*float(LOG2_UP)/4+float(B)*H)/(2*tau*(1-c)*(1-a-b))
                tested += 1
                if ratio < best:
                    best, choice = ratio, (F(ai,32),F(bi,64),F(ci,32),F(ti,8))
    result = signed_certificate(*choice,matrix,tail)
    return {"source_criterion":"Li-Liu section 7, equation (65); separate from the radial product",
            "diagonal_tail_sqrt_upper":list(map(str,tail)), "source_coefficients":published,
            "search_size":tested, "search_grid_numerators":{"a_over_32":[3,13],"b_over_64":[0,8],
              "c_over_32":[1,9],"tau_over_8":[8,24]}, "selected_coefficients":result}


def dyadic_shift(values, length, alternating=False):
    out = np.zeros(len(values)+2**length)
    for nu in range(1,length+1):
        h = 2**nu
        sign = -1 if alternating and nu%2 else 1
        out[h:h+len(values)] += sign*values/length
    return out


def minor_arc_fourier(n, P, degree):
    # Coefficients of the indicator of the complement of the disjoint major arcs.
    assert 2*P*P < n
    h = np.arange(1,degree+1)
    minor = np.zeros(degree+1)
    minor[0] = 1
    for q in range(1,P+1):
        units = [a for a in range(q) if gcd(a,q) == 1]
        # Ramanujan sums are integers; obtain them by divisor recursion.
        residues = np.arange(q)
        ram = np.zeros(q,dtype=int)
        for d in range(1,q+1):
            if q % d == 0:
                factors = distinct(q//d, factor_table(q))
                if prod(factors) == q//d:
                    ram[residues % d == 0] += d*(-1)**len(factors)
        width = P/(n*q)
        minor[0] -= len(units)*2*width
        minor[1:] -= ram[h % q]*np.sin(2*np.pi*h*width)/(np.pi*h)
    return minor


def integrate_minor(coeff, arc, n):
    # Analytically integrate each Fourier mode, evaluating trig functions in binary64.
    size = 1 << (2*len(coeff)-2).bit_length()
    spectrum = np.fft.rfft(coeff,size)
    auto = np.fft.irfft(spectrum.real**2+spectrum.imag**2,size)[:len(coeff)]
    return float((auto[0]*arc[0]+2*np.dot(auto[1:],arc[1:len(coeff)]))/(2*n))


def layer_quadrature(prime, L, P, multiplier):
    n, grid = 2**L, multiplier * 2**L
    dyadic = np.zeros(n+1)
    dyadic[2**np.arange(1,L+1)] = 1/L
    u = np.minimum(1.,np.abs(np.fft.rfft(dyadic,grid)))
    S = np.fft.rfft(prime,grid)
    # Even integrands: account for the conjugate grid points on the omitted half.
    measure = np.full(len(u),2/grid)
    measure[[0,-1]] = 1/grid
    indices = np.arange(len(u))
    minor = np.ones(len(u),dtype=bool)
    for q in range(1,P+1):
        for a in range(q//2+1):
            if gcd(a,q) == 1:
                minor &= np.abs(q*indices-a*grid)*n > P*grid
    full_T = []
    for k in range(1,5):
        bare = np.dot(measure,u**(2*k))
        assert abs(bare - float(F(dyadic_moment(k,L),L**(2*k)))) < 1e-12
        if k <= 3:
            full_T.append(float(np.dot(measure*(S.real**2+S.imag**2)/(2*n), u**(2*k))))
    measure *= minor
    density = ((S.real**2+S.imag**2)/(2*n)) * u**2 * measure
    edges = (0.,0.25,0.5,0.625,float(RADIAL),1.)
    ids = np.searchsorted(edges[1:-1],u,side="right")
    def bins(values):
        return np.bincount(ids,weights=values,minlength=len(edges)-1).tolist()
    layers = {"u_edges":edges, "lebesgue":bins(measure), "base_mass":bins(density),
              "second":bins(density*u**2), "third":bins(density*u**4)}
    return layers, np.array([sum(layers[key]) for key in ("base_mass","second","third")]), np.array(full_T)


def finite_pair_weighting(prime, counts, L):
    n = 2**L
    odd = slice(1,n,2)
    x, y = counts[1][odd], counts[2][odd]
    z = dyadic_shift(dyadic_shift(prime,L,True),L,True)[odd]
    m0, m1 = x.mean(), z.mean()
    dx, dz = x-m0, z-m1
    v0, v01, v1 = (np.mean(dx*dx), np.mean(dx*dz), np.mean(dz*dz))
    candidates = [-1.,0.,1.]
    denom = v1*m0-v01*m1
    if denom != 0:
        t = (v0*m1-v01*m0)/denom
        if -1 < t < 1:
            candidates.append(float(t))
    def ratio(t):
        return float(np.std(x+t*z)*np.std(y)/(np.mean(x+t*z)*np.mean(y)))
    best = min(candidates,key=ratio)
    left = x+best*z
    assert left.min() >= -1e-12 and y.min() >= 0
    actual = np.mean(left*y[::-1])/(left.mean()*y.mean())
    assert actual >= 1-ratio(best)-1e-12
    return {"t":best, "normalized_empirical_CS_unweighted":ratio(0),
            "normalized_empirical_CS_minimum":ratio(best), "normalized_convolution":float(actual)}


def finite_fourier(L, spf):
    n = 2**L
    P = isqrt(isqrt(n))
    prime = np.zeros(n+1)
    ps = [p for p in range(3,n,2) if spf[p] == p]
    prime[ps] = np.log(ps)
    counts = []
    coeff = prime
    for _ in range(3):
        coeff = dyadic_shift(coeff,L)
        counts.append(coeff)
    arc = minor_arc_fourier(n,P,len(counts[-1])-1)
    T = np.array([integrate_minor(c,arc,n) for c in counts])
    full = np.array([np.dot(c,c)/(2*n) for c in counts])
    assert np.all((T > 0) & (T < full))
    runs = {}
    for mult in (8,32):
        layers, grid_T, grid_full = layer_quadrature(prime,L,P,mult)
        full_error = float(np.max(np.abs(grid_full-full)))
        assert full_error < 1e-11
        runs[mult] = {"full_parseval_abs_error":full_error, "mass_grid":grid_T.tolist(), "layers":layers,
                      "max_abs_error_against_integrated_modes":float(np.max(np.abs(grid_T-T)))}
    # Tight refinement check with a fixed absolute tolerance for these diagnostic cases.
    assert runs[32]["max_abs_error_against_integrated_modes"] < 0.015
    return {"N":n, "L":L, "P":P, "minor_measure":float(arc[0]), "full_T":full.tolist(),
            "minor_T":T.tolist(), "T2_over_T1":float(T[1]/T[0]), "T3_over_T1":float(T[2]/T[0]),
            "bare_torus_Eu4_over_Eu2":float(F(dyadic_moment(2,L),L**3)),
            "quadratures":runs, "finite_pair_kernel":finite_pair_weighting(prime,counts,L)}


def direct_romanoff_lower(c0_low, limit=4_000_000):
    # Independent series truncation. A verified period multiple suffices for a lower bound.
    spf = factor_table(limit)
    periods = array("I",[0])*(limit+1)
    periods[1] = 1
    scale = 10**24
    subtotal, count = scale, 1
    for d in range(3,limit+1,2):
        p = spf[d]
        k = d//p
        if k % p == 0 or not periods[k]:
            continue
        if k == 1:
            t = p-1
            for ell in distinct(p-1,spf):
                while t%ell == 0 and pow(2,t//ell,p) == 1:
                    t //= ell
        else:
            t = lcm(periods[p],periods[k])
        assert pow(2,t,d) == 1
        periods[d] = t
        divisor_weight = prod(ell-2 for ell in distinct(d,spf))
        subtotal += scale//(t*divisor_weight)
        count += 1
    R_low = F(subtotal,scale)
    assert c0_low*R_low > F("1.2784421041")
    return {"squarefree_odd_d_max":limit, "terms_including_one":count,
            "R0_lower":directed(R_low), "C2R0_lower":directed(c0_low*R_low)}


def main():
    spf = factor_table(1_000_000)
    c0lo, c0hi, finite = finite_singular_series(spf)
    product_lo, product_hi, romanoff = romanoff_enclosure(c0lo,c0hi)
    romanoff["independent_direct_sum"] = direct_romanoff_lower(c0lo)
    matrix, moduli, gram = gram_sum()
    lower, upper, diag = diagonal_bounds(matrix,moduli,len(spf)-1,spf,product_hi-1)
    lower[0] = max(lower[0],product_lo-1)
    diag["A_intervals_outward"] = [[directed(lo),directed(hi,upper=True)] for lo,hi in zip(lower,upper)]
    result = {
        "lean_rational_certificates":lean_certificate_values(),
        "scope":"Rational arithmetic and integer counts except explicitly labeled finite binary64 diagnostics and weight selection. Analytic inputs and tails are stated in THEOREMS.md.",
        "romanoff_product":romanoff, "singular_series":{"finite_L":finite, "primitive_gram":gram, "limit_bounds":diag},
        "exact_dyadic_moments":moment_report(), "unweighted":unweighted_report(lower,upper),
        "level_set_LP_optimistic_unit_prime_cap":[markov_layers(L) for L in (16,32,64,128,256)],
        "exact_marginal_countermodel":marginal_countermodel(),
        "finite_fourier_binary64":[finite_fourier(L,spf) for L in (10,12,14,16)],
        "signed_joint_criterion":signed_search(matrix,upper)
    }
    target = Path(__file__).with_name("results.json")
    target.write_text(json.dumps(result,indent=2,allow_nan=False)+"\n")


if __name__ == "__main__":
    main()
