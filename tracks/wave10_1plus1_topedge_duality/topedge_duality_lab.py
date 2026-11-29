#!/usr/bin/env python3
"""Finite checks for the AD2 reduction. No third-party packages."""
import argparse
import cmath
import json
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import ceil, exp, fsum, gcd, isclose, isqrt, log, pi, sqrt
from pathlib import Path


@lru_cache(None)
def divisors(n):
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return tuple(small + [n // d for d in reversed(small) if d * d != n])


@lru_cache(None)
def units(q):
    return tuple(a for a in range(q) if gcd(a, q) == 1)


def sieve(n):
    mu = [1] * (n + 1)
    mu[0] = 0
    mangoldt = [0.0] * (n + 1)
    composite = bytearray(n + 1)
    for p in range(2, n + 1):
        if composite[p]:
            continue
        for j in range(p, n + 1, p):
            mu[j] = -mu[j]
            if j != p:
                composite[j] = 1
        for j in range(p * p, n + 1, p * p):
            mu[j] = 0
        power = p
        while power <= n:
            mangoldt[power] = log(p)
            power *= p
    return mu, mangoldt


def bump(t):
    return exp(1 - 1 / (1 - t*t)) if abs(t) < 1 else 0.0


def weight(x):
    return bump(16 * (x - 0.5))


def omega(x):
    return bump((x - 0.75) / (3/16))


def mass(steps):
    # The smooth periodic extension and all of its derivatives vanish at the endpoints.
    return fsum(weight(j / steps) for j in range(steps)) / steps


def cutoff(n):
    # floor(n^(15/64)) with an integer comparison even at exact powers.
    u = 1
    while (u + 1)**64 <= n**15:
        u += 1
    return u


def tables(n, mu, mangoldt):
    U = cutoff(n)
    alpha = [0.0] * (n + 1)
    short = [0.0] * (n + 1)
    for a in range(1, n + 1):
        if not mu[a]:
            continue
        if a <= U:
            for v in range(1, n // a + 1):
                short[a*v] += mu[a] * log(v)
        for v in range(2, n // a + 1):
            if not mangoldt[v]:
                continue
            value = mu[a] * mangoldt[v]
            if a > U and v > U:
                alpha[a*v] += value
            elif a <= U and v <= U:
                for m in range(a*v, n + 1, a*v):
                    short[m] -= value
    for m in range(1, U + 1):
        short[m] += mangoldt[m]
    for m in range(1, n + 1):
        close(short[m] + fsum(alpha[d] for d in divisors(m)), mangoldt[m])
    return alpha, short


def projection_checks():
    pairs = fibers = 0
    for q in range(1, 301):
        for r in divisors(q):
            k = q // r
            hist = Counter(a % r for a in units(q))
            assert set(hist) == set(units(r))
            assert all(size * len(units(r)) == len(units(q)) and size <= k
                       for size in hist.values())
            pairs += 1
            fibers += len(hist)
    return {"max_q": 300, "divisor_pairs": pairs, "unit_fibers": fibers}


def long_prime_guards():
    retained = expanded = 0
    for q in range(1, 91):
        p = next(v for v in range(q+1, 2*q+3) if len(divisors(v)) == 2)
        for a in range(1, 97):
            u = a*p
            for g in divisors(gcd(q,u)):
                for k in divisors(q//g):
                    if (u//g) % k == 0:
                        assert a % (g*k) == 0
                        retained += 1
                    for d in divisors(g):
                        for h in (1,2,3,5,6):
                            if (h*d*(u//g)) % k == 0:
                                assert (h*d*a) % (g*k) == 0
                                expanded += 1
    return {"retained_rows": retained, "expanded_rows": expanded}


def principal_progressions():
    mu, _ = sieve(36)
    count = 0
    for r in range(1, 37):
        def ram(j):
            return sum(d*mu[r//d] for d in divisors(gcd(j,r)))
        for t in range(1, 13):
            q = r*t
            for n in range(q):
                actual = F(sum(ram((n-j)//t) for j in units(q) if (n-j) % t == 0), len(units(q)))
                expected = (F(mu[r]*ram(n),len(units(t))*len(units(r)))
                            if gcd(n,t)==gcd(t,r)==1 else 0)
                assert actual == expected
                count += 1
    return count


def close(a, b, tol=3e-9):
    assert abs(a - b) <= tol * (1 + max(abs(a), abs(b))), (a, b)


def e(x):
    return cmath.exp(2j * pi * x)


def rational_characters(q):
    return [e(j / q) for j in range(q)]


def evaluate(values, a, roots):
    q = len(roots)
    return sum(v * roots[(a*i) % q] for i, v in values)


def summarize(x):
    # Eight decimal places are diagnostic precision, not an interval enclosure.
    return round(float(x), 8) + 0.0


def sparse_power_energy(n, mu, mangoldt, w, moduli):
    U = cutoff(n)
    triples = [(a*v, z, mu[a]*mangoldt[v]*w[a*v*z])
               for v in range(U+1, 2*U+1) if mangoldt[v] and len(divisors(v)) > 2
               for a in range(U+1, n//v+1) if mu[a]
               for z in range(1, n//(a*v)+1) if w[a*v*z]]
    # For the exact mask (av,q)>1, Cauchy costs the maximum number of its
    # nonzero divisor-pair summands at a common q.
    pairs = {q: [(g,b) for g in divisors(q) if g > 1
                  for b in divisors(q//g) if mu[b]] for q in moduli}
    max_pairs = max(map(len,pairs.values()))
    products = {g*b for rows in pairs.values() for g,b in rows}
    upper = 0.
    for k in products:
        coeff = Counter()
        for u,z,value in triples:
            if u % k == 0:
                coeff[(u//k)*z] += value
        multiplicity = sum(1 for g in divisors(k) if g > 1 and mu[k//g])
        upper += multiplicity*k*(n//k+n/k**2)*fsum(v*v for v in coeff.values())
    upper *= max_pairs
    actual = 0.
    for q in moduli:
        roots = rational_characters(q)
        left = [(u*z,value) for u,z,value in triples if gcd(u,q) > 1]
        actual += fsum(abs(evaluate(left,a,roots))**2 for a in units(q))
    assert actual <= upper*(1+1e-11)+1e-11
    return {"v_interval": [U+1,2*U], "triples":len(triples),
            "large_gcd_squared_energy":summarize(actual), "finite_divisor_sieve":summarize(upper)}


def physical(n, integral):
    mu, mangoldt = sieve(n)
    alpha, type_i = tables(n, mu, mangoldt)
    w = [weight(j / n) for j in range(n + 1)]
    endpoint = [(i, mangoldt[i]*w[i]) for i in range(n + 1) if mangoldt[i]*w[i]]
    short = [(i, type_i[i]*w[i]) for i in range(n + 1) if type_i[i]*w[i]]
    # M6 fixes u <= 3N/4 before Poisson. An empty z support still has a
    # continuous h=0 term when q|u, canceled by its other h frequencies.
    terms = [(u, [(z, w[u*z]) for z in range(1, n // u + 1) if w[u*z]])
             for u in range(1, 3*n//4+1) if alpha[u]]
    Q = sqrt(n)
    moduli = [q for q in range(ceil(Q/2), isqrt(n) + 1) if omega(q / Q)]
    cstar = Q / fsum(omega(q / Q) for q in moduli)
    data = Counter()
    thresholds = [1, 2, 4, 8]
    tails = {G: Counter() for G in thresholds}
    fixed_energy = Counter()
    max_expansion_error = 0
    max_component_error = 0
    max_shifted_error = 0

    for q in moduli:
        norm = cstar * omega(q / Q) / (q / Q)
        roots = rational_characters(q)
        residues = units(q)
        ram_cache = {}

        def ram(r, j):
            key = r, j % r
            if key not in ram_cache:
                ram_cache[key] = sum(d * mu[r//d] for d in divisors(gcd(*key)))
            return ram_cache[key]

        prime = {a: evaluate(endpoint, a, roots) for a in residues}
        # A nontrivial one-sign completion interval. Evaluate the unit packet from
        # the finite h-classes, then independently as shifted polynomials in (u+j)z.
        if q == moduli[len(moduli)//2]:
            def xi(x):
                a, b = exp(-1/(1-x)), exp(-1/x)
                return a/(a+b)
            freqs = [(s,xi(s/q)) for s in range(1,q) if q <= 4*s <= 3*q]
            proj = [sum(value*roots[(s*j) % q] for s,value in freqs)/q for j in range(q)]
            unitterms = [(u,z,alpha[u]*wz) for u,zs in terms if gcd(u,q)==1
                         for z,wz in zs]
            signed = 0j
            for u,z,vw in unitterms:
                for v in residues:
                    vi = pow(v,-1,q)
                    inner = fsum(val*ram(q,(n-i)*vi-z) for i,val in endpoint)
                    signed += vw*proj[(v-u) % q]*inner
            dual = 0j
            for j in range(-(q-1)//2 + int(q % 2 == 0), q//2+1):
                for a in residues:
                    left = sum(vw*roots[(-a*(u+j)*z) % q] for u,z,vw in unitterms if gcd(u+j,q)==1)
                    dual += proj[j % q]*left*roots[(a*n) % q]*prime[(-a) % q]
            close(signed,dual)
            max_shifted_error = abs(signed-dual)*norm/n
            data["selected_unit_dual_real"] = dual.real*norm/n
            data["selected_unit_dual_imag"] = dual.imag*norm/n

        prime_at_shift = {a: prime[a] * roots[(-n*a) % q] for a in residues}
        full = sum(prime_at_shift[a]*prime[a] for a in residues).real * norm/n
        direct = fsum(left*right*ram(q, m+j-n) for m, left in endpoint for j, right in endpoint)
        close(direct * norm/n, full)
        pole = norm / n * ram(q, n) * (mu[q]*n*integral/len(residues))**2
        ti = sum(evaluate(short, a, roots)*prime_at_shift[a] for a in residues).real * norm/n
        data["full_centered"] += full - pole
        data["critical_pole"] += pole
        data["type_I"] += ti

        layers = {g: [0.0]*q for g in divisors(q)}
        for u, zs in terms:
            g = gcd(u, q)
            for z, wz in zs:
                layers[g][(u*z) % q] += alpha[u]*wz
        spectra = {g: {a: evaluate(enumerate(vec), a, roots) for a in residues}
                   for g, vec in layers.items()}
        # F_k is sampled at the reduced denominator q/k. It includes all k|u.
        reduced = {}
        for k in divisors(q):
            r = q//k
            reduced_roots = rational_characters(r)
            coeffs = Counter()
            for u, zs in terms:
                if u % k == 0:
                    for z, wz in zs:
                        coeffs[(u//k)*z] += alpha[u]*wz
            values = {a: evaluate(coeffs.items(), a, reduced_roots) for a in units(r)}
            reduced[k] = values
            fixed_energy[k] += sum(abs(values[a % r])**2 for a in residues)
        for g in divisors(q):
            for a in residues:
                opened = sum(mu[b]*reduced[g*b][a % (q//(g*b))] for b in divisors(q//g))
                max_expansion_error = max(max_expansion_error, abs(opened - spectra[g][a]))
                close(opened, spectra[g][a])
        principal = mu[q]*fsum(val for i,val in endpoint if gcd(i,q)==1)/len(residues)
        nonunit = [(i,val) for i,val in endpoint if gcd(i,q)>1]
        for G in thresholds:
            left = {a: sum(vals[a] for g, vals in spectra.items() if g > G) for a in residues}
            tail = tails[G]
            tail["signed"] += norm/n * sum(left[a] * prime_at_shift[a] for a in residues).real
            split_principal = norm/n * sum(left[a]*roots[(-n*a) % q]*principal for a in residues).real
            split_bad = norm/n * sum(left[a]*roots[(-n*a) % q]*evaluate(nonunit,a,roots)
                                     for a in residues).real
            tail["right_principal"] += split_principal
            tail["right_nonunit"] += split_bad
            principal_direct = norm*principal/n * fsum(alpha[u]*wz*ram(q,u*z-n)
                        for u,zs in terms if gcd(u,q)>G for z,wz in zs)
            close(principal_direct,split_principal)
            tail["left_sq"] += sum(abs(v)**2 for v in left.values())
            tail["weighted_left_sq"] += norm**2 * sum(abs(v)**2 for v in left.values())
            tail["right_sq"] += sum(abs(v)**2 for v in prime_at_shift.values())

        reference_ii = norm/n * sum(sum(layer[a] for layer in spectra.values())*prime_at_shift[a]
                                     for a in residues).real
        pieces = Counter()
        for u, zs in terms:
            g = gcd(q, u)
            r, b = q//g, u//g
            if r == 1:
                prime_ram = fsum(v * ram(q, n-j) for j, v in endpoint)
                all_h = norm/n * alpha[u] * fsum(wz for _, wz in zs) * prime_ram
                h0 = norm * alpha[u]/u * integral * prime_ram
                pieces["h0"] += h0
                pieces["r1_h_nonzero"] += all_h - h0
                continue
            for d in divisors(g):
                if not mu[d] or gcd(d, r) != 1:
                    continue
                t = g//d
                inverse = pow(d*b, -1, r)
                seq = [((n-j)//t, value) for j, value in endpoint if (n-j) % t == 0]
                scale = norm/n * alpha[u] * mu[d]*t
                for z, wz in zs:
                    zero = fsum(value * ram(r, z)*ram(r, k)/r for k, value in seq)
                    regular = fsum(value * (ram(r, k*inverse-z) - ram(r, z)*ram(r, k)/r)
                                   for k, value in seq)
                    pieces["s0_r_gt_1"] += scale*wz*zero
                    pieces["s_nonzero"] += scale*wz*regular
                    if g <= 2:
                        data["s0_g_le_2"] += scale*wz*zero
        zero_coefficient = fsum(alpha[u]/u for u in range(q, 3*n//4+1, q))
        prime_fiber = sum(prime_at_shift.values()).real
        close(pieces["h0"], norm*integral*zero_coefficient*prime_fiber)
        max_component_error = max(max_component_error, abs(reference_ii - sum(pieces.values())))
        close(reference_ii, sum(pieces.values()))
        close(full, ti + reference_ii)
        data.update(pieces)
        data["type_II"] += reference_ii
    close(data["full_centered"], data["type_I"] + data["h0"] + data["r1_h_nonzero"] +
          data["s0_r_gt_1"] + data["s_nonzero"] - data["critical_pole"])

    max_ratio = 0.0
    fixed_rows = {}
    for k, val in fixed_energy.items():
        coeffs = Counter()
        for u, zs in terms:
            if u % k == 0:
                for z, wz in zs:
                    coeffs[u//k*z] += alpha[u]*wz
        certificate = k*(n//k + (Q/k)**2)*fsum(c*c for c in coeffs.values())
        assert val <= certificate*(1+1e-11) + 1e-11
        if certificate:
            max_ratio = max(max_ratio, val/certificate)
            if k in (1,2,4,8,16):
                fixed_rows[str(k)] = {"k_times_E_over_N_sq": summarize(k*val/n**2),
                                      "actual_over_sieve": summarize(val/certificate)}
    for tail in tails.values():
        bound = sqrt(tail["weighted_left_sq"]*tail["right_sq"]) / n
        assert abs(tail["signed"]) <= bound + 1e-9
        tail["cauchy_radius"] = bound
    return {"N": n, "U": cutoff(n), "moduli": moduli, "values": {k: summarize(v) for k,v in data.items()},
            "proper_prime_power_dyad": sparse_power_energy(n, mu, mangoldt, w, moduli),
            "tail_by_G": {str(G): {k: summarize(v) for k,v in t.items()} for G,t in tails.items()},
            "max_fixed_product_sieve_ratio": summarize(max_ratio), "fixed_products": fixed_rows,
            "selected_duality_error": float(format(max_shifted_error, ".3g")),
            "max_mobius_reconstruction_error": float(format(max_expansion_error, ".3g")),
            "max_completion_reconstruction_error": float(format(max_component_error, ".3g"))}


def prime_obstruction(n, integral):
    Q = isqrt(n)
    assert Q*Q == n
    two_q = 2*Q
    mu, mangoldt = sieve(two_q)
    U = cutoff(n)
    energy = 0.0
    ratios = []
    for q in range((4*Q + 4)//5, 9*Q//10 + 1):
        if len(divisors(q)) != 2:
            continue
        T = n/q
        from_a = from_v = formula_a = formula_v = 0.0
        for l in range(1, ceil(T*9/16)):
            w = weight(l/T)
            if not w:
                continue
            assert U < l < q
            for a1 in divisors(l):
                for v in divisors(l//a1):
                    if v > U:
                        from_a -= w * mu[a1] * mangoldt[v]
            from_v += w*log(q)*sum(mu[a] for a in divisors(l) if a > U)
            formula_a -= w*mangoldt[l]
            formula_v -= w*log(q)*sum(mu[a] for a in divisors(l) if a <= U)
        close(from_a, formula_a)
        close(from_v, formula_v)
        amplitude = from_a + from_v
        energy += (q - 1)*amplitude**2
        ratios.append(-amplitude/(T*integral))
    assert ratios
    return {"N": n, "prime_count": len(ratios), "energy_times_logN_over_N_sq": summarize(energy*log(n)/n**2),
            "min_minus_A_over_T_integral": summarize(min(ratios)),
            "max_minus_A_over_T_integral": summarize(max(ratios))}


# Affine forms in (alpha, lambda, p, level); beta=1/2+lambda-alpha, gamma=1/2-lambda.
# A form (a,b,c,d,e) is a*x+b*y+c*z+d*t+e. All vertex operations use rationals.
def add(*rows):
    return tuple(map(sum, zip(*rows)))


def scale(n, row):
    return tuple(n * a for a in row)


def sub(first, second):
    return add(first, scale(-1, second))


ONE = (0, 0, 0, 0, 1)
ALPHA, LAM, SPEED, LEVEL = [tuple(int(j == i) for j in range(5)) for i in range(4)]
HALF = scale(F(1, 2), ONE)
ZERO = scale(0, ONE)
V = F(15, 64)
DOMAIN = [sub(ALPHA, scale(V, ONE)), sub(add(HALF, LAM), add(ALPHA, scale(V, ONE))),
          LAM, sub(HALF, LAM), sub(SPEED, LAM), sub(add(HALF, LAM), SPEED),
          LEVEL, sub(HALF, LEVEL)]


def integer_plane(row):
    from math import lcm
    factor = lcm(*(F(x).denominator for x in row))
    values = tuple(int(factor*x) for x in row)
    common = gcd(*values)
    if not common:
        return None
    orientation = 1 if next(x for x in values if x) > 0 else -1
    return tuple(orientation * x // common for x in values)


def determinant(matrix):
    a, b, c, d = matrix
    # Expand in the first two rows. The six complementary minors have signs +-++-+.
    return sum(sign*(a[i]*b[j]-a[j]*b[i])*(c[k]*d[l]-c[l]*d[k])
               for i,j,k,l,sign in [(0,1,2,3,1), (0,2,1,3,-1), (0,3,1,2,1),
                                     (1,2,0,3,1), (1,3,0,2,-1), (2,3,0,1,1)])


def vertices(planes, constraints):
    points = set()
    boundaries = sorted({integer_plane(row) for row in planes} - {None})
    for rows in combinations(boundaries, 4):
        det = determinant([row[:4] for row in rows])
        if not det:
            continue
        numerators = [determinant([row[:j]+(-row[-1],)+row[j+1:4] for row in rows]) for j in range(4)]
        sign = 1 if det > 0 else -1
        if all(sign*(sum(row[i]*numerators[i] for i in range(4))+row[4]*det) >= 0 for row in constraints):
            points.add(tuple(F(x, det) for x in numerators))
    return points


def envelopes(point):
    a, lam, p, k = point
    speed = p + max(0, p - F(1,2))
    prices = {}
    for retained in (False, True):
        name = "retained" if retained else "expanded"
        gain = k if retained else max(0, k-lam)
        elementary = min(2*lam-gain, speed-2*gain)
        prices[name+"_unconditional"] = 1 + elementary/2
        prices[name+"_RH"] = 1 + min(elementary, speed+p-a-gain)/2
        character_bound = 1 + max(lam-gain, 2*lam-a)/2
        prices[name+"_Dirichlet_GRH"] = min(prices[name+"_RH"], character_bound)
    return prices


def coords(point):
    a, lam, p, k = point
    return [str(x) for x in (a, F(1, 2)+lam-a, F(1, 2)-lam, p, k)]


def polytope():
    # On each alias and gain branch all five candidates are affine. Their pairwise
    # equality planes partition the domain into cells of linearity of every envelope.
    pts = set()
    aliases = [(ZERO, sub(HALF,SPEED)), (sub(SPEED,HALF), sub(SPEED,HALF))]
    gains = [(LEVEL, []), (ZERO, [sub(LAM,LEVEL)]),
             (sub(LEVEL,LAM), [sub(LEVEL,LAM)])]
    for (alias, alias_region), (gain, gain_region) in product(aliases, gains):
        domain = DOMAIN + [alias_region] + gain_region
        speed = add(SPEED, alias)
        candidates = [sub(scale(2,LAM),gain), sub(speed,scale(2,gain)),
                      sub(add(speed,SPEED),add(ALPHA,gain)),
                      sub(LAM,gain), sub(scale(2,LAM),ALPHA)]
        planes = [sub(left,right) for left,right in combinations(candidates,2)]
        pts.update(vertices(domain+planes, domain))
    records = {}
    for key in envelopes(next(iter(pts))):
        series = [(envelopes(point)[key], point) for point in pts]
        lo, hi = min(series), max(series)
        records[key] = {"min": str(lo[0]), "at_min": coords(lo[1]),
                        "max": str(hi[0]), "at_max": coords(hi[1])}
    for key, ans in records.items():
        assert ans["max"] == ("177/128" if "Dirichlet" in key else "3/2"), (key, ans)
        assert F(ans["min"]) < 1
    # Does a full dyad admit a speed in the (closed) small-speed RH window?
    window_domain = DOMAIN + [sub(ALPHA, scale(2,SPEED))]
    feasible = vertices(window_domain, window_domain)
    long_a = max(pt[0] for pt in feasible)
    long_v = max(F(1,2)+pt[1]-pt[0] for pt in feasible)
    assert long_a == 1-2*V and long_v == F(1,2)-V/2
    # beta >= 1/2 is lambda >= alpha. The strict long-prime region has this closure.
    long_domain = DOMAIN + [sub(LAM,ALPHA)]
    long_vertices = vertices(long_domain, long_domain)
    retained_excess = max(k-a for a,lam,p,k in long_vertices)
    expanded_excess = max(k-a-lam for a,lam,p,k in long_vertices)
    assert (retained_excess, expanded_excess) == (F(17,64), F(1,32))
    samples = [(F(1,4),F(0),F(1,2),F(0)),
               (F(1,4),F(0),F(1,2),F(1,8)),
               (F(33,64),F(1,4),F(1,4),F(0)),
               (V,F(1,4),F(1,2),F(1,2)),
               (F(1,4),F(1,8),F(3,8),F(3,8)),
               (F(33,64),F(1,4),F(5,8),F(3,8)),
               (F(1,4),F(0),F(1,8),F(3,8))]
    for point in samples:
        assert all(sum(x*y for x,y in zip(row, point+(1,))) >= 0 for row in DOMAIN)
    assert envelopes(samples[-1])["expanded_unconditional"] == F(11,16)
    return {"v": str(V), "coordinates": ["alpha","beta","gamma","p","level"],
            "feasible_arrangement_vertices": len(pts), "extrema": records,
            "max_alpha_for_p_le_alpha_over_2": str(long_a),
            "max_beta_for_p_le_alpha_over_2": str(long_v),
            "long_prime_max_level_excess_on_closed_raw_domain":
                {"retained":str(retained_excess), "expanded":str(expanded_excess)},
            "samples": [{"point": coords(pt), "bounds": {k: str(v) for k,v in envelopes(pt).items()}}
                        for pt in samples]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="recompute and compare with results.json")
    args = parser.parse_args()
    integral = mass(4096)
    close(integral, mass(8192), 2e-14)
    result = {"unit_projection": projection_checks(), "long_prime_level_guards": long_prime_guards(),
              "principal_progression_identities": principal_progressions(), "integral_w": summarize(integral),
              "physical": [physical(n, integral) for n in (256, 448, 512, 1024)],
              "prime_modulus_obstruction": [prime_obstruction(q*q, integral) for q in (64,128,256,512,1024)],
              "polytope": polytope()}
    path = Path(__file__).resolve().with_name("results.json")
    if args.verify:
        expected = json.loads(path.read_text())
        def check(got, want):
            if isinstance(got, dict):
                assert got.keys() == want.keys()
                for k in got:
                    check(got[k], want[k])
            elif isinstance(got, list):
                assert len(got) == len(want)
                for x,y in zip(got, want):
                    check(x,y)
            elif isinstance(got, float):
                assert isclose(got, want, abs_tol=3e-8, rel_tol=2e-10), (got, want)
            else:
                assert got == want, (got, want)
        check(result, expected)
        print("Verified unit fibers, physical decompositions, fixed-product bounds, prime rows and rational vertices.")
    else:
        path.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
