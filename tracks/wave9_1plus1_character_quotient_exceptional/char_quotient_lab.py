#!/usr/bin/env python3
"""Exact finite Dirichlet character checks and rational exponent certificates."""
import argparse
import json
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt, lcm
from pathlib import Path

RESULTS = Path(__file__).with_name("results.json")


def require(statement, context):
    if not statement:
        raise ArithmeticError(context)


@cache
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


@cache
def units(q):
    return tuple(a for a in range(q) if gcd(a, q) == 1)


@cache
def phi(q):
    return len(units(q))


def characters(q):
    """Extend phases to one cyclic factor of the finite unit group at a time."""
    m = phi(q)
    group = units(q)
    rows = [{1 % q: 0}]
    while len(rows[0]) < m:
        subgroup = rows[0]
        g = next(a for a in group if a not in subgroup)
        powers = [1 % q]
        end = g
        while end not in subgroup:
            powers.append(end)
            end = end * g % q
        extended = []
        for row in rows:
            for x in range(m):
                if (len(powers) * x - row[end]) % m == 0:
                    extended.append({
                        a * b % q: (phase + i * x) % m
                        for a, phase in row.items()
                        for i, b in enumerate(powers)
                    })
        rows = extended
    require(len(rows) == m, ("character count", q))
    for row in rows:
        require(all(row[a*b % q] == (row[a] + row[b]) % m
                    for a in group for b in group), ("multiplicativity", q))
    result = [tuple(row[a] for a in group) for row in rows]
    require(len(set(result)) == m, ("duplicate character", q))
    return result


def primitive(q, row):
    for d in divisors(q):
        fibers = {}
        for a, phase in zip(units(q), row):
            b = a % d
            if phase != fibers.setdefault(b, phase):
                break
        else:
            require(set(fibers) == set(units(d)), ("unit reduction", q, d))
            return d, tuple(F(fibers[b], phi(q)) for b in units(d))
    raise ArithmeticError(("no conductor", q))


@cache
def cyclotomic(n):
    coeff = [-1] + [0] * (n-1) + [1]
    for d in divisors(n)[:-1]:
        fac = cyclotomic(d)
        quotient = [0] * (len(coeff)-len(fac)+1)
        for i in range(len(quotient)-1, -1, -1):
            k = coeff[i+len(fac)-1]
            quotient[i] = k
            if k:
                for j, a in enumerate(fac):
                    coeff[i+j] -= k*a
        require(not any(coeff), ("non-exact polynomial division", n, d))
        coeff = quotient
    return tuple(coeff)


def cyclotomic_model(q):
    """Injective zero test on the bounded differences used by this lab."""
    length = lcm(q, phi(q))
    pol = cyclotomic(length)
    degree = len(pol)-1
    require(degree == phi(length), ("cyclotomic degree", q))
    monomial = [1] + [0] * (degree-1)
    height = 1
    for _ in range(length):
        height = max(height, max(map(abs, monomial)))
        top = monomial[-1]
        monomial = [0] + monomial[:-1]
        if top:
            for j in range(degree):
                monomial[j] -= top * pol[j]
    require(monomial == [1] + [0]*(degree-1), ("root period", q))
    # Gram: q*m² monomials, and q*m for its integer RHS.
    # A squared Gauss sum has m² monomials; its predicted RHS is <= m².
    bound = height * (q*phi(q)**2 + q*phi(q) + 2*phi(q)**2)
    bits = (4*max(bound, max(map(abs, pol)))+4).bit_length()
    base = 1 << bits
    modulus = 0
    for a in reversed(pol):
        modulus = modulus*base + a
    # A remainder of degree < degree with coefficients <= bound has
    # absolute value at base <= bound*(base**degree-1)/(base-1).
    require(bound*(base**degree-1) < modulus*(base-1), ("packing bound", q))
    roots = [1]
    for _ in range(1, length):
        roots.append(roots[-1]*base % modulus)
    require(roots[-1]*base % modulus == 1, ("packed root", q))
    return length, modulus, roots, bits


def squarefree(n):
    return all(n % (a*a) for a in range(2, 1+isqrt(n)))



def induced_gauss_square(q, d, n):
    t = q//gcd(q, n)
    if t % d or gcd(t//d, d) != 1 or not squarefree(t//d):
        return 0
    return (phi(q)//phi(t))**2*d


def finite_certificate(q):
    group, m = units(q), phi(q)
    rows = characters(q)
    primitives = {r: primitive(q, r) for r in rows}
    length, modulus, roots, bits = cyclotomic_model(q)
    gauss, adjoints, norms = [], [], []
    for row in rows:
        gs, bars, squared = [], [], []
        for n in range(q):
            powers = [(v*(length//m)-a*n*(length//q)) % length for a, v in zip(group, row)]
            g = sum(roots[k] for k in powers) % modulus
            bar = sum(roots[-k % length] for k in powers) % modulus
            square = induced_gauss_square(q, primitives[row][0], n)
            require(0 <= square <= m*m and g*bar % modulus == square % modulus,
                    ("primitive Gauss reduction", q, row, n))
            gs.append(g)
            bars.append(bar)
            squared.append(square)
        gauss.append(gs)
        adjoints.append(bars)
        norms.append(squared)
    indices = {row:i for i,row in enumerate(rows)}
    principal_pairs = 0
    coefficient_checks = 0
    for i, a in enumerate(rows):
        d1, p1 = primitives[a]
        for j, b in enumerate(rows):
            d2, p2 = primitives[b]
            product = tuple((x+y) % m for x, y in zip(a, b))
            d, _ = primitives[product]
            inverse = d1 == d2 and all((x+y).denominator == 1 for x, y in zip(p1, p2))
            require((d == 1) == inverse and lcm(d1, d2) % d == 0, ("primitive product", q,i,j))
            principal_pairs += (d == 1)
            gram = sum(x*y for x, y in zip(gauss[i], adjoints[j])) % modulus
            rhs = q*m if i == j else 0
            char_gram = q * sum(roots[((x-y)*(length//m)) % length] for x,y in zip(a,b))
            require(gram == char_gram % modulus == rhs % modulus, ("pairwise Parseval", q,i,j))
            ell = lcm(d1,d2)
            admissible = all(squarefree(ell//v) and gcd(ell//v,v) == 1 for v in (d1,d2))
            tail = q//ell
            survives = admissible and squarefree(tail) and gcd(tail,ell) == 1
            l = indices[product]
            tau_pair = norms[i][1 % q] * norms[j][1 % q]
            for n in range(1,q+1):
                # Compare squared numerators at q, before the common phi(q)^4 denominator.
                v = n % q
                direct = tau_pair * norms[l][v]
                local = (d1*d2*induced_gauss_square(ell,d,n)*induced_gauss_square(tail,1,n)
                         if survives else 0)
                require(direct == local, ("fixed/free local factors",q,i,j,n))
                coefficient_checks += 1
    if q == 5:
        # quartic character is different from its conjugate but its self Gram is 20.
        a = next(r for r in rows if 1 in r)
        require(any(2*v % m for v in a), "quartic character")
    if q == 3:
        i = rows.index((0, 0))
        j = rows.index((0, 1))
        # With the sixth root z, z - z^(-1) represents i*sqrt(3).
        imaginary_sqrt_three = (roots[1] - roots[-1]) % modulus
        require(imaginary_sqrt_three != 0, "nonzero quadratic phase")
        cross = [gauss[i][n] * adjoints[j][n] % modulus for n in range(q)]
        require(cross == [0, -imaginary_sqrt_three % modulus, imaginary_sqrt_three],
                "quadratic cross terms at every residue")
        quadratic = (0, 1, -1)
        require(all(quadratic[n] * cross[n] % modulus == -imaginary_sqrt_three % modulus
                    for n in units(q)), "profile aligns the two unit cross terms")
    return dict(q=q, characters=m, primitive_characters=sum(d == q for d,_ in primitives.values()),
                product_pairs=m*m, principal_products=principal_pairs, gram_entries=m*m,
                squared_gauss_values=q*m, local_coefficient_checks=coefficient_checks, root_order=length, packing_base_bits=bits)


def schedule(w):
    f, c, u, k = F(1,2), F(401,100), F(1,18), F(453,100)
    B = 1/w
    margins = dict(
        relative_repulsion=B-c-k, intermediate=(B-c)*u-f/2,
        bulk=(B-F(501,100))/5-f/2, completion=1-3*f/2,
        moderate_excess=1/(w*f)-8, optimized_width=B-(6+5*f))
    require(all(v > 0 for v in margins.values()), ("budget", w))
    return dict(width=str(w), B=str(B), conductor_cut=str(w*f),
                pre_slack_exponent=str(1-w*min(f,1-f)),
                margins={a:str(v) for a,v in margins.items()})


def arithmetic_certificates():
    pairs = [(136,1009),(143,1098),(129,1177),(118,1271),
             (114,1377),(118,1464),(131,1374),(153,1249),
             (185,1141),(229,1047),(287,967),(337,897),
             (372,835),(395,784),(420,738),(414,704)]
    products = [F(a*b, 10**6) for a,b in pairs]
    worst = max(products)
    weighted = worst*(1+F(2,10**5))**2
    margin = F(6601,10000)-F(20797,10000)*F(311,1000)-F(1,10**9)
    require(weighted < F(311,1000) and margin > F(1,100), "Li finite arithmetic")
    e = F(1,10000)
    c = F(401,100)
    checks = [(2+e)*(2+3*e) < c, (2+e)*(F(3,2)+F(1,200))/(1-F(6,18)) < F(453,100),
              (2+e)*(2+F(1,200))/(1-F(6,18)) < F(61,10),
              (2+3*e)*3/(1+F(1,5)) < F(501,100),
              F(9569,10000) < F(957,1000) < F(96,100),
              F(113,120) < F(471,500), F(7,10)<F(18,25)<F(19,24),
              1-1/F(10,3)==F(7,10), 1-1/F(25,7)==F(18,25),
              1-1/F(17)==F(16,17)]
    require(all(checks), "rational bounds")
    return dict(li=dict(printed_pairs_thousandths=pairs, maximum_case=1+products.index(worst),
                        maximum_product=str(worst), with_two_prefactors=str(weighted),
                        final_margin_after_1e_minus_9=str(margin)),
                density=dict(box_padding=str(e), power_boxes=10000,
                             near_count_power=str(c), split="1/18", small_repulsion="453/100",
                             large_repulsion="61/10", height_derivative_order=40001),
                schedules=[schedule(F(431,5000)),schedule(F(7,60))],
                limiting_effective_exponent="16/17 + epsilon",
                concrete_exponents=["957/1000","471/500"],
                literature_comparison=["7/10","18/25","19/24"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="recompute and byte-compare the certificate")
    args = parser.parse_args()
    rows = [finite_certificate(q) for q in range(1,41)]
    counts = {k:sum(row[k] for row in rows) for k in
              ("characters","primitive_characters","product_pairs","principal_products","gram_entries","squared_gauss_values","local_coefficient_checks")}
    result = dict(arithmetic=arithmetic_certificates(), exact_finite_checks=counts, by_modulus=rows,
                  counterexamples=dict(hermitian="q=5, quartic self Gram 20, character differs from inverse",
                                       interval="q=3, even n in [X/2,X], X=12j+2: cross term i*sqrt(3)",
                                       profile="q=3, quadratic kernel: cross term -i*sqrt(3) at every unit, zero elsewhere"))
    data = (json.dumps(result, indent=2, sort_keys=True)+"\n").encode()
    require(len(data) < 300000, "certificate size")
    if args.verify:
        require(RESULTS.read_bytes() == data, "stored results differ")
    else:
        RESULTS.write_bytes(data)
    print(f"{counts['gram_entries']} exact Gram entries, {counts['product_pairs']} conductor pairs, "
          f"{counts['squared_gauss_values']} individual Gauss norms; {len(data)} bytes")


if __name__ == "__main__":
    main()
