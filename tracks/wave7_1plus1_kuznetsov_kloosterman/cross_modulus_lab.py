#!/usr/bin/env python3
"""AA1 finite DFI and cyclotomic certificates, with floating-point Vaughan diagnostics."""
import argparse
import cmath
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
import hashlib
import json
from math import exp, fsum, gcd, isqrt, lcm, log, pi, sqrt
from pathlib import Path


@cache
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


@cache
def mobius(n):
    factors = 0
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            factors += 1
        p += 1
    return (-1) ** (factors + (n > 1))


@cache
def ram(q, k):
    return sum(d * mobius(q // d) for d in divisors(gcd(q, k)))


def prime_bases(n):
    base = [0] * (n + 1)
    composite = bytearray(n + 1)
    for p in range(2, n + 1):
        if composite[p]:
            continue
        for j in range(2*p, n + 1, p):
            composite[j] = 1
        a = p
        while a <= n:
            base[a] = p
            a *= p
    return base


@cache
def omega_square(z):
    """Piecewise polynomial sample in t². Thus even nonsquare targets stay rational."""
    y = 256*z
    return (y-81)**2 * (225-y)**2 / 72**4 if 81 < y < 225 else F(0)


def sample(n, v):
    return omega_square(F(v*v, n))


def hplus_over_qroot(n, q):
    return sum((sample(n, v)/v for v in range(q, isqrt(n)+1, q)), F(0))


def reverse_over_qroot(n, q, k):
    # Nonzero terms require v < 2|k|/sqrt(N). Round the bound outwards.
    return -sum((omega_square(F(k*k, n*v*v))/v
                 for v in range(q, 2*abs(k)//isqrt(n)+1, q)), F(0))


def end_sample(n, a, eta):
    z = F(32*(2*a-n), 31*n)/eta
    return (1-z*z)**2 if abs(z) < 1 else F(0)


def digest_add(digest, record):
    digest.update((json.dumps(record, separators=(',', ':')) + '\n').encode())


def dfi_checks():
    digest = hashlib.sha256()
    cases = []
    normalized_forms = 0
    nonempty_off = 0
    for n in (36, 50, 64, 90, 100, 144, 200, 256):
        qmax = isqrt(n)
        norm = sum(sample(n, b) for b in range(1, qmax+1))
        assert norm > 0
        hp = [F(0)] + [hplus_over_qroot(n, q) for q in range(1, qmax+1)]
        shifts = {}
        reverse_mass = {}
        for k in range(-n, n+1):
            lhs = sum(ram(q, k)*hp[q] for q in range(1, qmax+1))
            rhs = norm if k == 0 else sum(sample(n, b) for b in divisors(abs(k)))
            assert lhs == rhs, (n, k, lhs, rhs)
            if abs(k) not in reverse_mass:
                reverse_mass[abs(k)] = sum(ram(q, k)*reverse_over_qroot(n, q, k)
                                           for q in range(1, 2*abs(k)//qmax+1))
            assert lhs+reverse_mass[abs(k)] == (norm if k == 0 else 0)
            shifts[k] = lhs
            digest_add(digest, [n, k, str(lhs)])
        base = prime_bases(n)
        widths = [F(1, 2), F(1, 4), F(1, 7), F(1, 2*qmax)]
        records = []
        for eta in widths:
            supported = [(a, end_sample(n, a, eta)) for a in range(n+1) if end_sample(n, a, eta)]
            maxshift = max(abs(a+b-n) for a, _ in supported for b, _ in supported)
            assert maxshift < eta*n
            tests = 0
            for q in range(1, 2*qmax+3):
                if q*q < 4*eta*eta*n:
                    continue
                for k in range(-maxshift, maxshift+1):
                    assert reverse_over_qroot(n, q, k) == 0, (n, eta, q, k)
                    tests += 1
            # Each key multiplies log(p) log(r). No logarithms or numerical
            # tolerances enter this comparison of ordered Lambda-endpoint sums.
            diagonal, circle, off = defaultdict(F), defaultdict(F), defaultdict(F)
            endpoints = [(a, w) for a, w in supported if base[a]]
            for a, wa in endpoints:
                for b, wb in endpoints:
                    k = a+b-n
                    key = tuple(sorted((base[a], base[b])))
                    circle[key] += wa*wb*shifts[k]/norm
                    if k == 0:
                        diagonal[key] += wa*wb
                    else:
                        for d in range(1, qmax+1):
                            if k % d == 0:
                                off[key] += wa*wb*sample(n, d)/norm
            for key in sorted(set(circle) | set(off) | set(diagonal)):
                assert diagonal[key] == circle[key]-off[key], (n, eta, key)
                digest_add(digest, [n, str(eta), key, str(circle[key]), str(off[key])])
            if 4*eta*eta*n <= 1:
                assert not any(off.values())
            normalized_forms += 1
            nonempty_off += bool(any(off.values()))
            records.append(dict(eta=str(eta), max_abs_shift=maxshift, reverse_checks=tests,
                                nonzero_off_coefficients=sum(bool(x) for x in off.values())))
        cases.append(dict(N=n, normalization_sum=str(norm), shifts=len(shifts), widths=records))
    # At eta=1/Q the implicit constant does not imply a zero off-diagonal.
    assert end_sample(100, 53, F(1, 10)) > 0 and sample(100, 6) > 0
    assert prime_bases(100)[53] == 53 and 53+53-100 == 6
    return dict(cases=cases, normalized_symbolic_checks=normalized_forms,
                checks_with_nonzero_off_mass=nonempty_off, exact_sha256=digest.hexdigest(),
                width_counterexample=dict(N=100, eta="1/10", m=53, n=53, b=6))


@cache
def units(q):
    return tuple(x for x in range(q) if gcd(x, q) == 1)


def inv(x, q):
    return pow(x, -1, q)


def poly_reduce(poly, monic):
    a = poly.copy()
    for i in range(len(a)-1, len(monic)-2, -1):
        c = a[i]
        if c:
            for j, b in enumerate(monic):
                a[i-len(monic)+1+j] -= c*b
    return a[:len(monic)-1]


@cache
def cyclotomic(n):
    # Divide X^n-1 successively by the monic Phi_d for d|n, d<n.
    a = [-1] + [0]*(n-1) + [1]
    for d in divisors(n)[:-1]:
        p = cyclotomic(d)
        quotient = [0]*(len(a)-len(p)+1)
        for j in reversed(range(len(quotient))):
            quotient[j] = c = a[j+len(p)-1]
            for t, coeff in enumerate(p):
                a[j+t] -= c*coeff
        assert not any(a)
        a = quotient
    return a


def literal_hist(p, r, i, j, ell, n):
    L = lcm(p, r)
    a, b = L//p, L//r
    out = [0]*L
    for m in range(L):
        left = [a*(i[0]*x+i[1]*(n-m*i[2])*inv(x, p)) for x in units(p)]
        right = [b*(j[0]*y+j[1]*(n-m*j[2])*inv(y, r)) for y in units(r)]
        for u in left:
            for v in right:
                out[(u-v+ell*m) % L] += 1
    return out


def fibre_hist(p, r, i, j, ell, n):
    L = lcm(p, r)
    a, b = L//p, L//r
    out = [0]*L
    for u in units(p):
        for v in units(r):
            if (ell-a*i[1]*i[2]*u+b*j[1]*j[2]*v) % L == 0:
                out[(a*(i[0]*inv(u, p)+n*i[1]*u)-b*(j[0]*inv(v, r)+n*j[1]*v)) % L] += L
    return out


def unit_solutions(c, t, q):
    d = gcd(c, q)
    if t % d:
        return ()
    period = q//d
    start = (t//d * inv(c//d, period)) % period
    return (x for x in range(start, q, period) if gcd(x, q) == 1)


def lift_hist(p, r, i, j, ell, n):
    L = lcm(p, r)
    a, b = L//p, L//r
    out = [0]*L
    for u in units(p):
        z = a*i[1]*i[2]*u-ell
        if z % b:
            continue
        for v in unit_solutions(j[1]*j[2], z//b, r):
            phase = a*(i[0]*inv(u, p)+n*i[1]*u)-b*(j[0]*inv(v, r)+n*j[1]*v)
            out[phase % L] += L
    return out


def coprime_hist(p, r, i, j, ell, n):
    # Separate one-modulus G factors in their own exponent coordinates.
    def local(q, ind, t):
        return [(ind[0]*inv(u, q)+n*ind[1]*u) % q
                for u in unit_solutions(ind[1]*ind[2], t, q)]
    left = local(p, i, ell*inv(r, p))
    right = local(r, j, -ell*inv(p, r))
    out = [0]*(p*r)
    for x in left:
        for y in right:
            out[(r*x-p*y) % (p*r)] += p*r
    return out


def correlation_checks():
    pairs = [(1, 1), (1, 5), (2, 3), (3, 5), (5, 7), (7, 11), (3, 3), (5, 5),
             (7, 7), (4, 6), (6, 9), (8, 12), (4, 8), (6, 10), (9, 15), (8, 9)]
    digest = hashlib.sha256()
    strata = []
    examples = []
    for p, r in pairs:
        L = lcm(p, r)
        count = nonzero = 0
        packets = [((2, 1, -1), (3, 1, 2), 100), ((1, 1, 1), (1, 1, 1), 144),
                   ((0, 1, p), (2, 0, 1), 98), ((0, 0, 1), (0, 0, 1), 100),
                   ((-2, 2, 3), (1, -3, 2), 2*p*r), ((2, 1, p), (1, 1, 1), 128)]
        saved = False
        for i, j, n in packets:
            for ell in range(-L//2, -L//2+L):
                f = fibre_hist(p, r, i, j, ell, n)
                assert f == lift_hist(p, r, i, j, ell, n)
                if gcd(p, r) == 1:
                    assert f == coprime_hist(p, r, i, j, ell, n)
                coeffs = poly_reduce(f, cyclotomic(L))
                assert coeffs == poly_reduce(literal_hist(p, r, i, j, ell, n), cyclotomic(L))
                digest_add(digest, [p, r, i, j, n, ell, coeffs])
                count += 1
                nonzero += bool(any(coeffs))
                if not saved and any(coeffs) and ell != 0:
                    examples.append(dict(p=p, r=r, i=i, j=j, ell=ell, N=n, coefficients=coeffs))
                    saved = True
        strata.append(dict(p=p, r=r, gcd=gcd(p, r), period=L, comparisons=count, nonzero=nonzero))
    witnesses = []
    for p, r, i, j, ell, n, scalar, exponent in [
        (3, 5, (1, 1, 1), (1, 1, 1), 1, 30, 15, 4),
        (3, 5, (1, 1, 1), (1, 1, 1), 0, 30, 0, 0),
        (4, 6, (0, 1, 2), (0, 1, 3), 0, 12, 48, 0),
    ]:
        L = lcm(p, r)
        expected = [0]*L
        expected[exponent] = scalar
        actual = poly_reduce(literal_hist(p, r, i, j, ell, n), cyclotomic(L))
        assert actual == poly_reduce(expected, cyclotomic(L))
        witnesses.append(dict(p=p, r=r, i=i, j=j, ell=ell, N=n, scalar=scalar,
                              exponent=exponent, period=L, coefficients=actual))
    return dict(strata=strata, exact_examples=examples, exact_sha256=digest.hexdigest(),
                sign_and_common_denominator_witnesses=witnesses)


def bump(x):
    return exp(1-1/(1-x*x)) if abs(x) < 1 else 0.0


def vaughan_block(n, M, K, eta):
    Q = sqrt(n)
    # M and K are lower dyadic endpoints; use all m,k in [M,2M), [K,2K).
    cutoff = int(n**(1/5))
    base = prime_bases(n)
    prime_weights = [log(p) if p else 0.0 for p in base]
    w = [bump((a/n-0.5)/(0.49*eta)) for a in range(n+1)]
    beta = {k: fsum(prime_weights[v] for v in divisors(k) if v > cutoff) for k in range(K, 2*K)}
    endpoint = [(a, la*w[a]) for a, la in enumerate(prime_weights) if la and w[a]]
    norm = fsum(bump((b/Q-0.75)/0.22) for b in range(1, isqrt(n)+1))
    cstar = Q/norm
    alpha = [mobius(m) if m > cutoff else 0 for m in range(M, 2*M)]
    v = [bump(2*(m-M)/M-1) for m in range(M, 2*M)]
    am = fsum(vv*aa*aa for vv, aa in zip(v, alpha))
    coefficients = []
    rows = []
    moduli = []
    direct = []
    contraction_error = 0.0
    for q in range(1, isqrt(n)+1):
        if q < 2*eta*Q or q <= Q/2:
            continue
        nu = fsum(Q/b*bump((b/Q-0.75)/0.22) for b in range(q, isqrt(n)+1, q))
        if not nu:
            continue
        # Aggregate Lambda(n)w(n/N) by residue, then contract all s. The
        # exact Y1 contraction is q*c_q. This is the real physical row F_q.
        classes = [0.0]*q
        for t, wt in endpoint:
            classes[t % q] += wt
        shifted = [fsum(wt*ram(q, (n-a-t) % q) for t, wt in enumerate(classes))
                   for a in range(q)]
        inner = [q*cstar/n * fsum(bk*w[m*k]*shifted[(m*k) % q]
                                  for k, bk in beta.items() if m*k <= n)
                 for m in range(M, 2*M)]
        rows.append(inner)
        coefficients.append(nu/q)
        moduli.append(q)
        # Independent additive-circle evaluation of the signed physical block.
        # No Ramanujan sums or q*s-contraction normalization enter this reference.
        phases = [cmath.exp(2j*pi*t/q) for t in range(q)]
        left = [0.0]*q
        for m, vm, aa in zip(range(M, 2*M), v, alpha):
            for k, bk in beta.items():
                if m*k <= n:
                    left[(m*k) % q] += vm*aa*bk*w[m*k]
        products = []
        for a in units(q):
            la = sum(wt*phases[(a*t) % q] for t, wt in enumerate(left))
            ra = sum(wt*phases[(a*t) % q] for t, wt in enumerate(classes))
            products.append(phases[(-a*n) % q]*la*ra)
        direct.append(cstar/n*nu*sum(products))
        # Test the uncontracted Kloosterman pair on a modulus from each block.
        if len(rows) == 1:
            t = endpoint[len(endpoint)//2][0]
            target = n-(M+1)*(K+1)
            def kl(s, h):
                return sum(phases[(s*z+h*inv(z, q)) % q] for z in units(q))
            contraction_error = abs(sum(kl(-t, -s)*kl(s, target) for s in range(q))/q
                                    - ram(q, (target-t) % q))
            assert contraction_error < 1e-8
    assert len(moduli) > 1 and am > 0
    combined = [fsum(c*row[m] for c, row in zip(coefficients, rows)) for m in range(M)]
    B = fsum(vv*aa*value for vv, aa, value in zip(v, alpha, combined))
    cross = fsum(vv*value**2 for vv, value in zip(v, combined))
    same_q = fsum(c*c*fsum(vv*value**2 for vv, value in zip(v, row))
                  for c, row in zip(coefficients, rows))
    old_a = am*fsum(coefficients)
    old_d = fsum(c*fsum(vv*value**2 for vv, value in zip(v, row))
                 for c, row in zip(coefficients, rows))
    old, new = sqrt(old_a*old_d), sqrt(am*cross)
    discrepancy = abs(B-sum(direct))
    assert abs(B) > 1e-10 and abs(B) <= new*(1+1e-12) and new <= old*(1+1e-12)
    assert discrepancy < 1e-8*(1+abs(B))
    return dict(N=n, M=M, K=K, eta=eta, U=cutoff, V=cutoff, q_first=min(moduli),
                q_last=max(moduli), modulus_count=len(moduli), prime_power_endpoint_count=len(endpoint),
                signed_B=B, m_energy=am, cross_energy=cross, same_modulus_energy=same_q,
                distinct_modulus_energy=cross-same_q, y1_A=old_a, y1_D=old_d, y1_bound=old,
                cross_bound=new, ratio=new/old, additive_circle_abs_error=discrepancy,
                kloosterman_contraction_abs_error=contraction_error)


def run():
    blocks = [vaughan_block(n, m, k, eta) for n, m, k, eta in [
        (256, 4, 16, 0.25), (256, 8, 8, 0.25), (256, 16, 4, 0.25),
        (4096, 16, 64, 0.25), (4096, 32, 32, 0.25), (4096, 64, 16, 0.25),
        (8192, 32, 64, 0.125), (8192, 64, 32, 0.125), (16384, 64, 64, 0.2)]]
    return dict(schema=1, dfi=dfi_checks(), correlation=correlation_checks(), vaughan=blocks)


def compare(reference, current):
    if isinstance(reference, dict):
        assert reference.keys() == current.keys()
        for key in reference:
            compare(reference[key], current[key])
    elif isinstance(reference, list):
        assert len(reference) == len(current)
        for a, b in zip(reference, current):
            compare(a, b)
    elif isinstance(reference, float):
        assert abs(reference-current) <= 1e-9*(1+abs(reference))
    else:
        assert reference == current


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--verify', action='store_true', help='recompute and check results.json')
    group.add_argument('--write', action='store_true', help='recompute the certificate file')
    args = parser.parse_args()
    if not __debug__:
        parser.error("verification requires Python with assertions enabled")
    result = run()
    path = Path(__file__).with_name('results.json')
    if args.write:
        path.write_text(json.dumps(result, indent=2, allow_nan=False)+'\n')
    else:
        compare(json.loads(path.read_text()), json.loads(json.dumps(result, allow_nan=False)))
    print(f"{len(result['dfi']['cases'])} DFI targets, "
          f"{sum(s['comparisons'] for s in result['correlation']['strata'])} exact correlations, "
          f"{len(result['vaughan'])} physical Type-II blocks")


if __name__ == '__main__':
    main()
