"""Exact certificates for AN5. Standard library only, no numerical zeta zeros."""
import argparse
import json
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd, lcm, prod
from pathlib import Path


@cache
def divisors(n):
    return tuple(j for j in range(1, n + 1) if n % j == 0)


@cache
def mobius(n):
    return 1 if n == 1 else -sum(mobius(d) for d in divisors(n)[:-1])


@cache
def density(n):
    return Q(sum(gcd(n, j) == 1 for j in range(n)), n)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def solve(rows):
    """Gauss-Jordan elimination on [matrix|rhs]; return solution and determinant."""
    matrix = [list(map(Q, row)) for row in rows]
    n = len(matrix)
    det = Q(1)
    for col in range(n):
        pivot = next(i for i in range(col, n) if matrix[i][col])
        if pivot != col:
            matrix[pivot], matrix[col] = matrix[col], matrix[pivot]
            det = -det
        scale = matrix[col][col]
        det *= scale
        matrix[col] = [x / scale for x in matrix[col]]
        for i in range(n):
            if i != col:
                factor = matrix[i][col]
                matrix[i] = [a - factor * b for a, b in zip(matrix[i], matrix[col])]
    return tuple(row[-1] for row in matrix), det


def slacks(b, point):
    v, r, s, p, m, k = point
    return dict(cut=b, cut_max=Q(3, 8)-b, type_I=Q(1, 4)-v, gcd=r,
                multiplier=v-r, sigma=s, speed_gap=p-r-s, speed_top=v/2-p,
                trunc=m, geom=Q(1, 2)-b-m, low_identity=Q(1, 2)-r-m,
                positive=k, local=Q(1, 2)-k, gcd_row=r/2-k, prime_power=v/4-k,
                zero_speed=(v-r)/2-k, critical=(Q(1, 2)-v)/4-k, slow=v/2-p-k,
                high=b/2-k, omitted=2*m-(1-v-b)/2-k)


def check_point(b, point, strict=True):
    vals = slacks(b, point)
    if vals["geom"] == 0:
        vals.pop("omitted")
    require(min(vals.values()) >= 0, (b, point, vals))
    if strict:
        for name in ("cut", "type_I", "gcd", "multiplier", "sigma",
                     "speed_gap", "speed_top", "low_identity", "positive"):
            require(vals[name] > 0, (name, vals))
    return vals


def optima():
    record = {}
    for b in (Q(1, 32), Q(1, 16), Q(1, 8), Q(3, 16), Q(3, 8)):
        # Coordinates (v, rho, sigma, speed, mu, gain).
        active = [[0, 0, 1, 0, 0, 0, 0], [0, -1, -1, 1, 0, 0, 0],
                  [0, 1, 0, 0, 0, -2, 0], [1, 0, 0, -2, 0, -2, 0],
                  [1, 0, 0, 0, 4, -2, 1-b]]
        endpoint = b/2 < Q(1, 24)
        active.append([0, 0, 0, 0, 0, 2, b] if endpoint else [1, 0, 0, 0, 0, 0, Q(1, 4)])
        vertex, det = solve(active)
        check_point(b, vertex, strict=False)
        best = min(b/2, Q(1, 24))
        require(vertex[-1] == best, vertex)
        k = best if endpoint else Q(1, 25)
        v = Q(1, 8)+3*k
        point = v, 2*k, (Q(1, 24)-k)/2, k+Q(1, 24), min((1-v)/4, Q(1, 2)-b), k
        sv = check_point(b, point)
        # A positive dual decomposition of 1/4 - 6k.
        weights = dict(type_I=1, slow=2, speed_gap=2, sigma=2, gcd_row=4)
        require(sum(weights[n]*sv[n] for n in weights) == Q(1, 4)-6*k, weights)
        for h in (Q(1, 1024), Q(1, 65536)):
            gain = best if endpoint else best-h
            v1 = 6*gain+h
            check_point(b, (v1, 2*gain, h/8, 2*gain+h/4, (1-v1-b+2*gain)/4, gain))
        record[str(b)] = dict(supremum=best, attained=endpoint, vertex=vertex,
                              active_matrix=active, determinant=det, dual=weights, witness=point)
    return record


def column_atoms(p):
    return ((1, 1),) if p <= 2 else ((1, -1), (p, p))


def gram_formula(t, u, p, q, lower, upper):
    if t % 2 == 0 or u % 2 == 0:
        return Q(0)
    result = 0
    for d, (i, a), (j, b) in product(divisors(lcm(t, u)), column_atoms(p), column_atoms(q)):
        modulus = lcm(d, i, j)
        result += mobius(d)*a*b*(upper//modulus-(lower-1)//modulus)
    return result / (density(t)*density(u))


def gram_mean(t, u, p, q):
    if t % 2 == 0 or u % 2 == 0:
        return Q(0)
    scale = density(lcm(t, u))/(density(t)*density(u))
    live = [j for j in (p, q) if j > 2]
    for j in set(live):
        count = live.count(j)
        if lcm(t, u) % j == 0:
            scale *= (-1)**count
        else:
            scale *= Q((j-1)**count+(j-1)*(-1)**count, j)
    return scale


def raw_column(t, p, n):
    if gcd(2*n, t) != 1:
        return 0
    c = 1 if p <= 2 else (p if 2*n % p == 0 else 0)-1
    return c/density(t)


def gram_tests():
    cols = [(t, p) for t in (1, 2, 3, 5, 9, 15) for p in (1, 2, 3, 5, 7)
            if p == 1 or t % p != 0]
    periods = intervals = 0
    for (t, p), (u, q) in product(cols, repeat=2):
        period = lcm(t, u, p, q)
        mean = gram_mean(t, u, p, q)
        for start, stop in ((1, period), (5, 4+period), (19, 56), (65, 129)):
            direct = sum(raw_column(t, p, n)*raw_column(u, q, n) for n in range(start, stop+1))
            require(direct == gram_formula(t, u, p, q, start, stop), (t, u, p, q, start))
            if stop-start+1 == period:
                require(direct == period*mean, ("mean", t, u, p, q))
                periods += 1
            intervals += 1
    example = [[gram_mean(t, u, p, q) for u, q in ((5, 3), (3, 5), (1, 3))]
               for t, p in ((5, 3), (3, 5), (1, 3))]
    return dict(columns=len(cols), complete_periods=periods, intervals=intervals, crossed_example=example)


def kernel(y):
    return y*y*(1-y)**2 if 0 < y < 1 else Q(0)


def lattice_tests():
    tests = density_tests = 0
    samples = {}
    for A, ell, d, channel, X in product(range(1, 14), range(1, 10), (1, 2, 3, 6),
                                        (1, 2, 3), (Q(29, 2), Q(51, 4))):
        e = gcd(ell, d)
        h = channel//gcd(channel, e)
        L = ell*h
        # Start with r=ell*k, including the e*k test, before the change k=h*n.
        direct = sum(kernel(Q(k, 1)/(X*h))*(int(gcd(A, ell*k) == 1)-density(ell*k))
                     for k in range(1, int(X*h)+1) if e*k % channel == 0)
        convolution = Q(0)
        approx = Q(0)
        residual = Q(0)
        for j in range(1, max(A, int(X))+1):
            c = mobius(j)*(int(gcd(A, L) == 1 and A % j == 0)
                           - density(L)*int(gcd(j, L) == 1)/j)
            dilates = sum(kernel(j*k/X) for k in range(1, int(X/j)+1))
            convolution += c*dilates
            approx += c*X/(30*j)
            residual += c*(dilates-X/(30*j))
        require(direct == convolution == approx+residual, (A, ell, d, channel, X))
        if (A, ell, d, channel, X) in ((6, 5, 1, 1, Q(29, 2)), (5, 6, 2, 2, Q(29, 2))):
            samples[str((A, ell, d, channel))] = dict(sum=direct, finite_density=approx, residual=residual)
        tests += 1
    for L, n in product(range(1, 25), range(1, 41)):
        actual = density(L)*sum(Q(mobius(j), j) for j in divisors(n) if gcd(j, L) == 1)
        require(actual == density(L*n), (L, n))
        density_tests += 1
    return dict(smooth_lattices=tests, totient_rows=density_tests, samples=samples)


def local(p, x, y, z, G, D, force, flat):
    """Independent valuation enumeration; j=1 represents the complete nonzero tail."""
    total = Q(0)
    for B, E, j in product((0, 1), repeat=3):
        if (G and B) or (force and not (j or (D and E))):
            continue
        selector = (1-Q(1, p) if E or j else 1) if flat else int(not ((D or B) and (E or j)))
        total += (-x)**B*(-y)**E*(z/(1-z) if j else 1)*selector
    return (1-z)*total


def euler_tests():
    count = 0
    for p, x, y, z in product((2, 3, 5, 7), (Q(2, 5), Q(-3, 8)),
                              (Q(1, 7), Q(5, 9)), (Q(1, 3), Q(1, 5))):
        u = Q(1, p)
        require(local(p, x, y, z, 0, 0, False, False) == 1-x-y+x*z, "unit")
        require(local(p, x, y, z, 0, 0, False, True) == (1-x)*(1-z*u-(1-u)*y), "flat")
        count += 2
        generic = 1-u*u-(1-u)*y
        g0 = local(p, x, y, u, 0, 0, False, True)
        g1d1 = x*u*local(p, x, y, u, 1, 1, False, True)
        g1d0 = -x*u*local(p, x, y, u, 1, 0, False, True)
        require(g0+g1d0+g1d1 == (1-x)*generic, "free odd prime")
        require(g0+g1d1 == (1-(1-u)*x)*generic, "unit detector")
        forced = local(p, x, y, u, 0, 0, True, True)+x*u*local(p, x, y, u, 1, 1, True, True)
        require(forced == u*(1-u)*(1-(1-u)*x-y), "forced column")
        require(-g1d0 == x*u*generic, "crossed column")
        count += 4
    # Compare a whole finite Euler product to enumeration of its physical multiplier tuples.
    primes = (2, 3, 5)
    candidates = [prod(p**e for p, e in zip(primes, es)) for es in product((0, 1), repeat=3)]
    ks = [prod(p**e for p, e in zip(primes, es)) for es in product(range(3), repeat=3)]
    global_checks = 0
    for prime, flat in product((1, 2, 3), (False, True)):
        physical = Q(0)
        for g, ell, b in product(candidates, repeat=3):
            if gcd(g, b) != 1:
                continue
            for d in divisors(g):
                if (g//d) % 2 == 0 or (prime > 1 and (g//d) % prime == 0):
                    continue
                for k in ks:
                    if gcd(ell, d)*k % prime:
                        continue
                    selector = density(ell*k) if flat else int(gcd(d*b, ell*k) == 1)
                    physical += Q(mobius(g*b)*mobius(ell)*mobius(d)*selector,
                                  (g*b)**2*ell**3*(g*k)**4)
        factors = []
        for p in primes:
            total = Q(0)
            for G, D, B, E, j in product((0, 1), (0, 1), (0, 1), (0, 1), range(3)):
                if D > G or G+B > 1 or ((p == 2 or p == prime) and G>D):
                    continue
                if p == prime and not (j or D*E):
                    continue
                selector = (1-Q(1, p) if E+j else 1) if flat else int(not ((D+B)*(E+j)))
                total += Q((-1)**(G+B+E+D)*selector, p**(2*(G+B)+3*E+4*(G+j)))
            factors.append(total)
        require(physical == prod(factors), (prime, flat, physical, factors))
        global_checks += 1
    return dict(local_equalities=count, finite_euler_products=global_checks)


def pairs():
    primes = {n for n in range(2, 1025) if len(divisors(n)) == 2}
    for n in range(4, 1025, 2):
        require(any(n-p in primes for p in primes if p < n), n)
    return 511


def stringify(obj):
    if isinstance(obj, Q):
        return str(obj)
    if isinstance(obj, (list, tuple)):
        return [stringify(i) for i in obj]
    if isinstance(obj, dict):
        return {k: stringify(v) for k, v in obj.items()}
    return obj


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--verify", action="store_true")
    group.add_argument("--record", action="store_true")
    args = parser.parse_args()
    result = stringify(dict(power=optima(), gram=gram_tests(), rprime=lattice_tests(),
                            euler=euler_tests(), finite_goldbach=pairs()))
    path = Path(__file__).with_name("results.json")
    if args.record:
        path.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    else:
        require(result == json.loads(path.read_text()), "recorded certificates differ")
    print("Exact checks passed:", result["gram"]["intervals"], "Gram intervals,",
          result["rprime"]["smooth_lattices"], "cofactor lattices,",
          result["euler"]["finite_euler_products"], "finite physical Euler products,",
          len(result["power"]), "optimal vertices.")
