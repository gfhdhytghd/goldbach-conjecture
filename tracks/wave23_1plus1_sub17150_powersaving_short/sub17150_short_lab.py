"""Exact exponent certificates for local smooth moments and masked Goldbach blocks."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
KAPPA = Q(13, 84)
HSTAR = Q(247, 1325)
YSTAR = Q(17, 30)
THETA = HSTAR * YSTAR
V0, V1 = Q(1, 10**9), Q(1, 250000)
CAP = Q(1, 5000000)


def require(test, label):
    if not test:
        raise ValueError(label)


class Linear(dict):
    """Sparse affine form. The empty string indexes the constant."""
    @staticmethod
    def of(value):
        return value if isinstance(value, Linear) else Linear({"": Q(value)})

    def __add__(self, other):
        other = self.of(other)
        out = Linear(self)
        for name, coeff in other.items():
            out[name] = out.get(name, 0) + coeff
        return Linear((k, v) for k, v in out.items() if v)

    __radd__ = __add__

    def __mul__(self, coeff):
        return Linear((k, v * coeff) for k, v in self.items() if v * coeff)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + self.of(other) * (-1)

    def __rsub__(self, other):
        return self.of(other) - self

    def __truediv__(self, coeff):
        return self * Q(1, coeff)


def implies(premises, conclusion):
    """Fourier–Motzkin over Q (also exact over R). Rows are nonnegative.
    Negate the conclusion strictly and test infeasibility by projection.
    """
    rows = [(row, False) for row in premises] + [(conclusion * -1, True)]
    names = {key for row, _ in rows for key in row if key}
    while names:
        def cost(key):
            return (sum(row.get(key, 0) > 0 for row, _ in rows)
                    * sum(row.get(key, 0) < 0 for row, _ in rows), key)
        key = min(names, key=cost)
        names.remove(key)
        positive, negative, keep = [], [], []
        for row, strict in rows:
            c = row.get(key, 0)
            if c:
                (positive if c > 0 else negative).append((row / abs(c), strict))
            else:
                keep.append((row, strict))
        for hi, sh in positive:
            for lo, sl in negative:
                keep.append((hi + lo, sh or sl))
        unique = {}
        for row, strict in keep:
            label = tuple(sorted((key, val) for key, val in row.items() if val))
            unique[label] = unique.get(label, False) or strict
        rows = [(Linear(row), strict) for row, strict in unique.items()]
    return any(row.get("", 0) < 0 or (strict and not row.get("", 0))
               for row, strict in rows)


def universal():
    h, t, e, R, F, f, m, p = (Linear({k: Q(1)}) for k in "hteRFfmp")
    bad = R + 2 * F - 1 + e
    gm = t + Q(2, 5) * (1 - m) + e - R - 4 * (F - f)
    rows = {}

    def prove(name, assumptions, conclusion):
        require(implies(assumptions, conclusion), name)
        rows[name] = True

    # With 2e < the uniform pointwise deficit, the common length branch fails.
    prove("common length branch", [bad, m-2*f-3*e, 1-m-2*(F-f)+e-R], e*(-1))
    for r in (3, 4, 5):
        prove(f"height {r}", [e, 2*F-r*(1-t-2*e),
                               r*t-1+2*r*e-(4*r-6)*F],
              t-(1-Q(1, 2*r)-2*e))
    prove("five all masses", [e, t-Q(9, 10)+2*e, 1-2*(h-e)-h-t/2+e],
          Q(11, 60)+2*e-h)
    prove("four all masses", [e, 2*t-8*F+6*f+4*e-p, F-1+t+2*e-f,
                               F-2*(1-t-2*e), p-h-t/2+e, 1-2*(h-e)-p],
          Q(13, 70)+2*e-h)
    prove("three singleton too long", [e, bad, gm, t+e-R-4*f,
                                       1-2*(h-e)-m, m-h-t/2+e],
          Q(5, 28)+2*e-h)
    prove("three complement too long", [1-m-h-t/2+e, t-1+h], t+2*e-2*m)
    prove("three pair GM middle dominated", [m-Q(1, 3), t-Q(4, 5)],
          t-Q(6, 5)*(1-m))
    prove("three high ordinate", [e, bad, m-Q(1, 3), gm, 2*F-4*f-h+4*e],
          t-h-Q(11, 15)+6*e)
    prove("three signed variance", [bad, t+3*e-R-(h+t-1)-4*f],
          2*F-4*f-h+4*e)
    prove("three log-ratio derivative range", [h-HSTAR, Q(1, 20000)-e,
          t-h-Q(11, 15)+6*e, 1-h-t/2+e-m], t-2*m-Q(1, 10))
    prove("three projection", [e, t-h-Q(11, 15)+6*e, 2*F-3*h+12*e,
                               Q(1, 2)-3*(h+t-1)+3*KAPPA*(1-h)+3*e-2*F],
          HSTAR+4*e-h)
    return rows


def contact():
    h = HSTAR
    t, m, f = h + Q(11, 15), Q(1, 3), h/2
    B, R = h+t-1, 1-6*f
    require(1-h <= t <= 1 and B > 0 and 2*m >= h+t/2, "geometry")
    active = [R+6*f-1, R+B+4*f-t, R+8*f-t-Q(2, 5)*(2*m),
              2*f-m/2+B-KAPPA*(t-B)]
    require(active == [0]*4, "balanced contact")
    group_rows = {}
    for k in (1, 2, 3):
        M, z = k*m, k*f
        group_rows[k] = {
            "mean": max(t, M)-2*z-R,
            "reflection": max(M-2*z, t+M-6*z)-R,
            "Guth_Maynard": max(M-2*z, Q(8, 5)*M-4*z, t+Q(2, 5)*M-4*z)-R,
            "variance": max(t, 2*M)-B-4*z-R,
            "single_bin_variance": 2*M-2*B-4*z,
            "Watt_amplifier": t+max(0, 2*M-t/2)-4*f-2*z-R
        }
        require(min(group_rows[k].values()) >= 0, f"group {k}")
    # All positive integral powers/monomials of total degree k>=3.
    require(3*(m-2*f) == R and m-2*f > 0 and R >= B, "all higher degrees")
    require(2*m > 2*f and 2*m >= t/2, "Watt monotonicity")
    # Equally spaced occupied bins are a model for the selected-interval rows.
    selected = Q(2, 3)*(R-B+t)-(R+4*f)
    require(selected >= 0 and R+4*f <= t and R+12*f <= 2*t and f <= KAPPA*t,
            "smooth moments")
    old_h, old_t = Q(1, 5), Q(14, 15)
    old_B = old_h + old_t - 1
    excess = old_h - (m/2-old_B+KAPPA*(old_t-old_B))
    require(excess > 0, "old contact is excluded")
    # With the levels, measure and ordinate fixed, the geometric inequalities
    # persist as h decreases. All variance/local-moment inequalities get weaker.
    require(t >= 1-Q(1, 6) and Q(1, 6)+t-1 > 0, "lower-side height and width")
    return {"h": h, "theta": THETA, "tau": t, "bin_width": B, "measure": R,
            "m": m, "f": f, "active_residuals": active, "group_margins": group_rows,
            "selected_fourth_margin": selected, "AP4_contact_violation": excess}


def detectors():
    out = []
    for eta, sqrt_bound, limit, W, U, Z, cost in (
            (Q(1, 10**8), Q(1, 10000), V0, Q(1, 20000), Q(9, 10000),
             Q(17, 10000), Q(1, 4500)),
            (Q(1, 25000), Q(64, 10000), V1, Q(1, 2000), Q(26, 1000),
             Q(1, 20), Q(14, 1000))):
        require(sqrt_bound**2 >= eta, "square root")
        margins = [cost-4*CAP-Q(445, 100)*Q(47, 100)*sqrt_bound,
                   Z*(1-limit/eta)-U-2*W-cost,
                   U*(1-2*limit/eta)-2*W-cost]
        require(min(margins) > 0 and 1+2*(Z-U)/W < 999, "Graham detector")
        out.append({"eta": eta, "u": limit, "W": W, "U": U, "Z": Z, "margins": margins})
    m0 = Q(1)/(50*CAP)
    # exp(x)>2^floor(x). This lower bound absorbs the *numerical* Gram prefactor.
    for Z, slope in ((out[0]["Z"], Q(49, 10000)), (out[1]["Z"], Q(109, 1000))):
        gap = slope-2*Z
        require(2**int(gap*m0) > 10**20*(1+m0)*(1+slope*m0), "Gram prefactor")
        require(gap > 2/m0, "Gram monotonicity")
    require(Q(12, 100)*V1 > 2*CAP+CAP/160, "middle conductor cost")
    require(Q(201, 100)*Q(434, 1000)/(1-6*V1) < Q(7, 8), "repulsion")
    require(Q(1, 8)*(1-Q(7, 8)) > Q(14, 1000), "near product")
    require(2**int(Q(9, 1000)*m0) > 10**80, "central tolerance")
    return out


def block_parameters(a):
    y, b = YSTAR+a, THETA+a
    w = min(CAP, a/400)
    lam = w/40
    g = lam/4
    upper = y-w/2
    lower = 1-upper
    rough = upper-lower
    # The first five margins use X exponents, so their sign needs no division by y.
    # Every entry is affine in (a, w). This also permits the endpoint proof below.
    margins = {
        "far": b-HSTAR*y-10000*lam, "far_tolerance": y/20000-1000*lam,
        "four": b-Q(13, 70)*y-2000*lam, "five": b-Q(11, 60)*y-2000*lam,
        "range": y/5-b, "mobius_cutoff": b-y/6-2*lam,
        "orientation": y-Q(1, 2)-Q(1, 16), "shifts": y-upper-w/4,
        "balanced_enlargement": upper-YSTAR, "rough_enlargement": rough-Q(2, 15),
        "sieve_cut_order": lower-rough, "semiprime_cut": 3*lower-1,
        "upper_cut": Q(23, 40)-upper,
        "type_I_length": y-lower-w-lam-Q(1, 16),
        "height_cap": Q(47, 100)-(y-b+10*lam),
        "annulus_density": 2*y-Q(12, 5)*(y-b+10*lam)-Q(1, 40),
        "annulus_bulk": V1/80-4*lam-g, "annulus_sparse": w/9-4*lam-g,
        "middle": (1-Q(201, 100)*(1-y+5*w))*V1-2*w-g,
        "GM_strip": (1-Q(30, 13)*(1-y+5*w))/5-4*w-g,
        "gcd": w/2-g, "prime_powers": y/2-g,
    }
    require(lam/2-g == g and w/160 == g, "optimal discard balance")
    return {"a": a, "b": b, "y": y, "h": b/y, "omega": w, "alpha_0": lower,
            "beta_0": upper, "w_0": rough, "lambda": lam, "d": g, "margins": margins}


def universal_schedule():
    # w changes slope once. On the first segment a zero margin at zero is allowed.
    # Its strict positivity at the far end proves strict positivity on (0,400*CAP].
    endpoints = [block_parameters(a) for a in (Q(0), 400*CAP, Q(1, 128))]
    require(min(endpoints[0]["margins"].values()) >= 0, "open endpoint")
    require(all(min(entry["margins"].values()) > 0 for entry in endpoints[1:]),
            "closed schedule endpoints")
    return endpoints


def schedule(theta):
    require(THETA < theta <= 1, "theta range")
    a = Q(1, 128)
    while a > theta-THETA:
        a /= 2
    block = block_parameters(a)
    require(block["b"] <= theta and min(block["margins"].values()) > 0, "schedule")
    return {"theta": theta, **block}


def certificate():
    targets = (Q(1, 9), Q(23, 200), Q(7, 60), Q(3, 25), Q(1, 8), Q(1, 6),
               Q(1, 5), Q(1, 4), Q(1, 3), Q(1, 2), Q(1))
    near = [schedule(THETA+Q(1, 2**i)) for i in (20, 40, 80)]
    return {"universal_real_linear_implications": universal(), "contact": contact(),
            "zero_detectors": detectors(), "benchmarks": [schedule(t) for t in targets],
            "piecewise_affine_schedule_endpoints": universal_schedule(),
            "near_boundary": near, "scope": "Real exponent implications and exact rational ledgers. Analytic estimates are proved in the manuscript."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    payload = json.dumps(certificate(), indent=2, sort_keys=True, default=str)+"\n"
    path = HERE/"results.json"
    if args.write:
        path.write_text(payload, encoding="utf-8")
    else:
        require(path.read_text(encoding="utf-8") == payload, "results.json differs")
    print("AQ4 exact certificates passed")


if __name__ == "__main__":
    main()
