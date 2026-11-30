"""Finite physical-space compressions of the Li--Liu Hardy operator."""

import math
import numpy as np

from prime_arithmetic import delta, mangoldt, series


class StepSpace:
    """Each column is one indicator, normalized in the true two-line norm."""

    def __init__(self, n, knots):
        self.n = n
        self.knots = np.asarray(knots, dtype=float)
        self.left, self.right = self.knots[:-1], self.knots[1:]
        self.exponents = (2 / math.log(n), 0.25)
        self.mass = sum(
            (self.left ** (-t) - self.right ** (-t)) / t for t in self.exponents
        )
        self.scale = 1 / np.sqrt(self.mass)

    def transforms(self, a):
        a = np.asarray(a, dtype=float)[:, None]
        x = np.minimum(np.maximum(a, self.left), self.right)
        val = sum(
            (x ** (-1 - t) - self.right ** (-1 - t)) / (1 + t) for t in self.exponents
        )
        return np.sqrt(a) * val * self.scale


def continuous_block(space, k, sign, nodes, weights):
    # Evaluate integral F(a) F(kN +/- a) da on each smooth piece.
    h = k * space.n
    b = space.right[-1]
    lo, hi = (0, b - h) if sign == 1 else (max(0, h - b), min(h, b))
    m = len(space.mass)
    if hi <= lo:
        return np.zeros((m, m))
    reflected = (space.knots - h) * sign
    knots = np.unique(np.clip(np.r_[lo, hi, space.knots, reflected], lo, hi))
    # The sine-square change removes both endpoint square roots.
    left, width = knots[:-1, None], np.diff(knots)[:, None]
    a = (left + width * np.sin(nodes * np.pi / 2) ** 2).ravel()
    jac = (width * (np.pi / 2 * np.sin(nodes * np.pi) * weights)).ravel()
    return space.transforms(a).T @ (
        jac[:, None] * space.transforms(np.maximum(0, h + sign * a))
    )


def compression(n, knots, order=14):
    space = StepSpace(n, knots)
    b = int(space.right[-1])
    base = mangoldt(b, n)
    active = np.flatnonzero(base)
    ar = space.transforms(active) * np.log(base[active])[:, None]
    diag = ar.T @ ar
    folded = np.zeros((n, ar.shape[1]))
    np.add.at(folded, active % n, ar)
    odd = folded - folded[(-np.arange(n)) % n]
    proj = odd.T @ odd / 2
    nodes, weights = np.polynomial.legendre.leggauss(order)
    nodes, weights = (nodes + 1) / 2, weights / 2
    model = np.zeros_like(diag)
    for k in range(1, int(2 * space.right[-1] / n) + 1):
        diff = continuous_block(space, k, 1, nodes, weights)
        pair = continuous_block(space, k, -1, nodes, weights)
        model += series(k * n) * (diff + diff.T - pair)
    matrices = [2 * np.pi * a for a in (proj, diag, (model + model.T) / 2)]
    return space, matrices, matrices[0] - matrices[1] - matrices[2]


def kernel(n, x, y):
    """Pointwise cumulative kernel with the right-continuous arithmetic convention."""
    if min(x, y) <= 0:
        raise ValueError("positive physical coordinates required")
    base = mangoldt(math.floor(max(x, y)), n)
    indices = np.arange(len(base))
    w = np.sqrt(indices) * np.log(np.maximum(base, 1))
    nodes, weights = np.polynomial.legendre.leggauss(48)
    u = (nodes + 1) * np.pi / 4

    def family(h, left, right, sgn):
        if right < left:
            return 0.0
        a = np.arange(max(1, math.ceil(left)), math.floor(right) + 1)
        # a, h +/- a are bounded by construction.
        ar = w[a] @ w[h + sgn * a]
        z = left + (right - left) * np.sin(u) ** 2
        integral = (
            (right - left)
            * np.pi
            / 4
            * (weights @ (np.sin(2 * u) * np.sqrt(z * np.maximum(0, h + sgn * z))))
        )
        return ar - series(h) * integral

    total = 0.0
    for k in range(1, int((x + y) / n) + 1):
        h = k * n
        total += family(h, 0, min(x, y - h), 1) + family(h, 0, min(y, x - h), 1)
        total -= family(h, max(0, h - y), min(x, h), -1)
    return 2 * math.pi * total / (x * y)


def witnesses():
    n = 32768
    return {
        n: (
            [
                3,
                12,
                30,
                65,
                120,
                240,
                340,
                500,
                900,
                2200,
                6000,
                n,
                2 * n,
                4 * n,
                8 * n,
                16 * n,
                32 * n,
                48 * n,
                64 * n,
                80 * n,
                96 * n,
                120 * n,
                160 * n,
                200 * n,
                256 * n,
            ],
            [
                1,
                2,
                5,
                7,
                10,
                5,
                1,
                2,
                5,
                7,
                2,
                1,
                14,
                14,
                2,
                -5,
                0,
                -10,
                -26,
                -25,
                -32,
                -36,
                -26,
                -17,
            ],
            180,
        ),
        33646: (
            [5, 17, 32, 128, 33774, 67164, 67420, 100810, 101066, 134456],
            [1, 2, 3, 0, -8, 0, -8, 0, -5],
            200,
        ),
    }


def results():
    from physical_certificate import verify_step

    data = {
        "certificate_endpoint_denominator": 10**9,
        "certificates": {},
        "hardy_galerkin": {},
    }
    for n, (knots, coeff, d) in witnesses().items():
        cert = verify_step(n, knots, coeff, d)
        if cert["rayleigh_over_delta"][0] <= 10**9:
            raise ArithmeticError("threshold not separated")
        data["certificates"][str(n)] = {
            "knots": knots,
            "coefficients": coeff,
            "mesh_divisions": d,
            **cert,
        }
    for e in range(12, 17):
        n = 2**e
        knots = np.unique(np.rint(np.geomspace(1, 12 * n, 65)))
        sp, components, t = compression(n, knots)
        spectra = [np.linalg.eigvalsh(A) for A in [*components, t]]
        data["hardy_galerkin"][str(n)] = {
            "standing_N_gt_exp10": e >= 15,
            "knots": knots.astype(int).tolist(),
            "delta_estimate": round(delta(n), 10),
            "compressed_norm_estimates": dict(
                zip(
                    ["P", "D", "K", "T"],
                    [round(float(np.max(abs(vals))), 9) for vals in spectra],
                )
            ),
            "T_eigenvalues_over_delta": [
                round(float(v / delta(n)), 8) for v in spectra[-1]
            ],
        }
    from boundary_lab import boundary_spectrum

    data["boundary_nystrom"] = {
        str(2**e): boundary_spectrum(2**e) for e in range(12, 17)
    }
    data["boundary_nystrom"]["32768_refined"] = boundary_spectrum(
        32768, cutoff=65536, half_steps=48, height=4.0
    )
    samples = [
        (19, 32748),
        (19, 32749),
        (0.5, 32767.875),
        (16000, 16000),
        (17000, 17000),
        (32805, 31),
    ]
    data["pointwise_E_32768"] = [
        {"x": x, "y": y, "value": round(kernel(32768, x, y), 14)} for x, y in samples
    ]
    return data


def main():
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    how = parser.add_mutually_exclusive_group()
    how.add_argument("--verify", action="store_true")
    how.add_argument("--write", action="store_true")
    a = parser.parse_args()
    new = results()
    out = Path(__file__).with_name("results.json")
    if a.verify:
        saved = json.loads(out.read_text())
        for field in ("certificates", "certificate_endpoint_denominator"):
            if new[field] != saved[field]:
                raise ValueError(f"{field} differs from the saved certificate")
        for n, row in new["hardy_galerkin"].items():
            reference = saved["hardy_galerkin"][n]
            if (
                row["knots"] != reference["knots"]
                or row["standing_N_gt_exp10"] != reference["standing_N_gt_exp10"]
            ):
                raise ValueError("Galerkin space changed")
            for key in ("delta_estimate", "T_eigenvalues_over_delta"):
                np.testing.assert_allclose(
                    row[key], reference[key], atol=2e-8, rtol=1e-9
                )
            for key, v in row["compressed_norm_estimates"].items():
                np.testing.assert_allclose(
                    v, reference["compressed_norm_estimates"][key], atol=2e-8
                )
        for n, grid in new["boundary_nystrom"].items():
            ref = saved["boundary_nystrom"][n]
            for key in ("nodes_per_line", "height", "prime_cutoff", "step"):
                if grid[key] != ref[key]:
                    raise ValueError("boundary quadrature changed")
            for key, v in grid["component_norm_estimates"].items():
                np.testing.assert_allclose(
                    v, ref["component_norm_estimates"][key], atol=1e-5
                )
            for key in ("T_extremes_over_delta", "T_eigenvalues_over_delta"):
                np.testing.assert_allclose(grid[key], ref[key], atol=1e-5)
        for got, want in zip(
            new["pointwise_E_32768"], saved["pointwise_E_32768"], strict=True
        ):
            if (got["x"], got["y"]) != (want["x"], want["y"]):
                raise ValueError("kernel sample changed")
            np.testing.assert_allclose(got["value"], want["value"], atol=1e-12)
        values = [r["value"] for r in new["pointwise_E_32768"]]
        if not (values[0] == 0 and values[1] < 0 and values[2] > 0 and values[3] == 0):
            raise ValueError("open triangle or counterexample failed")
        for n, row in new["certificates"].items():
            print(
                n,
                "Rayleigh/delta, endpoints in billionths:",
                row["rayleigh_over_delta"],
            )
    elif a.write:
        out.write_text(json.dumps(new, indent=2) + "\n")
    else:
        print(json.dumps(new, indent=2))


if __name__ == "__main__":
    main()
