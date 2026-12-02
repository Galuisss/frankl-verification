"""Check the two-potential baseline and optional-projection comparisons."""

import gzip
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from flint import arb

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/certificates"))
import itertools

from check_rank import (
    DB,
    SCALE,
    C,
    L,
    M,
    P,
    Q,
    ceil_upper,
    diagonal_input,
    entropy_range,
    exact,
    floor_lower,
)


def query_budgets(data):
    budgets = []
    for query in data.get("queries", []):
        cost, weight = exact(query["cost"]), exact(query["weight"])
        amplitudes = [arb(v) / SCALE for v in query["amplitudes"]]
        if not (cost > 0 and weight >= 0 and len(amplitudes) == len(data["anchors"])):
            raise ValueError("invalid positive-part query")
        # Compare the supplied rational values before converting them to balls:
        # an amplitude can equal the upper endpoint exactly.
        if any(
            v < 0 or Fraction(v, SCALE) > Fraction(query["weight"])
            for v in query["amplitudes"]
        ):
            raise ValueError("query amplitude outside its budget")
        gamma = (1 + (-cost).exp()).log() / L
        budgets.append((cost, weight, gamma, amplitudes))
    return budgets


def feature_table(data, budgets):
    # Each of 200 equal spans is subdivided by the increasing map y²(3−2y).
    n = data["x_cells"]
    subdivisions, remainder = divmod(n, 200)
    assert subdivisions and remainder == 0
    anchor_rows = data["anchors"]
    indices = [row[0] for row in anchor_rows]
    assert indices[0] == 0 and indices[-1] == 200
    assert all(a < b for a, b in itertools.pairwise(indices))
    knots = [arb(j) / 200 for j in indices]
    f = [arb(row[1]) / SCALE for row in anchor_rows]
    slope = [arb(row[2]) / SCALE for row in anchor_rows]
    activation = [
        sum((u[j] for _, _, _, u in budgets), arb(0)) for j in range(len(knots))
    ]
    charges = [
        sum((c * u[j] for c, _, _, u in budgets), arb(0)) for j in range(len(knots))
    ]
    entropy_charge = sum((w * g for _, w, g, _ in budgets), arb(0))

    def boundary(i):
        span, j = divmod(i, subdivisions)
        y = arb(j) / subdivisions
        return (span + y * y * (3 - 2 * y)) / 200

    lo, hi = [], []
    j = 0
    for i in range(n):
        if i == indices[j + 1] * subdivisions:
            j += 1
        a, b = boundary(i), boundary(i + 1)
        x = a.union(b)
        h = entropy_range(a, b)
        phi = (
            (entropy_range(diagonal_input(a), diagonal_input(b)) / L)
            .nonnegative_part()
            .sqrt()
        )
        bias = x - h / P - C * phi
        diagonal = arb(0).union(Q * L * phi)
        if phi > 0:
            local = (entropy_range(a * a, b * b) + Q * L * phi**2 - 2 * x * h) / phi
            diagonal = diagonal.intersection(local)
        width = knots[j + 1] - knots[j]
        t = (x - knots[j]) / width
        early = (
            f[j]
            + t * (f[j + 1] - f[j])
            + t
            * (1 - t)
            * width
            * (slope[j] - slope[j + 1] + charges[j] - charges[j + 1])
        )
        candidates = [
            (p - M + u - entropy_charge) * h - v - k * (x - p) - charge * (1 - p)
            for p, v, k, u, charge in zip(knots, f, slope, activation, charges)
        ]
        late = candidates[0]
        for candidate in candidates[1:]:
            late = late.min(candidate)
        features = [
            arb(1),
            x,
            h,
            phi,
            bias.nonnegative_part(),
            diagonal.nonnegative_part(),
            early + 8,
            late + 8,
        ]
        lower = [floor_lower(v * SCALE) for v in features]
        # The first six features are nonnegative by the local entropy inequalities.
        lower[:6] = [max(v, 0) for v in lower[:6]]
        if min(lower) < 0:
            raise ArithmeticError("shifted potential below zero")
        lo.append(lower)
        hi.append([ceil_upper(v * SCALE) for v in features])
    return np.array(lo, dtype=np.int64).T.copy(), np.array(hi, dtype=np.int64).T.copy()


def tail_margin(data, budgets, z, eps, mu, lam, s0):
    eta = lam - arb(500) / 191
    delta = exact(data["delta"])
    gamma = Q * (1 + 1 / delta) * exact("6.25")
    loss = Q * (1 + delta) * exact("1.96")
    cuts = [arb(0), z]
    for cost, _, _, _ in budgets:
        cuts.append((cost * (1 - s0)).min(z))
    margins = []
    for e in cuts:
        tail_lambda = 2 * s0 - loss * e
        margin = (
            (2 * s0 - 1) * arb(500) / 191 - M + eta * (tail_lambda - 1) - 2 * mu * eps
        )
        for cost, weight, factor, _ in budgets:
            gain = (1 - cost * (1 - s0) / e).nonnegative_part() if e > 0 else arb(0)
            margin += weight * (gain - factor)
        margins.append(margin)
    tail = margins[0]
    for margin in margins[1:]:
        tail = tail.min(margin)
    if not (0 < eta and eta * gamma <= mu and tail > 0):
        raise ArithmeticError("tail constraint failed")
    return tail


def replay(data):
    budgets = query_budgets(data)
    z, eps, mu, lam = [exact(data[key]) for key in ("z", "eps", "mu", "lambda")]
    s0 = M - eps
    tail = tail_margin(data, budgets, z, eps, mu, lam, s0)
    lo, hi = feature_table(data, budgets)
    magnitudes = [int(row.max()) for row in hi]
    dual = data["dual"]
    nw, nt = len(dual) - 1, len(dual[0])
    tmin = (z - exact(".0675")) / exact(".8")
    edges = [tmin + (1 - tmin) * i / nt for i in range(nt + 1)]
    lower = []
    for j, row in enumerate(dual):
        assert len(row) == nt
        w = arb(j) / nw
        bounds = []
        for weights, a, b in zip(row, edges, edges[1:]):
            assert len(weights) == 5 and weights[0] <= Fraction(data["mu"]) * 10**6
            constrained = [weights[0], *weights[2:]] if data.get("regular") else weights
            assert min(constrained) >= 0
            y, nu, k, pi, xi = [arb(v) / 10**6 for v in weights]
            cs = 2 * z * (mu + lam) - nu
            coeff = [
                -8 - cs * s0 + lam * Q * L * a * b + k * z + pi * a - xi * b,
                cs,
                lam * (2 * s0 - 1) - 2 * mu * eps - k,
                -lam * Q * L * (a + b) - pi + xi,
                y * a * a / DB,
                (mu + lam - y) * a,
                w,
                1 - w,
            ]
            ints = [floor_lower(v * SCALE) for v in coeff]
            assert sum(abs(v) * m for v, m in zip(ints, magnitudes)) < 2**63
            dots = sum(v * (l if v >= 0 else h) for v, l, h in zip(ints, lo, hi))
            bounds.append(int(dots.min()))
        lower.append(min(bounds))
    average = Fraction(2 * sum(lower) - lower[0] - lower[-1], 2 * nw * SCALE * SCALE)
    assert average > 0
    print(data["eps"], average, tail, flush=True)


if __name__ == "__main__":
    with gzip.open(Path(__file__).with_name("prefix-planes.json.gz"), "rt") as stream:
        for case in json.load(stream):
            replay(case)
