"""Check the restricted-response experiments using the main certificate's feature boxes."""

import gzip
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from flint import arb

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "numerical"))
from diagonal_tail import verify_interior
from verify import (
    SCALE,
    InterpolatedKernel,
    L,
    M,
    Q,
    coefficients,
    exact,
    features,
    floor_lower,
)

MU = 3917801
LAM = 2730240
Z = Fraction(17, 100)
REFERENCE = 1636


def cell_edges():
    edges = [Fraction(41, 320)]
    for a, b, n in [
        (edges[0], Fraction(83, 100), 28),
        (Fraction(83, 100), Fraction(997, 1000), 144),
        (Fraction(997, 1000), Fraction(1), 1),
    ]:
        edges.extend(
            Fraction(round(((n - i) * a + i * b) / n * SCALE), SCALE)
            for i in range(1, n + 1)
        )
    return edges


def entropy_floors(low, high, edges):
    # For each slope k/8 bound the intercept of a line below h as a function of phi.
    lines = [
        (
            Fraction(k, 8),
            Fraction(int((8 * low[:, 2] - k * high[:, 3]).min()), 8 * SCALE),
        )
        for k in range(33)
    ]
    return [
        max([Z] + [slope * a + offset for slope, offset in lines]) for a in edges[:-1]
    ]


def compare(mode, rows, low, high, edges, floors):
    constants = [
        exact(Z),
        exact(Fraction(MU, 10**6)),
        exact(Fraction(LAM, 10**6)),
        M - exact(Fraction(REFERENCE, 10**6)),
        M,
        Q * L,
    ]
    endpoints = list(map(exact, edges))
    group = 48
    lower = low.reshape(-1, group, 11).min(axis=1)
    upper = high.reshape(-1, group, 11).max(axis=1)
    maxima = high.max(axis=0).tolist()
    values, slopes = [], []
    assert len(rows) == 25 * 173
    for index, row in enumerate(rows):
        j, i = divmod(index, 173)
        mean, k, l, n, table, arc, u, v = row
        assert -120 * 10**6 <= mean <= 120 * 10**6 and min(k, l, n, table, arc) >= 0
        assert 0 <= u <= 10**6 and 0 <= v <= 10**6 and table + arc <= MU
        shares = {"c": MU - table - arc, "t": table, "a": arc}
        assert all(shares[key] == 0 for key in shares if key not in mode)
        w = arb(j) / 24
        x = [arb(z) / 10**6 for z in row[:6]]
        u, v = arb(u) / 10**6, arb(v) / 10**6
        weight = (1 - w) / 2 + x[5]
        x.extend([x[4] * u, x[4] * u * u, weight * v, weight * v * v])
        c = [
            floor_lower(y * 10**8)
            for y in coefficients(w, endpoints[i], endpoints[i + 1], x, constants)
        ]
        assert sum(abs(y) * m for y, m in zip(c, maxima)) < 2**63
        c = np.array(c, dtype=np.int64)
        pos, neg = c.clip(0), c.clip(max=0)
        hull = lower @ pos + upper @ neg
        start = int(hull.argmin()) * group
        cap = int(
            (low[start : start + group] @ pos + high[start : start + group] @ neg).min()
        )
        indices = (
            group * np.flatnonzero(hull <= cap)[:, None] + np.arange(group)
        ).ravel()
        values.append(int((low[indices] @ pos + high[indices] @ neg).min()))
        slopes.append((2 * (LAM + MU) * floors[i] - mean).__floor__())
    values = np.array(values, dtype=np.int64)
    slopes = np.array(slopes, dtype=np.int64)

    def average(increment):
        ranks = (
            (values + 1000 * (REFERENCE - increment) * slopes)
            .reshape(25, 173)
            .min(axis=1)
            .tolist()
        )
        return Fraction(2 * sum(ranks) - ranks[0] - ranks[-1], 48 * 10**15)

    attainable = next(e for e in range(REFERENCE, -1, -1) if average(e) > 0)
    print(mode, attainable, average(REFERENCE), average(attainable), flush=True)


def diagonal_comparison():
    alpha = exact(".966")

    def predicate(diag, x, h, h0):
        return (
            alpha * (13 * Q * h0).sqrt() + ((1 - alpha**2) * exact(".46")).sqrt() * h
            >= (14 * diag).sqrt()
        )

    print(
        "Unclipped diagonal interior boxes:", verify_interior(arb(1) / 1024, predicate)
    )
    lam, mu = arb(LAM) / 10**6, arb(MU) / 10**6
    debt = (lam - 1 / exact(".382")) * exact(".46") * exact(Z)
    cutoff = (lam * (2 * M - 1) - M - debt) / (2 * (lam + mu))
    assert exact(".001022") < cutoff < exact(".001023")
    print("Unclipped tail cutoff:", cutoff)


def main():
    data = json.loads((ROOT / "numerical/inputs.json").read_text())
    knots = data["response"]
    table = InterpolatedKernel([(j, t) for j, _, t in knots], [f for _, f, _ in knots])
    low, high = features(data["anchors"], table)
    edges = cell_edges()
    floors = entropy_floors(low, high, edges)
    with gzip.open(Path(__file__).with_name("response-planes.json.gz"), "rt") as stream:
        experiments = json.load(stream)
    full = json.loads((ROOT / "numerical/planes.json").read_text())["three_response"]
    experiments["cta"] = [r["multipliers"] + [r["u"], r["v"]] for r in full]
    for mode, rows in experiments.items():
        compare(mode, rows, low, high, edges, floors)
    diagonal_comparison()


if __name__ == "__main__":
    main()
