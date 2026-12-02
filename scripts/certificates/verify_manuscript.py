"""Recompute the rank certificate in the paper using only its two small knot tables.

Run with OPENBLAS_NUM_THREADS=1. The linear programs propose rational supporting
planes. Only the interval enclosures and the subsequent integer comparisons
are used to accept a plane.
"""

import re
import json
import struct
from fractions import Fraction
from pathlib import Path

import numpy as np
from calibrated_kernel import improvement
from check_rank import exact
from check_rank import (
    SCALE,
    TAU,
    L,
    M,
    Q,
    ceil_upper,
    diagonal_input,
    entropy_range,
    floor_lower,
)
from diagonal_tail import diagonal_residual, verify_clipped_tail
from flint import arb
from interpolated_kernel import InterpolatedKernel
from mixed_gap import HIGH, LOW, band_gain
from mixed_gap import verify as verify_arc
from scipy.optimize import linprog


def cut_interval(a, b, predicate):
    stack = [(a, b)]
    leaves = 0
    while stack:
        a, b = stack.pop()
        if predicate(a, b, a.union(b)):
            leaves += 1
        else:
            mid = (a + b) / 2
            stack.extend([(a, mid), (mid, b)])
    return leaves


def scalar_checks():
    def root_fn(x):
        return (1 - x) * (1 - x).log() + x * (1 + x).log()

    assert (
        root_fn(exact("0.69090773872540775"))
        < 0
        < root_fn(exact("0.69090773872540776"))
    )

    def second(a, b, x):
        u = diagonal_input(a).union(diagonal_input(b))
        du = 2 * x * (1 + TAU * (1 - x) * (1 - 2 * x))
        ddu = 2 + TAU * (2 - 12 * x + 12 * x * x)
        curvature = Q * ((1 / u - 1).log() * ddu - du**2 / (u * (1 - u)))
        return curvature + 2 * ((1 + x).log() - (1 - x).log() - 1 + x / (1 + x)) > 0

    def positive(a, b, x):
        phi = (entropy_range(diagonal_input(a), diagonal_input(b)) / L).sqrt()
        return diagonal_residual(a, b, x, phi) > 0

    edge = arb(1) / 65536
    l, u = exact(".68"), exact(".70")
    n = cut_interval(edge, l, positive) + cut_interval(l, u, second)
    n += cut_interval(u, 1 - edge, positive)

    def moment(a, b, x):
        phi = (
            (entropy_range(diagonal_input(a), diagonal_input(b)) / L)
            .nonnegative_part()
            .sqrt()
        )
        return entropy_range(a, b) <= 4 * phi / 5 + arb(27) / 400

    return n, cut_interval(arb(0), arb(1), moment)


def calibrated_rectangles():
    from functools import lru_cache

    @lru_cache(None)
    def point(a, b, kind):
        a, b = exact(a), exact(b)
        x = a.union(b)
        phi = (
            (entropy_range(diagonal_input(a), diagonal_input(b)) / L)
            .nonnegative_part()
            .sqrt()
        )
        gain = improvement(a, b, phi, kind)
        if kind == "off":
            f = TAU.sqrt() * x * (1 - x)
        elif kind == "linear":
            f = x
        else:
            f = (arb(1) / 2 - x * x).sqrt()
        return x, f, phi, gain

    def visit(a, b, k, c, d, j):
        x, f, px, gx = point(a, b, k)
        y, g, py, gy = point(c, d, j)
        i = x * y + f * g
        if entropy_range(i.lower(), i.upper()) >= L * (px * py + px * gy + py * gx):
            return 1
        if b - a > d - c:
            m = (a + b) / 2
            return visit(a, m, k, c, d, j) + visit(m, b, k, c, d, j)
        m = (c + d) / 2
        return visit(a, b, k, c, m, j) + visit(a, b, k, m, d, j)

    cuts = list(map(Fraction, ["0.0009765625", ".4", ".5", ".67", "1"]))
    pieces = list(zip(cuts, cuts[1:], ["off", "linear", "circle", "off"]))
    return sum(visit(*left, *right) for left in pieces[1:3] for right in pieces)


def features(anchors, profile):
    # Each original span has 768 subintervals graded towards both ends.
    knots = [arb(i) / 200 for i, _, _ in anchors]
    fs = [arb(f) / SCALE for _, f, _ in anchors]
    ks = [arb(k) / SCALE for _, _, k in anchors]

    def boundary(i):
        span, j = divmod(i, 768)
        y = arb(j) / 768
        return (span + y * y * (3 - 2 * y)) / 200

    low, high = [], []
    j = 0
    for i in range(200 * 768):
        if i == anchors[j + 1][0] * 768:
            j += 1
        a, b = boundary(i), boundary(i + 1)
        x = a.union(b)
        h = entropy_range(a, b)
        phi = (
            (entropy_range(diagonal_input(a), diagonal_input(b)) / L)
            .nonnegative_part()
            .sqrt()
        )
        d = arb(0).union(Q * L * phi)
        if phi > 0:
            d = d.intersection(
                (entropy_range(a * a, b * b) + Q * L * phi**2 - 2 * x * h) / phi
            )
            if 0 < a and b < 1:
                d = d.intersection(diagonal_residual(a, b, x, phi))
        d = d.nonnegative_part()
        width = knots[j + 1] - knots[j]
        t = (x - knots[j]) / width
        early = (
            fs[j] + t * (fs[j + 1] - fs[j]) + t * (1 - t) * width * (ks[j] - ks[j + 1])
        )
        late = (knots[0] - M) * h - fs[0] - ks[0] * (x - knots[0])
        for p, f, k in zip(knots[1:], fs[1:], ks[1:]):
            late = late.min((p - M) * h - f - k * (x - p))
        span = i // 768
        kind = (
            "linear" if 80 <= span < 100 else "circle" if 100 <= span < 134 else "off"
        )
        bump = improvement(a, b, phi, kind)
        gain = (
            band_gain(a, b, x)
            if LOW * 200 <= span < HIGH * 200
            else (phi * (d + 2 * Q * L * bump)).nonnegative_part().sqrt()
        )
        values = [
            arb(1),
            x,
            h,
            phi,
            d,
            early + 8,
            late + 8,
            bump,
            bump**2,
            profile.feature(span, x),
            gain,
        ]
        assert early + 8 >= 0 and late + 8 >= 0
        low.append([max(0, floor_lower(y * SCALE)) for y in values])
        high.append([ceil_upper(y * SCALE) for y in values])
    return np.array(low, dtype=np.int64), np.array(high, dtype=np.int64)


def coefficients(w, a, b, v, constants):
    z, mu, lam, s, m, ql = constants
    mean, k, left, right, table, arc, v1, v2, b1, b2 = v
    cal = mu - table - arc
    return [
        -8
        - mean * s
        + (lam + table) * ql * a * b
        + k * z
        + left * a
        - right * b
        - ql * v2
        - b2,
        mean,
        lam * (2 * s - 1) - 2 * mu * (m - s) - k,
        -(lam + table) * ql * (a + b) - left + right,
        (mu + lam - arc) * a,
        w,
        1 - w,
        2 * cal * ql * a,
        -cal * ql,
        2 * ql * v1,
        2 * b1,
    ]


def certify_ranks(low, high, edges, constants):
    # For a proposed coefficient vector find the minimizing corner of each box.
    # Blocks of 48 only accelerate the search for violated inequalities.
    lo, hi = low / SCALE, high / SCALE
    group = 48
    cl = lo.reshape(-1, group, lo.shape[1]).min(axis=1)
    ch = hi.reshape(-1, group, hi.shape[1]).max(axis=1)
    n = len(lo)
    starts = np.arange(201) * 768
    ids = np.unique(np.r_[np.linspace(0, n - 1, 390).astype(int), starts, starts - 1])
    ids = ids[(0 <= ids) & (ids < n)]
    grid = (lo[ids] + hi[ids]) / 2
    cf = list(map(float, constants))
    mu = cf[1]
    levels = []
    records = []
    # Reuse integer block bounds when certifying a proposed plane.
    il = low.reshape(-1, group, low.shape[1]).min(axis=1)
    ih = high.reshape(-1, group, high.shape[1]).max(axis=1)
    mag = high.max(axis=0).tolist()

    def one_cell(j, i, target):
        w, a, b = j / 24, float(edges[i]), float(edges[i + 1])
        base = np.array(coefficients(w, a, b, np.zeros(10), cf))
        dirs = np.array([coefficients(w, a, b, v, cf) for v in np.eye(10)]) - base
        constraints = [*np.c_[-grid @ dirs.T, np.ones(len(grid))]]
        rhs = list(grid @ base)

        def append(items, value=0):
            row = np.zeros(11)
            for idx, entry in items:
                row[idx] = entry
            constraints.append(row)
            rhs.append(value)

        append([(4, 1), (5, 1)], mu)
        f = (1 - w) / 2

        def tangent(u, d):
            append([(4, -u * u), (6, 2 * u), (7, -1)])
            append([(5, -d * d), (8, 2 * d), (9, -1)], f * d * d)

        for u, d in zip(
            [0, 0.5, 0.75, 0.85, 0.92, 0.96, 0.985, 1, (a + b) / 2],
            [0, 0.01, 0.025, 0.04, 0.055, 0.07, 0.095, 0.13, 0.25],
        ):
            tangent(u, d)
        bounds = [
            (-120, 120),
            *[(0, 120)] * 3,
            (0, mu),
            (0, mu),
            *[(0, 10)] * 4,
            (None, None),
        ]
        for _ in range(35):
            res = linprog(
                [0] * 10 + [-1],
                A_ub=constraints,
                b_ub=rhs,
                bounds=bounds,
                method="highs",
            )
            if not res.success:
                raise ArithmeticError(res.message)
            v = res.x[:10].copy()
            table, arc = v[4:6]
            u = np.clip(v[6] / table, 0, 1) if table > 1e-10 else 0.95
            d = np.clip(v[8] / (f + arc), 0, 1) if f + arc > 1e-10 else 0.04
            v[6:] = [table * u, table * u * u, (f + arc) * d, (f + arc) * d * d]
            co = base + v @ dirs
            pos, neg = co.clip(0), co.clip(max=0)
            threshold = min(target, res.x[-1] - 8e-8)
            need = np.flatnonzero(cl @ pos + ch @ neg < threshold)
            if len(need) == 0:
                break
            active = group * need[:, None] + np.arange(group)
            vals = lo[active] @ pos + hi[active] @ neg
            if vals.min() >= threshold:
                break
            worst = np.argsort(vals.min(axis=1))[:15]
            ids = active[worst, vals[worst].argmin(axis=1)]
            corners = np.where(co >= 0, lo[ids], hi[ids])
            constraints.extend(np.c_[-corners @ dirs.T, np.ones(len(corners))])
            rhs.extend(corners @ base)
            tangent(u, d)

        ints = [int(np.floor(x * 10**6)) for x in v[:6]]
        ints[4] = min(ints[4], 3917801 - ints[5])
        assert min(ints[1:]) >= 0 and ints[4] + ints[5] <= 3917801
        v = [arb(x) / 10**6 for x in ints]
        u, d = (arb(round(float(x) * 10**6)) / 10**6 for x in (u, d))
        w = arb(j) / 24
        weight = (1 - w) / 2 + v[5]
        v += [v[4] * u, v[4] * u * u, weight * d, weight * d * d]
        co = coefficients(w, edges[i], edges[i + 1], v, constants)
        c = [floor_lower(x * 10**8) for x in co]
        assert sum(abs(x) * m for x, m in zip(c, mag)) < 2**63
        c = np.array(c, dtype=np.int64)
        pos, neg = c.clip(0), c.clip(max=0)
        rough = il @ pos + ih @ neg
        # An actual box in the worst block gives an upper bound on the minimum.
        block = int(rough.argmin()) * group
        upper = int(
            (low[block : block + group] @ pos + high[block : block + group] @ neg).min()
        )
        ids = (
            group * np.flatnonzero(rough <= upper)[:, None] + np.arange(group)
        ).ravel()
        minimum = int((low[ids] @ pos + high[ids] @ neg).min())
        records.append({"rank":j,"cell":i,"multipliers":ints,
                        "u":int(round(float(u)*10**6)),"v":int(round(float(d)*10**6)),
                        "coefficients":c.tolist(),"bound":minimum})
        return minimum

    for j in range(25):
        level = 10**16
        order = sorted(
            range(len(edges) - 1),
            key=lambda i: abs(float(edges[i]) - (0.90 + 0.08 * j / 24)),
        )
        for i in order:
            level = min(level, one_cell(j, i, level / 10**15 + 0.000012))
        levels.append(level)
        print(j, level, flush=True)
    directory = Path(__file__).resolve().parents[2] / "certificates"
    (directory / "planes.json").write_text(json.dumps(sorted(records,key=lambda r:(r["rank"],r["cell"])),separators=(",",":"))+"\n")
    (directory / "levels.json").write_text(json.dumps(levels)+"\n")
    return levels


def main():
    directory = Path(__file__).resolve().parents[2] / "certificates"
    data = json.loads((directory / "inputs.json").read_text())
    anchors = data["anchors"]
    response = data["response"]
    print(
        "scalar",
        scalar_checks(),
        "calibrated",
        calibrated_rectangles(),
        "arc",
        verify_arc(),
        "tail",
        verify_clipped_tail(),
        flush=True,
    )
    table = InterpolatedKernel(
        [(j, t) for j, _, t in response], [f for _, f, _ in response]
    )
    low, high = features(anchors, table)
    print("feature boxes", len(low), flush=True)
    directory = Path(__file__).resolve().parents[2] / "certificates"
    low.astype("<i4").tofile(directory / "features-lower.bin")
    high.astype("<i4").tofile(directory / "features-upper.bin")
    edges = [Fraction(41, 320)]
    for first, last, n in [
        (edges[0], Fraction(83, 100), 28),
        (Fraction(83, 100), Fraction(997, 1000), 144),
        (Fraction(997, 1000), Fraction(1), 1),
    ]:
        for j in range(1, n + 1):
            x = (first * (n - j) + last * j) / n
            edges.append(Fraction(round(x * SCALE), SCALE))
    z, mu, lam, eps = map(exact, [".17", "3.917801", "2.73024", ".001636"])
    s = M - eps
    tail = lam * (2 * s - 1) - M - 2 * mu * eps
    assert tail > exact(".00063556")
    levels = certify_ranks(
        low, high, list(map(exact, edges)), [z, mu, lam, s, M, Q * L]
    )
    result = Fraction(2 * sum(levels) - levels[0] - levels[-1], 48 * 10**15)
    targets = dict(data["ranks"])
    assert set(targets) == set(range(25))
    assert all(level >= targets[j] * 10**8 for j, level in enumerate(levels))
    printed = Fraction(2 * sum(targets.values()) - targets[0] - targets[24], 48 * SCALE)
    assert printed == Fraction(41, 80000000) and result >= printed
    print("rank average", result, "tail", tail)


if __name__ == "__main__":
    main()
