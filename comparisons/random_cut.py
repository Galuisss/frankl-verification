"""Single-threshold random-cut certificate at increment 519 / 10^6."""

import gzip
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
from flint import arb, ctx

ctx.prec = 100
HALF = arb(1) / 2
L = arb(2).log()
R = arb("0.69090773872540775").union(arb("0.69090773872540776"))
P = (1 - R).log() - R.log()
M = HALF + (1 - R) * (1 + R).log() / (2 * L)
Q = 2 * M - 1
TAU = (HALF - R**2) / (R**2 * (1 - R) ** 2)
DB = 11 / (1 - 1 / (44 * Q * L))
EPS = arb("0.000519")
S0 = M - EPS
Z = arb("0.28")
CUT = arb("0.670")
MU = 15
ETA = arb("0.32")
LAMBDA = arb(500) / 191 + ETA
SIGMA = 2 * MU * EPS
SCALE = 10**7


def entropy(x):
    if x.is_zero() or (1 - x).is_zero():
        return arb(0)
    return -x * x.log() - (1 - x) * (1 - x).log()


C = R - entropy(R) / P


def entropy_range(a, b):
    values = entropy(a).union(entropy(b))
    if not (b < HALF or a > HALF):
        values = values.union(L)
    return values


def diagonal_input(x):
    return x**2 * (1 + TAU * (1 - x) ** 2)


def features(a, b):
    x = a.union(b)
    h = entropy_range(a, b)
    phi = (
        (entropy_range(diagonal_input(a), diagonal_input(b)) / L)
        .nonnegative_part()
        .sqrt()
    )
    loss = (CUT - x).nonnegative_part() * h
    bias = x - h / P - C * phi
    diagonal = arb(0).union(Q * L * phi)
    if phi > 0:
        direct = (entropy_range(a * a, b * b) + Q * L * phi**2 - 2 * x * h) / phi
        diagonal = diagonal.intersection(direct)
    return [arb(1), x, h, phi, loss, bias, diagonal]


def floor_lower(x):
    return int(x.lower().floor().unique_fmpz())


def ceil_upper(x):
    return int(x.upper().ceil().unique_fmpz())


def feature_bounds(n):
    # A cubic change of variable resolves both entropy endpoints.
    def boundary(j):
        y = arb(j) / n
        return y * y * (3 - 2 * y)

    low, high = [], []
    for j in range(n):
        cell = features(boundary(j), boundary(j + 1))
        low.append([max(0, floor_lower(v * SCALE)) for v in cell])
        high.append([max(0, ceil_upper(v * SCALE)) for v in cell])
    return np.array(low, dtype=np.int64).T.copy(), np.array(
        high, dtype=np.int64
    ).T.copy()


def coefficients(w, a, b, dual):
    split, mean, ent, left, right = dual
    cs = 2 * Z * (MU + LAMBDA) - mean
    return [
        -cs * S0 + LAMBDA * Q * L * a * b + ent * Z + left * a - right * b,
        cs,
        (CUT - M) * (1 - w) + LAMBDA * (2 * S0 - 1) - SIGMA - ent,
        -LAMBDA * Q * L * (a + b) - left + right,
        -w,
        split * a * a / DB,
        (MU + LAMBDA - split) * a,
    ]


def cell_bound(w, a, b, witness, low, high, magnitudes):
    denominator = 10**5
    assert len(witness) == 5 and 0 <= witness[0] <= MU * denominator
    assert min(witness[1:]) >= 0
    coeffs = coefficients(w, a, b, [arb(v) / denominator for v in witness])
    ints = [floor_lower(v * SCALE) for v in coeffs]
    if sum(abs(v) * m for v, m in zip(ints, magnitudes)) >= 2**63:
        raise ArithmeticError("integer dot product exceeds signed 64-bit range")
    return int(
        sum(v * (lo if v >= 0 else hi) for v, lo, hi in zip(ints, low, high)).min()
    )


def main():
    n, nt, nw = 2**16, 100, 16
    low, high = feature_bounds(n)
    magnitudes = [int(row.max()) for row in high]
    with gzip.open(Path(__file__).with_name("cut-planes.json.gz"), "rt") as stream:
        planes = json.load(stream)
    assert len(planes) == nw + 1 and all(len(row) == nt for row in planes)
    bounds = []
    for j in range(nw + 1):
        w = arb(j) / nw
        slab = [arb(1) / 4 + (arb(3) / 4) * i / nt for i in range(nt + 1)]
        bound = min(
            cell_bound(w, a, b, values, low, high, magnitudes)
            for a, b, values in zip(slab, slab[1:], planes[j])
        )
        bounds.append(bound)
        print(f"rank {j}/{nw} lower numerator {bound}", flush=True)
    average = Fraction(
        bounds[0] + 2 * sum(bounds[1:-1]) + bounds[-1], 2 * nw * SCALE**2
    )
    delta = arb("0.1")
    tail_lambda = 2 * S0 - Q * (1 + delta) * arb("1.96") * Z
    tail_gamma = Q * (1 + 1 / delta) * arb("6.25")
    tail = (2 * S0 - 1) * arb(500) / 191 - M + ETA * (tail_lambda - 1) - SIGMA
    print(f"rank average >= {average} ({float(average):.12g})")
    print(f"tail margin {tail}")
    if not (
        average > 0
        and tail > 0
        and MU >= ETA * tail_gamma
        and (Z - arb("0.0675")) / arb("0.8") > arb(1) / 4
    ):
        raise ArithmeticError("a sign check failed")


if __name__ == "__main__":
    main()
