"""Calibrated response and its diagonal entropy improvement."""

from check_rank import L, entropy_range
from flint import arb

GAIN = arb(58) / 100


def ball(value):
    return arb(value.numerator) / value.denominator


def improvement(a, b, phi, kind):
    if kind == "off":
        return arb(0)
    optimum = (
        (entropy_range(2 * a * a, 2 * b * b) / L).nonnegative_part().sqrt()
        if kind == "linear"
        else arb(1)
    )
    return (GAIN * (optimum - phi)).nonnegative_part()
