"""Interval bounds for the calibrated shared-sign response."""
from fractions import Fraction
from functools import lru_cache

from flint import arb

from check_rank import C, HALF, L, P, Q, R, TAU, diagonal_input, entropy, entropy_range

GAIN = arb(58)/100
VARIANCE_SHARE = arb(1)/4
BAND_LOW = Fraction(2, 5)
BAND_HIGH = Fraction(67, 100)


def ball(value):
    return arb(value.numerator)/value.denominator


def improvement(a, b, phi, kind):
    if kind == "off":
        return arb(0)
    optimum = (entropy_range(2*a*a, 2*b*b)/L).nonnegative_part().sqrt() if kind == "linear" else arb(1)
    return (GAIN*(optimum-phi)).nonnegative_part()


@lru_cache(None)
def features(lo, hi, kind):
    a, b = ball(lo), ball(hi)
    x = a.union(b)
    phi = (entropy_range(diagonal_input(a), diagonal_input(b))/L).nonnegative_part().sqrt()
    if kind == "linear":
        response = x
    elif kind == "circle":
        response = (HALF-x*x).nonnegative_part().sqrt()
    else:
        response = TAU.sqrt()*x*(1-x)
    h = entropy_range(a, b)
    bias = (x-h/P-C*phi).nonnegative_part()
    residual = ((entropy_range(R*a, R*b)+Q*L*phi-x*entropy(R)-R*h)/(Q*L)).nonnegative_part()
    return x, response, phi, improvement(a, b, phi, kind), bias, residual


def verify_rectangle(left, right, depth=0):
    a, b, left_kind = left
    c, d, right_kind = right
    x, f, px, dx, bx, rx = features(a, b, left_kind)
    y, g, py, dy, by, ry = features(c, d, right_kind)
    z = x*y+f*g
    remainder = entropy_range(z.lower(), z.upper())-L*(px*py+px*dy+py*dx)
    target = (px*by+py*bx)/5-arb(11)/50*(rx+ry)
    if remainder >= 0 and remainder >= target:
        return 1
    if depth >= 40:
        raise ArithmeticError((left, right, remainder, target))
    if b-a > d-c:
        mid = (a+b)/2
        return (verify_rectangle((a, mid, left_kind), right, depth+1)
                +verify_rectangle((mid, b, left_kind), right, depth+1))
    mid = (c+d)/2
    return (verify_rectangle(left, (c, mid, right_kind), depth+1)
            +verify_rectangle(left, (mid, d, right_kind), depth+1))


def verify_kernel():
    # Pairs outside the band use the published kernel. The strip y < 1/1024
    # is controlled analytically in calibrated-bound.md.
    pieces = [(Fraction(1, 1024), BAND_LOW, "off"),
              (BAND_LOW, Fraction(1, 2), "linear"),
              (Fraction(1, 2), BAND_HIGH, "circle"),
              (BAND_HIGH, Fraction(1), "off")]
    return sum(verify_rectangle(left, right) for left in pieces[1:3] for right in pieces)
