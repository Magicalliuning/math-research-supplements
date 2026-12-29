"""Integer and rational arithmetic shared by the scalar proof checkers."""
from fractions import Fraction as F
from math import isqrt

SCALE = 10**24


class Reject(Exception):
    """A checked mathematical precondition failed."""


def need(test, reason):
    if not test:
        raise Reject(reason)


def roots(q):
    q = F(q)
    need(q >= 0, "negative radicand")
    n, d = q.numerator * SCALE**2, q.denominator
    z = isqrt(n // d)
    lo, hi = F(z, SCALE), F(z + (z*z*d < n), SCALE)
    need(0 <= lo <= hi and lo*lo <= q <= hi*hi, "incorrect radical bracket")
    return lo, hi


def lower(q):
    return roots(q)[0]


def upper(q):
    return roots(q)[1]


def decimal(q, places=14):
    q = F(q)
    v = abs(q.numerator) * 10**places // q.denominator
    unit = 10**places
    return ("-" if q < 0 else "") + str(v // unit) + "." + str(v % unit).zfill(places)


def reject_change(name, fn, *args, **kwargs):
    try:
        fn(*args, **kwargs)
    except Reject as exc:
        print("REJECT", name, "-", str(exc))
        return
    raise Reject("tamper accepted: " + name)

