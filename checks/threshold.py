"""Isolate the quoted algebraic number by exact rational bisection.

This script checks the constant and the mass sums in the cluster illustration.
The graph-theoretic identification of the threshold is a separate result.
"""
from fractions import Fraction as Q

COEFFICIENTS = (9, 72, 288, 448, 470, 88, -208, -128, -15)


def polynomial(q):
    value = 0
    for coefficient in COEFFICIENTS:
        value = value * q + coefficient
    return value


def isolate():
    # Descartes' rule of signs and the endpoint signs give one positive root.
    changes = sum(a * b < 0 for a, b in zip(COEFFICIENTS, COEFFICIENTS[1:]))
    assert changes == 1
    lo, hi = Q(0), Q(1)
    assert polynomial(lo) < 0 < polynomial(hi)
    for _ in range(160):
        middle = (lo + hi) / 2
        if polynomial(middle) < 0:
            lo = middle
        else:
            hi = middle
    assert polynomial(lo) < 0 <= polynomial(hi)
    return lo, hi


def threshold(q):
    # Strictly increasing for q > 0 since the derivative is 10/(7+q)^2.
    return (4 + 2*q) / (7 + q)


def check_rows(q):
    masses = (1, 1, 1, 1, 1, 1, 1+q)
    rows = (
        (1, 1, 1, q, 0, 0, 1),
        (1, 1, q, 1, 0, 0, 1),
        (1, q, 1, 1, 1, q, 0),
        (q, 1, 1, 1, q, 1, 0),
        (0, 0, 1, q, 1, 1, 1),
        (0, 0, q, 1, 1, 1, 1),
        (1, 1, 0, 0, 1, 1, 1),
    )
    assert tuple(zip(*rows)) == rows
    degrees = [sum(a*b for a, b in zip(row, masses))/sum(masses) for row in rows]
    # The unsplit cluster W has a larger degree than the other six.
    assert degrees[:6] == [threshold(q)] * 6
    assert degrees[6] > threshold(q)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are enabled.")
    q_lo, q_hi = isolate()
    for endpoint in (q_lo, q_hi):
        check_rows(endpoint)
    lo, hi = map(threshold, (q_lo, q_hi))
    scale = 10**36
    a, b = lo * scale // 1, hi * scale // 1
    assert a == b
    assert Q(11, 16) < lo < hi < 1
    print(f"Certified prefix of the threshold: 0.{a:036d}...")
    print("PASS   unique positive root, degree fractions, comparison with 11/16")
