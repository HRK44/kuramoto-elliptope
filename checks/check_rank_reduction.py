"""Exact arithmetic checks for sections 3–8 of Graph_Elliptope_Theorem.pdf.

Run with Python 3 and SymPy installed. No network, decimal target or defining
polynomial is used. The checks cover algebra inside the reduction, not the
external theorems on the circle or the entire mathematical argument.
"""
from itertools import combinations_with_replacement
import sympy as s

if not __debug__:
    raise RuntimeError("Run without -O so the checks are enabled.")


def same(lhs, rhs):
    assert s.cancel(lhs - rhs) == 0, (lhs, rhs)


def check_hessian():
    # Expand the symmetric-basis sum for an arbitrary pair, choosing coordinates
    # x=e1, y=t e1+v e2. Only v^2=1-t^2 is needed. For general r the extra
    # cross terms below are identical for each additional coordinate.
    t, v = s.symbols("t v")
    for r in range(2, 8):
        x, y = s.eye(r)[:, 0], s.Matrix([t, v] + [0] * (r - 2))
        norm = cross = first = 0
        for i, j in combinations_with_replacement(range(r), 2):
            H = s.zeros(r)
            H[i, j] = H[j, i] = 1 if i == j else s.sqrt(2) / 2
            a = H*x - x*(x.dot(H*x))
            b = H*y - y*(y.dot(H*y))
            norm += a.dot(a)
            cross += a.dot(b)
            first += (a.dot(y)+b.dot(x))**2

        def reduce_unit(q):
            return s.rem(s.expand(q), v*v+t*t-1, v)

        same(reduce_unit(norm), s.Rational(r-1, 2))
        same(reduce_unit(cross), ((r-3)*t+2*t**3)/2)
        same(reduce_unit(first), 2*(1-t*t)**2)
    r = s.Symbol("r")
    total = 2*(1-t*t)**2 + t*((r-3)*t+2*t**3) - t**2*(r-1)
    same(total, 2*(1-t**2)*(1-2*t**2))
    print("PASS   Symmetric basis in dimensions 2 through 7 and the symbolic sum")


def check_moments():
    # V = sym(I tensor D), D=alpha*M+beta*I and trace M=1.
    r, p = s.symbols("r p")
    alpha, beta = 6/(r+4), -3/((r+2)*(r+4))
    same((r+4)*alpha/6, 1)
    same(((r+4)*beta+(alpha+r*beta))/6, 0)
    same(k - 2*p + 2*(alpha*p+beta), lower(r, p))
    print("PASS   Fourth-moment projection and bound (6)")


def lower(r, p):
    return k - s.Integer(6)/((r+2)*(r+4)) - 2*(r-2)*p/(r+4)


def check_rank_at_least_four():
    w, a = s.symbols("w a")
    r = w + 4
    first, second = h/2+1/r, h*h+(1+h)/r
    expr = a*a+(h+2/r-a)*(1-a)
    same(expr.subs(a, first), first)
    same(expr.subs(a, h+1/r), second)
    assert s.diff(expr, a, 2) == 4
    same((a+k/r-r*a*(k/r)).subs(a, h+1/r), h*h+1/r)
    for upper_p in [first, second]:
        gap = s.factor(lower(r, upper_p)-h*h-1/r)
        numerator, denominator = s.fraction(gap)
        # Every coefficient positive, including constants. Hence positive
        # on the whole half-line w >= 0, with no rank cutoff.
        for poly in (numerator, denominator):
            assert all(c > 0 for c in s.Poly(poly, w).all_coeffs())
        print(f"PASS   Rank r = w+4, w >= 0, gap = {gap}")


def check_rank_three():
    a, c = s.symbols("a c")
    b = 1-a-c
    ell = (k-c)/2
    d = ell+h

    def gap(u):
        return lower(3, a**2+b**2+c**2)-(a+u-3*a*u)

    left = gap(ell)
    right = gap(a-h)
    same(s.diff(left, a), -4*(a-b)/7-(1-3*ell))
    same(s.diff(right, a), -4*(a-b)/7-2+6*a-3*h)
    assert s.diff(right, a, 2) > 0
    same(s.diff(right, a).subs(a, d), 1-3*c-4*h/7)
    same((b-c).subs(a, d), (k-3*c)/2)
    delta = s.Rational(11, 35840)
    for branch in [left, right]:
        same(branch.subs(a, d), s.Rational(9, 28)*(c-s.Rational(1, 3))**2+delta)
    print(f"PASS   Rank 3, gap at the joining point >= {delta}")


def check_lift():
    t, a, b, u = s.symbols("t a b u")
    new_dot = t*s.sqrt(1-u*u*a*a)*s.sqrt(1-u*u*b*b)+u*u*a*b
    same(-s.diff(new_dot**2, u, 2).subs(u, 0)/2, t*t*(a*a+b*b)-2*t*a*b)
    same(k/2-h, s.Rational(1, 32))
    print("PASS   Transverse second variation, gap at least 1/32")


if __name__ == "__main__":
    k = s.Rational(11, 16)
    h = 1-k
    check_hessian()
    check_moments()
    check_rank_at_least_four()
    check_rank_three()
    check_lift()
