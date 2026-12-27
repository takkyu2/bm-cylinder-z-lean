"""Deterministic checks on small inputs independent of the Lean code.

All matrix entries, spectral weights and window coefficients are rational.
No numerical extrapolation. Run under ordinary Python without optimization.
"""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run these checks with assertions enabled")


def diagonal(*xs):
    return tuple(tuple(Q(x) if i == j else Q(0) for j in range(len(xs)))
                 for i, x in enumerate(xs))


def add(a, b, scale=1):
    return tuple(tuple(x + scale*y for x, y in zip(v, w, strict=True))
                 for v, w in zip(a, b, strict=True))


def scale(c, a):
    return tuple(tuple(c*x for x in v) for v in a)


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(v, w, strict=True))
                       for w in zip(*b, strict=True)) for v in a)


def bracket(a, b):
    return add(mul(a, b), mul(b, a), -1)


def outer(a, b):
    return tuple(tuple(Q(x*y, a*a+b*b) for y in (a, b)) for x in (a, b))


def kron(a, b):
    return tuple(tuple(x*y for x in v for y in w) for v in a for w in b)


def trace(a):
    return sum(v[i] for i, v in enumerate(a))


def expect(rho, a):
    return trace(mul(rho, a))


I = diagonal(1, 1)
N = diagonal(0, 1)
Z = diagonal(0, 0)


def response():
    # Two-site one-particle subspace. The real matrix C is [H,P].
    # The current is -i C, so its quadratic form uses the real transpose.
    count = 0
    for a, b in [(1, 1), (3, 4), (-2, 7)]:
        ground = outer(a, b)
        excited = add(I, ground, -1)
        charges = (add(I, N, -1), N)
        for gap, nu, d, volume in product(
                (Q(1, 7), Q(2), Q(31)), (Q(1, 29), Q(1), Q(11, 5)),
                (Q(-3, 5), Q(1), Q(7, 4)), (1, 2, 45)):
            h = scale(gap, excited)
            p = scale(d, N)
            current = bracket(h, p)
            contact = expect(ground, bracket(p, current))
            kernel = scale(2/(gap**2+nu**2), h)
            subtraction = -expect(ground, mul(mul(current, kernel), current))
            assert contact > 0 and 0 < subtraction < contact
            physical = (contact - subtraction)/volume
            ward = scale(nu**2, kernel)
            moment = -sum(((y-x)*d)**2 * expect(ground, mul(mul(charges[x], ward), charges[y]))
                          for x, y in product(range(2), repeat=2))/(2*volume)
            assert physical == moment == contact * nu**2/(gap**2+nu**2)/volume
            count += 1
    print(f"exact dimer contact, current, Ward moment and area normalization passed for {count} cases")


def twists():
    # Each band has one charge shared by the two halves. P = N is the
    # positive half. X = P + B has eigenvalues 0 and 1/2. Compute its
    # exponential and the two-end exponential by spectral polynomials.
    for a, b in [(1, 1), (3, 4), (-2, 7)]:
        e = outer(a, b)
        x = scale(Q(1, 2), e)
        correction = add(x, N, -1)
        assert bracket(N, correction) != Z
        assert bracket(add(N, add(I, N, -1)), correction) == Z
        sharp = add(kron(N, I), kron(I, add(I, N, -1)))
        y = add(add(sharp, kron(correction, I)), kron(I, correction), -1)
        ident = kron(I, I)
        shift = add(y, ident, -1)
        # shift^3 = shift/4. At energies 1, 1 ± 1/2 the exponential
        # is the polynomial 1 - 8*shift^2.
        square = mul(shift, shift)
        assert mul(square, shift) == scale(Q(1, 4), shift)
        exp_y = add(ident, square, -8)
        u = add(I, e, -2)
        assert mul(u, u) == I and exp_y == kron(u, u)
    print("noncommuting half charges and exactly factored twists passed for 3 cases")

def windows():
    # Clear the common denominator of w(j) = (1 - (j/2r)^2)_+^2.
    widths = remainders = 0
    for r in (1, 2, 3, 5, 12):
        support = range(-2*r, 2*r+1)
        w = {k: ((2*r)**2-k*k)**2 for k in support}
        mass = sum(w.values())
        assert r*(2*r)**4 <= mass <= 5*r*(2*r)**4
        d1 = {k: w.get(k+1, 0)-w.get(k, 0) for k in range(-2*r-1, 2*r+1)}
        d2 = {k: d1.get(k+1, 0)-d1.get(k, 0) for k in range(-2*r-2, 2*r+1)}
        square = sum(z*z for z in w.values())
        first = sum(z*z for z in d1.values())
        second = sum(z*z for z in d2.values())
        for k in range(-6*r, 6*r+1):
            overlap = sum(w[j]*w.get(j+k, 0) for j in support)
            assert 2*abs(2*(overlap-square) + k*k*first) <= k**4*second
            remainders += 1

        # Check each column coefficient and the common signed prefix.
        def edge(k):
            return sum(c * ((j < k <= 0) - (0 < k <= j)) for j, c in w.items())

        for m in (8*r+3, 8*r+4):
            total = 0
            for k in range(-2*r-1, m+2*r+2):
                coeff = sum(c for j, c in w.items() if 1 <= k-j <= m)
                assert coeff == mass*(1 <= k <= m) + edge(k) - edge(k-m)
                total += coeff
            assert total == m*mass
            widths += 1
    print(f"window autocorrelations passed for {remainders} shifts and winding sums for {widths} widths")


def controls():
    # The examples here only check the elementary failure mechanisms.
    # No test asserts the hypotheses on a sequence of physical cylinders.
    for L in range(3, 50, 2):
        assert abs(1 - (-1)**L) == 2 and 1 - 1**L == 0
        for m in (2*L, 2*L+1):
            assert (-1)**(L*m) == -(-1)**(L*(m+1))
        vacuum, mixed = diagonal(1, 0), scale(Q(1, 2), I)
        assert expect(vacuum, N) == 0
        assert expect(mixed, N) == Q(1, 2)
        # At H = 0 the spectral projection is the identity for any s >= 0.
        assert mul(add(N, I, -Q(1, 2)), add(N, I, -Q(1, 2))) == scale(Q(1, 4), I)
        assert Q(1, 2)*L**2 > 1
    sign = diagonal(1, -1)
    assert expect(mixed, sign) == 0 and expect(mixed, mul(sign, sign)) == 1
    print("odd circumference, vacuum, mixed charges and shared dimer sign checks passed")


if __name__ == "__main__":
    response()
    twists()
    windows()
    controls()
