"""Coefficients c_1 and c_2 from the loop identity, solved exactly over Q(p).

Uses loop_solver.py, which implements the recursion of Lemma 9.4 order by order in
nu = 1/(N-2).  Five residuals of the loop identity are then checked.  Three of them
(the first, second and fifth in the list `extra`) are on types of graph with a
distinguished edge that do not occur in the solution at order two.
Finally, as a numerical consistency check, c_2 is compared at four densities with the
value from a saddle-point expansion of the generating function, after subtracting c_1.
"""
from fractions import Fraction as F

import mpmath as mp
import sympy as sp
from sympy import QQ
from sympy.polys.fields import field

import loop_solver as LS

P3, K3 = ((0, 1), (1, 2)), ((0, 1), (0, 2), (1, 2))
q = sp.symbols('q')
C1 = q * (2 - q) / (1 + q)
C2 = -q * (2 * q**7 + 11 * q**6 + q**5 - 33 * q**4 + 17 * q**3 + 94 * q**2 + 64 * q + 36) / (
    2 * (1 - q) * (1 + q)**4)
PHI2_P3 = 2 * q * (q**4 - 2 * q**3 - 7 * q**2 - 5 * q - 3) / ((1 - q) * (1 + q)**4)
PHI2_K3 = q**3 * (q**2 + 5 * q - 5) / (1 + q)**2


def symbolic():
    K, p = field('p', QQ)

    def const(a, b=1):
        if type(a) is type(p):
            return a / b
        if isinstance(a, F):
            return K(QQ(a.numerator, a.denominator) / QQ(b))
        return K(QQ(a) / QQ(b))

    LS.F = const
    s = LS.Solver(p, 2)

    def same(x, y):
        return sp.simplify(x.as_expr().subs(sp.symbols('p'), 1 - q) - y) == 0

    log = s.rho3().log().c
    assert same(s.phi(P3, 1), q / (1 + q)) and same(s.phi(K3, 1), -q)
    assert same(s.phi(P3, 2), PHI2_P3) and same(s.phi(K3, 2), PHI2_K3)
    assert same(log[1], C1) and same(log[2], C2)
    extra = [(((0, 1),), (2, 3)), (((0, 1), (1, 2)), (3, 4)), (((0, 1), (1, 2), (0, 2)), (0, 3)),
             (((0, 1), (1, 2), (2, 3)), (0, 3)), (((0, 1), (0, 2), (0, 3)), (1, 2))]
    for g, e in extra:
        assert all(x == 0 for x in s.residual(g, e)), (g, e)
    LS.F = F
    print('c_1, c_2 and the second-order terms (9.12) confirmed;', len(extra), 'residuals vanish')


def saddle_point():
    mp.mp.dps = 60

    def const(l):
        s, w = l / (1 + l), 2 * l / (1 + 2 * l)
        a, b = l**2 - 2 * l * s, l * s
        return (-mp.log(1 + 2 * l) / 2 + mp.log(1 + l) / 2 + s - l / 2 + l**2 / 2 - l**2 / 12
                - mp.mpf(3) / 8 * a**2 + (a**2 * w + 2 * a * b * (1 - w) - b**2 * (1 - w)) / 4
                + s**3 / 3 - l**2 * s + mp.mpf(2) / 9 * l**3 + l * s**2 - l**2 * s**2 / 4
                - l**3 * s / 2 + l**4 / 6)

    def log_ratio(n, p):
        m = n * (n - 1) / mp.mpf(2)

        def lz(l):
            return -m * mp.log(1 - l) - 2 * m * l / 3 + n * ((l - mp.log(1 + l)) / 2 - l**2 / 12) + const(l)

        def slope(l):
            return 1 / l + 3 / (1 - l)

        def mean(l):
            return mp.diff(lz, l, h=mp.mpf(10)**-20) / slope(l)

        def log_a(x):
            l0 = 6 * x / (n * (n - 1))
            l = mp.findroot(lambda y: mean(y) - x, (l0, l0 * (1 - 1 / n)), solver='secant')
            var = mp.diff(mean, l, h=mp.mpf(10)**-12) / slope(l)
            act = mp.log(l) - mp.log(n - 2) - 3 * mp.log(1 - l)
            return lz(l) - x * act - mp.log(2 * mp.pi * var) / 2

        x = (1 - p) * n * (n - 1) / 6
        return log_a(x + 1) - log_a(x) + mp.log(x + 1) - mp.log(n * (n - 1) * (n - 2) / 6) - 3 * mp.log(p)

    for p in (F(1, 2), F(1, 3), F(1, 10), F(9, 10)):
        c1, c2 = (mp.mpf(c.subs(q, 1 - sp.Rational(p.numerator, p.denominator)).p)
                  / c.subs(q, 1 - sp.Rational(p.numerator, p.denominator)).q for c in (C1, C2))
        pm = mp.mpf(p.numerator) / p.denominator
        e = [(log_ratio(n, pm) * (n - 2) - c1) * (n - 2) for n in map(mp.mpf, (10**4, 2 * 10**4, 4 * 10**4))]
        x1, x2 = 2 * e[1] - e[0], 2 * e[2] - e[1]
        value = (4 * x2 - x1) / 3
        assert abs(value - c2) < 1e-6
        print(f'  p = {p}:  c_2 = {mp.nstr(c2, 12)},  saddle point {mp.nstr(value, 12)}')


if __name__ == '__main__':
    symbolic()
    saddle_point()
    print('PASS')
