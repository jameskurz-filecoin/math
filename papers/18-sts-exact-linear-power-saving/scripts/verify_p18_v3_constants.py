"""Exact small orders, the constants c and C_0, low-order formal expansions and
the Stirling ledger.  Needs SymPy, mpmath and a C/C++ compiler.  No network.

S_n is recomputed for n <= 15 by exact cover.  S_19 and S_21 are computed from
the published numbers of isomorphism classes with given automorphism group order
(n = 19: Kaski-Ostergard 2004 and Table 1 of Colbourn et al. 2010; n = 21: Kaski 2005 and
Table 3 of Heinlein-Ostergard 2023).  That is a check of the arithmetic and of
the totals, not an independent classification.
"""
from fractions import Fraction as F
from math import factorial, prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import mpmath as mp
import sympy as S

HERE = Path(__file__).resolve().parent
PUBLISHED = {7: 30, 9: 840, 13: 1197504000, 15: 60281712691200,
             19: 1348410350618155344199680000,
             21: 755952181048907354964715609522176000}  # OEIS A030128
A19 = {1: 11084710071, 2: 149522, 3: 12728, 4: 2121, 6: 182, 8: 101, 9: 19, 12: 37, 16: 13,
       18: 11, 19: 1, 24: 11, 32: 3, 54: 2, 57: 2, 96: 1, 108: 1, 144: 1, 171: 1, 432: 1}
A21 = {1: 14796207455537154, 2: 60588267, 3: 1732131, 4: 11467, 5: 1772, 6: 2379, 7: 66,
       8: 222, 9: 109, 12: 85, 14: 14, 16: 12, 18: 33, 21: 10, 24: 19, 27: 3, 36: 5, 42: 7,
       48: 2, 54: 1, 72: 5, 108: 1, 126: 2, 144: 1, 294: 1, 504: 1, 882: 1, 1008: 1}


def run(*args):
    return subprocess.check_output(list(map(str, args)), text=True)


def packings(tmp):
    """Numbers of sets of pair-disjoint k-sets on n <= 10 points, k = 3, 4."""
    exe = Path(tmp) / 'pack'
    run('c++', '-std=c++17', '-O3', HERE / 'enum_packings.cpp', '-o', exe)
    out = {}
    for line in run(exe).splitlines():
        k, n, *co = map(int, line.split())
        out[k, n] = co
    return out


def exact_counts(tmp):
    exe = Path(tmp) / 'sts'
    run('cc', '-O3', HERE / 'enum_sts.c', '-o', exe)
    count = {n: int(run(exe, 'sts', n)) * prod(range(n - 2, 0, -2)) for n in (7, 9, 13)}
    cases = [int(s.split()[1]) for s in run(exe, 'sts15').splitlines()]
    types = [[6], [4, 2], [3, 3], [2, 2, 2]]
    mult = [factorial(6) * 2**6 // prod((2 * j)**v.count(j) * factorial(v.count(j)) for j in set(v))
            for v in types]
    count[15] = prod(range(13, 0, -2)) * sum(m * c for m, c in zip(mult, cases))
    for n, a, classes in ((19, A19, 11084874829), (21, A21, 14796207517873771)):
        assert sum(a.values()) == classes
        total = sum(F(factorial(n) * m, g) for g, m in a.items())
        assert total.denominator == 1
        count[n] = int(total)
    assert count == PUBLISHED
    print('Exact counts S_n agree with the published values for n =', *count)


def table():
    c = S.Rational(1, 12) + S.log(2) / 2
    c0 = S.Rational(19, 72) + S.log(S.Rational(3, 2)) / 2
    tex = next(p for p in (HERE.parent / 'paper_v3.tex', HERE.parent / 'paper.tex') if p.exists()).read_text()
    end = tex.index(r'\label{tab:exact-small}')
    block = tex[tex.rindex(r'\begin{tabular}', 0, end):end].splitlines()
    for n, s in PUBLISHED.items():
        diff = S.log(s) - S.Rational(n * (n - 1), 6) * (S.log(n) - 2)
        r = diff - c * n
        line = next(x for x in block if x.startswith('$%d$ ' % n))
        cells = [x.strip().strip('$').replace('{,}', '') for x in line.split(r'\\')[0].split('&')]
        assert int(cells[1]) == s
        for exact, printed in zip((diff / n, r, S.exp(r - c0)), cells[2:]):
            assert abs((exact - S.Rational(printed)).evalf(40)) < S.Rational(1, 200000)
        print(f'  n={n:2d}  (log S-L)/n={(diff/n).evalf(12)}  r={r.evalf(12)}  '
              f'ratio={S.exp(r - c0).evalf(10)}')
    print('Table of small orders OK;  c =', c.evalf(15), ' C_0 =', c0.evalf(15))


def predictor():
    """Constant and linear coefficient of the conjectured formula; block sizes 3, 4."""
    t = S.symbols('t')
    u, r, w = t / (1 + t), -2 * t**2 / (1 + t), 2 * t / (1 + 2 * t)
    parts = [-3 * r**2 / 8, t * (r * u + 2 * u**2) / 2, t**2 * (-6 * r - 12 * u) / 12,
             -t**2 * u**2 / 2, 2 * t**3 / 9, t**3 * u / 2, -t**4 / 4, t**4 / 24,
             (r + t**2 - t * u)**2 * w / 4, u**3 / 3]
    corr = S.factor(sum(parts))
    assert corr.subs(t, 1) == -S.Rational(11, 72)
    x = S.Symbol('x', positive=True)
    n = 1 / x
    m, d = n * (n - 1) / 2, n - 2
    logdet = S.log(1 + 2 * t) + (n - 1) * S.log(1 + (n - 4) * t / d) + (m - n) * S.log(1 - 2 * t / d)
    val = (m / 3 * S.log(1 - 2 * x) - logdet.subs(t, 1) / 2 - m / (6 * d) + corr.subs(t, 1)
           + S.log(3) + (n - 1) * S.log(2))
    c = S.Rational(1, 12) + S.log(2) / 2
    c0 = S.Rational(19, 72) + S.log(S.Rational(3, 2)) / 2
    assert S.simplify(S.series(val - c / x - c0, x, 0, 1).removeO()) == 0
    k = S.symbols('k', positive=True, integer=True)
    coef = S.log(k - 1) / 2 + (k - 2) / 2 - (k - 2)**2 / 12
    shift = (k - 2) * (k + 1) / (2 * k * (k - 1))
    assert S.simplify((coef - shift).subs(k, 3) - c) == 0
    print('Predictor: linear coefficient c, constant C_0, index factor 3*2^(n-1) OK')
    return t, corr


def low_order(packs, k, t, corr):
    """Coefficients of the normalised log generating function, by exact interpolation."""
    n = S.Symbol('n')
    a, q = k - 2, k * (k - 1) // 2
    m = n * (n - 1) / 2
    d = prod(n - i for i in range(2, k)) / factorial(a)
    ell = {}
    for v in range(11):
        b, row = packs[k, v], [0]
        for j in range(1, len(b)):
            row.append(b[j] - sum(S.Rational(i, j) * row[i] * b[j - i] for i in range(1, j)))
        ell[v] = row
    deg = len(ell[0]) - 1
    fs = ((a * t - S.log(1 + a * t)) / 2 - a * a * t * t / 12).series(t, 0, deg + 1).removeO().expand()
    const = -S.log(1 + 2 * t) / 2 + S.log(1 + t) / 2 + t / (1 + t) - t / 2 + t * t / 2 - t * t / 12 + corr
    cs = const.series(t, 0, deg + 1).removeO().expand()
    p = {}
    for j in range(1, deg + 1):
        p[j] = S.interpolate([(v, ell[v][j]) for v in range(a * j + 3)], n).expand()
        assert all(p[j].subs(n, v) == ell[v][j] for v in range(11))
        val = -m / j + ((q - 1) * m / q if j == 1 else 0)
        val += sum(p[i] * S.binomial(q * i + j - i - 1, j - i) / d**i for i in range(1, j + 1))
        num, den = S.cancel(val).as_numer_denom()
        quo = S.div(num, den, n)[0].expand()
        assert S.degree(quo, n) <= 1 and quo.coeff(n, 1) == fs.coeff(t, j)
        if k == 3:
            assert quo.coeff(n, 0) == cs.coeff(t, j)
    print(f'Formal expansion for block size {k} OK through degree {deg}')


def ledger():
    """Lemma 8.8: the difference of the two sides is O(H^2)."""
    mp.mp.dps = 260
    c = mp.mpf(1) / 12 + mp.log(2) / 2
    f = lambda x: (x - mp.log(1 + x)) / 2 - x * x / 12
    f1 = mp.mpf(5) / 12 - mp.log(2) / 2
    assert abs(f(mp.mpf(1)) - f1) < mp.mpf(10)**-200 and abs(mp.log(2) - mp.mpf(1) / 3 + f1 - c) < mp.mpf(10)**-200
    out = []
    for e in (20, 40, 60, 80):
        n = 10**e + 3
        h = int(mp.power(n, mp.mpf(2) / 5)) // 6 * 6 + 1
        N, L = n - h, n - h - 1
        assert n % 6 == 1 and N % 2 == 0 and N * (L - h) % 6 == 0
        i, b, bs = N * (L - h) // 6, n * (n - 1) // 6, mp.mpf(N) * L / 6
        lg = mp.loggamma
        mi = (i * mp.log(mp.mpf(N) * (N - 1) * (N - 2) / 6) - lg(i + 1)
              + 3 * (lg(bs + 1) - lg(bs - i + 1) - i * mp.log(bs)))
        lhs = (mi + N * f(mp.mpf(i) / bs) + N * mp.log(2 / mp.sqrt(2 * mp.pi * h))
               + N * (lg(h + 1) - mp.mpf(h) / 2 * mp.log(h)))
        rhs = b * (mp.log(n) - 2) + c * n - mp.mpf(h) * (h - 1) / 6 * (mp.log(n) - 2)
        out.append((lhs - rhs) / mp.mpf(h)**2)
    assert all(abs(x) < 2 for x in out)
    print('Ledger: difference / H^2 =', *[mp.nstr(x, 6) for x in out])


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        packs = packings(tmp)
        exact_counts(tmp)
    table()
    t, corr = predictor()
    for k in (3, 4):
        low_order(packs, k, t, corr)
    ledger()
    print('PASS')
