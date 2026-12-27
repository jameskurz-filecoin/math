"""The functions f and g in (1.4), and formula (1.6) against exact values of a_I.

The comparison covers N = 8, 9, 10, 1 <= I <= 8 and Q < 3/4.  The exact counts come from
enum_packings.cpp.
"""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import mpmath as mp
import sympy as sp

HERE = Path(__file__).resolve().parent
q = sp.symbols('q', positive=True)
C1 = q * (2 - q) / (1 + q)
C2 = -q * (2 * q**7 + 11 * q**6 + q**5 - 33 * q**4 + 17 * q**3 + 94 * q**2 + 64 * q + 36) / (
    2 * (1 - q) * (1 + q)**4)
f = (q - sp.log(1 + q)) / 2 - q**2 / 12
REG = (q**4 / 4 + 5 * q**3 / 6 - 9 * q**2 / 2 + 15 * q / 2 + sp.Rational(27, 2) * (1 / (1 + q) - 1)
       - 2 * (1 / (1 + q)**3 - 1)) / 6
g = REG + sp.log(1 - q) + sp.log(1 + q)

assert sp.simplify(6 * sp.diff(f, q) - C1) == 0 and f.subs(q, 0) == 0
assert sp.simplify(6 * sp.diff(g, q) - C2) == 0 and g.subs(q, 0) == 0
assert REG.subs(q, 1) == -sp.Rational(11, 72)
print("6f' = c_1, 6g' = c_2, f(0) = g(0) = 0, and g(Q) - log(1-Q) -> log 2 - 11/72")

with TemporaryDirectory() as tmp:
    exe = Path(tmp) / 'pack'
    subprocess.check_call(['c++', '-std=c++17', '-O3', str(HERE / 'enum_packings.cpp'), '-o', str(exe)])
    out = subprocess.check_output([str(exe)], text=True)
counts = {n: co for k, n, *co in (map(int, s.split()) for s in out.splitlines()) if k == 3}
F, G = sp.lambdify(q, f, 'mpmath'), sp.lambdify(q, g, 'mpmath')
mp.mp.dps = 40
last = {}
for N in (8, 9, 10):
    B = mp.mpf(N * (N - 1)) / 6
    for i in range(1, 9):
        Q = i / B
        if Q >= mp.mpf(3) / 4 or not counts[N][i]:
            break
        pred = (i * mp.log(mp.mpf(N * (N - 1) * (N - 2)) / 6) - mp.log(mp.factorial(i))
                + 3 * (mp.loggamma(B + 1) - mp.loggamma(B - i + 1) - i * mp.log(B))
                + (N + 1) * F(Q) + G(Q))
        err = mp.log(counts[N][i]) - pred
        assert abs(err) < mp.log(N) / N
        last[N, i] = err
        print(f'  N={N:2d} I={i} Q={mp.nstr(Q, 4):>6}  a_I={counts[N][i]:>12}  log a_I - formula = {mp.nstr(err, 4)}')
assert round(float(last[10, 8]), 3) == .028
print('PASS')
