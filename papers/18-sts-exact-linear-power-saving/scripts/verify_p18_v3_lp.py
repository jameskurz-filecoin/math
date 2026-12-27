"""Error budget of Theorem 1.1, in exact rational arithmetic.

Reads Table 2 (label tab:budget) of ../paper_v3.tex (or ../paper.tex) and compares the
row labels, the stars, the exponents and the values at alpha = 2/5 with the formulas used
in the proof.  The columns with references and sizes are not read.  Then checks the dual identity, the strict margin
in the repair step, and the optimum 4/5.  The five-parameter budget of version 2
(optimum 6/7) is reproduced for comparison.  SciPy is used only for an optional
floating-point cross-check.
"""
from fractions import Fraction as Q
from pathlib import Path
import re

try:
    from scipy.optimize import linprog
except ImportError:
    linprog = None

# size = N^(c0 + c1*alpha), with s = H^(1/4) and D = H^(1/2)
SIGMA, DELTA = Q(1, 4), Q(1, 2)
ROWS = [  # (start of table line, c0, c1, starred)
    ('Reserve pattern', Q(0), Q(2), False),
    ('Level count, density above', Q(3, 4), Q(0), False),
    ('Level count, density below', Q(1), Q(-1, 2), False),
    ('End pins', Q(1), Q(-1, 2), False),
    ('Middle pins, off-diagonal', Q(1, 2), Q(1, 2), False),
    ('Middle pins, triangles', Q(0), Q(3, 2), False),
    ('$^*$First and last', Q(1), 2 * SIGMA - 1, True),
    ('$^*$Middle matchings, $r', Q(1), -2 * SIGMA, True),
    ('$^*$Middle matchings, $4', Q(1), Q(-1), True),
    ('$^*$Peeling', Q(1), -2 * DELTA, True),
    ('$^*$Oriented', Q(1), DELTA - 1, True),
]
FORMULA = {r'$2\alpha$': (0, 2), '$3/4$': (Q(3, 4), 0), r'$1-\alpha/2$': (1, Q(-1, 2)),
           r'$(1+\alpha)/2$': (Q(1, 2), Q(1, 2)), r'$3\alpha/2$': (0, Q(3, 2)),
           r'$1-\alpha$': (1, -1)}


def value(row, alpha):
    return row[1] + row[2] * alpha


def check_table():
    root = Path(__file__).resolve().parents[1]
    tex = next(p for p in (root / 'paper_v3.tex', root / 'paper.tex') if p.exists()).read_text()
    end = tex.index(r'\label{tab:budget}')
    block = tex[tex.rindex(r'\begin{tabular}', 0, end):end]
    lines = [s for s in block.splitlines() if s.count('&') == 4 and 'Exponent' not in s]
    assert len(lines) == len(ROWS), len(lines)
    for line, row in zip(lines, ROWS):
        cells = [c.strip() for c in line.rstrip('\\ ').split('&')]
        assert cells[0].startswith(row[0]), (cells[0], row[0])
        assert tuple(map(Q, FORMULA[cells[3]])) == (row[1], row[2]), line
        assert Q(cells[4].strip('$')) == value(row, Q(2, 5)), line
        assert cells[0].startswith('$^*$') == row[3]
    print('Table: all', len(ROWS), 'rows: labels, stars, exponents and values agree')


def check_optimum():
    weights = (Q(1, 5), Q(4, 5))
    assert weights[0] * 2 + weights[1] * Q(-1, 2) == 0 and weights[1] == Q(4, 5)
    assert max(value(r, Q(2, 5)) for r in ROWS) == Q(4, 5)
    for num in range(1, 101):
        eps = Q(num, 10000)
        a = Q(2, 5) + eps / 3
        assert Q(1, 3) < a < Q(12, 25)
        top = max(value(r, a) for r in ROWS)
        starred = max(value(r, a) for r in ROWS if r[3])
        assert top == 2 * a == Q(4, 5) + 2 * eps / 3 < Q(4, 5) + eps
        assert 2 * a - starred == 5 * eps / 6 > 0
    print('Optimum 4/5; at alpha = 2/5 + eps/3 the repair margin is 5 eps/6')
    if linprog:
        res = linprog([0, 1], A_ub=[[float(r[2]), -1] for r in ROWS],
                      b_ub=[-float(r[1]) for r in ROWS],
                      bounds=[(1 / 3, 12 / 25), (None, None)], method='highs')
        assert res.success and abs(res.fun - .8) < 1e-9 and abs(res.x[0] - .4) < 1e-9
        print('HiGHS agrees')


def check_version2():
    """Rows (alpha, sigma, delta, xi, beta, 1) of the budget in version 2."""
    r = [tuple(map(Q, x)) for x in [
        (2, 0, 0, 0, 0, 0), (0, 0, 0, 0, 2, '1/2'), ('-1/2', 0, 0, 0, 0, 1),
        (0, 0, 0, 0, -1, 1), (0, 0, 0, -1, 0, 1), ('-1/2', 0, 0, 0, 0, 1),
        ('1/2', 0, 0, 0, 0, '1/2'), ('3/2', 0, 0, 0, 0, 0), (-1, 2, 0, 0, 0, 1),
        (0, -1, 0, 0, 0, 1), (-1, 0, 0, 0, 0, 1), (0, 0, -1, 0, 0, 1), (-1, 0, 1, 0, 0, 1)]]
    dual = {0: Q(1, 7), 8: Q(2, 7), 9: Q(4, 7)}
    assert [sum(w * r[i][j] for i, w in dual.items()) for j in range(6)] == [0] * 5 + [Q(6, 7)]
    p = tuple(map(Q, ('0.4295', '0.1425', '0.2140', '0.2100', '0.1667', 1)))
    v = [sum(a * b for a, b in zip(x, p)) for x in r]
    assert max(v) == Q(859, 1000) < Q(43, 50) and v[0] - max(v[8:]) == Q(3, 2000)
    print('Version 2 budget reproduced: optimum 6/7, concrete exponent 43/50')


if __name__ == '__main__':
    check_table()
    check_optimum()
    check_version2()
    print('PASS')
