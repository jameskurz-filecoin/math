#!/usr/bin/env python3
"""Wave 30A (Opus): integral 'sextuple' certificates for the M(theta) targets on wheels, on C_n(1,2):
six columns (Hamiltonian cycles / figure-eights at 0, repetition allowed) with weight 1/6 each, realising the
target at 0 and the Z law at every other vertex (each class P, T, X exactly twice, every edge not at 0 used at
most 4 times).  MILP (HiGHS) then exact integer re-check.  Prints the columns as block words.
Usage: circ_sext.py <n> <frame S|P> <target M12|V0|Vsym> [count]"""
import sys, os
import numpy as np
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w30a_opus_circ as C   # noqa: E402
from scipy.optimize import milp, LinearConstraint, Bounds

def target(name):
    if name == 'M12':
        return {'D=': 1, 'Dx': 1, 'h1': 1, 'h2': 1, 'RJ': 2}
    if name == 'V0':
        return {'h1': 2, 'h2': 2, 'RJ': 2}
    if name == 'Vsym':
        return {'D=': 2, 'Dx': 2, 'RJ': 2}

def word(col, n):
    es, kind, tr, st0 = col
    return kind + ' ' + ''.join({'P': 'p', 'T': 't', 'X': 'x'}[C.CLS[tr[j]]] if C.CLS.get(tr[j]) else '*' for j in range(n)) + \
        '  [' + ' '.join(f'{j}:{"/".join(str(o) for o in sorted(tr[j]))}' for j in range(n)) + ']'

def main():
    n, fr, tg = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    cnt = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    cols, _ = C.build(n)
    Aeq, beq, Aub, bub, sts = C.lp_rows(cols, n, fr)
    # integer version: counts c_i >= 0, sum = 6; class rows: 3*count = 6*(1/3)*... -> count of class = 2
    N = len(cols)
    A, lo, hi = [], [], []
    for j in range(1, n):
        for c in ('P', 'T', 'X'):
            A.append([1 if C.CLS[col[2][j]] == c else 0 for col in cols]); lo.append(2); hi.append(2)
    edges = set()
    for j in range(n):
        edges.add(frozenset((j, (j + 1) % n))); edges.add(frozenset((j, (j + 2) % n)))
    for e in edges:
        if 0 in e: continue
        A.append([1 if e in col[0] else 0 for col in cols]); lo.append(0); hi.append(4)
    mu = target(tg)
    for s in C.ST:
        A.append([1 if x == s else 0 for x in sts]); lo.append(mu.get(s, 0)); hi.append(mu.get(s, 0))
    A.append([1] * N); lo.append(6); hi.append(6)
    A = np.array(A, dtype=float)
    found = []
    extra_A, extra_lo, extra_hi = [], [], []
    for it in range(cnt):
        AA = np.vstack([A] + ([np.array(extra_A)] if extra_A else []))
        LL = lo + extra_lo; HH = hi + extra_hi
        res = milp(c=np.random.RandomState(it).rand(N), constraints=LinearConstraint(AA, LL, HH),
                   integrality=np.ones(N), bounds=Bounds(0, 6))
        if res.status != 0:
            print('no (more) integral sextuple:', res.message); break
        x = np.round(res.x).astype(int)
        # exact integer re-check
        assert (A @ x >= np.array(lo) - 1e-9).all() and (A @ x <= np.array(hi) + 1e-9).all()
        sup = [i for i in range(N) if x[i]]
        print(f'n={n} frame {fr} target {tg}: sextuple #{it}')
        for i in sup:
            print(f'   x{x[i]} e*={sts[i]:>3}  ' + word(cols[i], n))
        found.append(sup)
        extra_A.append([1 if i in sup else 0 for i in range(N)]); extra_lo.append(0); extra_hi.append(len(sup) - 1)

if __name__ == '__main__':
    main()
