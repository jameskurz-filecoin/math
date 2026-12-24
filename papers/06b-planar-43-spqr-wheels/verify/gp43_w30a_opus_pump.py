#!/usr/bin/env python3
"""Wave 30A (Opus): base sextuples WITH A PUMPABLE WINDOW for the wheel M(1/2) targets on C_n(1,2).

Window = positions c..c+7.  Required: four of the six columns (any kind) are pure braid tilings on the window with the
four distinct phases (braid letters by position in the block: 1 = X(-1,+2), 2 = T(+1,+2), 3 = T(-1,-2),
4 = X(-2,+1)), and the other two columns (any kind) have P(+-2) on the whole window.  Pumping Lemma (note): inserting
4 new vertices at the cut c+3|c+4 gives a sextuple for n+4 with the same property, so one base case per residue
of n mod 4 proves every larger n of that residue.
Usage: pump.py <n> <frame S|P> [c]   (frame S: target M(1/2)_S with TT figure-eights; P: M(1/2)_P with PP)"""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w30a_opus_circ as C        # noqa: E402
import gp43_w30a_opus_circ_sext as SX  # noqa: E402
from scipy.optimize import milp, LinearConstraint, Bounds

BR = {1: frozenset((-1, 2)), 2: frozenset((1, 2)), 3: frozenset((-1, -2)), 4: frozenset((-2, 1))}
P2 = frozenset((-2, 2))

def phase(col, n, c):
    es, kind, tr, st0 = col
    if all(tr[(c + i) % n] == P2 for i in range(8)):
        return 'F'
    for ph in range(4):
        if all(tr[(c + i) % n] == BR[(i + ph) % 4 + 1] for i in range(8)):
            return ph
    return None

def solve(n, fr, c):
    cols, _ = C.build(n)
    Aeq, beq, Aub, bub, sts = C.lp_rows(cols, n, fr)
    keep = [i for i, col in enumerate(cols) if phase(col, n, c) is not None]
    cols = [cols[i] for i in keep]; sts = [sts[i] for i in keep]
    N = len(cols)
    if N == 0:
        return None
    A, lo, hi = [], [], []
    for j in range(1, n):
        for cl in ('P', 'T', 'X'):
            A.append([1 if C.CLS[col[2][j]] == cl else 0 for col in cols]); lo.append(2); hi.append(2)
    edges = set()
    for j in range(n):
        edges.add(frozenset((j, (j + 1) % n))); edges.add(frozenset((j, (j + 2) % n)))
    for e in edges:
        if 0 in e: continue
        A.append([1 if e in col[0] else 0 for col in cols]); lo.append(0); hi.append(4)
    mu = {'D=': 1, 'Dx': 1, 'h1': 1, 'h2': 1, 'RJ': 2}
    for s in C.ST:
        A.append([1 if x == s else 0 for x in sts]); lo.append(mu.get(s, 0)); hi.append(mu.get(s, 0))
    for ph in range(4):
        A.append([1 if phase(col, n, c) == ph else 0 for col in cols]); lo.append(1); hi.append(1)
    A.append([1 if phase(col, n, c) == 'F' else 0 for col in cols]); lo.append(2); hi.append(2)
    A = np.array(A, dtype=float)
    res = milp(c=np.zeros(N), constraints=LinearConstraint(A, lo, hi), integrality=np.ones(N), bounds=Bounds(0, 6))
    if res.status != 0:
        return None
    x = np.round(res.x).astype(int)
    assert (A @ x >= np.array(lo) - 1e-9).all() and (A @ x <= np.array(hi) + 1e-9).all()
    return [(int(x[i]), sts[i], cols[i]) for i in range(N) if x[i]]

if __name__ == '__main__':
    n, fr = int(sys.argv[1]), sys.argv[2]
    cs = [int(sys.argv[3])] if len(sys.argv) > 3 else list(range(3, n - 10))
    for c in cs:
        sol = solve(n, fr, c)
        if sol:
            print(f'n={n} frame {fr} window {c}..{c+7}: FOUND')
            for mult, st, col in sol:
                print(f'   x{mult} e*={st:>3}  ' + SX.word(col, n))
            break
    else:
        print(f'n={n} frame {fr}: no pumpable base sextuple for windows {cs[0]}..{cs[-1]}')
