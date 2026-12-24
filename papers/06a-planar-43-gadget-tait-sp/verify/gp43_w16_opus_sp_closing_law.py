#!/usr/bin/env python3
"""Wave 16C (Opus) -- EXACT check of the Closing-Law conjecture:
   every series-rooted SP block X realises nu_S2 = (01 + 23 + P_LR)/3,
   every parallel-rooted SP block X realises nu_P2 = (03 + 12 + P_TB)/3
(with all internal loads <= 2/3).  This implies CPC(1/3) for every closed SP medial (Lemma 9).
Exhaustive over canonical blocks with n edges (leaves 'e'), and over blocks whose leaves are also the
limit chains D (infinite series path) and B (infinite parallel bundle)."""
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from itertools import product
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from gp43_w13_opus_4port_lib import exact_simplex
from gp43_w16_opus_sp_treelp import TreeLP, tree_str
from gp43_w16_opus_sp_exhaustive import blocks

T3 = F(1, 3)
NU_S2 = [T3, 0, 0, 0, 0, T3, 0, 0, T3]
NU_P2 = [0, 0, T3, T3, 0, 0, 0, T3, 0]


def member_exact(t, mu):
    lp = TreeLP(t)
    ub = []
    for d, r in lp.ub[:-4]:                     # drop root port rows
        d = dict(d); co = d.pop(0, 0)
        ub.append((d, F(r).limit_denominator(3) - co * F(2, 3)))
    eq = [(dict(d), F(r)) for d, r in lp.eq[:-1]]
    for s in range(9):
        eq.append((dict(lp.root_mu[s]), F(mu[s])))
    nvar = lp.nvar
    A = lil_matrix((max(1, len(ub)), nvar)); b = np.zeros(max(1, len(ub)))
    for i, (d, r) in enumerate(ub):
        for v, c in d.items(): A[i, v] = c
        b[i] = float(r)
    E = lil_matrix((len(eq), nvar)); be = np.zeros(len(eq))
    for i, (d, r) in enumerate(eq):
        for v, c in d.items(): E[i, v] = c
        be[i] = float(r)
    res = linprog(np.zeros(nvar), A_ub=A.tocsr(), b_ub=b, A_eq=E.tocsr(), b_eq=be,
                  bounds=[(0, 0)] + [(0, None)] * (nvar - 1), method='highs')
    cols = list(range(1, nvar))
    tries = ([sorted(v for v in cols if res.x[v] > 1e-10)] if res.status == 0 else []) + [cols]
    for S in tries:
        idx = {v: k for k, v in enumerate(S)}
        def rows(R):
            out = []
            for d, r in R:
                row = [F(0)] * len(S)
                for v, c in d.items():
                    if v in idx: row[idx[v]] = F(c)
                out.append(row)
            return out
        st, x, _, _, _ = exact_simplex([F(0)] * len(S), rows(ub), [r for _, r in ub], rows(eq), [r for _, r in eq])
        if st == 'opt':
            sol = {S[k]: x[k] for k in range(len(S)) if x[k]}
            for d, r in ub:
                assert sum(F(c) * sol.get(v, 0) for v, c in d.items()) <= r
            for d, r in eq:
                assert sum(F(c) * sol.get(v, 0) for v, c in d.items()) == r
            return True
        if st == 'infeasible' and S is cols:
            return False
    return False


def relabel(t, labels, it):
    if t == 'e':
        return next(it)
    return (t[0], relabel(t[1], labels, it), relabel(t[2], labels, it))


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    NL = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    t0 = time.time()
    res = {}
    for n in range(2, N + 1):
        ok = bad = 0
        for t in blocks(n, None):
            mu = NU_S2 if t[0] == 'H' else NU_P2
            if member_exact(t, mu): ok += 1
            else:
                bad += 1; print('FAIL', tree_str(t), flush=True)
        res[f'finite n={n}'] = (ok, bad)
        print(f'finite leaves, n={n}: {ok} realise the closing law, {bad} fail  ({time.time()-t0:.0f}s)', flush=True)
    for n in range(1, NL + 1):
        ok = bad = 0
        for t in blocks(n, None):
            for lab in product('eDB', repeat=n):
                tt = relabel(t, lab, iter(lab))
                if tt == 'e':
                    continue
                root = tt if tt in ('D', 'B') else tt[0]
                mu = NU_S2 if root in ('H', 'D') else NU_P2
                if member_exact(tt, mu): ok += 1
                else:
                    bad += 1; print('FAIL', tree_str(tt), flush=True)
        res[f'limit leaves n={n}'] = (ok, bad)
        print(f'leaves in {{e,D,B}}, n={n}: {ok} realise the closing law, {bad} fail  ({time.time()-t0:.0f}s)', flush=True)
    here = os.path.dirname(os.path.abspath(__file__))
    json.dump(res, open(os.path.join(here, '..', 'notes', 'grand_prize_43', 'wave16_opus_sp_closing_law.json'), 'w'), indent=1)
