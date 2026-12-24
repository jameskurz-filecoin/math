#!/usr/bin/env python3
"""Wave 18D (Opus) -- census of the candidate invariant family G for the SP Closing Law.

Uniform frame.  A non-edge block X has a root composition sharing a pair of boundary vertices of Q,
the RAILS (r1, r2), and running along the other pair, the ENDS (e1, e2):
    series-rooted   X:  rails = (a, b) faces (top, bottom),   ends = (s, t) terminals;
    parallel-rooted X:  rails = (s, t) terminals,             ends = (a, b) faces (top, bottom).
Uniform states (9 in all, colours up to swap):
    Eq1 : rails differ, e1 = e2 = r1         Eq2 : rails differ, e1 = e2 = r2
    D=  : rails differ, e1 = r1, e2 = r2      Dx  : rails differ, e1 = r2, e2 = r1
    h1  : r1 = r2 = c, e1 = c != e2           h2  : r1 = r2 = c, e2 = c != e1
    J   : r1 = r2 != e1 = e2, nothing joined
    RJ  : r1 = r2 != e1 = e2, rails joined    EJ  : same colours, ends joined
Family  G = { J = EJ = 0,  Eq1+Eq2 = h1+h2 =: h,  D= + Dx = 2/3 - h,  RJ = 1/3 - h,  0 <= h <= 1/3 }.
Closing law  nu = (Eq1 + Eq2 + RJ)/3.

This script checks EXACTLY that every block in the Wave 16C censuses realises all 5 vertices of
G_p = G + {four port loads <= 2/3} (gp43_w18_opus_spcl_lib) and nu (in its own root frame), using Wave 16C's tree LP (gp43_w16_opus_sp_closing_law.member_exact).
"""
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from itertools import product
from gp43_w16_opus_sp_closing_law import member_exact, relabel
from gp43_w16_opus_sp_treelp import tree_str
from gp43_w16_opus_sp_exhaustive import blocks

U = ['Eq1', 'Eq2', 'D=', 'Dx', 'h1', 'h2', 'J', 'RJ', 'EJ']
# uniform state -> Wave 13A / 16C state index (0:'01' 1:'02' 2:'03' 3:'12' 4:'13' 5:'23' 6:J 7:P1=P_TB 8:P2=P_LR)
SER = {'Eq1': 5, 'Eq2': 0, 'D=': 4, 'Dx': 1, 'h1': 3, 'h2': 2, 'J': 6, 'RJ': 8, 'EJ': 7}
PAR = {'Eq1': 3, 'Eq2': 2, 'D=': 4, 'Dx': 1, 'h1': 5, 'h2': 0, 'J': 6, 'RJ': 7, 'EJ': 8}
T3 = F(1, 3)


def to_frame(u, root):
    """u: dict uniform-state -> prob.  root 'H' (series) or 'V' (parallel)."""
    m = SER if root == 'H' else PAR
    mu = [F(0)] * 9
    for k, v in u.items():
        mu[m[k]] += F(v)
    assert sum(mu) == 1
    return mu


def g_vertices():
    out = []
    for d in ('D=', 'Dx'):
        out.append({d: F(2, 3), 'RJ': T3})
    for e in ('Eq1', 'Eq2'):
        for hh in ('h1', 'h2'):
            for d in ('D=', 'Dx'):
                out.append({e: T3, hh: T3, d: T3})
    return out


NU = {'Eq1': T3, 'Eq2': T3, 'RJ': T3}


def root_of(t):
    if t == 'D':
        return 'H'
    if t == 'B':
        return 'V'
    return t[0]


def check(t, laws):
    r = root_of(t)
    return [member_exact(t, to_frame(u, r)) for u in laws]


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    NL = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    from gp43_w18_opus_spcl_lib import Gp_vertices, U7
    laws = [dict(zip(U7, v)) for v in Gp_vertices()] + [NU]
    names = ['Gp' + str(i) for i in range(len(laws) - 1)] + ['nu']
    t0 = time.time()
    res = {}
    fails = []
    for n in range(2, N + 1):
        ok = 0; tot = 0
        for t in blocks(n, None):
            r = check(t, laws)
            tot += 1
            if all(r):
                ok += 1
            else:
                fails.append((tree_str(t), [names[i] for i, x in enumerate(r) if not x]))
                print('FAIL', fails[-1], flush=True)
        res[f'finite n={n}'] = [ok, tot]
        print(f'finite n={n}: {ok}/{tot} blocks realise all 5 G_p-vertices and nu  ({time.time()-t0:.0f}s)', flush=True)
    for n in range(1, NL + 1):
        ok = 0; tot = 0
        for t in blocks(n, None):
            for lab in product('eDB', repeat=n):
                tt = relabel(t, lab, iter(lab))
                if tt == 'e':
                    continue
                r = check(tt, laws)
                tot += 1
                if all(r):
                    ok += 1
                else:
                    fails.append((tree_str(tt), [names[i] for i, x in enumerate(r) if not x]))
                    print('FAIL', fails[-1], flush=True)
        res[f'limit leaves n={n}'] = [ok, tot]
        print(f'leaves in {{e,D,B}}, n={n}: {ok}/{tot}  ({time.time()-t0:.0f}s)', flush=True)
    here = os.path.dirname(os.path.abspath(__file__))
    json.dump(dict(results=res, fails=fails), open(os.path.join(here, '..', 'notes', 'grand_prize_43',
              'wave18_opus_spcl_family_census.json'), 'w'), indent=1)
