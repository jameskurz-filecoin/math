#!/usr/bin/env python3
"""Wave 30A (Opus): the Z-test on wheels, recast on the medial graph M(W_k) = C_n(1,2) (n = 2k, the antiprism).

Independent of the Q-colouring engine.  Vertices 0..n-1 (z_j: spokes at odd j, rims at even j in W_k), edges
{j, j+1} ("1-edges") and {j, j+2} ("2-edges").  Corner cyclic order at every vertex: (-2, -1, +1, +2).
A forest 2-colouring of Q with every quad != e* in a 2-mono state  <->  a Hamiltonian cycle of C_n(1,2)
(the USED = non-mono corners), with e* either in a 2-mono state (the cycle passes e* once) or in a four-port
state (a figure-eight: two cycles meeting only at e*; the turn pairing {+1,+2}|{-1,-2} is 'TT', the pairing
{-1,+1}|{-2,+2} is 'PP'; the crossing pairing is impossible in the plane).
Transition classes at a vertex (pair of used offsets): P = {-1,+1} or {-2,+2};  T = {+1,+2} or {-1,-2};
X = {-1,+2} or {-2,+1}.  The Z law at a vertex != e*: P = T = X = 1/3, every edge used with probability <= 2/3.
Dictionary at e* = vertex 0 (a rim vertex r_1 of W_k; frame S):
   Eq1 = {-2,+2}, Eq2 = {-1,+1}, h1 = {+1,+2}, h2 = {-1,-2}, D= = {+1,-2}, Dx = {-1,+2}, RJ_S = TT, EJ_S = PP.
Frame P at the same vertex is the 90-degree rotation rho (Eq <-> h, RJ <-> EJ); a spoke e* is the same vertex
class by the rotation j -> j+1 of the circulant composed with rho (self-duality of W_k).
Targets: U0..U3 and M(theta) = theta*Vsym + (1-theta)*V0 (four-port mass as RJ; J does not occur).
Exact LP (HiGHS basis -> exact flint check, Wave 22D xlp).
Usage: circ.py <nmin> <nmax> [out.jsonl]
"""
import os
import sys
import json
import time
from fractions import Fraction as F
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
_PYLIB = '/opt/work/w30a/pylib'
if os.path.isdir(_PYLIB):
    sys.path.insert(0, _PYLIB)
import gp43_w22d_opus_xlp as XL      # noqa: E402
import gp43_w22d_opus_poly as PO     # noqa: E402

OFF = (-2, -1, 1, 2)
PAIR_STATE_S = {frozenset((-2, 2)): 'Eq1', frozenset((-1, 1)): 'Eq2', frozenset((1, 2)): 'h1',
                frozenset((-1, -2)): 'h2', frozenset((1, -2)): 'D=', frozenset((-1, 2)): 'Dx'}
RHO = {'Eq1': 'h1', 'h1': 'Eq1', 'Eq2': 'h2', 'h2': 'Eq2', 'D=': 'D=', 'Dx': 'Dx', 'RJ': 'EJ', 'EJ': 'RJ'}
CLS = {frozenset((-1, 1)): 'P', frozenset((-2, 2)): 'P', frozenset((1, 2)): 'T', frozenset((-1, -2)): 'T',
       frozenset((-1, 2)): 'X', frozenset((-2, 1)): 'X'}
T3 = F(1, 3)
ST = ['Eq1', 'Eq2', 'D=', 'Dx', 'h1', 'h2', 'RJ', 'EJ']


def ham_cycles(n):
    """All Hamiltonian cycles of C_n(1,2) through 0, each once (as a sorted tuple of edges), plus
    figure-eights at 0 (two cycles sharing only vertex 0) with their pairing.  Returns list of
    (edges frozenset, kind) with kind in {'ham', 'TT', 'PP'}."""
    nb = {j: [(j + d) % n for d in OFF] for j in range(n)}
    out = set()
    # Hamiltonian cycles: paths from 0 visiting all vertices, closing back to 0.
    seen = [False] * n
    path = [0]
    seen[0] = True

    def dfs(v, cnt):
        if cnt == n:
            if 0 in nb[v]:
                es = frozenset(frozenset((path[i], path[(i + 1) % n])) for i in range(n))
                out.add((es, 'ham'))
            return
        for w in nb[v]:
            if not seen[w]:
                seen[w] = True; path.append(w)
                dfs(w, cnt + 1)
                path.pop(); seen[w] = False
    dfs(0, 1)
    # figure-eights: loop A = 0 -> ... -> 0 (length >= 3), then loop B = 0 -> ... -> 0 through all remaining
    # vertices, B leaving and entering 0 by the two edges A does not use.
    figs = set()
    ncross = [0]
    walk = [0]

    def close_fig():
        i1 = walk.index(0, 1)
        A, B = walk[:i1 + 1], walk[i1:]
        oa = frozenset((off(0, A[1], n), off(0, A[-2], n)))
        es = frozenset(frozenset((w[i], w[i + 1])) for w in (A, B) for i in range(len(w) - 1))
        if len(es) != n + 1:
            return
        kind = {frozenset((1, 2)): 'TT', frozenset((-1, -2)): 'TT', frozenset((-1, 1)): 'PP',
                frozenset((-2, 2)): 'PP'}.get(oa, 'cross')
        figs.add((es, kind))

    def dfs2(v, cnt, inB):
        for w in nb[v]:
            if w == 0:
                if not inB and len(walk) >= 3:
                    walk.append(0)
                    dfs2(0, cnt, True)
                    walk.pop()
                elif inB and cnt == n and walk[-1] != 0 and walk[walk.index(0, 1) + 1] != v:
                    used0 = {walk[1], walk[walk.index(0, 1) - 1], walk[walk.index(0, 1) + 1]}
                    if v not in used0:
                        walk.append(0); close_fig(); walk.pop()
            elif not seen[w]:
                if v == 0 and inB and w in (walk[1], walk[walk.index(0, 1) - 1]):
                    continue
                seen[w] = True; walk.append(w)
                dfs2(w, cnt + 1, inB)
                walk.pop(); seen[w] = False
    dfs2(0, 1, False)
    ncross = sum(1 for f in figs if f[1] == 'cross')
    return list(out) + [f for f in figs if f[1] != 'cross'], ncross


def off(a, b, n):
    d = (b - a) % n
    return d if d <= 2 else d - n


def transitions(es, n):
    """per vertex: frozenset of used offsets."""
    inc = {j: [] for j in range(n)}
    for e in es:
        a, b = tuple(e)
        inc[a].append(off(a, b, n)); inc[b].append(off(b, a, n))
    return {j: frozenset(inc[j]) for j in range(n)}


def build(n):
    cyc, ncross = ham_cycles(n)
    cols = []
    for es, kind in cyc:
        tr = transitions(es, n)
        st0 = PAIR_STATE_S.get(tr[0]) if kind == 'ham' else ('RJ' if kind == 'TT' else 'EJ')
        cols.append((es, kind, tr, st0))
    return cols, ncross


def lp_rows(cols, n, frame):
    """rows common to every target: Z law at j != 0 and edge usage <= 2/3 for edges not at 0."""
    N = len(cols)
    Aeq, beq, Aub, bub = [], [], [], []
    for j in range(1, n):
        for c in ('P', 'T', 'X'):
            Aeq.append([3 if CLS[col[2][j]] == c else 0 for col in cols]); beq.append(F(1))
    edges = set()
    for j in range(n):
        edges.add(frozenset((j, (j + 1) % n))); edges.add(frozenset((j, (j + 2) % n)))
    for e in edges:          # all edges, incl. the four at 0 (the child on their other side is a Z child)
        Aub.append([3 if e in col[0] else 0 for col in cols]); bub.append(F(2))
    Aeq.append([1] * N); beq.append(F(1))
    sts = [col[3] if frame == 'S' else RHO[col[3]] for col in cols]
    return Aeq, beq, Aub, bub, sts


def solve(cols, n, frame, mu):
    """mu: dict state -> prob (states as in ST, frame coordinates).  'RJ' realised exactly (no J here)."""
    Aeq, beq, Aub, bub, sts = lp_rows(cols, n, frame)
    for s in ST:
        Aeq.append([6 if x == s else 0 for x in sts]); beq.append(6 * F(mu.get(s, 0)))
    N = len(cols)
    r = XL.exact_lp_min([0] * N, np.array(Aub, dtype=np.int64), bub, np.array(Aeq, dtype=np.int64), beq,
                        fallback=PO.exact_lp_min_slow)
    return r


def theta_interval(cols, n, frame):
    Aeq, beq, Aub, bub, sts = lp_rows(cols, n, frame)
    N = len(cols)
    # mu(theta) = theta*(D= + Dx + RJ)/3 + (1-theta)*(h1 + h2 + RJ)/3; variables lam (N) + theta
    Aeq = [row + [0] for row in Aeq]
    for s in ST:
        row = [3 if x == s else 0 for x in sts]
        if s in ('D=', 'Dx'):
            Aeq.append(row + [-1]); beq.append(F(0))
        elif s in ('h1', 'h2'):
            Aeq.append(row + [1]); beq.append(F(1))
        elif s == 'RJ':
            Aeq.append(row + [0]); beq.append(F(1))
        else:
            Aeq.append(row + [0]); beq.append(F(0))
    Aub = [row + [0] for row in Aub] + [[0] * N + [1]]; bub = bub + [F(1)]
    out = []
    for sgn in (1, -1):
        r = XL.exact_lp_min([0] * N + [sgn], np.array(Aub, dtype=np.int64), bub, np.array(Aeq, dtype=np.int64), beq,
                            fallback=PO.exact_lp_min_slow)
        if r[0] != 'opt':
            return None
        out.append(sgn * r[1])
    return tuple(out)


U = {'U0': {'Eq2': T3, 'Dx': T3, 'h1': T3}, 'U1': {'Eq2': T3, 'D=': T3, 'h2': T3},
     'U2': {'Eq1': T3, 'Dx': T3, 'h2': T3}, 'U3': {'Eq1': T3, 'D=': T3, 'h1': T3}}


def main():
    nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
    outp = sys.argv[3] if len(sys.argv) > 3 else None
    for n in range(nmin, nmax + 1, 2):
        t0 = time.time()
        cols, ncross = build(n)
        rec = dict(n=n, k=n // 2, ham=sum(1 for c in cols if c[1] == 'ham'),
                   TT=sum(1 for c in cols if c[1] == 'TT'), PP=sum(1 for c in cols if c[1] == 'PP'), cross=ncross)
        for fr in ('S', 'P'):
            rec[fr] = dict(U=[solve(cols, n, fr, U[u])[0] == 'opt' for u in ('U0', 'U1', 'U2', 'U3')])
            I = theta_interval(cols, n, fr)
            rec[fr]['I'] = None if I is None else [str(I[0]), str(I[1])]
        rec['secs'] = round(time.time() - t0, 1)
        print(rec, flush=True)
        if outp:
            with open(outp, 'a') as fh:
                fh.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main()
