#!/usr/bin/env python3
"""Wave 22D (Opus): exact realisable polytopes of typed pieces.

R~(X, frame) = { mu : X realises mu up to RJ -> J }  (= (R(X) + cone(e_RJ - e_J)) intersected with mu >= 0).
Computed exactly by an LP support oracle plus exact cdd (GMP) hulls:
  1. collect exact optimisers for coordinate and random directions;
  2. hull them (exact);  3. for every facet / linearity, minimise its functional over R~ exactly;
  a violated facet yields a new point; stop when every facet and linearity is certified.
The oracle LP is solved exactly: float HiGHS support -> exact simplex on the support -> integer reduced-cost
check of every column -> add violators -> repeat (Wave 13A TourLP pattern, general objective).
"""
import os
import sys
import random
import math
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w13_opus_4port_lib as L13   # noqa: E402
import gp43_w22d_opus_lib as D          # noqa: E402

UJ, URJ = D.U['J'], D.U['RJ']


def exact_lp_min_slow(c, Aub, bub, Aeq, beq, max_rounds=40):
    """min c.x s.t. Aub x <= bub, Aeq x = beq, x >= 0; Aub/Aeq int64 numpy (rows x cols), c ints/Fractions,
    b Fractions.  Returns (status, obj, x dict col->Fraction)."""
    nC = Aub.shape[1] if Aub.size else Aeq.shape[1]
    cf = np.array([float(v) for v in c])
    res = linprog(cf, A_ub=Aub.astype(float) if len(bub) else None, b_ub=[float(v) for v in bub] if len(bub) else None,
                  A_eq=Aeq.astype(float) if len(beq) else None, b_eq=[float(v) for v in beq] if len(beq) else None,
                  bounds=[(0, None)] * nC, method='highs')
    if res.status == 2:
        return 'infeasible', None, None
    assert res.status == 0, res.message
    cols = set(np.nonzero(res.x > 1e-12)[0].tolist())
    cols |= set(np.argsort(-res.x)[:5].tolist())
    cF = [F(v) for v in c]
    # scale c to integers for the reduced-cost check
    for _ in range(max_rounds):
        idx = sorted(cols)
        Au = [[F(int(Aub[r, j])) for j in idx] for r in range(Aub.shape[0])]
        Ae = [[F(int(Aeq[r, j])) for j in idx] for r in range(Aeq.shape[0])]
        st, x, obj, yu, ye = L13.exact_simplex([cF[j] for j in idx], Au, list(bub), Ae, list(beq))
        if st == 'infeasible':
            cols |= set(np.argsort(-res.x)[:len(cols) + 50].tolist())
            continue
        assert st == 'opt', st
        y = list(yu) + list(ye)
        Aall = np.vstack([Aub, Aeq]) if Aeq.size and Aub.size else (Aub if Aub.size else Aeq)
        den = 1
        for v in y + cF:
            den = den * F(v).denominator // math.gcd(den, F(v).denominator)
        yi = [int(F(v) * den) for v in y]
        ci = np.array([int(F(v) * den) for v in cF], dtype=object)
        red = ci.copy()
        for r, yv in enumerate(yi):
            if yv:
                red = red - Aall[r].astype(object) * yv
        viol = [j for j in range(nC) if red[j] < 0]
        if not viol:
            xs = {idx[k]: x[k] for k in range(len(idx)) if x[k] != 0}
            # independent exact primal re-check
            for r in range(Aub.shape[0]):
                assert sum(int(Aub[r, j]) * v for j, v in xs.items()) <= bub[r]
            for r in range(Aeq.shape[0]):
                assert sum(int(Aeq[r, j]) * v for j, v in xs.items()) == beq[r]
            assert all(v >= 0 for v in xs.values())
            dual = sum(F(a) * b for a, b in zip(y, list(bub) + list(beq)))
            assert dual == obj, (dual, obj)
            return 'opt', obj, xs
        viol.sort(key=lambda j: red[j])
        cols |= set(viol[:200])
    raise RuntimeError('no convergence')


def exact_lp_min(c, Aub, bub, Aeq, beq):
    """Fast exact path (HiGHS basis -> exact flint solve -> full exact primal/dual check), slow fallback."""
    import gp43_w22d_opus_xlp as XL
    return XL.exact_lp_min(c, Aub, bub, Aeq, beq, fallback=exact_lp_min_slow)


class Oracle:
    """Support oracle of R~(piece, frame) for a TypedPiece."""

    def __init__(self, tp, frame, extra_eq=None, free=None):
        st, feats, ub, eqx = tp.build(frame, free=free)
        self.st = st
        n = len(st)
        K = feats.shape[1]
        rows_ub, b_ub, rows_eq, b_eq = [], [], [], []

        def vec(sc, uc):
            v = np.zeros(n, dtype=np.int64)
            if sc is not None:
                v += np.array(list(sc)[:9] + [0] * (9 - len(list(sc)[:9])), dtype=np.int64)[st]
            if uc is not None:
                v += feats @ np.array(uc, dtype=np.int64)
            return v
        for sc, uc, b, *_ in ub:
            rows_ub.append(vec(sc, uc)); b_ub.append(F(b))
        for sc, uc, b in eqx:
            rows_eq.append(vec(sc, uc)); b_eq.append(F(b))
        rows_eq.append(np.ones(n, dtype=np.int64)); b_eq.append(F(1))
        # columns: n laws + delta (RJ <- J transfer)
        Aub = np.array(rows_ub, dtype=np.int64).reshape(len(rows_ub), n)
        Aeq = np.array(rows_eq, dtype=np.int64).reshape(len(rows_eq), n)
        Aub = np.hstack([Aub, np.zeros((Aub.shape[0], 1), dtype=np.int64)])
        Aeq = np.hstack([Aeq, np.zeros((Aeq.shape[0], 1), dtype=np.int64)])
        # delta <= mass of J
        jr = np.r_[-(st == UJ).astype(np.int64), [1]]
        Aub = np.vstack([Aub, jr]); b_ub.append(F(0))
        self.Aub, self.bub, self.Aeq, self.beq = Aub, b_ub, Aeq, b_eq
        # state indicator matrix (9 x (n+1)) for mu
        M = np.zeros((9, n + 1), dtype=np.int64)
        for s in range(9):
            M[s, :n] = (st == s)
        M[URJ, n] += 1; M[UJ, n] -= 1
        self.M = M
        self.n = n

    def minimize(self, w):
        """min w.mu over R~ ; returns (value, mu) exactly, or None if empty."""
        c = [sum(F(w[s]) * int(self.M[s, j]) for s in range(9)) for j in range(self.n + 1)]
        st, obj, xs = exact_lp_min(c, self.Aub, self.bub, self.Aeq, self.beq)
        if st != 'opt':
            return None
        mu = [sum(int(self.M[s, j]) * v for j, v in xs.items()) for s in range(9)]
        return obj, mu


def hull_H(points):
    import cdd.gmp as g
    rows = [[F(1)] + [F(v) for v in p] for p in points]
    m = g.matrix_from_array(rows, rep_type=g.RepType.GENERATOR)
    p = g.polyhedron_from_matrix(m)
    H = g.copy_inequalities(p)
    lin = set(H.lin_set)
    ineqs, eqs = [], []
    for i, r in enumerate(H.array):
        b, a = F(r[0]), [F(v) for v in r[1:]]
        (eqs if i in lin else ineqs).append((a, b))     # b + a.x >= 0  (or == 0)
    return ineqs, eqs


def hull_V(ineqs, eqs):
    """Vertices of {b + a.x >= 0 (ineqs), b + a.x == 0 (eqs)} exactly."""
    import cdd.gmp as g
    rows = [[b] + a for a, b in eqs] + [[b] + a for a, b in ineqs]
    m = g.matrix_from_array(rows, lin_set=set(range(len(eqs))), rep_type=g.RepType.INEQUALITY)
    p = g.polyhedron_from_matrix(m)
    G = g.copy_generators(p)
    out = []
    for r in G.array:
        assert r[0] == 1, 'unbounded'
        out.append(tuple(F(v) for v in r[1:]))
    return out


def realisable_polytope(orc, seed=1, nrand=24, log=None):
    rnd = random.Random(seed)
    pts = []
    dirs = []
    for s in range(9):
        e = [0] * 9; e[s] = 1; dirs.append(e); dirs.append([-x for x in e])
    for _ in range(nrand):
        dirs.append([rnd.randint(-6, 6) for _ in range(9)])
    for w in dirs:
        r = orc.minimize(w)
        if r is None:
            return None
        if tuple(r[1]) not in pts:
            pts.append(tuple(r[1]))
    it = 0
    while True:
        it += 1
        ineqs, eqs = hull_H(pts)
        new = []
        for a, b in eqs:
            for sgn in (1, -1):
                w = [sgn * x for x in a]
                val, mu = orc.minimize(w)
                if val + sgn * b < 0:
                    new.append(tuple(mu))
        for a, b in ineqs:
            # perturb slightly to land on a vertex of the face
            val, mu = orc.minimize(a)
            if val + b < 0:
                new.append(tuple(mu))
        new = [p for p in dict.fromkeys(new) if p not in pts]
        if log:
            log(f'  iter {it}: {len(pts)} pts, {len(ineqs)} facets, {len(eqs)} eqs, {len(new)} new')
        if not new:
            return dict(points=pts, ineqs=ineqs, eqs=eqs, vertices=hull_V(ineqs, eqs))
        pts += new


def fmt_ineq(a, b):
    terms = []
    for s, x in zip(D.UST, a):
        if x:
            terms.append(f'{x}*{s}')
    return ' + '.join(terms) + f' >= {-b}'
