#!/usr/bin/env python3
"""Wave 30A (Opus): G_theta interface engine (builds on Wave 22D's typed-piece engine, imported read-only).

Families (9 uniform states Eq1, Eq2, D=, Dx, h1, h2, J, RJ, EJ; each in the block's own frame):
  U0..U3            the four-port-free vertices (rho permutes them: rho U0 = U2, rho U1 = U3, ...)
  M(theta)          theta*Vsym + (1-theta)*V0,  Vsym = (D= + Dx + RJ)/3,  V0 = (h1 + h2 + RJ)/3
  G_I               conv(U0..U3, M(I))  for an interval I = [lo, hi]  (vertices M(lo), M(hi))
  GG(I_S, I_P)      conv(G_{I_S} u rho G_{I_P})  -- what an R-child realising G_{I_S} in frame S and G_{I_P} in
                    frame P offers its parent, in the child's frame-S coordinates (Wave 22D Lemma R / Thm 2)
  Z                 conv(U0..U3)  (= GG with both intervals empty; frame independent)
  K1                conv(U0..U3, Vsym, nu)  (compound SP blocks, Wave 22D)
Child slot codes:  'cS', 'cP' (compound, K1 in that frame), 'z' (R-child offering only Z),
                   ('r', IS, IP) with IS, IP intervals (tuples of Fractions, or None = empty).
"""
import os
import sys
from fractions import Fraction as F
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
_PYLIB = os.environ.get('W30A_PYLIB', '/opt/work/w30a/pylib')
if os.path.isdir(_PYLIB):
    sys.path.insert(0, _PYLIB)           # exact-GMP pycddlib (private install, does not touch /opt/mathvenv)
import gp43_w22d_opus_lib as D           # noqa: E402  (read-only import)
import gp43_w22d_opus_xlp as XL          # noqa: E402
import gp43_w22d_opus_poly as PO         # noqa: E402
import gp43_w22d_opus_fixpoint2 as FP    # noqa: E402
import gp43_w20_opus_lib as W            # noqa: E402

T3 = F(1, 3)
NAMED = dict(D.NAMED)
V0 = D.law(h1=T3, h2=T3, RJ=T3)
NAMED['V0'] = V0
U4 = [NAMED[k] for k in ('U0', 'U1', 'U2', 'U3')]
VSYM = NAMED['Vsym']
UJ, URJ = D.U['J'], D.U['RJ']


def M(th):
    th = F(th)
    return [th * a + (1 - th) * b for a, b in zip(VSYM, V0)]


def verts_GG(IS, IP):
    V = [tuple(u) for u in U4]
    for I, rot in ((IS, False), (IP, True)):
        if I is None:
            continue
        for th in sorted(set(I)):
            v = M(th)
            V.append(tuple(D.rho(v) if rot else v))
    return sorted(set(V))


_HC = {}


def H_of_verts(V):
    key = tuple(sorted(V))
    if key not in _HC:
        I, E = PO.hull_H([tuple(v) for v in key])
        _HC[key] = FP.to_engine(I, E)
    return _HC[key]


def K1_verts():
    return [tuple(NAMED[k]) for k in ('Vsym', 'nu', 'U0', 'U1', 'U2', 'U3')]


def child_type(slot):
    if slot in ('cS', 'cP'):
        return ('fam', slot[1], H_of_verts(K1_verts()), {'J': False, 'RJ': True})
    if slot in ('plS', 'plP'):
        return ('pl', slot[2])
    if slot == 'z':
        return ('fam', 'S', H_of_verts([tuple(u) for u in U4]), {'J': False, 'RJ': False, 'EJ': False})
    if slot == 'e':
        return 'e'
    _, IS, IP = slot
    return ('fam', 'S', H_of_verts(verts_GG(IS, IP)), {'J': False, 'RJ': IS is not None, 'EJ': IP is not None})


def make(line, es, tt):
    P = W.from_plantri(line) if isinstance(line, str) else line
    others = [e for e in range(len(P.edges)) if e != es]
    tau = {e: child_type(t) for e, t in zip(others, tt)}
    return D.TypedPiece(P, es, tau)


# --------------------------------------------------------------------------- tests
def test_target(tp, fr, mu, free=None):
    """'pass' (exact witness) / 'value' t* (exact) / 'infeasible'."""
    return D.test_fast(tp, fr, list(mu), free=free)[0]


def _theta_mats(tp, fr, free=None):
    """LP over (lambda_cols, theta): realise M(theta) up to RJ->J, 0 <= theta <= 1."""
    st, feats, ub, eqx = tp.build(fr, free=free)
    Aub, bub, Aeq, beq = D._rows_to_mats(st, feats, list(eqx), [(a, b, c, 0) for a, b, c, *_ in ub])
    Aub = Aub[:, :-1]; Aeq = Aeq[:, :-1]; n = len(st)
    rows, rhs = [], []
    for s in range(9):
        if s in (UJ, URJ):
            continue
        r = 3 * np.r_[(st == s).astype(np.int64), [0]]
        r[-1] = -int(3 * (VSYM[s] - V0[s])); rows.append(r); rhs.append(3 * V0[s])
    rows.append(3 * np.r_[((st == UJ) | (st == URJ)).astype(np.int64), [0]]); rhs.append(F(1))
    A_eq = np.vstack([np.hstack([Aeq, np.zeros((Aeq.shape[0], 1), dtype=np.int64)])] + [np.array(rows)])
    b_eq = list(beq) + rhs
    rj = np.r_[(st == URJ).astype(np.int64), [0]]      # RJ realised <= 1/3 (as asked)
    A_ub = np.vstack([np.hstack([Aub, np.zeros((Aub.shape[0], 1), dtype=np.int64)]),
                      np.r_[np.zeros(n, dtype=np.int64), [1]][None, :], 3 * rj[None, :]])
    b_ub = list(bub) + [F(1), F(1)]
    return n, A_ub, b_ub, A_eq, b_eq


def theta_interval(tp, fr, free=None):
    """Exact [lo, hi] of theta in [0,1] with M(theta) realisable, or None (empty: use theta_phase1)."""
    n, A_ub, b_ub, A_eq, b_eq = _theta_mats(tp, fr, free)
    out = []
    for sgn in (1, -1):
        r = XL.exact_lp_min([0] * n + [sgn], A_ub, b_ub, A_eq, b_eq, fallback=PO.exact_lp_min_slow)
        if r[0] != 'opt':
            return None
        out.append(sgn * r[1])
    return tuple(out)


def phase1(Aub, bub, Aeq, beq):
    """Exact phase-1 optimum (sum of artificial deviations); > 0 certifies infeasibility."""
    n = Aub.shape[1] if Aub.size else Aeq.shape[1]
    me, mu = Aeq.shape[0], Aub.shape[0]
    A1 = np.hstack([Aeq, np.eye(me, dtype=np.int64), -np.eye(me, dtype=np.int64), np.zeros((me, mu), dtype=np.int64)])
    A2 = np.hstack([Aub, np.zeros((mu, 2 * me), dtype=np.int64), -np.eye(mu, dtype=np.int64)])
    c = [0] * n + [1] * (2 * me + mu)
    r = XL.exact_lp_min(c, A2, list(bub), A1, list(beq), fallback=PO.exact_lp_min_slow)
    assert r[0] == 'opt', r[0]
    return r[1]


def theta_phase1(tp, fr, free=None):
    """Exact phase-1 optimum of 'some M(theta), theta in [0,1], realisable'.  > 0 => the whole segment fails."""
    _, A_ub, b_ub, A_eq, b_eq = _theta_mats(tp, fr, free)
    return phase1(A_ub, b_ub, A_eq, b_eq)


def target_phase1(tp, fr, mu, free=None):
    st, feats, ub, eqx = tp.build(fr, free=free)
    eq = list(eqx)
    for s in range(9):
        if s in (UJ, URJ):
            continue
        sc = [0] * 10; sc[s] = 1; eq.append((sc, None, mu[s]))
    sc = [0] * 10; sc[UJ] = 1; sc[URJ] = 1; eq.append((sc, None, mu[UJ] + mu[URJ]))
    sc = [0] * 10; sc[URJ] = 1
    ub2 = [(a, b, c, 0) for a, b, c, *_ in ub] + [(sc, None, mu[URJ], 0)]
    Aub, bub, Aeq, beq = D._rows_to_mats(st, feats, eq, ub2)
    return phase1(Aub[:, :-1], bub, Aeq[:, :-1], beq)


def profile(tp, frames=('S', 'P'), free=None):
    """Per frame: (tuple of U0..U3 pass flags, theta interval or None)."""
    out = {}
    for fr in frames:
        us = tuple(test_target(tp, fr, u, free) == 'pass' for u in U4)
        out[fr] = (us, theta_interval(tp, fr, free))
    return out


def fmt_I(I):
    return None if I is None else [str(I[0]), str(I[1])]
