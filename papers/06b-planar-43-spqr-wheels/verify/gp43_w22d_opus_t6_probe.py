#!/usr/bin/env python3
"""Wave 22D (Opus): exact analysis of the first HH-closure failure found by the sampled census:
skeleton T6 = plantri '6 bcdef,afec,abed,ace,adcbf,aeb' (6-vertex triangulation, 12 edges), e* = (0,4)
(the unique edge joining the two degree-5 vertices).  For the failing typings and frames: exact phase-1
certificate that V0 is not realisable, and which of U0..U3, V0, Vsym, nu ARE realisable (exact).
Also: does the failure survive if compound children are plain (dominance check) or if the piece's
compound children may also take V0 / H_p?"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w22d_opus_lib as D             # noqa: E402
import gp43_w22d_opus_verify_hh as VHH     # noqa: E402
import gp43_w22d_opus_verify_hp as VH      # noqa: E402
import gp43_w22d_opus_infeas_cert as IC    # noqa: E402
import gp43_w20_opus_lib as W              # noqa: E402

LINE = '6 bcdef,afec,abed,ace,adcbf,aeb'
P = W.from_plantri(LINE)
ES = [i for i, e in enumerate(P.edges) if set(e) == {0, 4}][0]
TT = [tuple(['cP'] * 11), tuple('cP cP cS cP cS cP r cP r cP cP'.split()), tuple('cP cP cP cS cP cP cS cP cP r cS'.split())]
TG = dict(VHH.TARGETS); TG['Vsym'] = D.NAMED['Vsym']; TG['nu'] = D.NAMED['nu']
print('T6 edges', P.edges, 'e*', P.edges[ES], 'degrees', [len(r) for r in P.rot], flush=True)
for tt in TT:
    tp = VHH.make(LINE, ES, tt)
    for fr in ('S', 'P'):
        got = {nm: D.test_fast(tp, fr, list(v))[0] for nm, v in TG.items()}
        print(' '.join(tt), fr, {k: (v == 'pass') for k, v in got.items()}, flush=True)
    v = IC.phase1(*IC.target_mats(tp, 'P', VH.V0))
    print('   exact phase-1 optimum for V0 in frame P:', v, '(> 0 = certified NOT realisable)', flush=True)
# dominance sanity: all children plain-P instead of compound-P
tp = VHH.make(LINE, ES, tuple(['plP'] * 11))
print('all plain-P children, frame P, V0:', D.test_fast(tp, 'P', list(VH.V0))[0], flush=True)
# all children R (HH) instead
tp = VHH.make(LINE, ES, tuple(['r'] * 11))
print('all R children, frame P, V0:', D.test_fast(tp, 'P', list(VH.V0))[0], flush=True)

# ---- follow-up: (a) is any bulk law M(theta) = theta*Vsym + (1-theta)*V0 realisable (exact, theta in [0,1])?
#                 (b) which single child, made plain, removes the obstruction?
from fractions import Fraction as F
import numpy as np
import gp43_w22d_opus_xlp as XL
import gp43_w22d_opus_poly as PO
tp = VHH.make(LINE, ES, TT[0])
def theta_range(tp, fr):
    st, feats, ub, eqx = tp.build(fr)
    # columns: lam (n) + theta (1).  mu(lam) = theta*Vsym + (1-theta)*V0 off {J,RJ}; J+RJ = 1/3; RJ <= 1/3
    eq = list(eqx); Aub_rows = [];
    Aub, bub, Aeq, beq = D._rows_to_mats(st, feats, eq, [(a, b, c, 0) for a, b, c, *_ in ub])
    Aub = Aub[:, :-1]; Aeq = Aeq[:, :-1]; n = len(st)
    Vs, V0 = D.NAMED['Vsym'], VH.V0
    rows, rhs = [], []
    for s in range(9):
        if s in (D.U['J'], D.U['RJ']): continue
        r = np.r_[(st == s).astype(np.int64), [0]]
        # sum lam[st==s] - theta*(Vs[s]-V0[s]) = V0[s] ; coefficients are multiples of 1/3 -> scale by 3
        r = 3 * r; r[-1] = -int(3 * (Vs[s] - V0[s])); rows.append(r); rhs.append(3 * V0[s])
    r = 3 * np.r_[((st == D.U['J']) | (st == D.U['RJ'])).astype(np.int64), [0]]; rows.append(r); rhs.append(F(1))
    A_eq = np.vstack([np.hstack([Aeq, np.zeros((Aeq.shape[0], 1), dtype=np.int64)])] + [np.array(rows)])
    b_eq = list(beq) + rhs
    A_ub = np.vstack([np.hstack([Aub, np.zeros((Aub.shape[0], 1), dtype=np.int64)]), np.r_[np.zeros(n, dtype=np.int64), [1]][None, :]])
    b_ub = list(bub) + [F(1)]
    out = []
    for sgn in (1, -1):
        r = XL.exact_lp_min([0] * n + [sgn], A_ub, b_ub, A_eq, b_eq, fallback=PO.exact_lp_min_slow)
        out.append(None if r[0] != 'opt' else sgn * r[1])
    return out
print('(a) realisable theta-range of the bulk segment, all-cP typing:',
      {fr: theta_range(tp, fr) for fr in ('S', 'P')}, '(None = empty)', flush=True)
for e in [x for x in range(len(P.edges)) if x != ES]:
    tt = list(TT[0]); idx = [x for x in range(len(P.edges)) if x != ES].index(e); tt[idx] = 'plP'
    r = D.test_fast(VHH.make(LINE, ES, tuple(tt)), 'P', list(VH.V0))[0]
    print(f'(b) child at edge {e} {P.edges[e]} made plain-P -> V0 frame P: {r}', flush=True)
