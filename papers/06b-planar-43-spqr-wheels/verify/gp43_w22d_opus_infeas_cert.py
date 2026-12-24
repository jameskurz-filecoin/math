#!/usr/bin/env python3
"""Wave 22D (Opus): EXACT infeasibility certificates for the negative claims (reviewer finding 3).

An LP {Aub x <= bub, Aeq x = beq, x >= 0} is infeasible iff the phase-1 LP
     min  1.(s+ + s-) + 1.r   s.t.  Aeq x + s+ - s- = beq,  Aub x - r <= bub,  x, s, r >= 0
has optimum > 0.  The phase-1 optimum is solved and certified exactly by gp43_w22d_opus_xlp (exact basis,
exact primal, exact duals, exact reduced costs, equal objectives), so a positive value is an exact proof.

Claims certified here:
  (a) Section 5.2: with the 16-vertex family of fixpoint2 'chains+k4' (fp2_chk4.json), the seed chains
      S(c,c,pl,c) and S(c,c,c,c) with x_1 free have EMPTY realisable sets  (no 3-shape interface);
  (b) K4, all five children compound-S (K1), frame S: Vsym is not realisable (the wall, exact).
"""
import os
import sys
import json
from fractions import Fraction as F
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w22d_opus_lib as D         # noqa: E402
import gp43_w22d_opus_xlp as XL        # noqa: E402
import gp43_w22d_opus_poly as PO       # noqa: E402
import gp43_w22d_opus_fixpoint2 as FP  # noqa: E402
import gp43_w22d_opus_verify_hp as VH  # noqa: E402


def phase1(Aub, bub, Aeq, beq):
    n = Aub.shape[1] if Aub.size else Aeq.shape[1]
    me, mu = Aeq.shape[0], Aub.shape[0]
    A1 = np.hstack([Aeq, np.eye(me, dtype=np.int64), -np.eye(me, dtype=np.int64), np.zeros((me, mu), dtype=np.int64)])
    A2 = np.hstack([Aub, np.zeros((mu, 2 * me), dtype=np.int64), -np.eye(mu, dtype=np.int64)])
    c = [0] * n + [1] * (2 * me + mu)
    r = XL.exact_lp_min(c, A2, list(bub), A1, list(beq), fallback=PO.exact_lp_min_slow)
    assert r[0] == 'opt', r[0]
    return r[1]


def oracle_mats(tp, frame, free=None):
    orc = PO.Oracle(tp, frame, free=free)
    return orc.Aub, orc.bub, orc.Aeq, orc.beq


def target_mats(tp, frame, mu, free=None):
    st, feats, ub, eqx = tp.build(frame, free=free)
    eq = list(eqx)
    for s in range(9):
        if s in (D.U['J'], D.U['RJ']):
            continue
        sc = [0] * 10; sc[s] = 1; eq.append((sc, None, mu[s]))
    sc = [0] * 10; sc[D.U['J']] = 1; sc[D.U['RJ']] = 1; eq.append((sc, None, mu[D.U['J']] + mu[D.U['RJ']]))
    sc = [0] * 10; sc[D.U['RJ']] = 1
    ub2 = [(a, b, c, 0) for a, b, c, *_ in ub] + [(sc, None, mu[D.U['RJ']], 0)]    # t = 0: no relaxation
    Aub, bub, Aeq, beq = D._rows_to_mats(st, feats, eq, ub2)
    return Aub[:, :-1], bub, Aeq[:, :-1], beq


def main():
    base = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'notes', 'grand_prize_43', 'gp43_w22d_opus_data')
    src = sys.argv[1] if len(sys.argv) > 1 else os.path.join(base, 'fp2_chk4.json')
    d = json.load(open(src))
    I = [([F(x) for x in a], F(b)) for a, b in d['ineqs']]; E = [([F(x) for x in a], F(b)) for a, b in d['eqs']]
    H = FP.to_engine(I, E)
    print('(a) family from', os.path.basename(src), ':', len(d['vertices']), 'vertices', flush=True)
    for tt in (('c', 'c', 'pl', 'c'), ('c', 'c', 'c', 'c')):
        X = ('chain', 4, tt, 'S', 2)
        FP._TP.clear(); tp = FP.make_piece(X, H)
        v = phase1(*oracle_mats(tp, 'S', free=2))
        print('    S(%s) with x1 free: exact phase-1 optimum = %s  ->  %s' % (','.join(tt), v, 'EMPTY (certified)' if v > 0 else 'nonempty'), flush=True)
    HK1 = VH.H_of(VH.K1_V)[0]
    tp = D.TypedPiece(D.K4(), 0, {e: ('fam', 'S', HK1, {'J': False, 'RJ': True}) for e in range(1, 6)})
    v = phase1(*target_mats(tp, 'S', D.NAMED['Vsym']))
    print('(b) K4, five compound-S (K1) children, frame S, Vsym: exact phase-1 optimum = %s -> %s' % (v, 'NOT realisable (certified)' if v > 0 else 'realisable'), flush=True)
    v = phase1(*target_mats(tp, 'S', VH.V0))
    print('    same piece, V0: exact phase-1 optimum = %s -> %s' % (v, 'NOT realisable' if v > 0 else 'realisable (consistent with the witness)'), flush=True)


if __name__ == '__main__':
    main()
