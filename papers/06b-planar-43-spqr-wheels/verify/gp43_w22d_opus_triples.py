#!/usr/bin/env python3
"""Wave 22D (Opus): integral 'triple certificates' for the HH interface.

For a skeleton piece with typed children (dominant slots {cS, cP, r}), frame F and target mu in
{U0..U3, V0} (all of which are uniform on three states), search for THREE columns (repetition allowed),
each of weight exactly 1/3, realising mu (up to RJ -> J) with every internal corner mono in >= 1 of them and
every child's three states forming a law in its family.  Found by HiGHS MILP (integer multiplicities n_j,
sum n_j = 3); every hit is re-verified exactly in rationals, row by row.
Usage: triples.py <plantri line with _ | k4> <estar> <workers> <out.json> [maxtypings]
"""
import os
import sys
import json
import time
import random
import collections
from fractions import Fraction as F
from multiprocessing import Pool
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w22d_opus_lib as D         # noqa: E402
import gp43_w22d_opus_verify_hh as VHH  # noqa: E402
import gp43_w20_opus_lib as W          # noqa: E402

VHH.SLOTS = ('cS', 'cP', 'r')


def triple(tp, fr, mu):
    st, feats, ub, eqx = tp.build(fr)
    eq = list(eqx)
    for s in range(9):
        if s in (D.U['J'], D.U['RJ']):
            continue
        sc = [0] * 10; sc[s] = 1; eq.append((sc, None, mu[s]))
    sc = [0] * 10; sc[D.U['J']] = 1; sc[D.U['RJ']] = 1; eq.append((sc, None, mu[D.U['J']] + mu[D.U['RJ']]))
    sc = [0] * 10; sc[D.U['RJ']] = 1
    Aub, bub, Aeq, beq = D._rows_to_mats(st, feats, eq, list(ub) + [(sc, None, mu[D.U['RJ']], 0)])
    n = len(st)
    Aub = Aub[:, :n]; Aeq = Aeq[:, :n]          # drop the t column (t = 0)
    # weights lam = n_j / 3 ; rows scaled by 3 stay integral after multiplying rhs by 3
    cons = [LinearConstraint(Aub.astype(float), -np.inf, [float(3 * b) for b in bub]),
            LinearConstraint(Aeq.astype(float), [float(3 * b) for b in beq], [float(3 * b) for b in beq]),
            LinearConstraint(np.ones((1, n)), 3, 3)]
    res = milp(np.zeros(n), constraints=cons, integrality=np.ones(n), bounds=Bounds(0, 3))
    if res.status != 0:
        return None
    nj = {j: int(round(x)) for j, x in enumerate(res.x) if round(x) > 0}
    lam = {j: F(c, 3) for j, c in nj.items()}
    # exact re-verification
    assert sum(lam.values()) == 1
    for r in range(Aub.shape[0]):
        assert sum(int(Aub[r, j]) * w for j, w in lam.items()) <= bub[r]
    for r in range(Aeq.shape[0]):
        assert sum(int(Aeq[r, j]) * w for j, w in lam.items()) == beq[r]
    return nj


def work(args):
    line, es, tt = args
    tp = VHH.make(line, es, tt)
    out = []
    for fr in ('S', 'P'):
        for nm, v in VHH.TARGETS:
            out.append((fr, nm, triple(tp, fr, list(v)) is not None))
    return tt, out


def main():
    line, es, nw, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    maxt = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    line = '4 bcd,adc,abd,acb' if line == 'k4' else line.replace('_', ' ')
    P = W.from_plantri(line)
    reps = VHH.typing_reps(P, es, True)
    if maxt and len(reps) > maxt:
        reps = random.Random(7).sample(reps, maxt)
    t0 = time.time(); cnt = collections.Counter(); miss = []
    with Pool(nw) as pool:
        for tt, out in pool.imap_unordered(work, [(line, es, tt) for tt, _ in reps], chunksize=2):
            for fr, nm, ok in out:
                cnt[(nm, ok)] += 1
                if not ok:
                    miss.append((tt, fr, nm))
    print(line, 'e*', P.edges[es], 'typing classes', len(reps), f'{time.time()-t0:.0f}s', dict(sorted(cnt.items())), flush=True)
    print('no triple certificate:', len(miss), miss[:12], flush=True)
    json.dump(dict(line=line, estar=es, counts={str(k): v for k, v in cnt.items()}, missing=miss), open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
