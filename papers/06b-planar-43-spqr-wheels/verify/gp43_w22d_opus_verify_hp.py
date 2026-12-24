#!/usr/bin/env python3
"""Wave 22D (Opus): direct exact verification of the candidate 4-shape interface

   Fc = K1 = conv(G_p u {nu})                    (compound S/P blocks, own frame)
   Fr = H_p = conv{U0, U1, U2, U3, V0},  V0 = (h1 + h2 + RJ)/3    (R-blocks, BOTH frames)

Checks (all exact, Wave 22D fast exact LP):
  [R]  every listed skeleton, every e* orbit rep, every typing of the other edges over
       {plS, plP, cS, cP, rS, rP} up to the stabiliser of e*, frames S and P: realises the 5 vertices of H_p;
  [C]  S-chains, children over {pl, c, r} (frame P): k = 2 realise the 6 vertices of K1; k = 3, 4 realise
       them with x_1 never a connector (Insertion Lemma seeds);
  [B]  band capability: Vsym (RJ) in K1 (c), V0 (RJ) in H_p (r), Vsym (J) for plain (automatic).
Usage: verify_hp.py <skeleton-spec> <workers> <out.json>    (skeleton-spec as in fixpoint3: 'k4' or
       'k4,<plantri line with _>@<estar>,...'; 'none' = chains only)
"""
import os
import sys
import json
import time
import collections
from fractions import Fraction as F
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w22d_opus_lib as D         # noqa: E402
import gp43_w22d_opus_fixpoint2 as FP  # noqa: E402
import gp43_w22d_opus_fixpoint3 as F3  # noqa: E402
import gp43_w22d_opus_poly as PO       # noqa: E402

T3 = F(1, 3)
V0 = D.law(h1=T3, h2=T3, RJ=T3)
K1_V = [D.NAMED[k] for k in ('Vsym', 'nu', 'U0', 'U1', 'U2', 'U3')]
HP_V = [D.NAMED[k] for k in ('U0', 'U1', 'U2', 'U3')] + [V0]


def H_of(verts):
    I, E = PO.hull_H([tuple(v) for v in verts])
    return FP.to_engine(I, E), I, E


def work(args):
    X, Hs = args
    tp = F3.make_piece(X, Hs)
    fr, free = F3.ff(X)
    verts = K1_V if X[0] == 'chain' else HP_V
    out = []
    for i, v in enumerate(verts):
        r = D.test_fast(tp, fr, list(v), free=free)
        out.append((i, r[0], str(r[1]) if r[0] == 'value' else ''))
    return X, out


def main():
    spec, nw, outp = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    Hc, Ic, Ec = H_of(K1_V)
    Hr, Ir, Er = H_of(HP_V)
    Hs = {'c': Hc, 'r': Hr}
    print('K1 facets', len(Ic), 'H_p facets', len(Ir), flush=True)
    for a, b in Ir:
        print('   H_p:', PO.fmt_ineq(a, b))
    for a, b in Er:
        print('   H_p eq:', PO.fmt_ineq(a, b))
    band = dict(c_Vsym_RJ=FP.contains(Ic, Ec, D.NAMED['Vsym']), r_V0_RJ=FP.contains(Ir, Er, V0))
    print('band capability', band, flush=True)
    Xs = F3.structures('k4' if spec == 'none' else spec)
    if spec == 'none':
        Xs = [X for X in Xs if X[0] == 'chain']
    print(len(Xs), 'structures', flush=True)
    t0 = time.time()
    fails = []
    cnt = collections.Counter()
    with Pool(nw) as pool:
        for X, out in pool.imap_unordered(work, [(X, Hs) for X in Xs], chunksize=4):
            for i, st, val in out:
                key = ('chain' if X[0] == 'chain' else X[1].split()[0] + 'v:' + str(X[2]), X[-1] if X[0] != 'chain' else 'S')
                cnt[(key, st == 'pass')] += 1
                if st != 'pass':
                    fails.append((str(X), i, st, val))
    print(f'done {time.time()-t0:.0f}s; tests by (structure-class, pass):', dict(cnt), flush=True)
    print('FAILS', len(fails), fails[:30], flush=True)
    json.dump(dict(spec=spec, band=band, counts={str(k): v for k, v in cnt.items()}, fails=fails),
              open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
