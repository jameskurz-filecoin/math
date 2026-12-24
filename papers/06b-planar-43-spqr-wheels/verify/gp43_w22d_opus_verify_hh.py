#!/usr/bin/env python3
"""Wave 22D (Opus): decisive exact test of the frame-mixed structure-aware interface ("HH interface").

Interface (own frame of each block; rho = 90-degree frame rotation Eq<->h, RJ<->EJ):
  plain chain  : F_pl = {EJ = 0, RD >= 2/3}                                (Lemma P)
  compound SP  : K1 = conv(G_p u {nu})                                      (Wave 18D + Insertion Lemma)
  R-block      : H_p in BOTH frames, i.e. realisable set  >= HH := conv(H_p u rho(H_p))  (claim)
                 H_p = conv{U0, U1, U2, U3, V0}, V0 = (h1 + h2 + RJ)/3.
Test on a skeleton: every typing of the non-reference edges over {plS, plP, cS, cP, r} (r: an R-child with
family HH in its edge's S-coordinates, four-port choices J / RJ / EJ), frames S and P, targets U0..U3, V0.
All pass  =>  every R-node on this skeleton (any depth, any children) realises H_p in both frames.
Usage: verify_hh.py <plantri line with _ | k4> <estar> <workers> <out.json> [sym]
"""
import os
import sys
import json
import time
import collections
from itertools import product
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w22d_opus_lib as D         # noqa: E402
import gp43_w22d_opus_verify_hp as VH  # noqa: E402
import gp43_w22d_opus_fixpoint3 as F3  # noqa: E402
import gp43_w20_opus_lib as W          # noqa: E402

U4 = [D.NAMED[k] for k in ('U0', 'U1', 'U2', 'U3')]
HK1, _, _ = VH.H_of(VH.K1_V)
HH_V = U4 + [VH.V0, D.rho(VH.V0)]
HHH, HHI, HHE = VH.H_of(HH_V)
TARGETS = [('U0', U4[0]), ('U1', U4[1]), ('U2', U4[2]), ('U3', U4[3]), ('V0', VH.V0)]
SLOTS = ('plS', 'plP', 'cS', 'cP', 'r')
NOJ = os.environ.get('W22D_NOJ', '1') == '1'


def typing_reps(P, es, sym):
    others = [e for e in range(len(P.edges)) if e != es]
    if not sym:
        return [(tt, 1) for tt in product(SLOTS, repeat=len(others))]
    perms = F3.stab_perms(P, es)
    seen = set(); out = []
    for tt in product(SLOTS, repeat=len(others)):
        if tt in seen:
            continue
        orb = set()
        for pe in perms:
            img = [None] * len(others)
            for i, e in enumerate(others):
                img[others.index(pe[e])] = tt[i]
            orb.add(tuple(img))
        seen |= orb; out.append((tt, len(orb)))
    return out


def make(line, es, tt):
    P = W.from_plantri(line)
    others = [e for e in range(len(P.edges)) if e != es]
    tau = {}
    for e, t in zip(others, tt):
        if t.startswith('pl'):
            tau[e] = ('pl', t[2])
        elif t[0] == 'c':      # K1 has J = 0 exactly, so J columns carry no weight: omit them (speed only)
            tau[e] = ('fam', t[1], HK1, {'J': not NOJ, 'RJ': True})
        else:                  # HH has J = 0 exactly as well
            tau[e] = ('fam', 'S', HHH, {'J': not NOJ, 'RJ': True, 'EJ': True})
    return D.TypedPiece(P, es, tau)


def work(args):
    line, es, tt = args
    tp = make(line, es, tt)
    out = []
    for fr in ('S', 'P'):
        for nm, v in TARGETS:
            r = D.test_fast(tp, fr, list(v))
            out.append((fr, nm, r[0], str(r[1]) if r[0] == 'value' else ''))
    return tt, out


def main():
    line, es, nw, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    sym = len(sys.argv) > 5 and sys.argv[5] == 'sym'
    line = '4 bcd,adc,abd,acb' if line == 'k4' else line.replace('_', ' ')
    P = W.from_plantri(line)
    reps = typing_reps(P, es, sym)
    wt = dict(reps)
    print(line, 'e*', P.edges[es], 'typings', len(reps), 'HH facets', len(HHI), flush=True)
    t0 = time.time(); cnt = collections.Counter(); fails = []
    with Pool(nw) as pool:
        for tt, out in pool.imap_unordered(work, [(line, es, tt) for tt, _ in reps], chunksize=4):
            for fr, nm, st, val in out:
                cnt[(fr, nm, st == 'pass')] += wt[tt]
                if st != 'pass':
                    fails.append((tt, fr, nm, st, val))
    print(f'{time.time()-t0:.0f}s  (frame, target, pass) weighted counts: {dict(sorted(cnt.items()))}', flush=True)
    print('FAILS', len(fails), fails[:25], flush=True)
    json.dump(dict(line=line, estar=es, sym=sym, typings=len(reps),
                   counts={str(k): v for k, v in cnt.items()}, fails=fails), open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
