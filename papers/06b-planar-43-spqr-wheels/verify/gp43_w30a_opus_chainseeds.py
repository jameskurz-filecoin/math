#!/usr/bin/env python3
"""Wave 30A (Opus): exact chain seeds of the Insertion Lemma (Wave 22D Cor. I with Lemma I') when R-children are
given (a) only Z = conv(U0..U3), or (b) GG({thS}, {thP}) for theta-classes on a grid.

S-chain C_1..C_k closed by e* (cycle_piece(k)); P-bundle of k children closed by e* (bundle_piece(k), checked
directly as well as by V/F duality).  Children: 'pl' (plain, F_pl), 'c' (compound, K1), R-letters.  Targets: the
6 vertices of K1 in frame S (chain) / frame P (bundle).  k = 2 plain; k = 3 with x_1 free and with x_2 free;
k = 4 with x_1, x_2, x_3 free (redundancy).
Usage: chainseeds.py <rmode> <workers> <out.json>
   rmode: 'z'  or  'grid:<N>'  (R-letters = GG({a/N},{b/N}) for all a, b in 0..N)  or 'z+grid:<N>'
"""
import os
import sys
import json
import time
import collections
from fractions import Fraction as F
from itertools import product
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w30a_opus_lib as L          # noqa: E402
D = L.D


def letters(rmode):
    out = ['pl', 'c']
    if rmode.startswith('z'):
        out.append('z')
    if 'grid:' in rmode:
        N = int(rmode.split('grid:')[1])
        for a in range(N + 1):
            for b in range(N + 1):
                out.append(('r', (F(a, N),) * 2, (F(b, N),) * 2))
    return out


def piece(kind, k, tt):
    P = D.cycle_piece(k) if kind == 'chain' else D.bundle_piece(k)
    cf = 'P' if kind == 'chain' else 'S'          # children's frame (rails = chain vertices / bundle faces)
    tau = {}
    for e, t in zip(range(1, k + 1), tt):
        if t == 'pl':
            tau[e] = ('pl', cf)
        elif t == 'c':
            tau[e] = L.child_type('c' + cf)
        else:
            tau[e] = L.child_type(t)
    return D.TypedPiece(P, 0, tau), ('S' if kind == 'chain' else 'P')


def work(args):
    kind, k, tt, free = args
    tp, fr = piece(kind, k, tt)
    out = []
    for i, v in enumerate(L.K1_verts()):
        out.append((i, L.test_target(tp, fr, v, free=free)))
    return kind, k, tt, free, out


def lbl(t):
    return t if isinstance(t, str) else f'r{t[1][0]}|{t[2][0]}'


def main():
    rmode, nw, outp = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    kmax = int(os.environ.get('W30A_KMAX', '4'))
    lets = letters(rmode)
    jobs = []
    for kind in ('chain', 'bundle'):
        for k, frees in ((2, [None]), (3, [2, 3]), (4, [2, 3, 4])):
            if k > kmax:
                continue
            for tt in product(lets, repeat=k):
                for fr in frees:
                    # bundle_piece has only 2 vertices: 'free' (a never-connector vertex) applies to chains only
                    jobs.append((kind, k, tt, fr if kind == 'chain' else None))
    jobs = sorted(set(jobs), key=str)
    t0 = time.time()
    cnt = collections.Counter(); fails = []
    with Pool(nw) as pool:
        for kind, k, tt, free, out in pool.imap_unordered(work, jobs, chunksize=8):
            for i, st in out:
                cnt[(kind, k, free, st == 'pass')] += 1
                if st != 'pass':
                    fails.append((kind, k, [lbl(t) for t in tt], free, i, st))
    print(f'rmode {rmode}: {len(lets)} letters, {len(jobs)} jobs, {time.time()-t0:.0f}s', flush=True)
    print('counts (kind, k, free, pass):', dict(sorted(cnt.items(), key=str)), flush=True)
    print('FAILS', len(fails), fails[:30], flush=True)
    json.dump(dict(rmode=rmode, letters=[lbl(t) for t in lets], counts={str(k): v for k, v in cnt.items()},
                   fails=fails), open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
