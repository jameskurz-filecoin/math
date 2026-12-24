#!/usr/bin/env python3
"""Wave 22D (Opus): exact verification of the chain seeds of the Insertion Lemma for a class system.

S-chain C_1..C_k (children in frame P) with child types over {pl, <family letters of the system>}.
Checks every vertex of Fc = K1 = conv(G_p u {nu}):
  k = 2 : plain realisability;
  k = 3 : realisable with x_1 free, and with x_2 free;
  k = 4 : realisable with x_1, x_2, x_3 free (each separately).
(x_j = Gamma-vertex j+1 of gp43_w22d_opus_lib.cycle_piece(k); 'free' = never a connector.)
P-bundles are the V/F dual and need no separate check.
Usage: chainseeds.py <system> <workers> <out.json>    (systems as in gp43_w22d_opus_classes.py)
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


def setup(sysname):
    os.environ['W22D_SYS'] = sysname
    import gp43_w22d_opus_classes as CL   # noqa: E402
    return CL


def work(args):
    sysname, k, tt, free = args
    CL = setup(sysname)
    P = D.cycle_piece(k)
    tau = {e: (('pl', 'P') if t == 'pl' else ('fam', 'P', CL.FAMS[t], {'J': True, 'RJ': True}))
           for e, t in zip(range(1, k + 1), tt)}
    tp = D.TypedPiece(P, 0, tau)
    out = []
    for i, v in enumerate(CL.K1_V):
        r = D.test_fast(tp, 'S', list(v), free=free)
        out.append((i, r[0]))
    return k, tt, free, out


def main():
    sysname, nw, outp = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    CL = setup(sysname)
    letters = ['pl'] + list(CL.SYSTEMS[sysname].keys())
    jobs = []
    for k, frees in ((2, [None]), (3, [2, 3]), (4, [2, 3, 4])):
        for tt in product(letters, repeat=k):
            for fr in frees:
                jobs.append((sysname, k, tt, fr))
    t0 = time.time()
    cnt = collections.Counter(); fails = []
    with Pool(nw) as pool:
        for k, tt, free, out in pool.imap_unordered(work, jobs, chunksize=8):
            for i, st in out:
                cnt[(k, free, st == 'pass')] += 1
                if st != 'pass':
                    fails.append((k, tt, free, i, st))
    print(f'system {sysname} letters {letters}: {len(jobs)} (typing, free) jobs, {time.time()-t0:.0f}s', flush=True)
    print('counts (k, free, pass):', dict(sorted(cnt.items(), key=str)), flush=True)
    print('FAILS', len(fails), fails[:20], flush=True)
    json.dump(dict(system=sysname, counts={str(k): v for k, v in cnt.items()}, fails=fails), open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
