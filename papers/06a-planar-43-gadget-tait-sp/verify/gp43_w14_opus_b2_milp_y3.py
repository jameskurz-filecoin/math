#!/usr/bin/env python3
"""Wave 14D (Opus): exact MILP certificate that every support H with Y3 nonempty has B2 excess <= -8
(the gadget-Tait theorem predicts <= -8; Y3-empty nonempty supports are <= -6 by Theorem A(ii)).
Reuses the Wave 10A formulation (imported read-only) plus one extra row sum z3 >= 1."""
import os, sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
import gp43_w10_opus_planar43_lib as W
import gp43_w10_opus_planar43_b2milp as M
from multiprocessing import Pool


def max_excess_y3(T, ep):
    # rebuild Wave 10A model by monkeypatching milp to append a row (keeps the original code untouched)
    captured = {}
    orig = M.milp
    def patched(c, constraints=None, integrality=None, bounds=None, options=None):
        A = constraints.A.tolil(); lo = list(constraints.lb); hi = list(constraints.ub)
        row = lil_matrix((1, A.shape[1]))
        for fi in range(T.f):
            row[0, fi] = 1                      # z3 block is first (offset 0) in Wave 10A layout
        from scipy.sparse import vstack
        A2 = vstack([A.tocsr(), row.tocsr()]).tocsr()
        return orig(c, constraints=LinearConstraint(A2, lo + [1], hi + [np.inf]), integrality=integrality,
                    bounds=bounds, options=options)
    M.milp = patched
    try:
        out = M.max_excess(T, ep)
    finally:
        M.milp = orig
    val, ex, Y3, Y2, st = out
    assert Y3, "constraint violated"
    assert val == ex, (val, ex)
    return val


def work(args):
    n, ti = args
    rot = W.plantri([], n)[ti]
    T = W.Tri(rot)
    best = -10 ** 9; cnt = 0
    for col in T.colourings():
        ep = T.edge_pairing(col)
        best = max(best, max_excess_y3(T, ep)); cnt += 1
    return n, ti, cnt, best


if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    t0 = time.time()
    for n in range(4, nmax + 1):
        jobs = [(n, ti) for ti in range(len(W.plantri([], n)))]
        with Pool(procs) as pool:
            res = pool.map(work, jobs, chunksize=4)
        cnt = sum(r[2] for r in res); best = max(r[3] for r in res)
        print(f"n_X={n}: {len(jobs)} triangulations, {cnt} colourings: max excess over supports with Y3 nonempty = {best} [{time.time()-t0:.0f}s]", flush=True)
