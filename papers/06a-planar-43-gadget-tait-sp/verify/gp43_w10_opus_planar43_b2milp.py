#!/usr/bin/env python3
"""Wave 10A (Opus): EXACT maximisation of Neon's B2 excess over ALL subgraphs H <= Q(T) by MILP.

For fixed (T, c) the B2 excess of H is
    ex(H) = 2|D| + 6 sum_P [cyc(U_P) + cyc(D_P)] - 9|Y3| - 6|Y2|        (target ex <= 0).
cyc(S) for S <= T_P equals (#components of Gamma_P - S) - 1, where Gamma_P is the plane dual of T_P
(nodes = regions of T_P, one edge per T_P edge).  ex is increasing in U, D, so u_e <= s_e, 2 d_e <= s_e.
Components are counted by the root-labelling formulation (x[i,r] = node i labelled by root r <= i).
Solve with HiGHS (scipy.optimize.milp).  Returns the exact integer maximum and an optimal support.
"""
import sys, os, itertools
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w10_opus_planar43_lib as W


def regions(T, ep, P):
    """Regions of T_P: faces of T joined across non-T_P edges."""
    d = W.DSU(T.f)
    for e in range(T.m):
        if ep[e] != P:
            a, b = T.ef[e]; d.union(a, b)
    roots = {}
    reg = [roots.setdefault(d.find(fi), len(roots)) for fi in range(T.f)]
    return reg, len(roots)


def max_excess(T, ep, nonempty=False, time_limit=600):
    nv = 0
    def new(k):
        nonlocal nv
        s = nv; nv += k; return s
    z3 = new(T.f)
    z2 = new(3 * T.f)               # z2[3*fi + j] -> edge T.fe[fi][j]
    u = new(T.m); d = new(T.m)
    blocks = []                      # per (P, kind): (node count, edges list, x offset, edge var offset)
    for P in range(3):
        reg, k = regions(T, ep, P)
        E = [(reg[T.ef[e][0]], reg[T.ef[e][1]], e) for e in range(T.m) if ep[e] == P]
        E = [(a, b, e) for (a, b, e) in E if a != b]
        for kind in (u, d):
            idx = {}
            for i in range(k):
                for r in range(i + 1):
                    idx[(i, r)] = None
            off = new(len(idx))
            for t, key in enumerate(sorted(idx)):
                idx[key] = off + t
            blocks.append((k, E, idx, kind))
    c = np.zeros(nv)
    # minimise c.x = -(excess + 36)
    c[z3:z3 + T.f] = 9
    c[z2:z2 + 3 * T.f] = 6
    c[d:d + T.m] -= 2
    rows = []; lo = []; hi = []
    def add(coefs, l, h):
        rows.append(coefs); lo.append(l); hi.append(h)
    for fi in range(T.f):
        add({z3 + fi: 1, z2 + 3 * fi: 1, z2 + 3 * fi + 1: 1, z2 + 3 * fi + 2: 1}, 0, 1)
    for e in range(T.m):
        s = {}
        for fi in T.ef[e]:
            j = T.fe[fi].index(e)
            s[z3 + fi] = s.get(z3 + fi, 0) + 1
            s[z2 + 3 * fi + j] = s.get(z2 + 3 * fi + j, 0) + 1
        cu = {k_: -v for k_, v in s.items()}; cu[u + e] = 1
        add(cu, -np.inf, 0)                       # u_e <= s_e
        cd = {k_: -v for k_, v in s.items()}; cd[d + e] = 2
        add(cd, -np.inf, 0)                       # 2 d_e <= s_e
    for (k, E, idx, kind) in blocks:
        for r in range(k):
            c[idx[(r, r)]] -= 6                   # objective: + 6 * (#roots) (constant -6 added later)
        for i in range(k):
            add({idx[(i, r)]: 1 for r in range(i + 1)}, 1, 1)
            for r in range(i):
                add({idx[(i, r)]: 1, idx[(r, r)]: -1}, -np.inf, 0)
        for (a, b, e) in E:
            for r in range(max(a, b) + 1):
                xa = idx.get((a, r)); xb = idx.get((b, r))
                # |xa - xb| <= kind_e   (missing var = 0)
                co = {kind + e: -1}
                if xa is not None: co[xa] = co.get(xa, 0) + 1
                if xb is not None: co[xb] = co.get(xb, 0) - 1
                add(co, -np.inf, 0)
                co = {kind + e: -1}
                if xa is not None: co[xa] = co.get(xa, 0) - 1
                if xb is not None: co[xb] = co.get(xb, 0) + 1
                add(co, -np.inf, 0)
    if nonempty:
        co = {z3 + fi: 1 for fi in range(T.f)}
        co.update({z2 + j: 1 for j in range(3 * T.f)})
        add(co, 1, np.inf)
    A = lil_matrix((len(rows), nv))
    for i, co in enumerate(rows):
        for j, v in co.items():
            A[i, j] = v
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=np.ones(nv),
               bounds=Bounds(0, 1), options={"time_limit": time_limit})
    if res.x is None:
        return None
    xv = np.round(res.x).astype(int)
    Y3 = {fi for fi in range(T.f) if xv[z3 + fi]}
    Y2 = {fi: T.fe[fi][j] for fi in range(T.f) for j in range(3) if xv[z2 + 3 * fi + j]}
    ex = W.b2_excess(T, ep, Y3, Y2)[0] if (Y3 or Y2) else 0
    # MILP objective = -(ex) - 36 const? recompute independently: value = -res.fun - 36
    val = int(round(-res.fun)) - 36
    return val, ex, Y3, Y2, res.status


if __name__ == "__main__":
    import random, time
    nmin = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 9
    t0 = time.time()
    for n in range(nmin, nmax + 1):
        rots = W.plantri([], n)
        worst = None; worst_ne = None; cnt = 0
        for ti, rot in enumerate(rots):
            T = W.Tri(rot)
            for col in T.colourings():
                ep = T.edge_pairing(col)
                val, ex, Y3, Y2, st = max_excess(T, ep)
                assert val == ex or (not Y3 and not Y2 and val == 0), (val, ex)
                vne, exne, Y3n, Y2n, _ = max_excess(T, ep, nonempty=True)
                assert vne == exne
                cnt += 1
                if worst is None or val > worst[0]: worst = (val, ti, col)
                if worst_ne is None or vne > worst_ne[0]: worst_ne = (vne, ti, col, len(Y3n), len(Y2n))
        print(f"n_X={n}: {len(rots)} triangulations, {cnt} colourings (mod S4): max excess over ALL H = {worst[0]},"
              f" max over nonempty H = {worst_ne[0]}  [{time.time()-t0:.0f}s]", flush=True)
