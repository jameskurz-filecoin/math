#!/usr/bin/env python3
"""Wave 16D (Opus): the naive correlated-bit B2 functional fails (exact integers).

For a full quad y (corners x1..x4, T-diagonal d = x1x3) the TRUE law contributes, under the diagonal
pairing P_d(y), exactly one of d (sigma = a) or the crossing pair v = x2x4 (sigma = 1-a).  The B2
supermodularity step over sigma then forces
    U'_P = U_P + {v_y : P_d(y) = P},   D'_P = D_P - {d_y},   no doubling of d_y,
    ex_B2'(H) = 2|D'| + 6 sum_P [cyc(U'_P) + cyc(D'_P)] - 3|E(H)|,
a valid upper bound for 36 E[cyc] - 3|E(H)| (checked here against the exact 18-labeling value).
This script evaluates ex_B2' and the exact ex_true on H = Q for radials Q of 3-connected plane
quadrangulations M (every Y-vertex is a full quad), keeps only irreducible cores, and reports maxima.
Usage: python3 gp43_w16_opus_corr_b2prime.py NMIN NMAX PER_GRAPH MAXGRAPHS SEED
"""
import os, random, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import networkx as nx
import gp43_w5_opus_4ct_lib as L
import gp43_w16_opus_corr_lib as C


def cyc(n, edges):
    d = C.DSU(n); c = 0
    for u, v in edges:
        if not d.union(u, v): c += 1
    return c


def b2prime_complete(Q, cq, cX):
    """ex_B2' for H = Q when every Y-vertex is a full quad (D = all M-edges, each supported twice)."""
    TE = cq.T_edges()
    D = [tuple(sorted(e)) for e in Q.MX]
    tot = 2 * len(D)
    for P in C.PAIRINGS:
        blk = {x: (0 if cX[x] in P[0] else 1) for x in Q.X}
        inP = lambda e: blk[e[0]] == blk[e[1]]
        UP = [e for e in TE if inP(e)]
        for y, c in cq.corners.items():
            d = cq.chords[y][0]; o = [x for x in c if x not in d]
            if inP(d) and blk[o[0]] == blk[o[1]]:
                UP.append(tuple(o))
        DP = [e for e in D if inP(e)]
        tot += 6 * (cyc(Q.n, UP) + cyc(Q.n, DP))
    return tot - 3 * Q.m


def radial_of(rot):
    G = nx.Graph(); G.add_edges_from((u, v) for u in range(len(rot)) for v in rot[u])
    ok, emb = nx.check_planarity(G); assert ok
    faces = []; seen = set()
    for u, v in emb.edges():
        if (u, v) in seen: continue
        faces.append(emb.traverse_face(u, v, mark_half_edges=seen))
    return C.radial_quad(len(rot), faces, "radial")


def main():
    nmin, nmax, per, maxg, seed = map(int, sys.argv[1:6])
    rng = random.Random(seed)
    for nM in range(nmin, nmax + 1):
        Ms = L.plantri(["-qc3"], nM)
        idx = list(range(len(Ms)))
        if len(idx) > maxg: idx = rng.sample(idx, maxg)
        best = None; cores = 0; viol_true = 0; checks = 0
        for gi in idx:
            Q = radial_of(Ms[gi])
            if min(len(r) for r in Q.rot) < 3 or not Q.is_irreducible():
                continue
            cores += 1
            cq = C.CQ(Q)
            for _ in range(per):
                ch = {y: rng.randrange(2) for y in Q.Y}
                cq.set_triangulation(ch); TE = cq.T_edges()
                cX = L.colour(Q.X, TE, rng); cY = L.colour(Q.Y, Q.MY, rng)
                assert C.proper(TE, cX) and C.proper(Q.MY, cY)
                b = b2prime_complete(Q, cq, cX)
                t = C.ex_true(Q, C.labelings(Q, cX, cY), list(range(Q.m)))
                checks += 1
                assert t <= b, ("B2' is not an upper bound?!", t, b)
                if t > 0: viol_true += 1
                if best is None or b > best[0]:
                    best = (b, t, gi, dict(ch), dict(cX), dict(cY))
        print(f"n_M={nM} (Q has {2*nM-2} vertices): cores={cores} checks={checks} max ex_B2'={best[0] if best else None} "
              f"(true ex there {best[1] if best else None}, plantri -qc3 index {best[2] if best else None}); "
              f"true ex > 0: {viol_true}", flush=True)
        if best and best[0] > 0:
            print("  WITNESS", nM, best[2], "diag", best[3], "cX", best[4], "cY", best[5], flush=True)


if __name__ == "__main__" and not os.environ.get("CHECKERBOARD"):
    main()


def checkerboard(nK, gi=0, bcol=None, ncy=6, seed=0):
    """Explicit family: K = plane quadrangulation (plantri -qc3 nK), M = radial(K) (A = V(K) coloured 0/2
    by K's bipartition, B = faces of K coloured 1 (or bcol)), Q = radial(M).  In every face of M the
    T-diagonal is the K-edge (colours 0-2), so every full quad has the SAME diagonal pairing
    P_d = {0,2}|{1,3}, and U'_{P_d} contains both diagonal graphs K and K* (cyc = |Y| - 2 + ...)."""
    rng = random.Random(seed)
    Ks = L.plantri(["-qc3"], nK)
    rotK = Ks[gi]
    M = radial_of(rotK)                       # X(M) = V(K) (0..nK-1), Y(M) = faces of K
    # M as a plane graph on n_M = |V(M)| vertices; build its faces (all 4-cycles) and radial Q
    MG = nx.Graph(); MG.add_edges_from(M.edges)
    Q = radial_of([list(r) for r in M.rot])
    cq = C.CQ(Q)
    side = {v: M.side[v] for v in range(M.n)}  # 0 = K-vertex, 1 = K-face
    # K-bipartition of K-vertices
    Kg = nx.Graph(); Kg.add_edges_from((u, v) for u in range(len(rotK)) for v in rotK[u])
    bip = nx.bipartite.color(Kg)
    cX = {}
    for x in Q.X:
        cX[x] = (0 if bip[x] == 0 else 2) if side[x] == 0 else (1 if bcol is None else bcol(x))
    ch = {}
    for y, c in cq.corners.items():
        ch[y] = 0 if side[c[0]] == 0 else 1     # diagonal joining the two K-vertex corners
    cq.set_triangulation(ch)
    TE = cq.T_edges(); assert C.proper(TE, cX)
    best = None
    for _ in range(ncy):
        cY = L.colour(Q.Y, Q.MY, rng)
        t = C.ex_true(Q, C.labelings(Q, cX, cY), list(range(Q.m)))
        best = t if best is None else max(best, t)
    return Q, b2prime_complete(Q, cq, cX), best, Q.is_irreducible() and min(len(r) for r in Q.rot) >= 3


if __name__ == "__main__" and os.environ.get("CHECKERBOARD"):
    for nK in (8, 10, 12, 14, 16, 18, 20):
        Q, b, t, core = checkerboard(nK)
        print(f"checkerboard K=-qc3 {nK}[0]: Q n={Q.n} m={Q.m} core={core}  ex_B2'(Q) = {b}   max true ex(Q) over 6 cY = {t}", flush=True)
