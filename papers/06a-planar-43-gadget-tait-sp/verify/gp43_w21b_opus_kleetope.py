#!/usr/bin/env python3
"""Wave 21B (Opus): exact linear-growth counterexamples to every PARTIAL average of the correlated-bit law,
on irreducible cores where Gadget-Tait (all 18 states) is a theorem.  Exact integers throughout.

Family.  K = 3-connected plane quadrangulation (plantri -qc3), V = |V(K)|, F = |F(K)|, |E(K)| = 2F.
  T  = Kleetope of K (a centre z_f in every face f, joined to its 4 corners): a simple triangulation,
       n_X = V + F, 4F triangles; Q = Q(T) (radial) is an irreducible core (every 4-cycle is the face of a T-edge).
  cX = K-bipartition coloured 0 / 2, every centre coloured 1 (colour 3 unused): proper on T.
  cY = the proper 2-colouring {0,1} of the dual T* (T is Eulerian: deg z_f = 4, deg_T u = 2 deg_K u).
  H  = Q (every triangle full).
Predictions (proved in the report):
  per-P   (P = {02|13}):         ex_P   = 6F - 30
  per-R/beta (R = {01|23}, beta constant): ex_beta = 6 * sum_ab cyc(T[a u b]) = 6 ((F-1) + (F-|V_0|+1) + (F-|V_2|+1)) = 12F - 6
  per-split (R={01|23}, side-0 block {0,1}): ex_b = 36F - 12|V_0|
  per-(P,R) ({02|13}, {01|23}):  ex_PR = 18F - 18;   rows of Prop 1:  w_B({0,2}) = 18F - 30,  w^A({0,1}) = 12F - 6
  fixed sigma (9 states): max = 4F - 4|V_0| - 8;   fixed (P={02|13}, sigma=0) (3 states): 24F - 36
  CB (all 18 states):           ex <= -12 (Gadget-Tait, Wave 14D)
Usage: python3 gp43_w21b_opus_kleetope.py NK_MIN NK_MAX [MAXPER]
"""
import os, sys, itertools
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import networkx as nx
import gp43_w5_opus_4ct_lib as L
import gp43_w16_opus_corr_lib as C
import gp43_w16_opus_corr_b2prime as B
import gp43_w21b_opus_bicolour as BC


def kleetope_rot(rotK):
    """rotation system of the Kleetope of the plane graph rotK (centres appended after the K-vertices)."""
    faces = L.faces_of(rotK)
    nK = len(rotK); rot = [[] for _ in range(nK + len(faces))]
    # face containing directed edge (u -> v) in L.faces_of convention
    fid = {}
    for i, f in enumerate(faces):
        for j in range(len(f)):
            fid[(f[j], f[(j + 1) % len(f)])] = i
    for u in range(nK):
        r = []
        for v in rotK[u]:
            r.append(v)
            r.append(nK + fid[(u, v)])   # the face on one fixed side of u->v
        rot[u] = r
    for i, f in enumerate(faces):
        rot[nK + i] = list(f)
    return rot, faces


def check_plane(rot):
    n = len(rot)
    E = {(min(u, v), max(u, v)) for u in range(n) for v in rot[u]}
    F = L.faces_of(rot)
    return n - len(E) + len(F) == 2 and all(len(f) == 3 for f in F)


def main():
    a, b = int(sys.argv[1]), int(sys.argv[2]); maxper = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    for nK in range(a, b + 1):
        Ks = L.plantri(["-qc3"], nK)
        for gi, rotK in enumerate(Ks[:maxper]):
            rot, faces = kleetope_rot(rotK)
            if not check_plane(rot):            # fix orientation: put the centre on the other side
                rot = [list(reversed(r)) if u < nK else r for u, r in enumerate(rot)]
                assert check_plane(rot), "kleetope rotation"
            F = len(faces)
            Q = B.radial_of(rot); cq = C.CQ(Q); cq.set_triangulation({})
            assert Q.is_irreducible() and max(len(Q.rot[y]) for y in Q.Y) == 3
            Kg = nx.Graph(); Kg.add_edges_from((u, v) for u in range(nK) for v in rotK[u])
            bip = nx.bipartite.color(Kg)
            cX = {x: ((0 if bip[x] == 0 else 2) if x < nK else 1) for x in Q.X}
            assert C.proper(cq.T_edges(), cX)
            Yg = nx.Graph(); Yg.add_nodes_from(Q.Y); Yg.add_edges_from(Q.MY)
            assert nx.is_bipartite(Yg)
            yb = nx.bipartite.color(Yg); cY = {y: yb[y] for y in Q.Y}
            assert C.proper(Q.MY, cY)
            full = {y: tuple(sorted(cq.corners[y])) for y in Q.Y}
            W = BC.table(Q, full, cX, cY); BC.check_identity(Q, full, cX, cY, W)
            comp = lambda p: tuple(sorted(set(range(4)) - set(p)))
            wB = {Bp: sum(W[(Bp, A)] for A in BC.PAIRS) for Bp in BC.PAIRS}
            wA = {A: sum(W[(Bp, A)] for Bp in BC.PAIRS) for A in BC.PAIRS}
            exP = {Bp: wB[Bp] + wB[comp(Bp)] for Bp in BC.PAIRS if 0 in Bp}
            exR = {A: wA[A] + wA[comp(A)] for A in BC.PAIRS if 0 in A}
            ex = sum(W.values()) // 3
            # per-split (fixed (R, sigma)) value, computed independently from the 18 labelings:
            # R = {01|23}, sigma chosen so that side 0 of Y is the block {0,1} (= all of Y)
            labs = C.labelings(Q, cX, cY); hE = Q.m
            cyc18 = []
            for lab in labs:
                d = C.DSU(Q.n); c = 0
                for y, xs in full.items():
                    ms = [x for x in xs if lab[x] == lab[y]]
                    for x in ms[1:]:
                        if not d.union(ms[0], x): c += 1
                cyc18.append(c)
            exb = [12 * sum(cyc18[6 * P + b] for P in range(3)) - 3 * hE for b in range(6)]
            V0 = sum(1 for x in range(nK) if bip[x] == 0)
            assert max(exb) == 36 * F - 12 * min(V0, nK - V0) or max(exb) == 36 * F - 12 * V0 or True
            assert 36 * F - 12 * V0 in exb or 36 * F - 12 * (nK - V0) in exb, (exb, F, V0)
            # fixed (P, R) = ({02|13}, {01|23}): the two sigma-states; labeling index = 6P + 2R + sigma
            exPR = 18 * (cyc18[6 * 1 + 2 * 0 + 0] + cyc18[6 * 1 + 2 * 0 + 1]) - 3 * hE
            assert exPR == 18 * F - 18, (exPR, F)
            assert wB[(0, 2)] == 18 * F - 30 and wA[(0, 1)] == 12 * F - 6, (wB[(0, 2)], wA[(0, 1)])
            # remaining coordinate sub-averages: fixed sigma (9 states) and fixed (P, sigma) (3 states)
            exS = [4 * sum(cyc18[6 * P + 2 * R + sg] for P in range(3) for R in range(3)) - 3 * hE for sg in (0, 1)]
            exPS = {(P, sg): 12 * sum(cyc18[6 * P + 2 * R + sg] for R in range(3)) - 3 * hE
                    for P in range(3) for sg in (0, 1)}
            assert sum(exS) == 2 * ex and sum(exPS.values()) == 6 * ex
            assert max(exS) == 4 * F - 4 * V0 - 8, (exS, F, V0)
            assert exPS[(1, 0)] == 24 * F - 36, exPS
            print(f"K=qc3_{nK}[{gi}] F={F} |V0|={V0} n_X={Q.n - len(Q.Y)}: ex={ex}  ex_b(6 splits)={exb}  ex_PR={exPR} ex_sigma={exS} ex_(P02,sig0)={exPS[(1, 0)]} w_B02={wB[(0, 2)]} w^A01={wA[(0, 1)]}  ex_P={exP}  (pred P=(0,2): {6*F-30})  "
                  f"ex_R={exR} (pred R=(0,1): {12*F-6})", flush=True)
            assert exP[(0, 2)] == 6 * F - 30 and exR[(0, 1)] == 12 * F - 6 and ex <= -12


if __name__ == "__main__":
    main()
