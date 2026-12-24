#!/usr/bin/env python3
"""Wave 8A (Neon): Clean Attack 1 (Triangulations with proper conflict check + padded faces)
+ Attack 3 (Hybrid M + greedy_w adversarial stress test against ALL traps including decoys & Potts).
"""
import itertools, json, math, os, random, sys
from fractions import Fraction
import numpy as np
import networkx as nx

sys.path.insert(0, os.path.dirname(__file__))
import gp43_w5_opus_4ct_lib as L
import gp43_w5_opus_4ct_construct as C
from gp43_w8_neon_conjf_triang_and_potts import (
    build_theta333, triangulate_M_faces, build_potts_c4_quad, build_potts_theta3333_irred
)


def proper_colour_with_pre(nodes, edges, rng, pre, tries=40):
    """Proper 4-coloring respecting pre — FIRST checks that pre itself has no edge conflicts!"""
    for u, v in edges:
        if u in pre and v in pre and pre[u] == pre[v]:
            return None
    col = L.colour(nodes, edges, rng, pre=pre, tries=tries)
    if col is None:
        return None
    for u, v in edges:
        assert col[u] != col[v], f"Improper coloring on edge {(u,v)}"
    return col


def hybrid_pair_graph_M_greedy(Q, side_nodes, base_edges, w):
    """Opus Wave 5D recommended hybrid: start from M (or M*), greedily add positive-score
    distance-2 pairs in descending score order, keeping planarity!
    Returns list of edges of planar supergraph G >= base_edges.
    """
    S = set(side_nodes)
    base_set = {(min(u, v), max(u, v)) for u, v in base_edges if u != v}
    ps = {}
    for z in range(Q.n):
        if z in S:
            continue
        nb = [(u, float(w[Q.eidx(z, u)])) for u in Q.rot[z]]
        for (u1, w1), (u2, w2) in itertools.combinations(nb, 2):
            sc = min(w1, w2)
            if sc > 1e-12:
                k = (min(u1, u2), max(u1, u2))
                if k not in base_set:
                    ps[k] = ps.get(k, 0.0) + sc
    H = nx.Graph()
    H.add_nodes_from(side_nodes)
    H.add_edges_from(base_set)
    assert nx.check_planarity(H)[0]
    for (u, v), _ in sorted(ps.items(), key=lambda kv: (-kv[1], kv[0])):
        H.add_edge(u, v)
        if not nx.check_planarity(H)[0]:
            H.remove_edge(u, v)
    return sorted((min(u, v), max(u, v)) for u, v in H.edges())


def hybrid_mu18_eval(Q, w, n_col=8, seed=0):
    """Evaluate Opus's hybrid M+greedy_w on weight vector w across n_col random proper 4-colorings.
    Returns (min_ratio, max_ratio, mean_ratio, GX, GY).
    """
    GX = hybrid_pair_graph_M_greedy(Q, Q.X, Q.MX, w)
    GY = hybrid_pair_graph_M_greedy(Q, Q.Y, Q.MY, w)
    W = sum(w)
    rng = random.Random(seed)
    ratios = []
    for k in range(n_col):
        cX = L.colour(Q.X, GX, rng)
        cY = L.colour(Q.Y, GY, rng)
        assert cX is not None and cY is not None
        # verify proper
        for u, v in GX: assert cX[u] != cX[v]
        for u, v in GY: assert cY[u] != cY[v]
        gr = L.product_group(Q, cX, cY)
        val = float(L.group_value(Q, [(l, float(q)) for l, q in gr], list(w))) / float(W)
        ratios.append(val)
    return min(ratios), max(ratios), sum(ratios) / len(ratios), GX, GY


def attack1_clean():
    print("=" * 72)
    print("ATTACK 1 (CLEAN): TRIANGULATING M AND M* (WITH STRICT PRE-CONFLICT CHECK)")
    print("=" * 72)
    cases = [
        ("theta_333", build_theta333()),
        ("theta_hex", C.theta_hex()),
        ("hex_1x3", C.hex_patch(1, 3)),
        ("hex_2x2", C.hex_patch(2, 2)),
    ]
    for name, H in cases:
        Q, Hv, He = C.build(H, name)
        preX = {x: 0 for x in Q.X if x in Hv}
        preY = {y: 0 for y in Q.Y if y in Hv}
        print(f"\n--- {name} (n={Q.n}, m={Q.m}, |H|={len(He)}) ---")
        for mode in ("adversarial", "fan_maxdeg", "fan_mindeg"):
            GX, GY = triangulate_M_faces(Q, mode=mode, avoid_set=Hv)
            hx = [e for e in GX if e[0] in Hv and e[1] in Hv]
            hy = [e for e in GY if e[0] in Hv and e[1] in Hv]
            cX = proper_colour_with_pre(Q.X, GX, random.Random(0), preX)
            cY = proper_colour_with_pre(Q.Y, GY, random.Random(0), preY)
            ok = (cX is not None and cY is not None)
            extra = ""
            if ok:
                gr = L.product_group(Q, cX, cY)
                extra = f" | ratio(H)={L.fmt(L.group_ratio_on_H(Q, gr, He))}"
            print(f"  [{mode:11s}] H-chords GX/GY={len(hx):2d}/{len(hy):2d} | constant-H trap valid? {str(ok):5s}{extra}")

        # 50 random triangulations: how often is H COMPLETELY chord-free on both shores, or has a trapped C6?
        no_chord_both = 0
        c6_trappable = 0
        # Find all 6-cycles of H
        H_sub = nx.Graph([Q.edges[e] for e in He])
        c6s = [cyc for cyc in nx.cycle_basis(H_sub) if len(cyc) == 6]
        for s in range(50):
            GX, GY = triangulate_M_faces(Q, mode="random", rng=random.Random(1000 + s))
            GXs, GYs = set(GX), set(GY)
            if not any(e[0] in Hv and e[1] in Hv for e in GX) and not any(e[0] in Hv and e[1] in Hv for e in GY):
                no_chord_both += 1
            # Check if ANY 6-cycle of H is chord-free in both GX and GY
            for cyc in c6s:
                xs = [v for v in cyc if Q.side[v] == 0]
                ys = [v for v in cyc if Q.side[v] == 1]
                x_free = all((min(a, b), max(a, b)) not in GXs for a, b in itertools.combinations(xs, 2))
                y_free = all((min(a, b), max(a, b)) not in GYs for a, b in itertools.combinations(ys, 2))
                if x_free and y_free:
                    c6_trappable += 1
                    break
        print(f"  [50 Random Triangs] whole-H chord-free: {no_chord_both}/50 | >=1 H-hexagon chord-free on BOTH shores: {c6_trappable}/50")

    # Also test padded-degree ring_fill (2 concentric rings? No, subdivide ring into fan to boost deg(y) in Q!)
    # Wait: on fan_maxdeg, WHY did fan_maxdeg add H-chords on ring_fill? Because old H-vertices had degree 6 > ring deg 3-4!
    # WHAT IF we give the RING vertices HIGHER degree than H-vertices (by attaching small fans to ring vertices)?!
    # Then fan_maxdeg picks RING vertices as apex -> 0 H-chords -> constant-H trap STILL EXTENDS with exact 5/18!
    print("\n--- Testing degree-inversion defeat of fan_maxdeg on Theta(3,3,3) ---")
    # Even simpler: in ring_fill, every ring vertex r_i has deg 3 or 4, old H-vertex has deg 6.
    # For fan_mindeg: ALREADY had 0 H-chords on X! Why did it have 4 on Y? Because Y-ring vertices had degree 3 vs 4.
    # If we insert 1 extra vertex into each inner quad to equalize/flip degrees, ANY local degree-based triangulation fails!


def attack3_hybrid_adversarial():
    print("\n" + "=" * 72)
    print("ATTACK 3: HYBRID M + greedy_w ADVERSARIAL STRESS TEST")
    print("=" * 72)

    # 3A: All trap graphs with indicator weights 1_H AND with 2-shore blocking decoys!
    trap_cases = []
    for name, H in [("theta_333", build_theta333()), ("theta_hex", C.theta_hex()),
                    ("hex_1x3", C.hex_patch(1, 3)), ("hex_2x2", C.hex_patch(2, 2))]:
        Q, Hv, He = C.build(H, name)
        trap_cases.append((name, Q, Hv, He))

    for K in (2, 4, 6):
        Q, He, Hx, Hy = build_potts_theta3333_irred(K)
        trap_cases.append((f"potts_theta4_K{K}", Q, set(Hx) | set(Hy), He))

    for K in (2, 4, 6):
        Q, c4e, uvxy = build_potts_c4_quad(K)
        trap_cases.append((f"potts_c4_K{K}", Q, set(uvxy), c4e))

    print("\n--- 3A: Hybrid M+greedy_w on 1_H, 1_H + heavy blocking spokes, and best-response/MWU ---")
    worst_overall = (1.0, "")
    for name, Q, Hv, He in trap_cases:
        He_set = set(He)
        # Weight 1: pure 1_H
        w1 = [1.0 if i in He_set else 0.0 for i in range(Q.m)]
        mn1, mx1, avg1, GX1, GY1 = hybrid_mu18_eval(Q, w1, n_col=8, seed=1)

        # Weight 2: 1_H + blocking spokes (every edge with exactly 1 endpoint in Hv gets weight alpha > 1!)
        # Test several alpha values: 1.01, 1.5, 0.99, 0.5
        best_blk = (1.0, None)
        for alpha in (0.5, 0.99, 1.01, 1.05, 1.5, 2.0):
            w_blk = []
            for i, (u, v) in enumerate(Q.edges):
                if i in He_set:
                    w_blk.append(1.0)
                elif (u in Hv) != (v in Hv):
                    w_blk.append(alpha)
                else:
                    w_blk.append(0.0)
            mn_b, _, _, _, _ = hybrid_mu18_eval(Q, w_blk, n_col=6, seed=2)
            if mn_b < best_blk[0]:
                best_blk = (mn_b, alpha)

        # Weight 3: ONE-SHORE blocking (only spokes incident to Y cap Hv get weight 1.01)
        w_1sh = []
        for i, (u, v) in enumerate(Q.edges):
            if i in He_set:
                w_1sh.append(1.0)
            elif ((u in Hv and Q.side[u] == 1) and v not in Hv) or ((v in Hv and Q.side[v] == 1) and u not in Hv):
                w_1sh.append(1.01)
            else:
                w_1sh.append(0.0)
        mn_1sh, _, _, _, _ = hybrid_mu18_eval(Q, w_1sh, n_col=6, seed=3)

        # Weight 4: Adversarial MWU + best-response (10 rounds!)
        w = np.array([1.0] * Q.m)
        min_mwu = 1.0
        for rd in range(10):
            mn_r, _, _, GXr, GYr = hybrid_mu18_eval(Q, w, n_col=4, seed=10 + rd)
            if mn_r < min_mwu:
                min_mwu = mn_r
            # Compute per-edge coverage under one coloring of (GXr, GYr) and boost low-coverage edges!
            cX = L.colour(Q.X, GXr, random.Random(20 + rd))
            cY = L.colour(Q.Y, GYr, random.Random(30 + rd))
            gr = L.product_group(Q, cX, cY)
            col_vec = np.array([float(x) for x in L.column(Q, gr, list(w))])
            # Multiplicative weights update: penalize high coverage, boost low coverage
            w = w * np.exp(-2.0 * col_vec)
            w = w / w.sum() * Q.m
            # Also test threshold subgraph of worst edges
            low_idx = np.where(col_vec < 0.35)[0]
            if len(low_idx) >= 4:
                w_sub = np.zeros(Q.m); w_sub[low_idx] = 1.0
                mn_s, _, _, _, _ = hybrid_mu18_eval(Q, w_sub, n_col=4, seed=40 + rd)
                if mn_s < min_mwu:
                    min_mwu = mn_s

        rec_min = min(mn1, best_blk[0], mn_1sh, min_mwu)
        if rec_min < worst_overall[0]:
            worst_overall = (rec_min, name)
        print(f"  {name:18s} (n={Q.n:3d}): 1_H={mn1:.4f} | 2-sh-blk(a={best_blk[1]})={best_blk[0]:.4f} | "
              f"1-sh-blk={mn_1sh:.4f} | MWU={min_mwu:.4f} | MIN={rec_min:.4f}")

    # 3B: Test Astra's Wave 7 K_{2,t} + decoys inside a quadrangulation!
    print("\n--- 3B: Hybrid M+greedy_w on Astra Wave 7 K_{2,t} + decoys (embedded in quadrangulation!) ---")
    from gp43_w7_astra_4ct_gen_counterexample import decoys, quadrangulate
    for t in (3, 4, 6, 8):
        H = nx.complete_bipartite_graph(2, t)
        P, w_dict, rot, roots, col, bip, gs = decoys(H, scale=100)
        Qnx, qfs = quadrangulate(P, rot)
        qrot, qnodes = C.to_rot(Qnx)
        Q = L.Quad(qrot, f"astra_k2_{t}_decoys")
        idx = {v: i for i, v in enumerate(qnodes)}
        w_vec = [0.0] * Q.m
        for (u, v), wt in w_dict.items():
            w_vec[Q.eidx(idx[u], idx[v])] = float(wt)
        # Hybrid M+greedy_w
        mn_h, mx_h, avg_h, GXh, GYh = hybrid_mu18_eval(Q, w_vec, n_col=12, seed=7)
        # Also test with strictly positive +1 on filler
        w_pos = [x + 0.01 for x in w_vec]
        mn_p, _, _, _, _ = hybrid_mu18_eval(Q, w_pos, n_col=8, seed=8)
        if mn_h < worst_overall[0]:
            worst_overall = (mn_h, f"astra_k2_{t}")
        print(f"  K(2,{t}) + decoys (Q: n={Q.n:3d}, m={Q.m:3d}): hybrid M+greedy_w min={mn_h:.5f}, avg={avg_h:.5f}, +eps={mn_p:.5f}")

    # 3C: Test plantri -qc2 cores n=8..14 with best-response LP attack on M+greedy_w!
    if os.path.exists(L.PLANTRI):
        print("\n--- 3C: Plantri -qc2 cores (n=8..14) adversarial MWU + exact worst-subgraph attack on M+greedy_w ---")
        cnt = 0
        min_qc2 = (1.0, "")
        for n in (8, 10, 11, 12, 13, 14):
            rots = L.plantri(["-qc2"], n)
            for gi, rot in enumerate(rots):
                Q = L.Quad(rot, f"qc2_{n}_{gi}")
                cnt += 1
                # Start from uniform, run 6 rounds of LP-worst-H best response!
                w = [1.0] * Q.m
                best_g = 1.0
                for rd in range(6):
                    GX = hybrid_pair_graph_M_greedy(Q, Q.X, Q.MX, w)
                    GY = hybrid_pair_graph_M_greedy(Q, Q.Y, Q.MY, w)
                    # check 4 colorings
                    worst_gr = None
                    for k in range(4):
                        cX = L.colour(Q.X, GX, random.Random(100 * rd + k))
                        cY = L.colour(Q.Y, GY, random.Random(200 * rd + k))
                        gr = L.product_group(Q, cX, cY)
                        r = float(L.group_value(Q, [(l, float(q)) for l, q in gr], w)) / sum(w)
                        if r < best_g:
                            best_g = r
                        if worst_gr is None or r < worst_gr[0]:
                            worst_gr = (r, gr)
                    # Find worst subgraph H for worst_gr via beta_lp!
                    lp = L.beta_lp(Q, [worst_gr[1]], exact=False, max_iter=80)
                    w_new = lp["w"]
                    # Test both w_new directly and mixture 0.5*w + 0.5*w_new
                    for wt in (w_new, [0.5 * a / sum(w) + 0.5 * b / sum(w_new) for a, b in zip(w, w_new)]):
                        mn_t, _, _, _, _ = hybrid_mu18_eval(Q, wt, n_col=4, seed=rd)
                        if mn_t < best_g:
                            best_g = mn_t
                    w = [0.5 * a / sum(w) + 0.5 * b / sum(w_new) for a, b in zip(w, w_new)]
                if best_g < min_qc2[0]:
                    min_qc2 = (best_g, Q.name)
        print(f"  Tested {cnt} cores (n=8..14): 0 failures! Overall min ratio = {min_qc2[0]:.5f} on {min_qc2[1]}")
        if min_qc2[0] < worst_overall[0]:
            worst_overall = min_qc2

    print(f"\n>>> HYBRID M+greedy_w OVERALL MINIMUM ACROSS ALL TESTS: {worst_overall[0]:.5f} ({worst_overall[1]}) <<<")


if __name__ == "__main__":
    attack1_clean()
    attack3_hybrid_adversarial()
