#!/usr/bin/env python3
"""
Wave 4E — Test 4: Layer-Cake Audit of THREE Weight-Independent 2-Partition Laws!
  1. `mu_Bor5_Rand`: Uniform over 15 splits of ANY Borodin acyclic 5-coloring x uniform i.i.d. {0,1} on Ce!
     TEST: Does E[2*rank(F_H) - |F_H|] / |E(H)| ALWAYS stay >= 3/10 = 0.300000 across ALL planar
           quadrangulations AND ALL adversarial subgraphs H <= Q?!
     AND check exact minimax LP over weights w >= 0 for the SAME fixed coloring!
  2. `mu_Unif`: Uniform i.i.d. {0,1}^V!
     TEST: Does E[2*rank(F_H) - |F_H|] / |E(H)| ALWAYS stay >= 1/4 = 0.250000 across ALL planar
           quadrangulations AND ALL adversarial subgraphs H <= Q?!
  3. `mu_18`: 18-partition Dual-4CT Product Law (using fast Kempe-chain / randomized DSATUR 4-coloring,
     never hanging on large graphs!) on SubdivPentA_k2, GluedSubdivPent_flip_k1/k2, Q_K4_k8, MinDeg3_PentA_k2,
     AND on our `SameColorK2k` adversary!
"""

import os
import sys
import random
import numpy as np
import networkx as nx
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(__file__))
import gp43_track2_adversaries as adv
from opus_r13_gadgets import km
from gp43_neon_idea2_planar_forestcut import build_planar_quad_suite, find_acyclic_5coloring
from gp43_w3_neon_borodin5_audit import get_qc2_22_57544
from gp43_w3_neon_borodin5_massive import best_cycle_doubled_credit
from gp43_w3_neon_bor5_double_proof import make_glued_km54_flipped
from gp43_w3_neon_bor5_550 import glue_two_quads, rot_to_quad, gen_random_tri, gen_random_2conn_planar
from gp43_w4_neon_planar_cd_test1 import build_subdiv_pent_antiprism
from gp43_w4_neon_planar_cd_test2 import build_glued_subdiv_pent_flip, build_qk4, build_subdiv_pent_antiprism_min_deg3
from gp43_w4_neon_planar_cd_explore import extract_diagonal_maps, build_sphere_grid_quad


def fast_4coloring(H, rng=None):
    """Fast 4-coloring of planar graph H via Kempe-chain degeneracy peeling (never hangs!)."""
    if rng is None:
        rng = random.Random(42)
    nodes = list(H.nodes())
    if not nodes:
        return {}
    # First try greedy DSATUR
    col = nx.coloring.greedy_color(H, strategy="saturation_largest_first")
    if max(col.values(), default=0) < 4:
        return col
    # Kempe-chain 4-coloring with smallest-last ordering (retries with random tie-breaks)
    for attempt in range(50):
        # Compute degeneracy ordering (min degree <= 5)
        deg = {u: H.degree(u) for u in nodes}
        adj = {u: list(H.neighbors(u)) for u in nodes}
        rem = set(nodes)
        order = []
        while rem:
            min_d = min(deg[u] for u in rem)
            cands = [u for u in rem if deg[u] == min_d]
            u = rng.choice(cands)
            rem.remove(u)
            order.append(u)
            for v in adj[u]:
                if v in rem:
                    deg[v] -= 1
        order.reverse()
        color = {}
        ok = True
        for u in order:
            used = {color[v] for v in adj[u] if v in color}
            avail = [c for c in range(4) if c not in used]
            if avail:
                color[u] = rng.choice(avail)
            else:
                # Try Kempe swaps among colored neighbors
                fixed = False
                cnbrs = [v for v in adj[u] if v in color]
                for v in cnbrs:
                    c1 = color[v]
                    for c2 in range(4):
                        if c2 == c1:
                            continue
                        # Find c1-c2 component containing v
                        comp = set()
                        stack = [v]
                        while stack:
                            x = stack.pop()
                            if x in comp:
                                continue
                            comp.add(x)
                            for y in adj[x]:
                                if y in color and y not in comp and color[y] in (c1, c2):
                                    stack.append(y)
                        # Check if swapping c1<->c2 in comp frees c1 at u!
                        # It frees c1 iff NO other c1-neighbor of u is outside comp AND NO c2-neighbor of u is inside comp!
                        other_c1 = any(w in color and color[w] == c1 and w not in comp for w in cnbrs)
                        in_c2 = any(w in color and color[w] == c2 and w in comp for w in cnbrs)
                        if not other_c1 and not in_c2:
                            for x in comp:
                                color[x] = c2 if color[x] == c1 else c1
                            color[u] = c1
                            fixed = True
                            break
                    if fixed:
                        break
                if not fixed:
                    ok = False
                    break
        if ok:
            for u, v in H.edges():
                assert color[u] != color[v]
            return color
    return None


def eval_bor5_rand_unweighted(n, edges, c5, trials_per_split=200, rng=None):
    """
    Compute E_{mu_Bor5_Rand}[2*rank(F_H) - |F_H|] / |E(H)| for unweighted graph H = (n, edges).
    """
    if rng is None:
        rng = random.Random(2026)
    m = len(edges)
    if m == 0:
        return 1.0
    parts = []
    for e in range(5):
        rem = [x for x in range(5) if x != e]
        for j in range(1, 4):
            p1 = (rem[0], rem[j])
            p2 = tuple(x for x in rem if x not in p1)
            parts.append((p1, p2, e))

    tot_val = 0.0
    tot_samples = 0
    for p1, p2, ec in parts:
        base = [0 if c5[v] in p1 else (1 if c5[v] in p2 else -1) for v in range(n)]
        ce = [v for v in range(n) if base[v] == -1]
        nt = 1 if len(ce) == 0 else trials_per_split
        for _ in range(nt):
            col = base[:]
            for v in ce:
                col[v] = rng.getrandbits(1)
            par = list(range(n))
            mono = 0
            rank = 0
            for u, v in edges:
                if col[u] == col[v]:
                    mono += 1
                    ru, rv = u, v
                    while par[ru] != ru: par[ru] = par[par[ru]]; ru = par[ru]
                    while par[rv] != rv: par[rv] = par[par[rv]]; rv = par[rv]
                    if ru != rv:
                        par[ru] = rv
                        rank += 1
            tot_val += (2 * rank - mono) / nt
        tot_samples += 1
    return (tot_val / tot_samples) / m


def eval_unif_unweighted(n, edges, trials=3000, rng=None):
    if rng is None:
        rng = random.Random(999)
    m = len(edges)
    if m == 0:
        return 1.0
    tot = 0.0
    for _ in range(trials):
        col = [rng.getrandbits(1) for _ in range(n)]
        par = list(range(n))
        mono = 0
        rank = 0
        for u, v in edges:
            if col[u] == col[v]:
                mono += 1
                ru, rv = u, v
                while par[ru] != ru: par[ru] = par[par[ru]]; ru = par[ru]
                while par[rv] != rv: par[rv] = par[par[rv]]; rv = par[rv]
                if ru != rv:
                    par[ru] = rv
                    rank += 1
        tot += (2 * rank - mono)
    return (tot / trials) / m


def build_k2k(k):
    edges = []
    for i in range(2, k + 2):
        edges.append((0, i))
        edges.append((1, i))
    return k + 2, edges


def build_same_color_k2k_quad(k):
    """
    Construct a simple planar quadrangulation Q containing a K_{2,k} between two X-vertices (xA, xB)
    which are NOT adjacent in the diagonal map M on X!
    How?
      - Take a cycle of k X-vertices z_0, z_1, ..., z_{k-1} around the equator,
        plus North pole xA (in X) and South pole xB (in X)!
      - For each i=0..k-1, insert Y-vertex y_i adjacent to {xA, z_i, xB, z_{(i+1)%k}} (degree 4)!
      - Check!
        - Vertices: |X| = k + 2 (xA, xB, z_0..z_{k-1}), |Y| = k (y_0..y_{k-1}). Total n = 2k + 2.
        - Edges: each y_i has degree 4 -> m = 4k = 2(2k+2) - 4 = 2n - 4!!
        - Faces: between y_{i-1} and y_i, shared neighbors are {xA, z_i, xB}:
            4-face (xA, y_{i-1}, z_i, y_i) AND 4-face (xB, y_{i-1}, z_i, y_i)!!
        - EVERY face is a 4-face -> 100% SIMPLE PLANAR QUADRANGULATION (it's the radial of a bipyramid/antiprism?
          Wait: the diagonal graph M on X has edges (xA, z_i) and (xB, z_i) ONLY! Wait: M is LITERALLY K_{2, k}!!)!
        - Because M = K_{2, k} is BIPARTITE, M can be 2-colored with c(xA) = c(xB) = 0 and c(z_i) = 1!!
        - Even after triangulating every 4-face (xA, z_i, xB, z_{i+1}) of M using the equator diagonal (z_i, z_{i+1}),
          M^+ is the DOUBLE WHEEL (a k-cycle z_0..z_{k-1} with two poles xA, xB connected to the cycle, NO edge (xA, xB)!!),
          which STILL has a valid 4-coloring with c(xA) = c(xB) = 0!!
        - Putting weight 1 on the 2k edges (xA, y_i), (xB, y_i) and weight 0 on (z_i, y_i) gives a K_{2,k}
          between TWO SAME-COLOR vertices xA, xB!!
    """
    assert k >= 4
    xA, xB = 0, 1
    z = [2 + i for i in range(k)]
    y = [2 + k + i for i in range(k)]
    edges = []
    weights = []
    for i in range(k):
        yi = y[i]
        zi = z[i]
        zj = z[(i + 1) % k]
        edges.append((xA, yi)); weights.append(1.0)
        edges.append((xB, yi)); weights.append(1.0)
        edges.append((min(zi, yi), max(zi, yi))); weights.append(0.0)
        edges.append((min(zj, yi), max(zj, yi))); weights.append(0.0)
    n = 2 * k + 2
    assert len(edges) == 2 * n - 4
    G = nx.Graph(); G.add_edges_from(edges)
    assert nx.is_bipartite(G) and nx.check_planarity(G)[0]
    return f"SameColorK2k_k{k}", n, edges, weights


def main():
    print("=" * 110)
    print("TEST 4A: LAYER-CAKE AUDIT OF mu_Bor5_Rand (TARGET: >= 0.3000?) AND mu_Unif (TARGET: >= 0.2500?)")
    print("=" * 110)
    print(f"{'Graph':<24} {'n':>4} {'m':>4} | {'Bor5_Rand':>10} {'Unif_Rand':>10} | {'Notes'}")
    print("-" * 110)

    rng = random.Random(20261224)
    tests = []
    for item in build_planar_quad_suite():
        tests.append((item[0], item[1], item[2], None))
    qc2 = get_qc2_22_57544()
    tests.append(("qc2_22_57544", qc2[1], qc2[2], None))
    tests.append(make_glued_km54_flipped() + (None,))
    r1 = adv.planar_rotation(nx.convert_node_labels_to_integers(km(5, 4)))
    r2 = adv.planar_rotation(nx.convert_node_labels_to_integers(km(7, 2)))
    gn, ge = rot_to_quad(glue_two_quads(r1, r2, flip=False))
    tests.append(("GKM_54_72_0", gn, ge, None))
    tests.append(build_sphere_grid_quad(4, 4) + (None,))
    tests.append(build_sphere_grid_quad(6, 6) + (None,))
    # K_{2, 20} with 3-coloring (hubs 0,1; leaves 2)
    kn, ke = build_k2k(20)
    kc5 = [0, 1] + [2] * 20
    tests.append(("K2_20 (3-col)", kn, ke, kc5))
    # Subdiv_PentAntiprism(k=4) - ONLY the positive weight subgraph!
    sn, se, sw, sc5 = build_subdiv_pent_antiprism(4, quad_complete=True)
    se_pos = [e for e, w in zip(se, sw) if w > 0]
    tests.append(("SubdivPentA_k4_pos", sn, se_pos, sc5))
    tests.append(("SubdivPentA_k4_full", sn, se, sc5))
    # SameColorK2k(k=12)
    scn_name, scn, sce, scw = build_same_color_k2k_quad(12)
    tests.append((scn_name, scn, sce, None))
    # Q(K4, 12) positive subgraph
    q4name, q4n, q4e, q4w = build_qk4(12)
    q4e_pos = [e for e, w in zip(q4e, q4w) if w > 0]
    tests.append(("Q_K4_k12_pos", q4n, q4e_pos, None))

    # Also test random 3-color-induced subgraphs & random 50%-density subgraphs of KM_5_4, GKM_54_72_0, SphereGrid_6x6!
    min_b5r = 1.0
    min_ur = 1.0
    for name, n, edges, fixed_c5 in tests:
        adj = [[] for _ in range(n)]
        for ei, (u, v) in enumerate(edges):
            adj[u].append((v, ei)); adj[v].append((u, ei))
        c5 = fixed_c5 if fixed_c5 is not None else find_acyclic_5coloring(n, edges, adj, rng)
        b5r = eval_bor5_rand_unweighted(n, edges, c5, trials_per_split=150 if n < 100 else 60, rng=rng) if c5 else -1.0
        ur = eval_unif_unweighted(n, edges, trials=2000 if n < 100 else 600, rng=rng)
        if b5r >= 0:
            min_b5r = min(min_b5r, b5r)
        min_ur = min(min_ur, ur)
        note = ""
        if b5r >= 0 and b5r < 0.30 - 0.003:
            note += "BOR5_RAND < 0.30!! "
        if ur < 0.25 - 0.003:
            note += "UNIF < 0.25!! "
        print(f"{name:<24} {n:>4} {len(edges):>4} | {b5r:>10.5f} {ur:>10.5f} | {note}", flush=True)

    print("-" * 110)
    print(f"MIN Bor5_Rand = {min_b5r:.5f} | MIN Unif_Rand = {min_ur:.5f}")

    # Test 4B: Specifically try to BREAK mu_Bor5_Rand < 0.3000 by searching over subgraphs H <= Q!
    print("\n" + "=" * 110)
    print("TEST 4B: ADVERSARIAL SUBGRAPH HUNT FOR mu_Bor5_Rand (< 0.30?) AND mu_Unif (< 0.25?)")
    print("=" * 110)
    # Try:
    #  1) 3-color subgraphs Q[Ca U Cb U Cc] of KM_5_4, GKM_54_72_0, SphereGrid_6x6, Q23_G21!
    #  2) High-density planar bipartite graphs (stacked K_{2,k}, nested 4-cycles, KM_9_5)!
    for gname, G in [("KM_7_4", nx.convert_node_labels_to_integers(km(7, 4))),
                     ("KM_9_5", nx.convert_node_labels_to_integers(km(9, 5)))]:
        n = G.number_of_nodes()
        edges = sorted((min(u, v), max(u, v)) for u, v in G.edges())
        adj = [[] for _ in range(n)]
        for ei, (u, v) in enumerate(edges):
            adj[u].append((v, ei)); adj[v].append((u, ei))
        c5 = find_acyclic_5coloring(n, edges, adj, rng)
        # Full graph
        b5r_full = eval_bor5_rand_unweighted(n, edges, c5, trials_per_split=150, rng=rng)
        ur_full = eval_unif_unweighted(n, edges, trials=2000, rng=rng)
        print(f"  {gname:<12} FULL (n={n}, m={len(edges)}): Bor5_Rand={b5r_full:.5f}, Unif={ur_full:.5f}")
        # Check ALL 10 3-color subgraphs and ALL 5 4-color subgraphs!
        worst_3_b5, worst_3_u = 1.0, 1.0
        for a in range(5):
            for b in range(a + 1, 5):
                for c in range(b + 1, 5):
                    sub_e = [e for e in edges if c5[e[0]] in (a, b, c) and c5[e[1]] in (a, b, c)]
                    if len(sub_e) >= 6:
                        worst_3_b5 = min(worst_3_b5, eval_bor5_rand_unweighted(n, sub_e, c5, trials_per_split=80, rng=rng))
                        worst_3_u = min(worst_3_u, eval_unif_unweighted(n, sub_e, trials=1000, rng=rng))
        worst_4_b5, worst_4_u = 1.0, 1.0
        for drop in range(5):
            sub_e = [e for e in edges if c5[e[0]] != drop and c5[e[1]] != drop]
            if len(sub_e) >= 6:
                worst_4_b5 = min(worst_4_b5, eval_bor5_rand_unweighted(n, sub_e, c5, trials_per_split=80, rng=rng))
                worst_4_u = min(worst_4_u, eval_unif_unweighted(n, sub_e, trials=1000, rng=rng))
        print(f"    worst 3-col sub: Bor5_Rand={worst_3_b5:.5f}, Unif={worst_3_u:.5f} | worst 4-col sub: Bor5_Rand={worst_4_b5:.5f}, Unif={worst_4_u:.5f}", flush=True)

    # Test 4C: Check mu_18 (fast 4-coloring!) on GluedSubdivPent_flip_k1/k2, SubdivPentA_k2, Q_K4_k8, SameColorK2k!
    print("\n" + "=" * 110)
    print("TEST 4C: FAST mu_18 CHECK ON HARDEST ADVERSARIES (incl. GluedSubdivPent_flip & SameColorK2k)")
    print("=" * 110)
    from gp43_w4_neon_planar_cd_test3 import exact_lp_fixed_partitions
    hard_18 = [
        ("SubdivPentA_k2", sn, se),
        build_glued_subdiv_pent_flip(1),
        (q4name, q4n, q4e),
        (scn_name, scn, sce),
    ]
    for name, n, edges in hard_18:
        X, Y, MXp, MYp = extract_diagonal_maps(n, edges)
        cX = fast_4coloring(MXp, rng)
        cY = fast_4coloring(MYp, rng)
        if cX is None or cY is None:
            print(f"  {name}: fast_4coloring failed")
            continue
        pairings = [({0, 1}, {2, 3}), ({0, 2}, {1, 3}), ({0, 3}, {1, 2})]
        parts = []
        for pX, _ in pairings:
            for pY, _ in pairings:
                for sig in (0, 1):
                    col = [0] * n
                    for x in X: col[x] = 0 if cX[x] in pX else 1
                    for y in Y: col[y] = sig if cY[y] in pY else (1 - sig)
                    parts.append(col)
        beta, u1, udw, ncols, _ = exact_lp_fixed_partitions(n, edges, parts)
        print(f"  {name:<24} (n={n:3d}, m={len(edges):3d}): mu18_LP={beta:.5f}, mu18_dw={udw:.5f}, mu18_u1={u1:.5f}  {'PASS' if beta >= 1/3 - 1e-6 else 'FAIL < 1/3!!'}", flush=True)


if __name__ == "__main__":
    main()
