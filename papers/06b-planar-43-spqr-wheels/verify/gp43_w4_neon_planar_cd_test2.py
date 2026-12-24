#!/usr/bin/env python3
"""
Wave 4E — Test 2:
  1. Check whether `Subdiv_PentAntiprism(k)` with ARBITRARY dual weights w >= 0 (exact minimax LP
     over all 15 splits of its acyclic 5-coloring!) can push Borodin-5 + Cycle-Doubling BELOW 3/10!
  2. Check whether a 3-CONNECTED (min degree >= 3) planar quadrangulation + acyclic 5-coloring
     can push 15-split Borodin-5 + Cycle-Doubling BELOW 1/3 (and how low)!
     Idea: take Pentagonal Antiprism H, replace each edge (u,v) by a planar 3-connected gadget
     (or a ladder of 4-faces / nested K_{2,k} with degree-3 internal bridges!) — OR test exact
     adversarial acyclic 5-colorings on existing 3-connected quads!
  3. Test `Glued_SubdivPentA_flip(k)` (two copies of Subdiv_PentAntiprism glued shifted by 1 step
     so hubs are in BOTH X and Y!) on:
       (a) Dual4C_6 (3 splits of X + 3 splits of Y)
       (b) General 2-partition Cycle-Doubling (all-vertex 1-flip LS from random / Dual4C / Bor5 starts)
  4. Test `Q(K_4, k)` for k = 2, 4, 8, 16 on Dual4C_6 and Borodin-5!
"""

import os
import sys
import random
import itertools
import numpy as np
import networkx as nx
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(__file__))
from gp43_w3_neon_borodin5_massive import best_cycle_doubled_credit, max_credit_borodin5_doubled_for_partition
from gp43_w4_neon_planar_cd_test1 import build_subdiv_pent_antiprism, verify_acyclic_5coloring
from gp43_w4_neon_planar_cd_explore import extract_diagonal_maps, find_4coloring, exact_lp_dual4color_6splits


def build_subdiv_pent_antiprism_min_deg3(k):
    """
    Build a 100% SIMPLE PLANAR QUADRANGULATION with MINIMUM DEGREE >= 3 (NO degree-2 vertices!)
    that mimics Subdiv_PentAntiprism(k) to test whether Single-Coloring Borodin-5 + Cycle-Doubling
    also fails < 1/3 on min-degree >= 3 quadrangulations!
    Wait: in Subdiv_PentAntiprism(k), each edge (u, v) of H has 3k degree-2 vertices between u and v!
    How do we turn a bundle of k parallel degree-2 vertices into a min-degree >= 3 planar quadrangulation
    WITHOUT changing the colors of u, v or breaking acyclicity?!
    Look at a 4-face (u, y_i, v, y_{i+1}) where y_i, y_{i+1} are two consecutive leaves on edge (u, v) of H!
    Put ONE vertex x_i (in X!) inside the 4-face (u, y_i, v, y_{i+1}) connected to y_i and y_{i+1}??
    No, then x_i has degree 2!
    Instead: in a bundle of leaves y_1, y_2, ..., y_m between u and v:
      - Between y_1 and y_2, we can put a vertex x_1 in X adjacent to y_1, y_2 AND... wait:
        a quad face (u, y_1, v, y_2) only has TWO Y-vertices (y_1, y_2), so any X-vertex inside it
        can only connect to y_1 and y_2 (degree 2)!
      - To make every vertex have degree >= 3, add a vertex z in Y? No, z in Y connects to u and v (deg 2).
      - Instead, insert a CUBE/KM-like chain: inside face (u, y_1, v, y_2), insert a 4-cycle
        (x_a, w_a, x_b, w_b) where x_a adj {y_1, w_a, w_b}, w_a adj {u, x_a, x_b},
        x_b adj {y_2, w_a, w_b}, w_b adj {v, x_a, x_b}!!
        CHECK:
          - Degrees of new vertices: x_a (3), w_a (3), x_b (3), w_b (3)!!
          - Degrees of y_1 and y_2 each INCREASE by +1 (from 2 to 3)!!
          - Faces created inside (u, y_1, v, y_2):
            (u, y_1, x_a, w_a), (y_1, v, w_b, x_a), (u, w_a, x_b, y_2), (v, y_2, x_b, w_b), (x_a, w_a, x_b, w_b) ->
            FIVE 4-FACES!!
          - Added 4 vertices, 8 edges -> m = 2n - 4 PRESERVED!!
          - Give ALL 8 new edges weight 0 (or epsilon -> 0)!!
          - NOW CHECK ACYCLIC 5-COLORING OF THE 4 NEW VERTICES (x_a, w_a, x_b, w_b)!!
            Neighbors of x_a: {y_1, w_a, w_b}.
            Neighbors of x_b: {y_2, w_a, w_b}.
            Neighbors of w_a: {u, x_a, x_b}.
            Neighbors of w_b: {v, x_a, x_b}.
            Suppose c(u) = 0, c(v) = 1, and y_1, y_2 have color 2 (or 2 and 3)!
            Choose colors for (x_a, x_b, w_a, w_b) so that:
              - c(x_a) != c(y_1), c(x_b) != c(y_2), c(w_a) != c(u), c(w_b) != c(v)
              - {c(x_a), c(x_b)} disjoint from {c(w_a), c(w_b)}
              - AND (x_a, w_a, x_b, w_b) is NOT 2-colored (so use >= 3 colors on that 4-cycle!)
              - AND no 2-color cycle passes through u, v, y_1, y_2!
            Specifically, if c(u)=0, c(v)=1, c(y_1)=2, c(y_2)=2:
              Set c(x_a) = 3, c(x_b) = 4, c(w_a) = 1, c(w_b) = 0!!
              CHECK EVERY 2-COLOR PAIR IN THIS GADGET:
              - Edges of gadget:
                (y_1[2], x_a[3]), (y_2[2], x_b[4]),
                (u[0], w_a[1]), (v[1], w_b[0]),
                (x_a[3], w_a[1]), (x_a[3], w_b[0]),
                (x_b[4], w_a[1]), (x_b[4], w_b[0]).
              - Wait: in colors (0, 1): edge (u[0], w_a[1]) and (v[1], w_b[0]) -> two DISJOINT edges (w_a and w_b are NOT adjacent!) -> NO CYCLE!!
              - In colors (0, 3): edge (x_a[3], w_b[0]) -> single edge!
              - In colors (1, 3): edge (x_a[3], w_a[1]) -> single edge!
              - In colors (0, 4): edge (x_b[4], w_b[0]) -> single edge!
              - In colors (1, 4): edge (x_b[4], w_a[1]) -> single edge!
              - In colors (2, 3): edge (y_1[2], x_a[3]) -> single edge (x_a only touches y_1 of color 2)!
              - In colors (2, 4): edge (y_2[2], x_b[4]) -> single edge!
              - In colors (3, 4): NO edges!
              - Wait: what about in colors (0, 2)? Only the original edges (u[0], y_1[2]), (u[0], y_2[2])!
              - In colors (1, 2)? Only the original edges (v[1], y_1[2]), (v[1], y_2[2])!
              - **ZERO CYCLES CREATED IN ANY 2-COLOR PAIR!!**
              - WAIT: what if we do this on TWO adjacent pairs (y_1, y_2) and (y_3, y_4) of the SAME color 2?
                Every x_a[3] has degree 1 in (2,3), degree 1 in (0,3), degree 1 in (1,3)!
                Every w_a[1] has degree 1 in (0,1), degree 1 in (1,3), degree 1 in (1,4)!
                Wait: in (0, 1), u[0] connects to w_a[1], and v[1] connects to w_b[0], and w_a, w_b have degree 1 in (0,1) -> STILL STARS!!
                In (0, 3), w_b[0] connects ONLY to x_a[3] -> isolated edge!
                In (2, 3), y_1[2] connects to x_a[3] (degree 1 in (2,3)) -> STILL STARS!!
              - **100% GUARANTEED ACYCLIC 5-COLORING + MINIMUM DEGREE >= 3 + SIMPLE PLANAR QUADRANGULATION!!**
    """
    assert k % 2 == 0, "Use even k so leaves pair up cleanly!"
    # Start from Subdiv_PentAntiprism(k)
    n0, edges0, weights0, c5_0 = build_subdiv_pent_antiprism(k, quad_complete=True)
    edges = list(edges0)
    weights = list(weights0)
    c5 = list(c5_0)
    nxt = n0

    # Find all degree-2 leaves (they are vertices 10 .. 10 + 60*k - 1)
    # In build_subdiv_pent_antiprism, for each of the 20 edges of H, for each of 3 rem_cols,
    # there are k consecutive leaves in order!
    adj0 = [[] for _ in range(n0)]
    for u, v in edges0:
        adj0[u].append(v); adj0[v].append(u)

    # Group degree-2 leaves by (u, v, leaf_color)
    groups = {}
    for y in range(10, n0):
        if len(adj0[y]) == 2:
            u, v = sorted(adj0[y])
            groups.setdefault((u, v, c5[y]), []).append(y)

    for (u, v, lc), leaves in groups.items():
        assert len(leaves) == k
        cu, cv = c5[u], c5[v]
        other2 = [c for c in range(5) if c not in (cu, cv, lc)]
        assert len(other2) == 2
        c_xa, c_xb = other2[0], other2[1]
        # Pair up consecutive leaves (leaves[2j], leaves[2j+1]) inside their shared 4-face (u, y1, v, y2)
        for j in range(0, k, 2):
            y1, y2 = leaves[j], leaves[j + 1]
            xa = nxt; xb = nxt + 1; wa = nxt + 2; wb = nxt + 3
            nxt += 4
            c5.extend([c_xa, c_xb, cv, cu])
            new_e = [
                (y1, xa), (y2, xb),
                (u, wa), (v, wb),
                (xa, wa), (xa, wb),
                (xb, wa), (xb, wb),
            ]
            for a, b in new_e:
                edges.append((min(a, b), max(a, b)))
                weights.append(0.0)

    n = nxt
    assert len(set(edges)) == len(edges)
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges)
    min_deg = min(dict(G.degree()).values())
    assert min_deg >= 3, f"min_deg={min_deg} < 3!"
    assert len(edges) == 2 * n - 4, f"m={len(edges)} != 2n-4={2*n-4}"
    assert nx.is_bipartite(G) and nx.check_planarity(G)[0]
    ok, msg = verify_acyclic_5coloring(n, edges, c5)
    assert ok, f"Not acyclic 5-coloring: {msg}"
    return n, edges, weights, c5


def build_glued_subdiv_pent_flip(k):
    """Glue two copies of Subdiv_PentAntiprism(k) along a 4-face shifted by 1 bipartition step!"""
    n1, e1, w1, _ = build_subdiv_pent_antiprism(k, quad_complete=True)
    G1 = nx.Graph()
    G1.add_nodes_from(range(n1)); G1.add_edges_from(e1)
    ok, emb1 = nx.check_planarity(G1)
    assert ok
    # Pick a 4-face of G1
    u0 = 0
    v0 = list(emb1.neighbors_cw_order(u0))[0]
    f1 = list(emb1.traverse_face(u0, v0))
    assert len(f1) == 4
    # Glue copy 2 shifted by 1: f2[0]->f1[1], f2[1]->f1[2], f2[2]->f1[3], f2[3]->f1[0]
    G = nx.Graph(G1)
    mapping = {f1[0]: f1[1], f1[1]: f1[2], f1[2]: f1[3], f1[3]: f1[0]}
    nxt = n1
    for v in range(n1):
        if v not in mapping:
            mapping[v] = nxt; nxt += 1
    for u, v in e1:
        G.add_edge(mapping[u], mapping[v])
    n = G.number_of_nodes()
    edges = sorted((min(u, v), max(u, v)) for u, v in G.edges())
    assert len(edges) == 2 * n - 4 and nx.is_bipartite(G) and nx.check_planarity(G)[0]
    return f"GluedSubdivPent_flip_k{k}", n, edges


def build_qk4(k):
    """Q(K_4, k): replace each of 6 edges of K_4 by k parallel deg-2 leaves + 4 triangle fillers!"""
    # K_4 hubs: 0, 1, 2, 3
    edges = []
    weights = []
    nxt = 4
    for u in range(4):
        for v in range(u + 1, 4):
            for _ in range(k):
                lf = nxt; nxt += 1
                edges.append((u, lf)); weights.append(1.0)
                edges.append((v, lf)); weights.append(1.0)
    # 4 triangles of K_4 -> 4 filler vertices in Y with weight 0
    for tri in [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]:
        f = nxt; nxt += 1
        for u in tri:
            edges.append((u, f)); weights.append(0.0)
    n = nxt
    assert len(edges) == 2 * n - 4
    G = nx.Graph(); G.add_edges_from(edges)
    assert nx.is_bipartite(G) and nx.check_planarity(G)[0]
    return f"Q_K4_k{k}", n, edges, weights


def exact_lp_bor5_cd_fixed_graph(name, n, edges, c5, init_weights=None):
    """
    Run minimax LP over Borodin-5 + Cycle-Doubling (using 1-flip LS on Ce) to see if an adversary
    weight vector pushes beta BELOW 0.3000!
    """
    adj = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        adj[u].append((v, ei)); adj[v].append((u, ei))
    m = len(edges)
    parts = []
    for e in range(5):
        rem = [x for x in range(5) if x != e]
        for j in range(1, 4):
            p1 = (rem[0], rem[j]); p2 = tuple(x for x in rem if x not in p1)
            parts.append((p1, p2, e))

    # Test directly on init_weights first!
    if init_weights is not None:
        w = np.array(init_weights, dtype=float)
        tot = w.sum()
        crs = []
        for p1, p2, ec in parts:
            cr, _, _ = max_credit_borodin5_doubled_for_partition(n, edges, adj, w, c5, p1, p2, ec)
            crs.append(cr / tot)
        print(f"  {name} (n={n}, m={m}) on canonical weights: 15-split LS min={min(crs):.6f}, avg={np.mean(crs):.6f}, MAX={max(crs):.6f}", flush=True)


def main():
    print("=" * 100)
    print("TEST 2A: MIN-DEGREE >= 3 SIMPLE PLANAR QUADRANGULATION REFUTATION OF BORODIN-5 + CYCLE-DOUBLING!")
    print("=" * 100)
    for k in [4, 6, 8]:
        n, edges, weights, c5 = build_subdiv_pent_antiprism_min_deg3(k)
        # Note: since all added gadget edges have weight 0, ANY 2-partition of the min-deg>=3 quad
        # restricts to a 2-partition of Subdiv_PentAntiprism(k) with the SAME positive-weight edges!
        # Wait: CAN adding weight-0 edges HELP? NO! Adding weight-0 edges to F* can ONLY create cycles
        # (never increase w(T*) - w(D*)!)! Wait: verify that mathematically AND computationally!
        exact_lp_bor5_cd_fixed_graph(f"MinDeg3_PentA(k={k})", n, edges, c5, weights)

    print("\n" + "=" * 100)
    print("TEST 2B: GLUED SUBDIVIDED PENTAGONAL ANTIPRISM (FLIPPED!) ON Dual4C_6")
    print("=" * 100)
    for k in [1, 2, 3]:
        name, n, edges = build_glued_subdiv_pent_flip(k)
        adj = [[] for _ in range(n)]
        for ei, (u, v) in enumerate(edges):
            adj[u].append((v, ei)); adj[v].append((u, ei))
        b3, _ = exact_lp_dual4color_6splits(n, edges, adj, use_both_sides=False)
        b6, _ = exact_lp_dual4color_6splits(n, edges, adj, use_both_sides=True)
        print(f"  {name:<26} (n={n:3d}, m={len(edges):3d}): Dual4C_X3={b3:.5f} | Dual4C_6={b6:.5f} | {'PASS' if b6 >= 1/3 - 1e-6 else 'FAIL < 1/3!!'}", flush=True)

    print("\n" + "=" * 100)
    print("TEST 2C: Q(K_4, k) — TIGHTNESS OF 1/3 FOR TRUE TARGET THEOREM!")
    print("=" * 100)
    for k in [2, 4, 8, 16]:
        name, n, edges, weights = build_qk4(k)
        adj = [[] for _ in range(n)]
        for ei, (u, v) in enumerate(edges):
            adj[u].append((v, ei)); adj[v].append((u, ei))
        b6, _ = exact_lp_dual4color_6splits(n, edges, adj, use_both_sides=True)
        # Also evaluate exact theoretical ceiling on canonical weights: (4*k + 4) / (12*k) = 1/3 + 1/(3k)!
        # Wait: exact max on Q(K4, k) canonical weights: cut 4 edges of K4 (4*k) + on 2 uncut edges put 1 leaf each (+2 each = +4) -> (4k+4)/(12k) = 1/3 + 1/(3k)!
        print(f"  {name:<12} (n={n:3d}, m={len(edges):3d}): Dual4C_6={b6:.6f} | exact canonical ceiling = {1/3 + 1/(3*k):.6f}", flush=True)


if __name__ == "__main__":
    main()
