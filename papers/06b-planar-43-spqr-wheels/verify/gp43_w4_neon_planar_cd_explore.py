#!/usr/bin/env python3
"""
Wave 4E — Exploratory Lab:
  1. Test 6-Split Dual-4-Coloring + Cycle-Doubling:
       Given Q = (X U Y, E) = R(M):
       - Triangulate M on X -> 4-color M^+ -> 3 splits of X = X0 U X1, optimize Y (1-flip LS + Kruskal)
       - Triangulate M* on Y -> 4-color (M*)^+ -> 3 splits of Y = Y0 U Y1, optimize X (1-flip LS + Kruskal)
     Run exact minimax column-generation LP over these 6 splits across ALL hard planar quadrangulations
     (including Subdiv_PentAntiprism(k), SphereGrid, Cube, Q23_G21, qc2_22_57544, KM, GluedKM, R(R(Cube)), R(Herschel))!
  2. Test 10-Fixed-Partition Borodin-5 + Cycle-Doubling across the same suite to find its true floor!
  3. On small/medium quads (n <= 18), compare EXACT beta_2F (pure induced-forest 2-partitions)
     vs EXACT beta_CD (ALL 2^{n-1} 2-partitions + Kruskal Cycle-Doubling) to see how much extra power
     Cycle-Doubling actually adds!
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
from gp43_neon_idea2_planar_forestcut import build_planar_quad_suite, find_acyclic_5coloring, bipartite_coloring
from gp43_w3_neon_borodin5_audit import get_qc2_22_57544
from gp43_w3_neon_borodin5_massive import best_cycle_doubled_credit
from gp43_w3_neon_bor5_double_proof import make_glued_km54_flipped, exact_lp_10part_doubled
from gp43_w3_neon_bor5_550 import glue_two_quads, rot_to_quad, gen_random_tri
from gp43_w4_neon_planar_cd_test1 import build_subdiv_pent_antiprism


def extract_diagonal_maps(n, edges):
    """
    Given simple planar quadrangulation Q = (X U Y, E), compute a planar embedding,
    extract the two dual diagonal maps M (on X) and M* (on Y) by adding the X-diagonal
    and Y-diagonal inside every 4-face of Q, and triangulate each (simple) to M^+ and (M*)^+.
    Then find a proper 4-coloring of M^+ (on X) and (M*)^+ (on Y)!
    """
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges)
    ok, emb = nx.check_planarity(G)
    assert ok, "Not planar!"
    bip = nx.bipartite.color(G)
    X = [v for v in range(n) if bip[v] == 0]
    Y = [v for v in range(n) if bip[v] == 1]

    # Traverse all faces of the planar embedding
    visited_darts = set()
    faces = []
    for u in range(n):
        for v in emb.neighbors_cw_order(u):
            if (u, v) not in visited_darts:
                face = list(emb.traverse_face(u, v, mark_half_edges=visited_darts))
                faces.append(face)
    assert all(len(f) == 4 for f in faces), f"Non-quad face lengths: {set(len(f) for f in faces)}"

    # Build simple diagonal graphs MX (on X) and MY (on Y)
    MX = nx.Graph()
    MX.add_nodes_from(X)
    MY = nx.Graph()
    MY.add_nodes_from(Y)
    for f in faces:
        # f = [a, b, c, d] alternating X, Y, X, Y
        if bip[f[0]] == 0:
            MX.add_edge(f[0], f[2])
            MY.add_edge(f[1], f[3])
        else:
            MY.add_edge(f[0], f[2])
            MX.add_edge(f[1], f[3])

    # Also add face-triangulation diagonals inside faces of MX (which correspond to vertices y in Y)
    # Wait: for each y in Y, its cyclic neighbors in emb around y are [x0, x1, ..., x_{d-1}] in X!
    # Adding chords (x0, x2), (x0, x3), ..., (x0, x_{d-2}) triangulates that face in MX (fan triangulation)
    # unless a chord already exists (still simple!). Wait: a chord could create a crossing if we aren't careful
    # about outer edges, wait: inside the face f_y of MX, the fan from x0 NEVER crosses any other face's chords!
    # Wait: could (x0, x_j) ALREADY exist outside face f_y? In a simple graph nx.Graph, add_edge is idempotent
    # and STILL planar (just draw the chord inside f_y if it wasn't there, or skip it since it already constrains
    # c(x0) != c(x_j)!!). So adding fan chords inside every face of MX keeps MX+ 100% SIMPLE AND PLANAR!!
    MXp = MX.copy()
    for y in Y:
        nbrs = list(emb.neighbors_cw_order(y))
        if len(nbrs) >= 4:
            x0 = nbrs[0]
            for j in range(2, len(nbrs) - 1):
                if x0 != nbrs[j]:
                    MXp.add_edge(x0, nbrs[j])
    MYp = MY.copy()
    for x in X:
        nbrs = list(emb.neighbors_cw_order(x))
        if len(nbrs) >= 4:
            y0 = nbrs[0]
            for j in range(2, len(nbrs) - 1):
                if y0 != nbrs[j]:
                    MYp.add_edge(y0, nbrs[j])

    assert nx.check_planarity(MXp)[0], "MXp not planar!"
    assert nx.check_planarity(MYp)[0], "MYp not planar!"
    return X, Y, MXp, MYp


def find_4coloring(H):
    """Exact backtracking 4-coloring (DSATUR) for planar graph H."""
    nodes = list(H.nodes())
    if not nodes:
        return {}
    # First try greedy DSATUR
    col = nx.coloring.greedy_color(H, strategy="saturation_largest_first")
    if max(col.values(), default=0) < 4:
        return col
    # Exact DSATUR backtracking with 4 colors
    adj = {u: list(H.neighbors(u)) for u in nodes}
    color = {}
    used_nbr = {u: [0, 0, 0, 0] for u in nodes}
    uncolored = set(nodes)

    def bt():
        if not uncolored:
            return True
        # Pick vertex with max saturation, tie-break by degree
        best_u = max(uncolored, key=lambda u: (sum(1 for c in range(4) if used_nbr[u][c] > 0), len(adj[u])))
        uncolored.remove(best_u)
        for c in range(4):
            if used_nbr[best_u][c] == 0:
                color[best_u] = c
                for v in adj[best_u]:
                    used_nbr[v][c] += 1
                if bt():
                    return True
                for v in adj[best_u]:
                    used_nbr[v][c] -= 1
                del color[best_u]
        uncolored.add(best_u)
        return False

    assert bt(), "4-coloring failed on planar graph?!"
    return color


def optimize_other_side_cd(n, edges, adj, weights, fixed_side, fixed_col):
    """
    Given fixed 2-coloring on one bipartition side (say X), assign every vertex v on the
    other side (Y) to {0, 1} to maximize w(T*) - w(D*).
    Uses greedy + 1-flip local search (with smart tie-breaking and multiple starts).
    """
    free = [v for v in range(n) if v not in fixed_side]
    base = [fixed_col[v] if v in fixed_side else 0 for v in range(n)]

    best_overall_cr = -1e18
    best_overall_vec = None

    for mode in (0, 1):
        col = base[:]
        for v in free:
            w0 = sum(weights[ei] for u, ei in adj[v] if col[u] == 0)
            w1 = sum(weights[ei] for u, ei in adj[v] if col[u] == 1)
            if mode == 0:
                # Greedy: heavier side
                col[v] = 0 if w0 >= w1 else 1
            else:
                # Solo-neighbor preference: if one side has degree 1, prefer it if positive, else heavier
                d0 = sum(1 for u, _ in adj[v] if col[u] == 0)
                d1 = sum(1 for u, _ in adj[v] if col[u] == 1)
                if d0 == 1 and d1 != 1 and w0 > 0:
                    col[v] = 0
                elif d1 == 1 and d0 != 1 and w1 > 0:
                    col[v] = 1
                else:
                    col[v] = 0 if w0 >= w1 else 1

        cr, vec = best_cycle_doubled_credit(n, edges, weights, col)
        improved = True
        while improved:
            improved = False
            for v in free:
                col[v] ^= 1
                cr2, vec2 = best_cycle_doubled_credit(n, edges, weights, col)
                if cr2 > cr + 1e-12:
                    cr, vec = cr2, vec2
                    improved = True
                else:
                    col[v] ^= 1
        if cr > best_overall_cr:
            best_overall_cr, best_overall_vec = cr, vec
    return best_overall_cr, best_overall_vec


def exact_lp_dual4color_6splits(n, edges, adj, use_both_sides=True):
    """
    Minimax LP using ONLY the 3 splits from 4-coloring MX+ (on X)
    (and optionally the 3 splits from 4-coloring MY+ on Y)!
    """
    X, Y, MXp, MYp = extract_diagonal_maps(n, edges)
    cX = find_4coloring(MXp)
    cY = find_4coloring(MYp)
    pairings = [({0, 1}, {2, 3}), ({0, 2}, {1, 3}), ({0, 3}, {1, 2})]

    configs = []
    Xset = set(X)
    Yset = set(Y)
    for p0, _ in pairings:
        configs.append((Xset, {x: (0 if cX[x] in p0 else 1) for x in X}))
    if use_both_sides:
        for p0, _ in pairings:
            configs.append((Yset, {y: (0 if cY[y] in p0 else 1) for y in Y}))

    m = len(edges)
    cols = []
    seen = set()
    w_u = np.ones(m)
    for fset, fcol in configs:
        _, vec = optimize_other_side_cd(n, edges, adj, w_u, fset, fcol)
        if vec not in seen:
            seen.add(vec); cols.append(vec)

    beta = 0.0
    for _ in range(80):
        k = len(cols)
        c = np.zeros(k + 1); c[k] = -1.0
        A = np.zeros((m, k + 1))
        for j, vec in enumerate(cols):
            for e in range(m):
                A[e, j] = -float(vec[e])
        A[:, k] = 1.0
        A_eq = np.zeros((1, k + 1)); A_eq[0, :k] = 1.0
        res = linprog(c, A_ub=A, b_ub=np.zeros(m), A_eq=A_eq, b_eq=[1.0],
                      bounds=[(0, 1)] * k + [(-1, 1)], method="highs")
        beta = float(res.x[k])
        dw = np.maximum(-res.ineqlin.marginals, 0.0)
        if dw.sum() <= 1e-12:
            break
        dw /= dw.sum()
        added = False
        for fset, fcol in configs:
            cr, vec = optimize_other_side_cd(n, edges, adj, dw, fset, fcol)
            if cr > beta + 1e-7 and vec not in seen:
                seen.add(vec); cols.append(vec); added = True
        if not added:
            break
    return beta, len(cols)


def build_sphere_grid_quad(rows, cols_c):
    """
    Build a simple planar quadrangulation where almost all vertices have degree 4:
    Cylinder C_{2k} x P_r with top and bottom caps (or radial of C_{2k} x P_r)!
    Actually: take a 4-regular planar quadrangulation = pseudo-grid on sphere (antiprism-like? No,
    C_{2k} x P_r capped with two poles? If r is odd and 2k is even, connecting poles to alternating
    vertices of top/bottom rings gives a 100% simple planar quadrangulation!).
    Check: rings 0..r-1, each of length L = 2*k (even).
    Edges: ring edges (i, (i+1)%L) and vertical edges (ring t, i) -- (ring t+1, i).
    Bipartition: (t + i) % 2!
    Top ring t=0: even i have bip=0, odd i have bip=1 -> add pole P_top (bip=1) connected to ALL even i on t=0!
      Faces around P_top: (P_top, (0, 2j), (0, 2j+1), (0, 2j+2)) -> ALL 4-FACES!!
    Bottom ring t=r-1: add pole P_bot of opposite parity to even/odd vertices!
      If r-1 is even, even i have bip=0 -> P_bot (bip=1) connected to all even i on t=r-1!
      If r-1 is odd, odd i have bip=0 -> P_bot (bip=1) connected to all odd i on t=r-1!
    Total vertices: n = r*L + 2.
    Edges: r*L (rings) + (r-1)*L (verticals) + L/2 (top) + L/2 (bot) = 2*r*L = 2*(r*L + 2) - 4 = 2n - 4!!
    EXACT SIMPLE PLANAR QUADRANGULATION with almost all vertices of degree 4!!
    """
    L = 2 * cols_c
    assert L >= 4 and rows >= 2
    G = nx.Graph()
    def vid(t, i):
        return t * L + (i % L)
    for t in range(rows):
        for i in range(L):
            G.add_edge(vid(t, i), vid(t, i + 1))
            if t + 1 < rows:
                G.add_edge(vid(t, i), vid(t + 1, i))
    p_top = rows * L
    p_bot = rows * L + 1
    for i in range(0, L, 2):
        G.add_edge(p_top, vid(0, i))
    start_b = 0 if (rows - 1) % 2 == 0 else 1
    for i in range(start_b, L, 2):
        G.add_edge(p_bot, vid(rows - 1, i))
    n = rows * L + 2
    edges = sorted((min(u, v), max(u, v)) for u, v in G.edges())
    assert len(edges) == 2 * n - 4 and nx.is_bipartite(G) and nx.check_planarity(G)[0]
    return f"SphereGrid_{rows}x{L}", n, edges


def exact_all_2part_compare(name, n, edges):
    """Exact comparison of beta_2F (pure forest 2-partitions) vs beta_CD (ALL 2^{n-1} 2-partitions + Kruskal)."""
    m = len(edges)
    # Enumerate all 2^{n-1} partitions (fix v=0 to 0)
    cols_2f = []
    seen_2f = set()
    # For CD, we use column generation with EXACT pricing over all 2^{n-1} partitions!
    all_parts = []
    for mask in range(1 << (n - 1)):
        col = [(mask >> (v - 1)) & 1 if v > 0 else 0 for v in range(n)]
        # Check if induced forest
        mono = [e for e, (u, v) in enumerate(edges) if col[u] == col[v]]
        par = list(range(n))
        cyc = False
        for e in mono:
            u, v = edges[e]
            while par[u] != u: par[u] = par[par[u]]; u = par[u]
            while par[v] != v: par[v] = par[par[v]]; v = par[v]
            if u == v:
                cyc = True; break
            par[u] = v
        if not cyc:
            vec = tuple(1 if col[u] == col[v] else 0 for u, v in edges)
            if vec not in seen_2f:
                seen_2f.add(vec); cols_2f.append(vec)
        all_parts.append(col)

    # Exact LP for 2F
    def solve_lp(cols):
        k = len(cols)
        c = np.zeros(k + 1); c[k] = -1.0
        A = np.zeros((m, k + 1))
        for j, vec in enumerate(cols):
            for e in range(m):
                A[e, j] = -float(vec[e])
        A[:, k] = 1.0
        A_eq = np.zeros((1, k + 1)); A_eq[0, :k] = 1.0
        res = linprog(c, A_ub=A, b_ub=np.zeros(m), A_eq=A_eq, b_eq=[1.0],
                      bounds=[(0, 1)] * k + [(-1, 1)], method="highs")
        dw = np.maximum(-res.ineqlin.marginals, 0.0)
        if dw.sum() > 1e-12:
            dw /= dw.sum()
        return float(res.x[k]), dw

    beta_2f, _ = solve_lp(cols_2f)

    # Exact LP for CD (column gen with exact exhaustive pricing over all 2^{n-1} partitions!)
    cols_cd = list(cols_2f)
    seen_cd = set(seen_2f)
    beta_cd = beta_2f
    for _ in range(40):
        beta_cd, dw = solve_lp(cols_cd)
        best_cr = beta_cd
        best_vec = None
        for col in all_parts:
            cr, vec = best_cycle_doubled_credit(n, edges, dw, col)
            if cr > best_cr + 1e-7:
                best_cr = cr
                best_vec = vec
        if best_vec is None or best_vec in seen_cd:
            break
        seen_cd.add(best_vec); cols_cd.append(best_vec)
    print(f"  EXACT {name:<16} (n={n:2d}, m={m:2d}): beta_2F = {beta_2f:.6f} | beta_CD = {beta_cd:.6f} | diff = {beta_cd - beta_2f:+.6f}")


def main():
    print("=" * 105)
    print("PART A: EXACT beta_2F vs EXACT beta_CD ON SMALL PLANAR QUADRANGULATIONS (n <= 14)")
    print("=" * 105)
    suite_small = []
    # Cube (n=8), Q10, Q12, Q14
    for item in build_planar_quad_suite():
        name, n, edges = item[0], item[1], item[2]
        if n <= 14:
            suite_small.append((name, n, edges))
    suite_small.append(build_sphere_grid_quad(2, 3))  # n=14
    for name, n, edges in suite_small:
        exact_all_2part_compare(name, n, edges)

    print("\n" + "=" * 105)
    print("PART B: 6-SPLIT DUAL-4-COLORING + CYCLE-DOUBLING & 10-FIXED-PARTITION BORODIN-5 ON HARD QUADS")
    print("=" * 105)
    print(f"{'Quad':<22} {'n':>4} {'m':>4} | {'Dual4C_X3':>10} {'Dual4C_6':>10} | {'Bor5_10fix':>10} | {'Notes'}")
    print("-" * 105)

    hard = []
    for item in build_planar_quad_suite():
        name, n, edges = item[0], item[1], item[2]
        hard.append((name, n, edges))
    # Add qc2_22_57544, GluedKM54_flip, GKM_54_72_0, SphereGrids, Subdiv_PentAntiprism(2)
    qc2_item = get_qc2_22_57544()
    hard.append(("qc2_22_57544", qc2_item[1], qc2_item[2]))
    hard.append(make_glued_km54_flipped())
    r1 = adv.planar_rotation(nx.convert_node_labels_to_integers(km(5, 4)))
    r2 = adv.planar_rotation(nx.convert_node_labels_to_integers(km(7, 2)))
    gn, ge = rot_to_quad(glue_two_quads(r1, r2, flip=False))
    hard.append(("GKM_54_72_0", gn, ge))
    hard.append(build_sphere_grid_quad(3, 4))  # n=26
    hard.append(build_sphere_grid_quad(4, 4))  # n=34
    hard.append(build_sphere_grid_quad(5, 5))  # n=52
    # Radial of Radial of Cube (n=26) and Radial of Herschel (n=20)
    # Subdiv_PentAntiprism(k=1) (n=84)
    sn, se, sw, sc5 = build_subdiv_pent_antiprism(1, quad_complete=True)
    hard.append(("SubdivPentA_k1", sn, se))

    rng = random.Random(42)
    for name, n, edges in hard:
        adj = [[] for _ in range(n)]
        for ei, (u, v) in enumerate(edges):
            adj[u].append((v, ei)); adj[v].append((u, ei))
        b3, _ = exact_lp_dual4color_6splits(n, edges, adj, use_both_sides=False)
        b6, _ = exact_lp_dual4color_6splits(n, edges, adj, use_both_sides=True)
        if name == "SubdivPentA_k1":
            c5 = sc5
        else:
            c5 = find_acyclic_5coloring(n, edges, adj, rng)
        b10 = -1.0
        if c5 is not None:
            b10, _, _ = exact_lp_10part_doubled(n, edges, c5)
        flag = "PASS >= 1/3" if b6 >= 1/3 - 1e-6 else "FAIL < 1/3!!"
        print(f"{name:<22} {n:>4} {len(edges):>4} | {b3:>10.5f} {b6:>10.5f} | {b10:>10.5f} | {flag}", flush=True)


if __name__ == "__main__":
    main()
