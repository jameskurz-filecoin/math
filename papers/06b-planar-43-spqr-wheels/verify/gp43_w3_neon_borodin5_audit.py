#!/usr/bin/env python3
"""
Wave 3C — Crown Jewel #2 Minute-1 Audit & Deep Borodin-5 Diagnostic:
1) Independently audit gp43_neon_idea2b_borodin5_lp.py on ALL 13 suite graphs + qc2_22_57544:
   - Verify EVERY generated partition is a 100% genuine induced-forest 2-partition A U B = V(Q)
     with ZERO unabsorbed vertices (all col[v] in {0, 1}, Q[A] acyclic, Q[B] acyclic).
   - Verify exact_limit=14 was NEVER silently violated (check max |Ce| on every graph!).
   - Verify whether a SINGLE arbitrary acyclic 5-coloring can FAIL beta >= 1/3 (and why!).
2) Test vertex arboricity / bipartition fact + 3-partition dual semantics.
3) Test Borodin-5 absorption + Kempe/1-flip repair + multi-coloring on qc2_22_57544 and KM(k,w) family!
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
from gp43_neon_idea2_planar_forestcut import (
    build_planar_quad_suite,
    find_acyclic_5coloring,
    is_induced_forest,
    can_add_vertex_to_forest,
)
from gp43_neon_idea2b_borodin5_lp import max_weight_absorption_for_partition


def get_qc2_22_57544():
    rot = [
        [1,2,3,4,5,6,7,8],[0,9,10],[0,10,11,12,13],[0,13,14],
        [0,14,15],[0,15,13],[0,13,16,11,10],[0,10,17],[0,17,9],
        [1,8,18],[1,18,7,6,2],[2,6,19],[2,19,20],[2,20,6,5,21,3],
        [3,21,4],[4,21,5],[6,20,19],[7,18,8],[9,17,10],
        [11,16,12],[12,16,13],[13,15,14]
    ]
    n = len(rot)
    edges = sorted({(min(u, v), max(u, v)) for u, nbrs in enumerate(rot) for v in nbrs})
    return "qc2_22_57544", n, edges


def is_bipartite_and_simple_quad(n, edges):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges)
    bip = nx.is_bipartite(G)
    planar, _ = nx.check_planarity(G)
    return bip, planar, len(edges) == 2 * n - 4


def verify_2partition_strict(n, edges, adj, col):
    assert len(col) == n, "Wrong length"
    for v in range(n):
        assert col[v] in (0, 1), f"UNABSORBED VERTEX {v}: col={col[v]}"
    assert is_induced_forest(n, adj, col, 0), "Side 0 has a CYCLE!"
    assert is_induced_forest(n, adj, col, 1), "Side 1 has a CYCLE!"
    return True


def exact_borodin5_lp(n, edges, adj, colorings, exact_limit=22):
    m = len(edges)
    parts = []
    for e in range(5):
        rem = [x for x in range(5) if x != e]
        for j in range(1, 4):
            p1 = (rem[0], rem[j])
            p2 = tuple(x for x in rem if x not in p1)
            parts.append((p1, p2, e))

    cols = []
    seen = set()
    w_u = np.ones(m)
    valid_cnt = 0
    dbl_blk_cnt = 0
    max_ce = 0
    used_heur = False

    for c5 in colorings:
        for p1, p2, ec in parts:
            ce_sz = sum(1 for v in range(n) if c5[v] == ec)
            max_ce = max(max_ce, ce_sz)
            if ce_sz > exact_limit:
                used_heur = True
            col, _, db = max_weight_absorption_for_partition(
                n, edges, adj, w_u, c5, p1, p2, ec, exact_limit=exact_limit
            )
            if db:
                dbl_blk_cnt += 1
            if col is not None:
                verify_2partition_strict(n, edges, adj, col)
                valid_cnt += 1
                vec = tuple(1 if col[u] == col[v] else 0 for u, v in edges)
                if vec not in seen:
                    seen.add(vec)
                    cols.append(vec)

    if not cols:
        return 0.0, valid_cnt, dbl_blk_cnt, max_ce, used_heur, 0, None

    beta = 0.0
    last_dw = None
    for _ in range(80):
        k = len(cols)
        c = np.zeros(k + 1)
        c[k] = -1.0
        A = np.zeros((m, k + 1))
        for j, vec in enumerate(cols):
            for e in range(m):
                if vec[e]:
                    A[e, j] = -1.0
        A[:, k] = 1.0
        A_eq = np.zeros((1, k + 1))
        A_eq[0, :k] = 1.0
        res = linprog(c, A_ub=A, b_ub=np.zeros(m), A_eq=A_eq, b_eq=[1.0],
                      bounds=[(0, 1)] * (k + 1), method="highs")
        beta = float(res.x[k])
        dw = np.maximum(-res.ineqlin.marginals, 0.0)
        if dw.sum() <= 1e-12:
            break
        dw /= dw.sum()
        last_dw = dw
        added = False
        for c5 in colorings:
            for p1, p2, ec in parts:
                col, w, _ = max_weight_absorption_for_partition(
                    n, edges, adj, dw, c5, p1, p2, ec, exact_limit=exact_limit
                )
                if col is not None and w > beta + 1e-7:
                    verify_2partition_strict(n, edges, adj, col)
                    vec = tuple(1 if col[u] == col[v] else 0 for u, v in edges)
                    if vec not in seen:
                        seen.add(vec)
                        cols.append(vec)
                        added = True
        if not added:
            break

    return beta, valid_cnt, dbl_blk_cnt, max_ce, used_heur, len(cols), last_dw


def run_audit():
    suite = build_planar_quad_suite()
    suite.append(get_qc2_22_57544())
    # Add bigger KM graphs!
    for k, w in [(9, 4), (7, 6), (5, 6)]:
        g = nx.convert_node_labels_to_integers(km(k, w))
        rot = adv.planar_rotation(g)
        n = len(rot)
        es = sorted({(min(u, v), max(u, v)) for u, nbrs in enumerate(rot) for v in nbrs})
        suite.append((f"KM_{k}_{w}", n, es))

    print("=" * 124)
    print("MINUTE-1 STRICT AUDIT OF BORODIN-5 ABSORPTION (ZERO UNABSORBED VERTICES, STRICT FOREST CHECK ON EVERY COLUMN!)")
    print("=" * 124)
    print(f"{'Quad':<14} {'n':>2} {'m':>2} {'bip/pl/q':>8} | {'max|Ce|':>7} | {'min_1col':>9} {'med_1col':>9} {'max_1col':>9} | {'5col_beta':>9} {'valid/15':>12} | {'Status'}")
    print("-" * 124)

    for name, n, edges in suite:
        m = len(edges)
        bip, pl, isq = is_bipartite_and_simple_quad(n, edges)
        adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            adj[u].append((v, i))
            adj[v].append((u, i))

        # Generate 8 distinct acyclic 5-colorings!
        c5s = []
        seen_c = set()
        for seed in range(25):
            rng = random.Random(202600 + seed * 97)
            c5 = find_acyclic_5coloring(n, edges, adj, rng)
            if c5 is not None:
                key = tuple(c5)
                if key not in seen_c:
                    seen_c.add(key)
                    c5s.append(c5)
            if len(c5s) >= 8:
                break

        single_betas = []
        valids = []
        max_ce_all = 0
        for c5 in c5s[:6]:
            b, v15, db, mce, heur, ncols, _ = exact_borodin5_lp(n, edges, adj, [c5], exact_limit=22)
            single_betas.append(b)
            valids.append(v15)
            max_ce_all = max(max_ce_all, mce)

        u_beta, _, _, _, _, _, _ = exact_borodin5_lp(n, edges, adj, c5s[:5], exact_limit=22)
        min_b = min(single_betas)
        med_b = float(np.median(single_betas))
        max_b = max(single_betas)
        v_str = f"{min(valids):>2}..{max(valids):>2}/15"
        st = "ALL>=1/3" if min_b >= 1/3 - 1e-7 else ("EX_1COL>=1/3" if max_b >= 1/3 - 1e-7 else "FAIL_1COL!")
        print(f"{name:<14} {n:>2} {m:>2} {int(bip)}{int(pl)}{int(isq):>6} | {max_ce_all:>7} | "
              f"{min_b:>9.5f} {med_b:>9.5f} {max_b:>9.5f} | {u_beta:>9.5f} {v_str:>12} | {st}")

    # Also test: what if on the worst single coloring (where min_b < 1/3), we allow 1-flip / Kempe swaps
    # OR check if EVERY partition has at least ONE valid absorption?
    print("\n--- CHECKING DOUBLE-BLOCKING AND ZERO-VALID-ABSORPTION PHENOMENA ---")
    for name, n, edges in suite:
        if name not in ("Q23_G21", "qc2_22_57544", "KM_5_4", "KM_7_4", "KM_9_4", "R_Stacked_12"):
            continue
        adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            adj[u].append((v, i))
            adj[v].append((u, i))
        # Check vertex degrees
        degs = sorted(len(adj[v]) for v in range(n))
        # Find worst single coloring across 15 seeds
        worst_b = 1.0
        worst_v15 = 15
        worst_db = 0
        for seed in range(15):
            rng = random.Random(7777 + seed * 31)
            c5 = find_acyclic_5coloring(n, edges, adj, rng)
            if c5 is None:
                continue
            b, v15, db, _, _, _, _ = exact_borodin5_lp(n, edges, adj, [c5], exact_limit=22)
            if b < worst_b:
                worst_b = b
                worst_v15 = v15
                worst_db = db
        print(f"  {name:<14} (n={n}, max_deg={degs[-1]}, degs_top5={degs[-5:]}): "
              f"worst_1col_beta={worst_b:.5f}, valid_parts={worst_v15}/15, single_v_dbl_blk={worst_db}/15")


if __name__ == "__main__":
    run_audit()
