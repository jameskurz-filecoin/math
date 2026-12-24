#!/usr/bin/env python3
"""
Neon Lateral-Thinking Theorist #2 — Idea 2 Deep-Dive:
EXACT Adversarial LP Audit of Borodin Acyclic 5-Coloring Absorption!

Question:
  Given ANY planar quadrangulation Q and an acyclic 5-coloring C_0..C_4 (guaranteed by Borodin 1979!),
  consider the family F_Bor5(Q) of ALL forest cuts obtainable by:
    1) picking one of the 15 partitions {a,b} U {c,d} U {e} of {0..4},
    2) assigning Ca U Cb -> 0, Cc U Cd -> 1,
    3) absorbing EVERY vertex of the independent set Ce into 0 or 1 so both sides stay forests!

  WAIT A SECOND:
  - First: for a given partition ({a,b}, {c,d}, e), does a valid absorption of Ce ALWAYS exist?!
    Let's check ALL 15 partitions on ALL 13 quadrangulations (including KM_5_4, KM_7_4, Q23_G21, Cube, R_Icosahedron)!
  - Second: what is the EXACT minimax coverage beta_Bor5 = min_{w>=0} max_{F in F_Bor5} w(F)/w(E)?!
    If beta_Bor5 >= 1/3 EVEN ON NON-ACYCLICALLY-4-COLORABLE QUADRANGULATIONS (KM_5_4, KM_7_4!),
    we have uncovered a genuinely brand-new candidate proof pathway for ALL planar half-integral 4/3 TSP!!
"""

import os
import sys
import random
import numpy as np
import networkx as nx
from scipy.optimize import linprog

sys.path.insert(0, os.path.join(os.path.dirname(__file__)))
from gp43_neon_idea2_planar_forestcut import (
    build_planar_quad_suite,
    find_acyclic_5coloring,
    can_add_vertex_to_forest,
    is_induced_forest,
    mono_weight,
)


def max_weight_absorption_for_partition(n, edges, adj, weights, acyc5, p1, p2, e_col, exact_limit=14):
    """
    Find maximum-weight valid absorption of Ce into V0=p1, V1=p2.
    For |Ce| <= exact_limit, run EXACT backtracking to find the TRUE global optimum (and check existence!).
    For larger |Ce|, run multi-order greedy + randomized local search.
    """
    color = [-1] * n
    ce = []
    for v in range(n):
        if acyc5[v] in p1:
            color[v] = 0
        elif acyc5[v] in p2:
            color[v] = 1
        else:
            ce.append(v)

    # Precompute base mono weight (edges inside p1 or inside p2)
    base_w = 0.0
    for (u, v), w in zip(edges, weights):
        if color[u] != -1 and color[u] == color[v]:
            base_w += w

    # Note: vertices in Ce are an INDEPENDENT SET!
    # Wait: CAN adding two vertices u, v of Ce to V0 create a cycle together even if each alone doesn't?!
    # YES! If u and v both connect to the same two components K1, K2 of Q[p1], then u+v creates a cycle K1-u-K2-v-K1!
    # So we MUST check component-graph acyclicity dynamically!

    # Precompute components of Q[p1] and Q[p2]
    def comp_ids(cval):
        cid = [-1] * n
        cur = 0
        for s in range(n):
            if color[s] == cval and cid[s] == -1:
                cid[s] = cur
                q = [s]
                head = 0
                while head < len(q):
                    x = q[head]
                    head += 1
                    for y, _ in adj[x]:
                        if color[y] == cval and cid[y] == -1:
                            cid[y] = cur
                            q.append(y)
                cur += 1
        return cid, cur

    cid0, nc0 = comp_ids(0)
    cid1, nc1 = comp_ids(1)

    # For each v in Ce, check if v ALONE is blocked in side 0 or side 1, and list component-neighbors
    v_nbrs0 = {}
    v_nbrs1 = {}
    v_w0 = {}
    v_w1 = {}
    blocked0 = {}
    blocked1 = {}
    for v in ce:
        n0 = [cid0[u] for u, _ in adj[v] if color[u] == 0]
        n1 = [cid1[u] for u, _ in adj[v] if color[u] == 1]
        blocked0[v] = len(n0) != len(set(n0))  # 2 edges to same component -> instant cycle!
        blocked1[v] = len(n1) != len(set(n1))
        v_nbrs0[v] = list(set(n0))
        v_nbrs1[v] = list(set(n1))
        v_w0[v] = sum(weights[e] for u, e in adj[v] if color[u] == 0)
        v_w1[v] = sum(weights[e] for u, e in adj[v] if color[u] == 1)
        if blocked0[v] and blocked1[v]:
            return None, -1.0, True  # Single-vertex double-blocked!

    # Sort Ce: forced vertices first, then largest |v_w0 - v_w1|
    ce.sort(key=lambda v: (not (blocked0[v] or blocked1[v]), -abs(v_w0[v] - v_w1[v])))

    # Helper to test if a set of Ce-vertices on side s creates a cycle in the bipartite (Ce_s, Comp_s) multigraph!
    # Wait: every v in Ce_s adds a star to its distinct neighbor components in Comp_s.
    # Adding v merges all components in v_nbrs[v]; cycle iff two components in v_nbrs[v] are ALREADY in the same UF group!
    if len(ce) <= exact_limit:
        best_gain = -1.0
        best_assign = None
        # Suffix max gain for branch-and-bound
        suffix = [0.0] * (len(ce) + 1)
        for i in range(len(ce) - 1, -1, -1):
            v = ce[i]
            mx = 0.0
            if not blocked0[v]:
                mx = max(mx, v_w0[v])
            if not blocked1[v]:
                mx = max(mx, v_w1[v])
            suffix[i] = suffix[i + 1] + mx

        p0 = list(range(nc0))
        p1_uf = list(range(nc1))
        cur_assign = [0] * len(ce)

        def find_p(par, x):
            while par[x] != x:
                x = par[x]
            return x

        def try_merge(par, comp_list):
            if len(comp_list) <= 1:
                return []
            roots = []
            for c in comp_list:
                r = find_p(par, c)
                if r in roots:
                    return None  # Cycle!
                roots.append(r)
            changes = []
            r0 = roots[0]
            for r in roots[1:]:
                changes.append((r, par[r]))
                par[r] = r0
            return changes

        def undo(par, changes):
            for r, old in reversed(changes):
                par[r] = old

        def dfs(idx, cur_gain):
            nonlocal best_gain, best_assign
            if cur_gain + suffix[idx] <= best_gain + 1e-12:
                return
            if idx == len(ce):
                best_gain = cur_gain
                best_assign = list(cur_assign)
                return
            v = ce[idx]
            # Order branches by weight
            branches = []
            if not blocked0[v]:
                branches.append((v_w0[v], 0))
            if not blocked1[v]:
                branches.append((v_w1[v], 1))
            branches.sort(reverse=True)
            for wv, side in branches:
                par = p0 if side == 0 else p1_uf
                nbrs = v_nbrs0[v] if side == 0 else v_nbrs1[v]
                ch = try_merge(par, nbrs)
                if ch is not None:
                    cur_assign[idx] = side
                    dfs(idx + 1, cur_gain + wv)
                    undo(par, ch)

        dfs(0, 0.0)
        if best_assign is None:
            return None, -1.0, False
        full_col = list(color)
        for v, s in zip(ce, best_assign):
            full_col[v] = s
        return full_col, base_w + best_gain, False
    else:
        # Fast randomized multi-start greedy
        rng = random.Random(42)
        best_w = -1.0
        best_col = None
        for trial in range(25):
            order = list(ce)
            if trial > 0:
                rng.shuffle(order)
                order.sort(key=lambda v: not (blocked0[v] or blocked1[v]))
            p0 = list(range(nc0))
            p1_uf = list(range(nc1))

            def find_p(par, x):
                while par[x] != x:
                    x = par[x]
                return x

            def try_merge(par, comp_list):
                if len(comp_list) <= 1:
                    return True
                roots = []
                for c in comp_list:
                    r = find_p(par, c)
                    if r in roots:
                        return False
                    roots.append(r)
                r0 = roots[0]
                for r in roots[1:]:
                    par[r] = r0
                return True

            ok = True
            full_col = list(color)
            gain = 0.0
            for v in order:
                branches = []
                if not blocked0[v]:
                    branches.append((v_w0[v] + (0 if trial == 0 else rng.uniform(0, 1e-4)), 0))
                if not blocked1[v]:
                    branches.append((v_w1[v] + (0 if trial == 0 else rng.uniform(0, 1e-4)), 1))
                branches.sort(reverse=True)
                placed = False
                for _, side in branches:
                    par = p0 if side == 0 else p1_uf
                    nbrs = v_nbrs0[v] if side == 0 else v_nbrs1[v]
                    if try_merge(par, nbrs):
                        full_col[v] = side
                        gain += v_w0[v] if side == 0 else v_w1[v]
                        placed = True
                        break
                if not placed:
                    ok = False
                    break
            if ok and base_w + gain > best_w:
                best_w = base_w + gain
                best_col = full_col
        return best_col, best_w, False


def run_borodin5_exact_lp_audit():
    suite = build_planar_quad_suite()
    py_rng = random.Random(20261229)

    print("=" * 105)
    print("IDEA 2 DEEP-DIVE: EXACT COLUMN-GENERATION MINIMAX LP OVER BORODIN ACYCLIC 5-COLORING ABSORPTION CUTS")
    print("  Testing whether a SINGLE acyclic 5-coloring ALWAYS yields beta_Bor5 >= 1/3 (= 0.33333)!")
    print("  (Including NON-acyclic-4-colorable Kostochka-Mel'nikov graphs KM_5_2, KM_5_4, KM_7_4!)")
    print("=" * 105)
    print(f"{'Quad':<14} {'n':>2} {'m':>2} | {'valid_15':>8} {'dbl_blk':>7} | {'beta_Bor5':>10} {'TSP_ratio':>10} | {'#cols':>6} {'Status'}")
    print("-" * 105)

    for name, n, edges in suite:
        m = len(edges)
        adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            adj[u].append((v, i))
            adj[v].append((u, i))

        acyc5 = find_acyclic_5coloring(n, edges, adj, py_rng)
        assert acyc5 is not None

        # All 15 partitions
        parts = []
        for e in range(5):
            rem = [x for x in range(5) if x != e]
            for j in range(1, 4):
                p1 = (rem[0], rem[j])
                p2 = tuple(x for x in rem if x not in p1)
                parts.append((p1, p2, e))

        # Check existence on all 15 partitions with uniform weights
        cols = []
        seen = set()
        valid_15 = 0
        dbl_blk = 0
        w_unif = np.ones(m)
        for p1, p2, e_col in parts:
            col, w, db = max_weight_absorption_for_partition(n, edges, adj, w_unif, acyc5, p1, p2, e_col)
            if db:
                dbl_blk += 1
            if col is not None:
                valid_15 += 1
                assert is_induced_forest(n, adj, col, 0) and is_induced_forest(n, adj, col, 1)
                vec = tuple(1 if col[u] == col[v] else 0 for u, v in edges)
                if vec not in seen:
                    seen.add(vec)
                    cols.append(vec)

        # Column generation LP!
        beta_val = 0.0
        for it in range(60):
            k = len(cols)
            c = np.zeros(k + 1)
            c[k] = -1.0
            A_ub = np.zeros((m, k + 1))
            for j, vec in enumerate(cols):
                for e in range(m):
                    if vec[e]:
                        A_ub[e, j] = -1.0
            A_ub[:, k] = 1.0
            b_ub = np.zeros(m)
            A_eq = np.zeros((1, k + 1))
            A_eq[0, :k] = 1.0
            b_eq = np.array([1.0])
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
                          bounds=[(0, 1)] * (k + 1), method="highs")
            beta_val = float(res.x[k])
            dual_w = np.maximum(-res.ineqlin.marginals, 0.0)
            if dual_w.sum() <= 1e-12:
                break
            dual_w /= dual_w.sum()

            # Price over all 15 partitions
            best_vec = None
            best_w = beta_val + 1e-6
            added_any = False
            for p1, p2, e_col in parts:
                col, w, _ = max_weight_absorption_for_partition(n, edges, adj, dual_w, acyc5, p1, p2, e_col)
                if col is not None and w > beta_val + 1e-6:
                    vec = tuple(1 if col[u] == col[v] else 0 for u, v in edges)
                    if vec not in seen:
                        seen.add(vec)
                        cols.append(vec)
                        added_any = True
            if not added_any:
                break

        tsp_ratio = 2.0 * (1.0 - beta_val)
        status = "BEATS 4/3!!" if beta_val >= 1/3 - 1e-9 else "BELOW 1/3"
        print(f"{name:<14} {n:>2} {m:>2} | {valid_15:>5}/15 {dbl_blk:>7} | {beta_val:>10.5f} {tsp_ratio:>10.5f} | {len(cols):>6} {status}")


if __name__ == "__main__":
    run_borodin5_exact_lp_audit()
