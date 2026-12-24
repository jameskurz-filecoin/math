#!/usr/bin/env python3
"""
Neon Lateral-Thinking Theorist #2 — Idea 2 Experiments:
Direct Non-Obvious Algorithms for Planar Weighted Max-Forest-Cut >= (1/3) w(E(Q))
(Equivalent to ALL Planar Half-Integral 4/3 Metric TSP!).

Tests:
  2A) Nash-Williams 2-Forest Decomposition + Max-Weight Tree Forest-Cut Extraction
  2B) 1-Flip Local Search on Induced-Forest 2-Partitions V(Q) = V0 U V1
      (Checking WORST-CASE local optimum ratio across random & LP-adversarial weights!)
  2C) 2-Color Kruskal (Greedy Weighted Induced-Forest 2-Partition Builder)
  2D) Borodin Acyclic 5-Coloring + Weighted Absorption of 5th Color
"""

import os
import sys
import random
import math
import numpy as np
import networkx as nx
from scipy.optimize import linprog

sys.path.insert(0, os.path.join(os.path.dirname(__file__)))
import gp43_track2_adversaries as adv
from opus_r13_gadgets import km


def build_planar_quad_suite():
    suite = []
    suite.append(("Cube", adv.planar_rotation(nx.cubical_graph())))
    q23 = "23 bcdefghi,ajk,akl,alj,ajm,amn,ano,aom,amj,bipqreds,bsc,csd,ertpihuf,fug,guh,jmv,jvw,jwm,jlk,mwv,mon,ptq,qtr"
    suite.append(("Q23_G21", adv.rot_from_ascii(q23)))
    H = adv.herschel_graph()
    rh = adv.radial_rot_from_rot(adv.planar_rotation(H))
    suite.append(("R_Herschel", rh))
    suite.append(("RR_Herschel", adv.radial_rot_from_rot(rh)))
    for name, g in [
        ("Octahedron", nx.octahedral_graph()),
        ("Icosahedron", nx.icosahedral_graph()),
        ("Dodecahedron", nx.dodecahedral_graph()),
        ("Prism7", nx.circular_ladder_graph(7)),
    ]:
        suite.append(("R_" + name, adv.radial_rot_from_rot(adv.planar_rotation(g))))
    for k, w in [(5, 2), (5, 4), (7, 4)]:
        g = nx.convert_node_labels_to_integers(km(k, w))
        suite.append((f"KM_{k}_{w}", adv.planar_rotation(g)))
    # Stacked triangulations
    for nv in (8, 12):
        g = nx.complete_graph(4)
        while len(g) < nv:
            f = adv.faces_from_rot(adv.planar_rotation(g))[0]
            v = len(g)
            g.add_edges_from((v, u) for u in f)
        suite.append((f"R_Stacked_{nv}", adv.radial_rot_from_rot(adv.planar_rotation(g))))
    # Extract clean (name, n, edges, adj)
    out = []
    for name, rot in suite:
        n = len(rot)
        es = sorted({(u, v) if u < v else (v, u) for u, nbrs in enumerate(rot) for v in nbrs})
        out.append((name, n, es))
    return out


class UnionFind:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return False
        self.p[ra] = rb
        return True


def is_induced_forest(n, adj, color, cval):
    """Check if Q[{v : color[v] == cval}] is acyclic."""
    uf = UnionFind(n)
    for u in range(n):
        if color[u] != cval:
            continue
        for v, _ in adj[u]:
            if v > u and color[v] == cval:
                if not uf.union(u, v):
                    return False
    return True


def can_add_vertex_to_forest(n, adj, color, v, target_c):
    """Check if flipping v to target_c keeps Q[target_c] acyclic (i.e., v has no 2 neighbors in same component)."""
    # Find components of Q[target_c \ {v}]
    nbrs = [u for u, _ in adj[v] if color[u] == target_c]
    if len(nbrs) <= 1:
        return True
    # BFS from each neighbor in Q[target_c \ {v}]
    seen_comp = {}
    for idx, start in enumerate(nbrs):
        if start in seen_comp:
            return False  # Two neighbors in same component -> creates cycle!
        q = [start]
        seen_comp[start] = idx
        head = 0
        while head < len(q):
            x = q[head]
            head += 1
            for y, _ in adj[x]:
                if y != v and color[y] == target_c:
                    if y not in seen_comp:
                        seen_comp[y] = idx
                        q.append(y)
    return True


def mono_weight(edges, weights, color):
    return sum(w for (u, v), w in zip(edges, weights) if color[u] == color[v])


def bipartite_coloring(n, adj):
    col = [-1] * n
    for s in range(n):
        if col[s] == -1:
            col[s] = 0
            q = [s]
            head = 0
            while head < len(q):
                x = q[head]
                head += 1
                for y, _ in adj[x]:
                    if col[y] == -1:
                        col[y] = 1 - col[x]
                        q.append(y)
    return col


def algo_1flip_local_search(n, edges, adj, weights, start_color=None, rng=None):
    """
    Start from a valid 2-forest partition (e.g., bipartition A/B which has 0 mono edges!)
    and greedily flip single vertices that preserve induced-forest validity and strictly increase mono weight.
    """
    if start_color is None:
        color = bipartite_coloring(n, adj)
    else:
        color = list(start_color)
    assert is_induced_forest(n, adj, color, 0) and is_induced_forest(n, adj, color, 1)

    improved = True
    while improved:
        improved = False
        order = list(range(n))
        if rng is not None:
            rng.shuffle(order)
        best_v = -1
        best_gain = 1e-12
        for v in order:
            c0 = color[v]
            c1 = 1 - c0
            w_same = sum(weights[e] for u, e in adj[v] if color[u] == c0)
            w_diff = sum(weights[e] for u, e in adj[v] if color[u] == c1)
            gain = w_diff - w_same
            if gain > best_gain and can_add_vertex_to_forest(n, adj, color, v, c1):
                best_gain = gain
                best_v = v
        if best_v != -1:
            color[best_v] = 1 - color[best_v]
            improved = True
    return color, mono_weight(edges, weights, color)


def algo_1flip_worst_order(n, edges, adj, weights, rng):
    """
    Test ADVERSARIAL 1-flip local search: start from bipartition (or random valid),
    make ANY valid improving 1-flip (even smallest-gain!) to probe WORST-CASE local optimum!
    """
    color = bipartite_coloring(n, adj)
    while True:
        cands = []
        for v in range(n):
            c0 = color[v]
            c1 = 1 - c0
            w_same = sum(weights[e] for u, e in adj[v] if color[u] == c0)
            w_diff = sum(weights[e] for u, e in adj[v] if color[u] == c1)
            gain = w_diff - w_same
            if gain > 1e-12 and can_add_vertex_to_forest(n, adj, color, v, c1):
                cands.append((gain, v))
        if not cands:
            break
        # Pick smallest positive gain (adversarial!)
        cands.sort()
        _, v = cands[0]
        color[v] = 1 - color[v]
    return color, mono_weight(edges, weights, color)


def algo_2color_kruskal(n, edges, adj, weights):
    """
    2-Color Kruskal (Greedy Weighted Induced-Forest 2-Partition):
    Start with all vertices unassigned; or better: process edges in decreasing weight order,
    assigning endpoints to the SAME color (0 or 1) whenever doing so keeps both induced subgraphs acyclic!
    Finally assign remaining unassigned vertices greedily to preserve acyclicity.
    """
    # Order edges descending by weight
    m = len(edges)
    order = sorted(range(m), key=lambda i: -weights[i])
    # Wait: even cleaner: maintain partial coloring color[v] in {-1, 0, 1}.
    # Check if setting unassigned endpoints to c keeps induced forest valid!
    color = [-1] * n

    def valid_assign(updates):
        old = {v: color[v] for v in updates}
        for v, c in updates.items():
            color[v] = c
        ok = is_induced_forest(n, adj, color, 0) and is_induced_forest(n, adj, color, 1)
        if not ok:
            for v, c in old.items():
                color[v] = c
        return ok

    for e in order:
        u, v = edges[e]
        cu, cv = color[u], color[v]
        if cu != -1 and cv != -1:
            continue
        elif cu == -1 and cv == -1:
            # Try putting both in 0, or both in 1 (prefer side with larger incident mono weight)
            for c_try in (0, 1):
                if valid_assign({u: c_try, v: c_try}):
                    break
        elif cu != -1 and cv == -1:
            valid_assign({v: cu})
        elif cv != -1 and cu == -1:
            valid_assign({u: cv})

    # Assign remaining unassigned vertices (using bipartition fallback if stuck!)
    unassigned = [v for v in range(n) if color[v] == -1]
    if unassigned:
        # Try greedy assignment
        for v in unassigned:
            w0 = sum(weights[e] for u, e in adj[v] if color[u] == 0)
            w1 = sum(weights[e] for u, e in adj[v] if color[u] == 1)
            pref = (0, 1) if w0 >= w1 else (1, 0)
            placed = False
            for c_try in pref:
                if valid_assign({v: c_try}):
                    placed = True
                    break
            if not placed:
                # Could get stuck! Fallback to 1-flip from bipartition
                return algo_1flip_local_search(n, edges, adj, weights)
    # Polish with 1-flip local search
    return algo_1flip_local_search(n, edges, adj, weights, start_color=color)


def algo_nash_williams_tree_cut(n, edges, adj, weights, rng):
    """
    Idea 2A: Compute the MAXIMUM-WEIGHT SPANNING TREE T* of (Q, w)
    (which ALWAYS has w(T*) >= (n-1)/(2n-4) w(E) > (1/2) w(E)!).
    Now build a 2-forest partition trying to keep T* edges monochromatic:
    Root T* and assign colors top-down (greedy same-color as parent whenever acyclic,
    else flip color to start a new tree component in the other forest!), then 1-flip polish.
    """
    G = nx.Graph()
    for i, (u, v) in enumerate(edges):
        G.add_edge(u, v, weight=weights[i], idx=i)
    T = nx.maximum_spanning_tree(G, weight="weight")
    t_weight = sum(d["weight"] for _, _, d in T.edges(data=True))

    best_col = None
    best_w = -1.0
    # Try multiple roots in T*
    roots = list(range(n))
    if len(roots) > 12:
        roots = rng.sample(roots, 12)
    for root in roots:
        # BFS order in T*
        color = [-1] * n
        color[root] = 0
        q = [root]
        head = 0
        stuck = False
        while head < len(q):
            x = q[head]
            head += 1
            # Process children in T* sorted by decreasing edge weight
            children = [(T[x][y]["weight"], y) for y in T.neighbors(x) if color[y] == -1]
            children.sort(reverse=True)
            for _, y in children:
                # Prefer same color as parent x to capture T* edge!
                placed = False
                for c_try in (color[x], 1 - color[x]):
                    color[y] = c_try
                    if is_induced_forest(n, adj, color, c_try):
                        placed = True
                        break
                    color[y] = -1
                if not placed:
                    stuck = True
                    break
                q.append(y)
            if stuck:
                break
        if not stuck:
            w_raw = mono_weight(edges, weights, color)
            if w_raw > best_w:
                best_w = w_raw
                best_col = list(color)
    if best_col is None:
        best_col, best_w = algo_1flip_local_search(n, edges, adj, weights)
    pol_col, pol_w = algo_1flip_local_search(n, edges, adj, weights, start_color=best_col)
    return t_weight, best_w, pol_w, pol_col


def find_acyclic_5coloring(n, edges, adj, rng):
    """Find a proper acyclic 5-coloring of planar bipartite graph Q via randomized DSATUR/backtracking."""
    # Since Q is planar, it has a 5-degeneracy ordering (actually 3-degenerate since planar bipartite!).
    # Wait: EVERY planar bipartite graph has a vertex of degree <= 3!
    # Check greedy/backtracking for acyclic 5-coloring (always exists by Borodin 1979!).
    deg = [len(adj[v]) for v in range(n)]
    alive = [True] * n
    order = []
    for _ in range(n):
        v = min((i for i in range(n) if alive[i]), key=lambda i: deg[i])
        alive[v] = False
        order.append(v)
        for u, _ in adj[v]:
            if alive[u]:
                deg[u] -= 1
    order.reverse()

    def is_pair_acyclic(col, c1, c2):
        uf = UnionFind(n)
        for u in range(n):
            if col[u] != c1 and col[u] != c2:
                continue
            for v, _ in adj[u]:
                if v > u and (col[v] == c1 or col[v] == c2):
                    if not uf.union(u, v):
                        return False
        return True

    for attempt in range(50):
        col = [-1] * n
        ok = True
        for v in order:
            used = {col[u] for u, _ in adj[v] if col[u] != -1}
            cands = [c for c in range(5) if c not in used]
            rng.shuffle(cands)
            placed = False
            for c in cands:
                col[v] = c
                # Check acyclicity with every other color seen among neighbors of v
                good = True
                for oc in used:
                    if not is_pair_acyclic(col, c, oc):
                        good = False
                        break
                if good:
                    placed = True
                    break
                col[v] = -1
            if not placed:
                ok = False
                break
        if ok:
            return col
    return None


def algo_borodin5_absorb(n, edges, adj, weights, acyc5):
    """
    Idea 2D: Given an acyclic 5-coloring C0..C4, test all 15 partitions {a,b} U {c,d} U {e}:
    Put Ca U Cb -> 0, Cc U Cd -> 1 (both guaranteed forests!),
    then greedily absorb vertices of the independent set Ce into 0 or 1 maximizing mono weight!
    """
    if acyc5 is None:
        return None, 0.0
    best_w = -1.0
    best_col = None
    # Generate all 15 partitions into two unordered pairs + 1 singleton
    pairs = []
    for e in range(5):
        rem = [x for x in range(5) if x != e]
        # 3 ways to pair rem[0] with rem[1..3]
        for j in range(1, 4):
            p1 = (rem[0], rem[j])
            p2 = tuple(x for x in rem if x not in p1)
            pairs.append((p1, p2, e))

    for (a, b), (c, d), e_col in pairs:
        color = [-1] * n
        ce_verts = []
        for v in range(n):
            if acyc5[v] in (a, b):
                color[v] = 0
            elif acyc5[v] in (c, d):
                color[v] = 1
            else:
                ce_verts.append(v)
        # Sort ce_verts by max potential mono gain
        ce_verts.sort(key=lambda v: -sum(weights[e] for _, e in adj[v]))
        ok = True
        for v in ce_verts:
            w0 = sum(weights[e] for u, e in adj[v] if color[u] == 0)
            w1 = sum(weights[e] for u, e in adj[v] if color[u] == 1)
            pref = (0, 1) if w0 >= w1 else (1, 0)
            placed = False
            for c_try in pref:
                if can_add_vertex_to_forest(n, adj, color, v, c_try):
                    color[v] = c_try
                    placed = True
                    break
            if not placed:
                ok = False
                break
        if ok:
            w = mono_weight(edges, weights, color)
            if w > best_w:
                best_w = w
                best_col = color
    return best_col, best_w


def generate_adversarial_weights(n, edges, adj, rng, n_trials=40):
    """
    Generate diverse AND LP-adversarial weight vectors w >= 0:
      - uniform (all 1s)
      - random exponential / Pareto / sparse 0-1 weights
      - LP-adversarial weights found via MWU against 1-flip local search!
    """
    m = len(edges)
    weight_list = [("uniform", np.ones(m))]
    for t in range(15):
        weight_list.append((f"exp_{t}", rng.exponential(1.0, size=m)))
    for t in range(10):
        # Sparse 0-1 / concentrated weights
        w = np.zeros(m)
        k = rng.integers(max(3, m // 4), m)
        idxs = rng.choice(m, size=k, replace=False)
        w[idxs] = rng.uniform(0.5, 2.0, size=k)
        weight_list.append((f"sparse_{t}", w))

    # Active MWU adversary trying to defeat 1-flip + NW-tree-cut + 2-color-kruskal!
    w_adv = np.ones(m) / m
    py_rng = random.Random(int(rng.integers(1, 10**9)))
    for it in range(n_trials):
        # Run best of our fast algorithms on w_adv
        _, w1 = algo_1flip_local_search(n, edges, adj, w_adv, rng=py_rng)
        c1, _ = algo_1flip_local_search(n, edges, adj, w_adv, rng=py_rng)
        # Update weights: decrease weights of edges covered by c1, increase uncovered!
        covered = np.array([1.0 if c1[u] == c1[v] else 0.0 for u, v in edges])
        w_adv = w_adv * np.exp(-0.5 * covered)
        w_adv /= w_adv.sum()
        if it in (10, 20, 30, n_trials - 1):
            weight_list.append((f"mwu_{it}", w_adv.copy()))
    return weight_list


def run_idea2():
    suite = build_planar_quad_suite()
    np_rng = np.random.default_rng(20261223)
    py_rng = random.Random(20261223)

    print("=" * 112)
    print("TEST 2: DIRECT PLANAR MAX-FOREST-CUT ALGORITHMS vs TARGET 1/3 (= 0.33333)")
    print("  Reported: WORST-CASE ratio w(mono)/w(E) across 30+ uniform/random/sparse/MWU-adversarial weight vectors!")
    print("=" * 112)
    print(f"{'Quad':<14} {'n':>2} {'m':>2} | {'1Flip_Best':>10} {'1Flip_Adv':>10} | {'NW_TreeRaw':>10} {'NW_TreePol':>10} | {'2ColKrusk':>10} | {'Borodin5':>10}")
    print("-" * 112)

    for name, n, edges in suite:
        m = len(edges)
        adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            adj[u].append((v, i))
            adj[v].append((u, i))

        acyc5 = find_acyclic_5coloring(n, edges, adj, py_rng)
        weights_suite = generate_adversarial_weights(n, edges, adj, np_rng)

        min_1f_best = 1.0
        min_1f_adv = 1.0
        min_nw_raw = 1.0
        min_nw_pol = 1.0
        min_krusk = 1.0
        min_bor5 = 1.0
        bor5_fails = 0

        for wname, w in weights_suite:
            tot = float(np.sum(w))
            if tot <= 1e-12:
                continue
            _, w_1fb = algo_1flip_local_search(n, edges, adj, w, rng=py_rng)
            _, w_1fa = algo_1flip_worst_order(n, edges, adj, w, py_rng)
            _, w_nwr, w_nwp, _ = algo_nash_williams_tree_cut(n, edges, adj, w, py_rng)
            _, w_kr = algo_2color_kruskal(n, edges, adj, w)
            c_b5, w_b5 = algo_borodin5_absorb(n, edges, adj, w, acyc5)

            min_1f_best = min(min_1f_best, w_1fb / tot)
            min_1f_adv = min(min_1f_adv, w_1fa / tot)
            min_nw_raw = min(min_nw_raw, w_nwr / tot)
            min_nw_pol = min(min_nw_pol, w_nwp / tot)
            min_krusk = min(min_krusk, w_kr / tot)
            if c_b5 is None:
                bor5_fails += 1
            else:
                min_bor5 = min(min_bor5, w_b5 / tot)

        b5_str = f"{min_bor5:>10.4f}" if bor5_fails == 0 else f"fail({bor5_fails})"
        print(f"{name:<14} {n:>2} {m:>2} | {min_1f_best:>10.4f} {min_1f_adv:>10.4f} | "
              f"{min_nw_raw:>10.4f} {min_nw_pol:>10.4f} | {min_krusk:>10.4f} | {b5_str:>10}")


if __name__ == "__main__":
    run_idea2()
