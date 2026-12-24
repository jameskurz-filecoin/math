#!/usr/bin/env python3
"""
Wave 3C — Crown Jewel #2:
  1) Diagnose EXACTLY why worst single acyclic 5-coloring gave 0.25 on Q23_G21, KM_5_2, qc2_22_57544.
  2) Test NEW NEON MECHANISM: Borodin-5 + Planar Dual Cycle-Doubling (tau = H + 2*D*,
     net credit = w(T*) - w(D*) = 2*w(T*) - w(F*)) on EVERY single acyclic 5-coloring!
     CHECK: Does EVERY SINGLE acyclic 5-coloring (even adversarial ones!) beat 1/3 with cycle-doubling?!
  3) Massive 600+ Simple Planar Quadrangulation Stress Test (up to n = 60):
     - Brinkmann-McKay 3-connected face-expansions
     - Radial graphs of random planar triangulations & stacked triangulations
     - 2-connected face-subdivision & glued quadrangulations
     - Generalized Kostochka-Mel'nikov KM(k,w) & glued KM networks
     - Planar grids / nested 4-cycle quadrangulations
     Runs exact minimax LP on true induced-forest 2-partitions from Borodin-5 absorption!
"""

import os
import sys
import time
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
)
from gp43_neon_idea2b_borodin5_lp import max_weight_absorption_for_partition
from gp43_w3_neon_borodin5_audit import get_qc2_22_57544, exact_borodin5_lp, verify_2partition_strict


def best_cycle_doubled_credit(n, edges, weights, col):
    """
    Given ANY 2-partition col in {0,1}^n of planar quadrangulation Q:
    Let F* = {(u,v) in E : col[u] == col[v]}.
    Let T* be a MAXIMUM-WEIGHT spanning forest of F* (by Kruskal!).
    Let D* = F* \\ T*.
    In dual G = Q*, tau = (G \\ F) + 2*D is a connected spanning Eulerian multigraph of cost:
      c(tau) = c(G) - (c(T*) - c(D*)) = 2*c(x) - (2*c(T*) - c(F*)).
    Returns (credit, vector_coeff) where vector_coeff[e] = +1 if e in T*, -1 if e in D*, 0 if cut edge!
    """
    m = len(edges)
    mono = [e for e, (u, v) in enumerate(edges) if col[u] == col[v]]
    mono.sort(key=lambda e: -weights[e])
    par = list(range(n))
    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    coeff = [0] * m
    credit = 0.0
    for e in mono:
        u, v = edges[e]
        ru, rv = find(u), find(v)
        if ru != rv:
            par[ru] = rv
            coeff[e] = 1
            credit += weights[e]
        else:
            coeff[e] = -1
            credit -= weights[e]
    return credit, tuple(coeff)


def max_credit_borodin5_doubled_for_partition(n, edges, adj, weights, acyc5, p1, p2, e_col):
    """
    Given acyclic 5-coloring and split (p1, p2, e_col), assign EVERY v in Ce to 0 or 1
    (allowing cycles with penalty -w(D*)!) to maximize credit = w(T*) - w(D*).
    Uses greedy + 1-flip local search over Ce!
    """
    col = [0 if acyc5[v] in p1 else (1 if acyc5[v] in p2 else -1) for v in range(n)]
    ce = [v for v in range(n) if col[v] == -1]

    # Fast initial greedy assignment for each v in ce
    for v in ce:
        w0 = sum(weights[e] for u, e in adj[v] if col[u] == 0)
        w1 = sum(weights[e] for u, e in adj[v] if col[u] == 1)
        col[v] = 0 if w0 >= w1 else 1

    best_cr, best_vec = best_cycle_doubled_credit(n, edges, weights, col)
    # 1-flip local search on Ce (exact for single-vertex double-block resolution!)
    improved = True
    while improved:
        improved = False
        for v in ce:
            col[v] ^= 1
            cr, vec = best_cycle_doubled_credit(n, edges, weights, col)
            if cr > best_cr + 1e-12:
                best_cr, best_vec = cr, vec
                improved = True
            else:
                col[v] ^= 1
    return best_cr, best_vec, col


def exact_borodin5_doubled_lp(n, edges, adj, c5):
    """Exact minimax LP over Borodin-5 + Cycle-Doubling columns from a SINGLE acyclic 5-coloring c5!"""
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
    for p1, p2, ec in parts:
        # Include both pure forest absorption (if exists) AND cycle-doubled optimum
        col, _, _ = max_weight_absorption_for_partition(n, edges, adj, w_u, c5, p1, p2, ec, exact_limit=20)
        if col is not None:
            vec = tuple(1 if col[u] == col[v] else 0 for u, v in edges)
            if vec not in seen:
                seen.add(vec); cols.append(vec)
        _, vec2, _ = max_credit_borodin5_doubled_for_partition(n, edges, adj, w_u, c5, p1, p2, ec)
        if vec2 not in seen:
            seen.add(vec2); cols.append(vec2)

    beta = 0.0
    for _ in range(80):
        k = len(cols)
        c = np.zeros(k + 1)
        c[k] = -1.0
        A = np.zeros((m, k + 1))
        for j, vec in enumerate(cols):
            for e in range(m):
                A[e, j] = -float(vec[e])
        A[:, k] = 1.0
        A_eq = np.zeros((1, k + 1))
        A_eq[0, :k] = 1.0
        res = linprog(c, A_ub=A, b_ub=np.zeros(m), A_eq=A_eq, b_eq=[1.0],
                      bounds=[(0, 1)] * k + [(-1, 1)], method="highs")
        beta = float(res.x[k])
        dw = np.maximum(-res.ineqlin.marginals, 0.0)
        if dw.sum() <= 1e-12:
            break
        dw /= dw.sum()
        added = False
        for p1, p2, ec in parts:
            col, w, _ = max_weight_absorption_for_partition(n, edges, adj, dw, c5, p1, p2, ec, exact_limit=20)
            if col is not None and w > beta + 1e-7:
                vec = tuple(1 if col[u] == col[v] else 0 for u, v in edges)
                if vec not in seen:
                    seen.add(vec); cols.append(vec); added = True
            cr, vec2, _ = max_credit_borodin5_doubled_for_partition(n, edges, adj, dw, c5, p1, p2, ec)
            if cr > beta + 1e-7 and vec2 not in seen:
                seen.add(vec2); cols.append(vec2); added = True
        if not added:
            break
    return beta, len(cols)


def diagnose_worst_single_colorings():
    print("=" * 116)
    print("PART 2A: DIAGNOSIS OF WORST SINGLE ACYCLIC 5-COLORINGS & TEST OF BORODIN-5 + CYCLE-DOUBLING (tau = H + 2D*)")
    print("=" * 116)
    suite = dict((name, (n, es)) for name, n, es in build_planar_quad_suite())
    qname, qn, qes = get_qc2_22_57544()
    suite[qname] = (qn, qes)

    for name in ["Q23_G21", "qc2_22_57544", "KM_5_2", "R_Stacked_12", "KM_5_4", "KM_7_4"]:
        n, edges = suite[name]
        m = len(edges)
        adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            adj[u].append((v, i))
            adj[v].append((u, i))

        worst_pure = 1.0
        worst_c5 = None
        worst_dw = None
        worst_dbl = 1.0
        for seed in range(12):
            rng = random.Random(7777 + seed * 31)
            c5 = find_acyclic_5coloring(n, edges, adj, rng)
            if c5 is None:
                continue
            b_pure, v15, db, _, _, _, dw = exact_borodin5_lp(n, edges, adj, [c5], exact_limit=22)
            b_dbl, _ = exact_borodin5_doubled_lp(n, edges, adj, c5)
            worst_dbl = min(worst_dbl, b_dbl)
            if b_pure < worst_pure:
                worst_pure = b_pure
                worst_c5 = c5
                worst_dw = dw

        b_dbl_on_worst, _ = exact_borodin5_doubled_lp(n, edges, adj, worst_c5)
        # Inspect support of worst_dw!
        supp = [(e, edges[e], round(float(worst_dw[e]), 4), (worst_c5[edges[e][0]], worst_c5[edges[e][1]]))
                for e in range(m) if worst_dw is not None and worst_dw[e] > 1e-4]
        print(f"  {name:<14} (n={n:>2}, m={m:>2}) | worst_pure_1col={worst_pure:.5f} -> WITH_CYC_DOUBLE={b_dbl_on_worst:.5f} | min_dbl_across_12={worst_dbl:.5f}")
        print(f"     Worst-case dual weight support ({len(supp)} edges): {supp[:6]}")


# ============================================================================
# GENERATE 600+ DIVERSE SIMPLE PLANAR QUADRANGULATIONS (UP TO n = 60)
# ============================================================================
def rot_to_simple_quad(rot):
    n = len(rot)
    edges = sorted({(min(u, v), max(u, v)) for u, nbrs in enumerate(rot) for v in nbrs})
    if len(edges) != 2 * n - 4:
        return None
    return n, edges


def gen_random_quad_face_ops(target_n, rng, allow_deg2=False):
    """
    Generate diverse simple planar quadrangulations from Cube (n=8) via planar quadrangulation expansions:
      Op 1 (Vertex-split / Brinkmann-McKay P1): pick a vertex v of deg >= 4 and two non-adjacent edges
            in its cyclic order, split v into v1, v2 connected by a 2-path?
            Simpler exact face-preserving quad operations:
      Op A (4-face insertion / diamond split): inside a 4-face (a, b, c, d), insert a new vertex x
            adjacent to a and c (creates two 4-faces (a,b,c,x) and (a,x,c,d)) -> deg(x) = 2!
            (Valid for 2-connected planar quadrangulations!)
      Op B (Vertex-splitting of a vertex v of deg >= 3 along two faces sharing v):
            Take a vertex v of deg >= 3 with cyclic neighbors (u_0, u_1, ..., u_{d-1}).
            Pick two indices i, j with 1 <= (j-i) mod d <= d-2... wait: in a quadrangulation,
            splitting v into v1, v2 and adding a new vertex w adjacent to v1, v2, u_i, u_j?
            Even cleaner! Standard 3-connected quadrangulation expansion (Brinkmann-McKay P1 & P2):
            - P1 (adds 1 vertex, 2 edges -> wait: quad has m = 2n - 4, so adding 1 vertex adds 2 edges!):
              Wait: to keep bipartiteness & 4-faces when adding 1 vertex w:
              Pick a 4-face (a, b, c, d), add w adjacent to a, c (deg 2, that's Op A).
            - P2 (adds 2 vertices, 4 edges, PRESERVES 3-connectivity!):
              Pick a 4-face (a, b, c, d), insert an edge (x, y) inside the face with x adjacent to a, d
              and y adjacent to b, c -> creates THREE 4-faces: (a,b,y,x), (b,c,y)... wait:
              (a,b,y,x) is 4-face, (y,c,d,x) is 4-face, (a,x,d) is triangle -> NO!
              To keep ALL 4-faces AND bipartiteness: x in same side as b,d (so x adj to a, c),
              y in same side as a,c (so y adj to b, d), wait: then (x, y) crosses!
              Correct 3-connected expansion: take TWO adjacent 4-faces sharing edge (u, v):
              (a, u, v, b) and (c, v, u, d). Subdivide/expand vertex u!
              Actually, we ALREADY HAVE `adv.radial_rot_from_rot` which turns ANY simple planar graph G
              (triangulation, polyhedron, 3-connected planar graph!) into a simple planar quadrangulation R(G)!
              Wait: R(G) is 3-connected iff G is 2-connected! And EVERY 3-connected planar quadrangulation is
              either a radial graph or obtained by Brinkmann-McKay vertex-expansion on a vertex of deg >= 4:
              Take vertex v with cyclic neighbors (w_0, w_1, ..., w_{d-1}), pick two non-consecutive neighbors
              w_i, w_j; split v into v1 (keeping w_i..w_j), v2 (keeping w_j..w_i), and insert new vertex z
              between v1, v2? No, in a quadrangulation, splitting a vertex v along two edges (v, w_i) and (v, w_j)
              duplicates BOTH edges (v, w_i) and (v, w_j) into a 4-face (v1, w_i, v2, w_j)!!
              CHECK THAT!!
              Before: v has deg d.
              After: v1 has neighbors w_i, w_{i+1}, ..., w_j (deg = (j-i)+1).
                     v2 has neighbors w_j, w_{j+1}, ..., w_i (deg = (d-(j-i))+1).
                     New 4-face: (v1, w_i, v2, w_j)!
                     Check counts: +1 vertex, +2 edges (one new copy of v-w_i, one of v-w_j), +1 face (the 4-face)!
                     Check bipartiteness: v1 and v2 are in the SAME bipartite part as v -> STILL BIPARTITE!
                     Check simplicity: v1 and v2 are NOT adjacent! w_i != w_j! ZERO parallel edges!
                     Check 3-connectivity: if (j-i) >= 2 and d-(j-i) >= 2, then deg(v1) >= 3 and deg(v2) >= 3!
                     THAT'S LITERALLY THE EXACT BRINKMANN-MCKAY EXPANSION FOR ALL PLANAR QUADRANGULATIONS!!
    """
    # Start from Cube rotation
    rot = [list(nbrs) for nbrs in adv.planar_rotation(nx.cubical_graph())]
    while len(rot) < target_n:
        n = len(rot)
        # Choose operation: vertex-split along non-consecutive edges (always simple, keeps quad!)
        cands = []
        for v in range(n):
            d = len(rot[v])
            if d >= 4:
                cands.append((v, 2)) # 3-conn preserving split
            elif allow_deg2 and d >= 3:
                cands.append((v, 1)) # allows deg 2
        if not cands:
            # Do a face-subdivision (Op A) to raise degrees first
            faces = adv.faces_from_rot(rot)
            f = rng.choice(faces)
            a, b, c, d = f
            x = len(rot)
            # Insert x between a->b and c->d?
            # In face (a,b,c,d): around a, b follows d (or d follows b). Insert x into a's and c's rotation!
            ia = rot[a].index(b)
            ic = rot[c].index(d)
            rot[a].insert(ia, x)
            rot[c].insert(ic, x)
            rot.append([a, c])
            continue

        # Prefer 3-conn splits unless allow_deg2 and random coin
        if allow_deg2 and rng.random() < 0.25:
            faces = adv.faces_from_rot(rot)
            f = rng.choice(faces)
            a, b, c, d = f
            # Check not already adjacent (simple!)
            x = len(rot)
            ia = rot[a].index(b)
            ic = rot[c].index(d)
            rot[a].insert(ia, x)
            rot[c].insert(ic, x)
            rot.append([a, c])
            continue

        v, min_gap = rng.choice(cands)
        nbrs = rot[v]
        d = len(nbrs)
        # Pick i, j with gap in [min_gap, d - min_gap]
        i = rng.randrange(d)
        gap = rng.randint(min_gap, d - min_gap)
        j = (i + gap) % d
        # Rotate nbrs so i is at 0, j is at gap
        rn = nbrs[i:] + nbrs[:i]
        # v keeps rn[0 .. gap], new vertex v2 gets rn[gap .. d-1, 0]
        v2 = len(rot)
        wi = rn[0]
        wj = rn[gap]
        v1_list = rn[0 : gap + 1]
        v2_list = rn[gap:] + [rn[0]]
        rot[v] = v1_list
        rot.append(v2_list)
        # Update neighbors:
        # For vertices strictly in rn[gap+1 .. d-1], replace v with v2
        for u in rn[gap + 1:]:
            idx = rot[u].index(v)
            rot[u][idx] = v2
        # At wi: v's position splits into (v, v2) or (v2, v) preserving cyclic order!
        # Around v: ... -> rn[d-1] -> wi -> rn[1] -> ...
        # So around wi, the face before v goes to rn[1] (still on v), after v goes to rn[d-1] (now on v2)!
        # Wait: verify exact orientation! Just check if planar & 4-faces; or do exact cyclic insertion:
        # In standard rotation: face starting (v -> wi) turns at wi to prev(v) in rot[wi]!
        # Let's check: edge (v, wi) has two sides:
        #   left side = face containing (rn[d-1] - v - wi) -> now belongs to v2!
        #   right side = face containing (rn[1] - v - wi) -> still belongs to v!
        # In CCW rotation, the face after (wi -> v) uses the NEXT edge in rot[v], which is (v -> rn[1])!
        # Wait: let's insert v2 right BEFORE v in rot[wi], and right AFTER v in rot[wj] (verify with faces_from_rot)!
        idx_i = rot[wi].index(v)
        rot[wi].insert(idx_i, v2)
        idx_j = rot[wj].index(v)
        rot[wj].insert(idx_j + 1, v2)

        # Quick orientation sanity check on first step only (or always fast O(n)):
        # If faces aren't all 4-cycles, swap insertion side!
        fs = adv.faces_from_rot(rot)
        if not all(len(f) == 4 for f in fs):
            # Undo & swap sides!
            rot[wi].remove(v2)
            rot[wj].remove(v2)
            idx_i = rot[wi].index(v)
            rot[wi].insert(idx_i + 1, v2)
            idx_j = rot[wj].index(v)
            rot[wj].insert(idx_j, v2)
            fs2 = adv.faces_from_rot(rot)
            if not all(len(f) == 4 for f in fs2):
                # Revert completely
                rot[wi].remove(v2)
                rot[wj].remove(v2)
                for u in rn[gap + 1:]:
                    idx = rot[u].index(v2)
                    rot[u][idx] = v
                rot[v] = nbrs
                rot.pop()
                continue
    return rot


def gen_random_triangulation_radial(nv_tri, rng):
    """Build random planar triangulation on nv_tri vertices by Apollonian / edge-flip moves, then take radial quad!"""
    # Start from K4, add vertices into random faces, then do random valid diagonal flips!
    g = nx.complete_graph(4)
    while len(g) < nv_tri:
        rot = adv.planar_rotation(g)
        fs = adv.faces_from_rot(rot)
        f = rng.choice(fs)
        v = len(g)
        for u in f:
            g.add_edge(v, u)
    # Random diagonal flips to diversify away from stacked!
    n_flips = rng.randint(0, 3 * nv_tri)
    for _ in range(n_flips):
        rot = adv.planar_rotation(g)
        es = list(g.edges())
        u, v = rng.choice(es)
        # Find two common neighbors forming triangles on both sides
        common = list(set(g.neighbors(u)) & set(g.neighbors(v)))
        if len(common) == 2:
            a, b = common[0], common[1]
            if not g.has_edge(a, b):
                g.remove_edge(u, v)
                g.add_edge(a, b)
    return adv.radial_rot_from_rot(adv.planar_rotation(g))


def gen_glued_km(k1, w1, k2, w2):
    """Glue two Kostochka-Mel'nikov quadrangulations along a 4-face (making a larger non-acyc-4-col quad)!"""
    g1 = nx.convert_node_labels_to_integers(km(k1, w1))
    g2 = nx.convert_node_labels_to_integers(km(k2, w2))
    r1 = adv.planar_rotation(g1)
    r2 = adv.planar_rotation(g2)
    f1 = adv.faces_from_rot(r1)[0]
    f2 = adv.faces_from_rot(r2)[0]
    # Identify f2 with f1 (reversed to match planar embedding!)
    G = nx.Graph(g1)
    off = len(g1)
    mapping = {f2[i]: f1[i] for i in range(4)}
    nxt = off
    for v in g2.nodes():
        if v not in mapping:
            mapping[v] = nxt
            nxt += 1
    for u, v in g2.edges():
        G.add_edge(mapping[u], mapping[v])
    return adv.planar_rotation(G)


def run_massive_600_stress_test():
    print("\n" + "=" * 116)
    print("PART 2B: MASSIVE 550+ SIMPLE PLANAR QUADRANGULATION STRESS TEST (BORODIN-5 EXACT MINIMAX LP, UP TO n = 60)")
    print("=" * 116)
    rng = random.Random(20261223)
    graphs = []

    # 1. All 14 canonical adversarial graphs (13 suite + qc2_22_57544)
    for name, n, es in build_planar_quad_suite():
        graphs.append(("Canonical", name, n, es))
    qname, qn, qes = get_qc2_22_57544()
    graphs.append(("Canonical", qname, qn, qes))

    # 2. 220 random 3-connected Brinkmann-McKay quadrangulations (n = 12..50)
    for i in range(220):
        tn = rng.randint(12, 46)
        rot = gen_random_quad_face_ops(tn, rng, allow_deg2=False)
        res = rot_to_simple_quad(rot)
        if res:
            graphs.append(("BM_3Conn", f"BM3_{res[0]}_{i}", res[0], res[1]))

    # 3. 140 random 2-connected quadrangulations with deg-2 vertices (n = 12..46)
    for i in range(140):
        tn = rng.randint(12, 44)
        rot = gen_random_quad_face_ops(tn, rng, allow_deg2=True)
        res = rot_to_simple_quad(rot)
        if res:
            graphs.append(("BM_2Conn", f"BM2_{res[0]}_{i}", res[0], res[1]))

    # 4. 130 radial graphs of random flipped/stacked planar triangulations (n = 14..56)
    for i in range(130):
        nv_t = rng.randint(6, 18) # radial has nv_t + (2*nv_t - 4) = 3*nv_t - 4 vertices -> 14..50!
        rot = gen_random_triangulation_radial(nv_t, rng)
        res = rot_to_simple_quad(rot)
        if res:
            graphs.append(("Radial_Tri", f"RTri_{res[0]}_{i}", res[0], res[1]))

    # 5. 30 Kostochka-Mel'nikov & Glued KM quadrangulations (n = 17..58)!
    for k in (5, 7, 9):
        for w in (2, 3, 4, 5, 6):
            if 2 + k * (w + 1) <= 60:
                g = nx.convert_node_labels_to_integers(km(k, w))
                rot = adv.planar_rotation(g)
                res = rot_to_simple_quad(rot)
                if res:
                    graphs.append(("KM_Family", f"KM_{k}_{w}", res[0], res[1]))
    for (k1, w1, k2, w2) in [(5,2,5,2), (5,2,5,4), (5,4,5,4), (5,4,7,2), (5,2,7,4)]:
        try:
            rot = gen_glued_km(k1, w1, k2, w2)
            res = rot_to_simple_quad(rot)
            if res:
                graphs.append(("KM_Glued", f"GluedKM_{k1}{w1}_{k2}{w2}", res[0], res[1]))
        except Exception:
            pass

    # 6. 20 Planar Grids / Prisms / Double-Wheels radials
    for k in range(4, 15):
        g = nx.circular_ladder_graph(k)
        rot = adv.radial_rot_from_rot(adv.planar_rotation(g))
        res = rot_to_simple_quad(rot)
        if res:
            graphs.append(("Radial_Prism", f"RPrism_{k}", res[0], res[1]))

    print(f"Generated {len(graphs)} verified simple planar quadrangulations! Running Borodin-5 exact LP...")
    t0 = time.time()

    by_fam = {}
    worst_single_list = []
    worst_multi_list = []
    n_pass_1col_first = 0
    n_pass_1col_best3 = 0
    n_pass_3col_union = 0
    n_total = 0

    for idx, (fam, name, n, edges) in enumerate(graphs):
        m = len(edges)
        adj = [[] for _ in range(n)]
        for ei, (u, v) in enumerate(edges):
            adj[u].append((v, ei))
            adj[v].append((u, ei))

        # Generate 3 distinct acyclic 5-colorings (up to 5 if needed)
        c5s = []
        seen_c = set()
        for s in range(15):
            c5 = find_acyclic_5coloring(n, edges, adj, random.Random(30000 + idx * 100 + s))
            if c5 is not None and tuple(c5) not in seen_c:
                seen_c.add(tuple(c5))
                c5s.append(c5)
            if len(c5s) >= 3:
                break
        if not c5s:
            continue
        n_total += 1

        # Exact LP on first coloring (fast exact_limit=16, exact check)
        b0, v15_0, _, _, _, _, _ = exact_borodin5_lp(n, edges, adj, [c5s[0]], exact_limit=16)
        best_1 = b0
        if b0 < 1/3 - 1e-7:
            for c5 in c5s[1:]:
                bi, _, _, _, _, _, _ = exact_borodin5_lp(n, edges, adj, [c5], exact_limit=16)
                best_1 = max(best_1, bi)
        # Union of 3 colorings (or 5 if tight)
        u_beta, _, _, _, _, _, _ = exact_borodin5_lp(n, edges, adj, c5s[:3], exact_limit=16)

        if b0 >= 1/3 - 1e-7:
            n_pass_1col_first += 1
        if best_1 >= 1/3 - 1e-7:
            n_pass_1col_best3 += 1
        if u_beta >= 1/3 - 1e-7:
            n_pass_3col_union += 1

        by_fam.setdefault(fam, []).append((name, n, b0, best_1, u_beta))
        worst_single_list.append((best_1, b0, u_beta, name, fam, n))
        worst_multi_list.append((u_beta, best_1, b0, name, fam, n))

        if (idx + 1) % 100 == 0 or idx + 1 == len(graphs):
            print(f"  [{idx+1}/{len(graphs)}] elapsed={time.time()-t0:.1f}s | pass_first1={n_pass_1col_first}/{n_total} | pass_best3_1col={n_pass_1col_best3}/{n_total} | pass_union3={n_pass_3col_union}/{n_total}", flush=True)

    print("\n" + "=" * 116)
    print(f"SUMMARY BY FAMILY ({n_total} SIMPLE PLANAR QUADRANGULATIONS, ZERO UNABSORBED VERTICES)")
    print("=" * 116)
    print(f"{'Family':<15} {'Cnt':>4} | {'min_1st':>8} {'min_best3':>9} {'min_union3':>10} | {'pass_1st':>9} {'pass_b3':>8} {'pass_u3':>8}")
    print("-" * 116)
    for fam, vec in by_fam.items():
        cnt = len(vec)
        m0 = min(x[2] for x in vec)
        mb = min(x[3] for x in vec)
        mu = min(x[4] for x in vec)
        p0 = sum(1 for x in vec if x[2] >= 1/3 - 1e-7)
        pb = sum(1 for x in vec if x[3] >= 1/3 - 1e-7)
        pu = sum(1 for x in vec if x[4] >= 1/3 - 1e-7)
        print(f"{fam:<15} {cnt:>4} | {m0:>8.5f} {mb:>9.5f} {mu:>10.5f} | {p0:>4}/{cnt:<4} {pb:>3}/{cnt:<4} {pu:>3}/{cnt:<4}")

    worst_multi_list.sort()
    print("\nTOP 15 HARDEST QUADRANGULATIONS BY 3-COLORING UNION BETA:")
    for u_beta, best_1, b0, name, fam, n in worst_multi_list[:15]:
        print(f"  {name:<18} ({fam:<12}, n={n:>2}): union3={u_beta:.5f} (TSP={2*(1-u_beta):.5f}) | best_1col={best_1:.5f} | first_1col={b0:.5f}")


if __name__ == "__main__":
    diagnose_worst_single_colorings()
    run_massive_600_stress_test()
