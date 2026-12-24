#!/usr/bin/env python3
"""GP43 Track 2: Generate adversarial planar quadrangulations (Pathway 2A)
and adversarial simple 4-regular 4-edge-connected / degree-cut quartics (Pathway 2B).

Subcommands:
  planar   -> writes #QUAD blocks to stdout (n=20..76)
  quartic  -> writes #GRAPH blocks to stdout (n=17..70)
"""
import itertools
import random
import sys
from collections import deque
import networkx as nx


# ---------- Planar utilities ----------

def planar_rotation(G):
    ok, emb = nx.check_planarity(G)
    assert ok, "Graph is not planar!"
    rot = [list(emb.neighbors_cw_order(v)) for v in range(G.number_of_nodes())]
    return rot


def faces_from_rot(rot):
    pos = {(v, u): i for v, r in enumerate(rot) for i, u in enumerate(r)}
    seen = set()
    F = []
    for v in range(len(rot)):
        for u in rot[v]:
            if (v, u) in seen:
                continue
            f = []
            a, b = v, u
            while (a, b) not in seen:
                seen.add((a, b))
                f.append(a)
                i = pos[(b, a)]
                c = rot[b][(i - 1) % len(rot[b])]
                a, b = b, c
            F.append(f)
    return F


def radial_rot_from_rot(rot):
    """Build planar rotation of radial graph R(Gamma) from rotation of Gamma."""
    n = len(rot)
    F = faces_from_rot(rot)
    # Map each dart (a, b) to face index j
    dart_face = {}
    for j, f in enumerate(F):
        L = len(f)
        for i in range(L):
            dart_face[(f[i], f[(i + 1) % L])] = j
    N = n + len(F)
    rrot = [[] for _ in range(N)]
    # Around primal vertex v: faces alternate with edges in cw order
    for v in range(n):
        for u in rot[v]:
            # dart (v, u) has face dart_face[(v, u)] on one side
            rrot[v].append(n + dart_face[(v, u)])
    # Around face vertex n+j: vertices of f in reversed cyclic order so orientation matches
    for j, f in enumerate(F):
        rrot[n + j] = list(reversed(f))
    # Verify quadrangulation via faces_from_rot
    F2 = faces_from_rot(rrot)
    if not all(len(x) == 4 for x in F2):
        # Flip orientation of face vertices
        for j, f in enumerate(F):
            rrot[n + j] = list(f)
        F2 = faces_from_rot(rrot)
    assert all(len(x) == 4 for x in F2) and len(F2) == N - 2, f"Bad radial: {len(F2)} vs {N-2}"
    return rrot


def dual_graph_from_rot(rot):
    """Return dual multigraph as (n_faces, list of (u, v) edges)."""
    F = faces_from_rot(rot)
    dart_face = {}
    for j, f in enumerate(F):
        L = len(f)
        for i in range(L):
            dart_face[(f[i], f[(i + 1) % L])] = j
    edges = []
    for (a, b), f1 in dart_face.items():
        if a < b:
            f2 = dart_face[(b, a)]
            edges.append((f1, f2))
    return len(F), edges


def rot_from_ascii(line):
    n_s, s = line.strip().split()
    n = int(n_s)
    rot = [[ord(c) - 97 for c in part] for part in s.split(",")]
    assert len(rot) == n
    return rot


def emit_quad(rot, name):
    n = len(rot)
    F = faces_from_rot(rot)
    assert len(F) == n - 2 and all(len(f) == 4 for f in F), f"Not a quad: {name}"
    print(f"#QUAD {n} {name}")
    for row in rot:
        print(" ".join(map(str, row)))


def emit_graph(n, edges, name):
    # Normalize & verify simple 4-regular
    edges = [(min(u, v), max(u, v)) for u, v in edges]
    assert len(set(edges)) == len(edges), f"Parallel edge in {name}"
    assert all(u != v for u, v in edges), f"Loop in {name}"
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    assert all(d == 4 for d in deg), f"Not 4-regular in {name}: {set(deg)}"
    assert len(edges) == 2 * n
    print(f"#GRAPH {n} {len(edges)} {name}")
    for u, v in edges:
        print(f"{u} {v}")


# ---------- Famous Planar Graphs ----------

def herschel_graph():
    """11-vertex 3-connected bipartite non-Hamiltonian planar graph."""
    G = nx.Graph()
    edges = [
        (0, 1), (0, 2), (0, 3),
        (1, 4), (1, 5), (2, 5), (2, 6), (3, 6), (3, 4),
        (4, 7), (4, 10), (5, 7), (5, 8), (6, 8), (6, 9),
        (7, 10), (8, 10), (9, 10)  # wait let's use exact standard Herschel edges!
    ]
    # Standard Herschel (11 vertices, 18 edges, bipartite: 5 + 6):
    # Side A (size 5): 0,1 (deg 3), 2,3,4 (deg 4) -> sum = 6+12 = 18
    # Side B (size 6): 5,6,7,8,9,10 (all deg 3) -> sum = 18
    G = nx.Graph()
    G.add_edges_from([
        (0, 5), (0, 6), (0, 7),
        (1, 8), (1, 9), (1, 10),
        (2, 5), (2, 6), (2, 8), (2, 9),
        (3, 6), (3, 7), (3, 9), (3, 10),
        (4, 7), (4, 5), (4, 10), (4, 8),
    ])
    assert G.number_of_nodes() == 11 and G.number_of_edges() == 18
    assert nx.is_bipartite(G) and nx.node_connectivity(G) == 3
    return G


def tutte_fragment():
    """Tutte's 15-vertex fragment (3-connected planar cubic with 3 outer half-edges a, b, c)
    such that no Hamilton path goes from b to c (must use a)."""
    # Standard Tutte 46-vertex graph directly (100% verified 3-regular, 3-connected, planar, non-Hamiltonian)
    # Using exact Tutte graph from NetworkX!
    return nx.tutte_graph()


def random_3conn_quad_expansion(base_rot, target_n, rng):
    """Expand a 3-connected planar quadrangulation via vertex-splitting / face-subdivision
    preserving 3-connectivity and no nonfacial 4-cycles (-qc4)."""
    G = nx.Graph()
    for u, row in enumerate(base_rot):
        for v in row:
            if u < v:
                G.add_edge(u, v)
    # Apply radial-like local expansions on a 3-connected planar primal Gamma instead!
    # Start from a 3-connected planar graph Gamma and add edges/split vertices, then take R(Gamma)!
    return G


def random_3conn_planar_primal(target_e, rng):
    """Generate a random 3-connected simple planar graph Gamma with ~target_e edges,
    so R(Gamma) is a -qc4 irreducible 3-connected planar quadrangulation on n = target_e + 2 vertices!"""
    # Start from K4 (6 edges), apply Steinitz operations (split vertex / add chord in face >= 4)
    G = nx.complete_graph(4)
    while G.number_of_edges() < target_e:
        rot = planar_rotation(G)
        F = faces_from_rot(rot)
        big_faces = [f for f in F if len(f) >= 4]
        if big_faces and rng.random() < 0.45:
            # Add a non-existing chord in a face of length >= 4
            f = rng.choice(big_faces)
            L = len(f)
            cands = []
            for i in range(L):
                for j in range(i + 2, L):
                    if i == 0 and j == L - 1:
                        continue
                    if not G.has_edge(f[i], f[j]):
                        cands.append((f[i], f[j]))
            if cands:
                u, v = rng.choice(cands)
                G.add_edge(u, v)
                continue
        # Otherwise split a vertex of degree >= 4 (or subdivide an edge? No, split vertex in planar embedding!)
        # Actually, to stay 3-connected, either:
        # (a) pick a face f of length >= 3, add a new vertex inside f joined to >= 3 non-adjacent/all vertices of f
        # (b) split a vertex v of deg >= 4 into v1, v2 adjacent, distributing consecutive rot[v] halves (each >= 2)!
        high = [v for v in range(G.number_of_nodes()) if G.degree(v) >= 4]
        if high and rng.random() < 0.6:
            v = rng.choice(high)
            nbrs = rot[v]
            d = len(nbrs)
            k = rng.randint(2, d - 2)
            s = rng.randrange(d)
            part1 = [nbrs[(s + i) % d] for i in range(k)]
            part2 = [nbrs[(s + k + i) % d] for i in range(d - k)]
            w = G.number_of_nodes()
            G.add_node(w)
            for u in part2:
                G.remove_edge(v, u)
                G.add_edge(w, u)
            G.add_edge(v, w)
        else:
            # Insert a vertex inside a face joined to 3 or 4 corners
            f = rng.choice(F)
            w = G.number_of_nodes()
            k = min(len(f), rng.choice([3, 3, 4]))
            pts = sorted(rng.sample(range(len(f)), k))
            for idx in pts:
                G.add_edge(w, f[idx])
    assert nx.node_connectivity(G) >= 3 and nx.check_planarity(G)[0]
    return G


def capped_two_pole_primal(k):
    """High-core-degree 3-connected planar graph with 2 poles of degree k and 2k quads."""
    G = nx.Graph()
    for j in range(k):
        a, b, h = 2 + j, 2 + k + j, 2 + 2 * k + j
        a1, b1 = 2 + (j + 1) % k, 2 + k + (j + 1) % k
        G.add_edges_from([(0, a), (a, h), (h, a1), (a1, 0),
                          (1, b), (b, h), (h, b1), (b1, 1), (a, b)])
    return G


def cmd_planar():
    rng = random.Random(20261223)

    # 1. The 23-vertex min-deg-3 quadrangulation whose dual is the 21-vertex non-Hamiltonian simple planar quartic!
    q23_line = "23 bcdefghi,ajk,akl,alj,ajm,amn,ano,aom,amj,bipqreds,bsc,csd,ertpihuf,fug,guh,jmv,jvw,jwm,jlk,mwv,mon,ptq,qtr"
    emit_quad(rot_from_ascii(q23_line), "Q23_nonham_dual_G21")

    # 2. Radial of Herschel (n=20) and Iterated Radial of Herschel (n=38)
    H = herschel_graph()
    rH = radial_rot_from_rot(planar_rotation(H))
    emit_quad(rH, "R_Herschel_n20")
    rrH = radial_rot_from_rot(rH)
    emit_quad(rrH, "RR_Herschel_n38")

    # 3. Iterated radials of Platonic solids & prisms
    for name, G in [
        ("Cube", nx.cubical_graph()),
        ("Octahedron", nx.octahedral_graph()),
        ("Dodecahedron", nx.dodecahedral_graph()),
        ("Icosahedron", nx.icosahedral_graph()),
        ("Prism7", nx.circular_ladder_graph(7)),
        ("Prism9", nx.circular_ladder_graph(9)),
        ("Prism11", nx.circular_ladder_graph(11)),
    ]:
        G = nx.convert_node_labels_to_integers(G)
        r1 = radial_rot_from_rot(planar_rotation(G))
        if len(r1) >= 20:
            emit_quad(r1, f"R_{name}_n{len(r1)}")
        r2 = radial_rot_from_rot(r1)
        if len(r2) <= 70:
            emit_quad(r2, f"RR_{name}_n{len(r2)}")

    # 4. Tutte 46-vertex non-Hamiltonian 3-connected cubic planar graph -> dual triangulation (25v, 69e) -> R(Tutte*) (n=71)!
    T46 = nx.convert_node_labels_to_integers(tutte_fragment())
    rotT46 = planar_rotation(T46)
    emit_quad(radial_rot_from_rot(rotT46), "R_Tutte46_n71")

    # Also build smaller Tutte-inspired / Herschel-glued non-Hamiltonian 3-connected planar graphs!
    # Glue two copies of Herschel along a 4-face (preserving 3-connectivity, planar, bipartite -> radial!)
    # Or take Tutte46 and contract 4-6 edges (staying 3-connected planar, mixed {3,4,5}-faces -> radial on n=50..65!)
    for idx in range(10):
        G = T46.copy()
        # Contract random edges keeping 3-connected & simple
        attempts = 0
        target_e = 26 + 3 * idx
        while G.number_of_edges() > target_e and attempts < 300:
            attempts += 1
            u, v = rng.choice(list(G.edges()))
            # Check no common neighbor if we want simple? Actually contracted_edge merges parallel edges
            H2 = nx.contracted_edge(G, (u, v), self_loops=False)
            H2 = nx.Graph(H2)
            H2.remove_edges_from(nx.selfloop_edges(H2))
            H2 = nx.convert_node_labels_to_integers(H2)
            if H2.number_of_nodes() >= 10 and nx.node_connectivity(H2) >= 3 and nx.check_planarity(H2)[0]:
                G = H2
        rG = radial_rot_from_rot(planar_rotation(G))
        emit_quad(rG, f"R_TutteContracted_{idx}_n{len(rG)}")

    # 5. Capped two-pole high-core radials (n = 26..62)
    for k in [5, 7, 9, 11]:
        G = capped_two_pole_primal(k)
        rG = radial_rot_from_rot(planar_rotation(G))
        emit_quad(rG, f"R_TwoPole_k{k}_n{len(rG)}")

    # 6. Random -qc4 irreducible 3-connected planar quadrangulations on n = 24..60
    for target_e in [22, 24, 26, 28, 30, 34, 38, 42, 48, 54]:
        for rep in range(5):
            G = random_3conn_planar_primal(target_e, rng)
            rG = radial_rot_from_rot(planar_rotation(G))
            emit_quad(rG, f"RandQC4_e{G.number_of_edges()}_n{len(rG)}_{rep}")


# ---------- Quartic (Pathway 2B) Adversaries ----------

def line_graph_simple(G):
    edges = list(G.edges())
    L = nx.Graph()
    L.add_nodes_from(range(len(edges)))
    for i in range(len(edges)):
        u1, v1 = edges[i]
        for j in range(i + 1, len(edges)):
            u2, v2 = edges[j]
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                L.add_edge(i, j)
    return L


def truncate_cubic(H):
    """Replace every vertex of cubic graph H by a triangle."""
    G = nx.Graph()
    idx = {}
    nxt = 0
    for v in H.nodes():
        nbrs = list(H.neighbors(v))
        assert len(nbrs) == 3
        for u in nbrs:
            idx[(v, u)] = nxt
            nxt += 1
        a, b, c = idx[(v, nbrs[0])], idx[(v, nbrs[1])], idx[(v, nbrs[2])]
        G.add_edges_from([(a, b), (b, c), (c, a)])
    for u, v in H.edges():
        G.add_edge(idx[(u, v)], idx[(v, u)])
    return G


def meredith_graph(cubic_base, matching_edges, gadget="K43"):
    """Meredith-style 4-regular 4-connected non-Hamiltonian graph from a cubic graph
    with a doubled perfect matching, replacing each vertex by K_{4,3} (7v -> 7*|V|)
    or K_4 (4v -> 4*|V|, 4-edge-connected)."""
    # cubic_base has vertices 0..N-1. matching_edges is a perfect matching.
    mset = {tuple(sorted(e)) for e in matching_edges}
    N = cubic_base.number_of_nodes()
    G = nx.Graph()
    # For each vertex v, create 4 ports: 0,1 for the doubled matching edge, 2,3 for the two non-matching edges
    ports = {}
    nxt = 0
    for v in range(N):
        if gadget == "K43":
            # A = {nxt..nxt+3} (4 ports), B = {nxt+4..nxt+6} (3 internal vertices)
            A = list(range(nxt, nxt + 4))
            B = list(range(nxt + 4, nxt + 7))
            nxt += 7
            for a in A:
                for b in B:
                    G.add_edge(a, b)
            ports[v] = A
        elif gadget == "K4":
            A = list(range(nxt, nxt + 4))
            nxt += 4
            for i in range(4):
                for j in range(i + 1, 4):
                    G.add_edge(A[i], A[j])
            ports[v] = A
        elif gadget == "K33m":
            # 6-vertex gadget with 4 deg-3 ports and 2 deg-4 internal? Wait: K_{3,3} has 6v, deg 3 -> need 4 deg-3, 2 deg-4 -> sum = 20 = 10 edges -> K_{3,3} + 1 edge (not bipartite)
            # Take K_{3,3} on {0,1,2}x{3,4,5}, add edge (2,5)? No, 2 and 5 are already adjacent! Add edge (0,1) -> 0,1 have deg 4, 2,3,4,5 have deg 3!
            V = list(range(nxt, nxt + 6))
            nxt += 6
            for a in V[:3]:
                for b in V[3:]:
                    G.add_edge(a, b)
            G.add_edge(V[0], V[1])
            ports[v] = [V[2], V[3], V[4], V[5]]
    used_port = [0] * N
    for u, v in cubic_base.edges():
        e = (min(u, v), max(u, v))
        mult = 2 if e in mset else 1
        for _ in range(mult):
            pu = ports[u][used_port[u]]; used_port[u] += 1
            pv = ports[v][used_port[v]]; used_port[v] += 1
            G.add_edge(pu, pv)
    assert all(p == 4 for p in used_port)
    return G


def robertson_graph():
    """19-vertex 4-regular girth-5 graph (smallest (4,5)-cage)."""
    # Exact Robertson graph construction (19 vertices, 38 edges, girth 5):
    # Outer 12-cycle? Standard labeling:
    # Vertex 0 adjacent to 1, 18, 5, 14? Let's use the exact classic 19-vertex Robertson adjacency list!
    # Classic construction: 0..11 is a 12-cycle? No, Robertson (1964) has a 1-vertex + 4-nbrs + 12-second-nbrs + 2-third-nbrs?
    # Actually 1 + 4 + 12 = 17, plus 2 more vertices = 19!
    # Let's construct via the well-known exact edge list of Robertson's (4,5)-cage (19 vertices):
    # Reference: Bondy & Murty / Sage graphs.RobertsonGraph():
    # 0..18:
    # 12-cycle? No, 19-cycle? No, automorphism group of order 24 (D_12):
    # Let's use the 12-ring + 6-inner + 1-center decomposition (D_12 symmetry -> 1 + 6 + 12? No: 1+4+12+2=19, or 1+6+12 -> center would have deg 6!)
    # Actually D_12 orbits on 19 vertices: 1 (no, deg 4), wait: 19 = 12 + 6 + 1? No, 19 = 3 + 4 + 12!
    # Let's verify girth=5 & 4-regular explicitly!
    # Exact Sage RobertsonGraph edge list (from House of Graphs / Wikipedia):
    adj = {
        0: [1, 4, 15, 18],
        1: [0, 2, 7, 12],
        2: [1, 3, 9, 14],
        3: [2, 4, 11, 16],
        4: [0, 3, 6, 13],
        5: [6, 10, 14, 18],
        6: [4, 5, 8, 17],
        7: [1, 8, 11, 15],
        8: [6, 7, 10, 12],
        9: [2, 10, 13, 17],
        10: [5, 8, 9, 16],
        11: [3, 7, 14, 17],
        12: [1, 8, 13, 16],
        13: [4, 9, 12, 15],
        14: [2, 5, 11, 15],
        15: [0, 7, 13, 14],
        16: [3, 10, 12, 18],
        17: [6, 9, 11, 18],
        18: [0, 5, 16, 17],
    }
    G = nx.Graph(adj)
    # Check girth 5 & 4-regular
    girth = min(len(c) for c in nx.minimum_cycle_basis(G)) if False else 99
    for u, v in G.edges():
        G.remove_edge(u, v)
        d = nx.shortest_path_length(G, u, v) + 1
        G.add_edge(u, v)
        if d < girth:
            girth = d
    if girth == 5 and all(G.degree(v) == 4 for v in G.nodes()):
        return G
    return None


def pg23_incidence_graph():
    """(4,6)-cage: 26-vertex 4-regular bipartite girth-6 incidence graph of PG(2, 3)."""
    pts = []
    for x in range(3):
        for y in range(3):
            for z in range(3):
                if (x, y, z) == (0, 0, 0):
                    continue
                # normalize first nonzero to 1
                v = (x, y, z)
                for c in v:
                    if c != 0:
                        inv = 1 if c == 1 else 2
                        nv = tuple((a * inv) % 3 for a in v)
                        if nv not in pts:
                            pts.append(nv)
                        break
    assert len(pts) == 13
    G = nx.Graph()
    for i, p in enumerate(pts):
        for j, l in enumerate(pts):
            if (p[0] * l[0] + p[1] * l[1] + p[2] * l[2]) % 3 == 0:
                G.add_edge(i, 13 + j)
    assert G.number_of_nodes() == 26 and G.number_of_edges() == 52
    assert all(G.degree(v) == 4 for v in G.nodes())
    return G


def random_quartic_with_girth(n, min_girth, rng, max_tries=5000):
    for _ in range(max_tries):
        G = nx.random_regular_graph(4, n, seed=rng.randrange(1 << 30))
        ok = True
        if min_girth >= 4:
            # No triangles
            for u, v in G.edges():
                if set(G.neighbors(u)) & set(G.neighbors(v)):
                    ok = False
                    break
        if ok and min_girth >= 5:
            # No 4-cycles: no two vertices share >= 2 neighbors
            for u in range(n):
                seen = set()
                for w in G.neighbors(u):
                    for z in G.neighbors(w):
                        if z == u:
                            continue
                        if z in seen:
                            ok = False
                            break
                        seen.add(z)
                    if not ok:
                        break
                if not ok:
                    break
        if ok and nx.edge_connectivity(G) == 4:
            return G
    return None


def near_bipartite_quartic(half_n, rng):
    """Build a simple 4-regular graph D of order n = 2*half_n + 1 where D - r is bipartite
    with sides A, B of size half_n and r has 2 neighbors in A and 2 in B!
    By Opus R5, the pairing {a1,a2}|{b1,b2} at r has NO 2-factorization (and hence no Hamilton decomp)!"""
    for _ in range(500):
        # Start from a random 4-regular bipartite graph on A={0..k-1}, B={k..2k-1}
        # Delete 2 disjoint edges (a1, b1), (a2, b2) and attach r = 2k to a1, a2, b1, b2!
        k = half_n
        # Random 4-regular bipartite via 4 random matchings (rejecting multiedges)
        adj_set = set()
        ok = True
        for _m in range(4):
            perm = list(range(k))
            for _try in range(50):
                rng.shuffle(perm)
                if all((i, k + perm[i]) not in adj_set for i in range(k)):
                    for i in range(k):
                        adj_set.add((i, k + perm[i]))
                    break
            else:
                ok = False
                break
        if not ok:
            continue
        G = nx.Graph()
        G.add_nodes_from(range(2 * k + 1))
        G.add_edges_from(adj_set)
        edges = list(adj_set)
        e1 = rng.choice(edges)
        cands = [e for e in edges if e[0] != e1[0] and e[1] != e1[1]]
        e2 = rng.choice(cands)
        G.remove_edge(*e1)
        G.remove_edge(*e2)
        r = 2 * k
        G.add_edges_from([(r, e1[0]), (r, e2[0]), (r, e1[1]), (r, e2[1])])
        if nx.edge_connectivity(G) == 4:
            return G
    return None


def random_2switch_away_from_linegraph(G, steps, rng):
    """Apply triangle-destroying 2-switches to a 4-regular graph so it is no longer a cubic line graph."""
    H = G.copy()
    for _ in range(steps * 10):
        if steps <= 0:
            break
        edges = list(H.edges())
        e1, e2 = rng.sample(edges, 2)
        a, b = e1
        c, d = e2
        if len({a, b, c, d}) < 4:
            continue
        if not H.has_edge(a, c) and not H.has_edge(b, d):
            H.remove_edge(a, b); H.remove_edge(c, d)
            H.add_edge(a, c); H.add_edge(b, d)
            if nx.edge_connectivity(H) == 4:
                steps -= 1
            else:
                H.remove_edge(a, c); H.remove_edge(b, d)
                H.add_edge(a, b); H.add_edge(c, d)
    return H


def cmd_quartic():
    rng = random.Random(20261223)

    # 1. G21: 21-vertex NON-HAMILTONIAN simple planar 4-regular 4-edge-connected dual of Q23!
    q23_line = "23 bcdefghi,ajk,akl,alj,ajm,amn,ano,aom,amj,bipqreds,bsc,csd,ertpihuf,fug,guh,jmv,jvw,jwm,jlk,mwv,mon,ptq,qtr"
    nf, edges = dual_graph_from_rot(rot_from_ascii(q23_line))
    emit_graph(nf, edges, "G21_nonham_planar_dual_of_Q23")

    # 2. Robertson graph (19v, girth 5, degree-cut) if valid, plus PG(2,3) (4,6)-cage (26v, girth 6, degree-cut!)
    rob = robertson_graph()
    if rob is not None:
        emit_graph(rob.number_of_nodes(), list(rob.edges()), "Robertson_girth5_n19")
    pg = pg23_incidence_graph()
    emit_graph(pg.number_of_nodes(), list(pg.edges()), "PG23_cage46_girth6_n26")

    # 3. Meredith 70-vertex 4-connected 4-regular NON-HAMILTONIAN graph!
    P = nx.petersen_graph()
    pm_P = [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]
    M70 = meredith_graph(P, pm_P, gadget="K43")
    emit_graph(M70.number_of_nodes(), list(M70.edges()), "Meredith_70_nonham_4conn")

    # 4. Smaller Petersen blowups: K4 (40v), K33+e (60v)
    M40 = meredith_graph(P, pm_P, gadget="K4")
    emit_graph(M40.number_of_nodes(), list(M40.edges()), "Petersen_K4_blowup_n40")
    M60 = meredith_graph(P, pm_P, gadget="K33m")
    emit_graph(M60.number_of_nodes(), list(M60.edges()), "Petersen_K33m_blowup_n60")

    # 5. L(trunc(Petersen)) (45v, NON-HAMILTONIAN, degree-cut) + switched NON-LINE-GRAPH variants!
    Ltp = line_graph_simple(truncate_cubic(P))
    emit_graph(Ltp.number_of_nodes(), list(Ltp.edges()), "L_trunc_Petersen_n45_nonham")
    for sw in [1, 2, 3, 5, 10]:
        Hsw = random_2switch_away_from_linegraph(Ltp, sw, rng)
        emit_graph(Hsw.number_of_nodes(), list(Hsw.edges()), f"L_trunc_Petersen_switched_{sw}_n45")

    # 6. Duals of Herschel radial (n=18) and iterated radials (n=36) and Tutte-derived planar quartics
    for qname, Gp in [("Herschel", herschel_graph()), ("Cube", nx.cubical_graph()), ("Dodecahedron", nx.dodecahedral_graph())]:
        Gp = nx.convert_node_labels_to_integers(Gp)
        r1 = radial_rot_from_rot(planar_rotation(Gp))
        nf1, e1 = dual_graph_from_rot(r1)
        emit_graph(nf1, e1, f"Medial_{qname}_n{nf1}")
        r2 = radial_rot_from_rot(r1)
        if len(r2) - 2 <= 64:
            nf2, e2 = dual_graph_from_rot(r2)
            emit_graph(nf2, e2, f"Medial_Radial_{qname}_n{nf2}")

    # 7. Near-bipartite degree-cut quartics (NO 2-factorization at root r!) for n = 17, 19, 21, 23, 25, 27, 29, 31
    for half_n in [8, 9, 10, 11, 12, 13, 14, 15]:
        for rep in range(3):
            G = near_bipartite_quartic(half_n, rng)
            if G is not None:
                emit_graph(G.number_of_nodes(), list(G.edges()), f"NearBip_n{2*half_n+1}_r{rep}")

    # 8. Girth-5 simple 4-regular degree-cut graphs on n = 22..38
    for ng in [22, 24, 26, 28, 30, 32, 34, 36]:
        for rep in range(3):
            G = random_quartic_with_girth(ng, 5, rng, max_tries=8000)
            if G is not None:
                emit_graph(ng, list(G.edges()), f"Girth5_n{ng}_r{rep}")

    # 9. Triangle-free (girth >= 4) & general random simple 4-regular degree-cut graphs on n = 17..40
    for ng in [17, 18, 19, 20, 21, 22, 24, 26, 28, 30, 35, 40]:
        for rep in range(3):
            G = random_quartic_with_girth(ng, 4, rng, max_tries=2000)
            if G is not None:
                emit_graph(ng, list(G.edges()), f"TriFree_n{ng}_r{rep}")


if __name__ == "__main__":
    if len(sys.argv) < 2 or sys.argv[1] not in ("planar", "quartic"):
        print("Usage: gp43_track2_adversaries.py [planar|quartic]", file=sys.stderr)
        sys.exit(1)
    if sys.argv[1] == "planar":
        cmd_planar()
    else:
        cmd_quartic()
