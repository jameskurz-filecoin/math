#!/usr/bin/env python3
"""Wave 5D constructions: ring-filled girth-6 skeletons inside irreducible quadrangulations.

ring_fill(H): H is a plane bipartite graph (networkx, 2-connected) whose faces all have length >= 6.
Inside every face v_0..v_{2k-1} insert a ring r_0..r_{2k-1} (r_i ~ v_i, r_i ~ r_{i+1}) and a centre c
adjacent to r_i for even i.  Faces: (v_i, v_{i+1}, r_{i+1}, r_i) and (r_i, r_{i+1}, r_{i+2}, c).
Then no Q-face contains two X-vertices (or two Y-vertices) of H, so H's X-side is independent in M
and H's Y-side is independent in M*: a 4-colouring may give all of them one colour.
"""
import itertools, sys
import networkx as nx
sys.path.insert(0, __import__("os").path.dirname(__file__))
import gp43_w5_opus_4ct_lib as L


def faces_nx(G):
    ok, emb = nx.check_planarity(G)
    assert ok
    seen, faces = set(), []
    for u, v in emb.edges():
        if (u, v) in seen:
            continue
        f = emb.traverse_face(u, v, mark_half_edges=seen)
        faces.append(f)
    return faces


def to_rot(G):
    ok, emb = nx.check_planarity(G)
    assert ok
    nodes = sorted(G.nodes())
    idx = {v: i for i, v in enumerate(nodes)}
    return [[idx[u] for u in emb.neighbors_cw_order(v)] for v in nodes], nodes


def ring_fill(H):
    Q = nx.Graph(); Q.add_edges_from(H.edges())
    nxt = max(H.nodes()) + 1
    for f in faces_nx(H):
        k2 = len(f)
        assert k2 % 2 == 0 and k2 >= 6, k2
        r = list(range(nxt, nxt + k2)); c = nxt + k2; nxt += k2 + 1
        for i in range(k2):
            Q.add_edge(f[i], r[i]); Q.add_edge(r[i], r[(i + 1) % k2])
        for i in range(0, k2, 2):
            Q.add_edge(c, r[i])
    return Q


def hex_patch(rows, cols):
    """Honeycomb patch (networkx hexagonal_lattice_graph), relabelled to 0..N-1."""
    G = nx.hexagonal_lattice_graph(rows, cols)
    return nx.convert_node_labels_to_integers(G)


def theta_hex():
    """Two hexagons sharing an edge: 10 vertices, 11 edges."""
    return hex_patch(1, 2)


def build(H, name):
    G = ring_fill(H)
    rot, nodes = to_rot(G)
    Q = L.Quad(rot, name)
    idx = {v: i for i, v in enumerate(nodes)}
    Hv = {idx[v] for v in H.nodes()}
    Hedges = [Q.eidx(idx[u], idx[v]) for u, v in H.edges()]
    return Q, Hv, Hedges


def forced_colouring(Q, Hv, seed=0):
    import random
    rng = random.Random(seed)
    preX = {x: 0 for x in Q.X if x in Hv}
    preY = {y: 0 for y in Q.Y if y in Hv}
    cX = L.colour(Q.X, Q.MX, rng, pre=preX)
    cY = L.colour(Q.Y, Q.MY, rng, pre=preY)
    return cX, cY


if __name__ == "__main__":
    for name, H in [("theta_hex", theta_hex()), ("hex_1x3", hex_patch(1, 3)), ("hex_2x2", hex_patch(2, 2))]:
        Q, Hv, He = build(H, name)
        fac, nonfac = Q.four_cycles()
        conn = nx.node_connectivity(nx.Graph([Q.edges[i] for i in range(Q.m)]))
        print(name, "n", Q.n, "m", Q.m, "mindeg", min(len(r) for r in Q.rot), "nonfacial4", len(nonfac),
              "conn", conn, "|H|", len(He))
