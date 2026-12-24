#!/usr/bin/env python3
"""Wave 10A (Opus, Target 2): exact evaluators for weight-adapted planar supergraph laws on
max-degree-4 positive supports P = supp(w) inside a min-degree-3 core quadrangulation Q.

Laws (both colour planar supergraphs G_X >= M(Q), G_Y >= M*(Q), so Theorem R applies):
  'greedy' : Opus/Neon hybrid M + greedy_w (gp43_w8_neon_conjf_audit2.hybrid_pair_graph_M_greedy).
  'diag4'  : M plus, inside every face f_v (v any vertex), the outerplanar graph on N_P(v) in the
             cyclic order of Q.rot[v]:  k=2 edge, k=3 triangle, k=4 4-cycle + the diagonal of the
             opposite pair with larger min-weight (ties: (x1,x3)).  Planar by Neon Theorem 2(2).
Credit phi_w(s) = 2 r_w(F_s) - w(F_s); E over the 18-multiset.  All values exact (int weights, Fraction).
Also: the 'peel' forest witness (delete lightest retained support edges down to degree 2 at every
vertex, then the lightest edge of every remaining cycle); target E[w(witness)] >= (5/12) W.
"""
import itertools, os, random, sys
from fractions import Fraction
import networkx as nx

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gp43_w5_opus_4ct_lib as L
from gp43_w8_neon_conjf_audit2 import hybrid_pair_graph_M_greedy


class Sub:
    """Support-restricted view usable by L.beta_lp / L.column / L.group_value (edges = supp only)."""

    def __init__(self, Q, eids):
        self.n = Q.n
        self.edges = [Q.edges[i] for i in eids]
        self.m = len(self.edges)
        self.qid = list(eids)


def nbrs_P(Q, v, w):
    return [u for u in Q.rot[v] if w[Q.eidx(v, u)] > 0]


def diag4_pairs(Q, side_nodes, w):
    """Edges added for law 'diag4' on the given shore (from faces f_v, v on the other shore)."""
    S = set(side_nodes)
    out = set(tuple(sorted(e)) for e in (Q.MX if Q.side[side_nodes[0]] == 0 else Q.MY))
    deg4_info = []
    for v in range(Q.n):
        if v in S:
            continue
        N = nbrs_P(Q, v, w)
        k = len(N)
        if k <= 1:
            continue
        if k > 4:
            raise ValueError("support degree > 4")
        if k == 2:
            out.add(tuple(sorted(N)))
        elif k == 3:
            for a, b in itertools.combinations(N, 2):
                out.add(tuple(sorted((a, b))))
        else:
            for i in range(4):
                out.add(tuple(sorted((N[i], N[(i + 1) % 4]))))
            s13 = min(w[Q.eidx(v, N[0])], w[Q.eidx(v, N[2])])
            s24 = min(w[Q.eidx(v, N[1])], w[Q.eidx(v, N[3])])
            d = (N[0], N[2]) if s13 >= s24 else (N[1], N[3])
            out.add(tuple(sorted(d)))
            deg4_info.append((v, N, d))
    G = nx.Graph(); G.add_nodes_from(side_nodes); G.add_edges_from(out)
    assert nx.check_planarity(G)[0]
    return sorted(out), deg4_info


def pair_graphs(Q, w, law):
    if law == "greedy":
        GX = hybrid_pair_graph_M_greedy(Q, Q.X, Q.MX, w)
        GY = hybrid_pair_graph_M_greedy(Q, Q.Y, Q.MY, w)
    elif law == "diag4":
        GX, _ = diag4_pairs(Q, Q.X, w)
        GY, _ = diag4_pairs(Q, Q.Y, w)
    else:
        raise ValueError(law)
    return GX, GY


def labels18(Q, cX, cY):
    return [lab for lab, _ in L.product_group(Q, cX, cY)]


def kruskal(n, items):
    """items: list of (w, u, v) ; returns forest weight."""
    d = L.DSU(n); tot = 0
    for wt, u, v in sorted(items, key=lambda t: -t[0]):
        if d.union(u, v):
            tot += wt
    return tot


def exact_value(Q, labs, w):
    """Exact E[phi_w] (Fraction) over the 18-multiset; w integer list over Q.edges."""
    supp = [i for i in range(Q.m) if w[i] > 0]
    tot = 0
    for lab in labs:
        F = [(w[i], Q.edges[i][0], Q.edges[i][1]) for i in supp if lab[Q.edges[i][0]] == lab[Q.edges[i][1]]]
        tot += 2 * kruskal(Q.n, F) - sum(t[0] for t in F)
    return Fraction(tot, len(labs))


def peel_witness(Q, labs, w):
    """E[w(peel forest)] (Fraction).  Peel: delete lightest retained edges to degree<=2, then lightest per cycle."""
    supp = [i for i in range(Q.m) if w[i] > 0]
    tot = 0
    for lab in labs:
        F = [i for i in supp if lab[Q.edges[i][0]] == lab[Q.edges[i][1]]]
        inc = {}
        for i in F:
            for x in Q.edges[i]:
                inc.setdefault(x, []).append(i)
        dele = set()
        for x, es in inc.items():
            if len(es) > 2:
                es = sorted(es, key=lambda i: (w[i], i))
                dele.update(es[:len(es) - 2])
        K = [i for i in F if i not in dele]
        G = nx.MultiGraph()
        for i in K:
            G.add_edge(*Q.edges[i], key=i)
        keep = sum(w[i] for i in K)
        for comp in nx.connected_components(G):
            sub = G.subgraph(comp)
            if sub.number_of_edges() >= sub.number_of_nodes():   # a cycle (max deg 2 => exactly one)
                keep -= min(w[k] for _, _, k in sub.edges(keys=True))
        tot += keep
    return Fraction(tot, len(labs))


def colourings(Q, GX, GY, rng, k, exhaustive_cap=0):
    """k random proper colouring pairs; or all pairs (mod S4 on each shore) if the product <= cap."""
    if exhaustive_cap:
        AX = L.all_colourings(Q.X, GX, limit=exhaustive_cap + 1)
        AY = L.all_colourings(Q.Y, GY, limit=exhaustive_cap + 1)
        if len(AX) * len(AY) <= exhaustive_cap:
            return [(a, b) for a in AX for b in AY], True
    out = []
    for _ in range(k):
        cX = L.colour(Q.X, GX, rng); cY = L.colour(Q.Y, GY, rng)
        assert cX is not None and cY is not None
        out.append((cX, cY))
    return out, False


def check_proper(edges, c):
    for u, v in edges:
        assert c[u] != c[v]


def evaluate(Q, w, law, rng, k=6, exhaustive_cap=0, peel=False):
    """Returns dict: min/max exact ratio over colourings, witness colouring, peel ratio at min."""
    GX, GY = pair_graphs(Q, w, law)
    W = sum(w)
    cols, exh = colourings(Q, GX, GY, rng, k, exhaustive_cap)
    best = None
    for cX, cY in cols:
        check_proper(GX, cX); check_proper(GY, cY)
        labs = labels18(Q, cX, cY)
        r = exact_value(Q, labs, w) / W
        if best is None or r < best[0]:
            best = (r, cX, cY, labs)
    res = {"min": best[0], "ncol": len(cols), "exhaustive": exh, "cX": best[1], "cY": best[2]}
    if peel:
        res["peel"] = peel_witness(Q, best[3], w) / W
    return res


def worst_H_fixed(Q, labs, supp_eids):
    """Exact fixed-law beta restricted to the support (LP with exact lower law and exact H upper)."""
    S = Sub(Q, supp_eids)
    group = [(lab, Fraction(1, len(labs))) for lab in labs]
    out = L.beta_lp(S, [group], max_iter=200)
    H = [S.qid[i] for i in out.get("H", [])] if out.get("H") else None
    return out["lower"], out["upper"], H


# ------------------------------------------------------------------ supports & weights

def random_subquartic_support(Q, rng, p=1.0):
    deg = [0] * Q.n; S = []
    order = list(range(Q.m)); rng.shuffle(order)
    for i in order:
        u, v = Q.edges[i]
        if rng.random() <= p and deg[u] < 4 and deg[v] < 4:
            S.append(i); deg[u] += 1; deg[v] += 1
    return S


def weights_on(Q, S, rng, mode):
    w = [0] * Q.m
    for i in S:
        if mode == "unit":
            w[i] = 1
        elif mode == "rand":
            w[i] = rng.randint(1, 20)
        elif mode == "heavytail":
            w[i] = rng.choice([1, 1, 1, 2, 3, 5, 8, 13, 50])
    return w


def quad_from_nx(G, name=""):
    G = nx.convert_node_labels_to_integers(G)
    ok, emb = nx.check_planarity(G)
    assert ok
    rot = [list(emb.neighbors_cw_order(v)) for v in range(len(G))]
    return L.Quad(rot, name)
