#!/usr/bin/env python3
"""Wave 22D (Opus): end-to-end exact CPC(1/3) on explicit graphs outside Wave 20A Corollary E
(SPQR trees with >= 2 all-virtual K4 R-nodes), independent of the typed-interface machinery.

Gamma is built as a simple plane graph (networkx planar embedding -> rotation system), Q and all forest
2-colourings are enumerated exhaustively, and the exact LP
     max z  s.t.  a law on tours with every corner of M(Gamma) mono with probability >= z/3
is solved by Wave 20A certify_min_t (min t with mono >= 1/3 - t; exact witness or exact column generation).
CPC(1/3) holds iff t* = 0.

Families (all simple, 2-connected; every K4 R-node all-virtual):
  KK   : K4_A with one edge replaced by K4_B - e (R-R adjacency); every other edge of both K4s subdivided
         once (S-nodes) -> two adjacent all-virtual K4s.
  KSK  : K4_A and K4_B joined in series through an S-node (path) at one edge each, other edges subdivided.
  KK3  : three K4s in an R-R-R path, other edges subdivided.
Usage: e2e.py <family> [subdiv]     (subdiv = number of internal vertices per S-edge, default 1)
"""
import os
import sys
import time
import numpy as np
import networkx as nx

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w20_opus_lib as W   # noqa: E402
from fractions import Fraction as F  # noqa: E402


def plane_from_nx(G):
    ok, emb = nx.check_planarity(G)
    assert ok
    nodes = sorted(G.nodes()); idx = {v: i for i, v in enumerate(nodes)}
    edges = []; eid = {}
    for u, v in G.edges():
        a, b = idx[u], idx[v]
        eid[frozenset((a, b))] = len(edges); edges.append((a, b))
    rot = []
    for v in nodes:
        r = []
        for w in emb.neighbors_cw_order(v):
            e = eid[frozenset((idx[v], idx[w]))]
            r.append(2 * e if edges[e][0] == idx[v] else 2 * e + 1)
        rot.append(r)
    return W.Plane(len(nodes), edges, rot)


def k4_edges(tag):
    vs = [f'{tag}{i}' for i in range(4)]
    return vs, [(vs[i], vs[j]) for i in range(4) for j in range(i + 1, 4)]


def build(family, sd):
    G = nx.Graph()
    cnt = [0]

    def path(u, v):
        prev = u
        for _ in range(sd):
            w = f's{cnt[0]}'; cnt[0] += 1
            G.add_edge(prev, w); prev = w
        G.add_edge(prev, v)
    if family == 'KK':
        A, EA = k4_edges('a'); B, EB = k4_edges('b')
        # identify the virtual edge: (a0,a1) of A is replaced by B - (b0,b1) with b0=a0, b1=a1
        ren = {'b0': 'a0', 'b1': 'a1'}
        for u, v in EA:
            if (u, v) != ('a0', 'a1'):
                path(u, v)
        for u, v in EB:
            if (u, v) != ('b0', 'b1'):
                path(ren.get(u, u), ren.get(v, v))
    elif family == 'KSK':
        A, EA = k4_edges('a'); B, EB = k4_edges('b')
        for u, v in EA:
            if (u, v) != ('a0', 'a1'):
                path(u, v)
        # A's virtual edge (a0,a1) -> series: a0 - m - a1 where the edge m-a1 is B - (b0,b1), b0=m, b1=a1
        G.add_edge('a0', 'mid')
        ren = {'b0': 'mid', 'b1': 'a1'}
        for u, v in EB:
            if (u, v) != ('b0', 'b1'):
                path(ren.get(u, u), ren.get(v, v))
    elif family == 'KK3':
        A, EA = k4_edges('a'); B, EB = k4_edges('b'); C, EC = k4_edges('c')
        for u, v in EA:
            if (u, v) != ('a0', 'a1'):
                path(u, v)
        renB = {'b0': 'a0', 'b1': 'a1'}
        for u, v in EB:
            if (u, v) not in (('b0', 'b1'), ('b2', 'b3')):
                path(renB.get(u, u), renB.get(v, v))
        renC = {'c0': 'b2', 'c1': 'b3'}
        for u, v in EC:
            if (u, v) != ('c0', 'c1'):
                path(renC.get(u, u), renC.get(v, v))
    else:
        raise ValueError(family)
    return G


def main():
    fam = sys.argv[1]; sd = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    G = build(fam, sd)
    assert nx.is_biconnected(G)
    P = plane_from_nx(G)
    print(fam, 'sd', sd, 'Gamma: n', P.n, 'm', len(P.edges), 'nQ', P.nQ, flush=True)
    t0 = time.time()
    # exhaustive forest colourings in chunks
    nQ = P.nQ; free = nQ - 1
    A = np.array([a for a, _ in P.Qedges]); B = np.array([b for _, b in P.Qedges])
    keep_mono = []
    CH = 1 << 18
    for start in range(0, 1 << free, CH):
        idx = np.arange(start, min(start + CH, 1 << free), dtype=np.int64)
        bits = np.zeros((len(idx), nQ), dtype=np.uint8)
        for j in range(free):
            bits[:, j + 1] = (idx >> j) & 1
        mono = bits[:, A] == bits[:, B]
        lab = W.components_vec(nQ, P.Qedges, bits, mono)
        ok = mono.sum(axis=1) == nQ - W._count_distinct(lab)
        keep_mono.append(mono[ok])
    mono = np.vstack(keep_mono)
    print('tours', mono.shape[0], f'{time.time()-t0:.0f}s', flush=True)
    st = np.zeros(mono.shape[0], dtype=np.int64)
    feats = mono.astype(np.int64)
    K = feats.shape[1]
    eq = [([1] + [0] * 9, None, F(1))]
    ub = []
    for k in range(K):
        uc = [0] * K; uc[k] = -1
        ub.append((None, uc, -F(1, 3), 1))
    kind, val = W.certify_min_t(st, feats, eq, ub)
    print(fam, 'CPC(1/3):', 'PASS (exact witness, t* = 0)' if kind == 'pass' else f'{kind} t* = {val}',
          f'{time.time()-t0:.0f}s', flush=True)


if __name__ == '__main__':
    main()
