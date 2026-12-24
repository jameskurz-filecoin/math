#!/usr/bin/env python3
"""Wave 30A (Opus): end-to-end exact CPC(1/3) on explicit graphs whose SPQR tree has an ALL-VIRTUAL R-node with
10-12 edges (outside Wave 22D Theorem E**), independent of every interface lemma.
Gamma = skeleton with every edge subdivided sd times (each skeleton edge becomes an S-node), so the skeleton is an
all-virtual R-node.  Exhaustive forest 2-colourings of Q + exact LP (Wave 20A certify_min_t), exactly as
gp43_w22d_opus_e2e.py (imported read-only).
Usage: e2e.py <skeleton: W5 | W6 | oct | T6 | cube> [sd]"""
import os, sys, time
import numpy as np
import networkx as nx
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w20_opus_lib as W       # noqa: E402
import gp43_w22d_opus_e2e as E22    # noqa: E402

SK = {
    'W5': [(0, i) for i in range(1, 6)] + [(i, i % 5 + 1) for i in range(1, 6)],
    'W6': [(0, i) for i in range(1, 7)] + [(i, i % 6 + 1) for i in range(1, 7)],
    'oct': [(a, b) for a in range(6) for b in range(a + 1, 6) if {a, b} not in ({0, 5}, {1, 3}, {2, 4})],
    'T6': None,
    'cube': [(a, b) for a in range(8) for b in range(a + 1, 8) if bin(a ^ b).count('1') == 1],
}

def skeleton_edges(name):
    if name == 'T6':
        P = W.from_plantri('6 bcdef,afec,abed,ace,adcbf,aeb')
        return list(P.edges)
    return SK[name]

def build(name, sd):
    G = nx.Graph(); cnt = [0]
    for u, v in skeleton_edges(name):
        prev = ('v', u)
        for _ in range(sd):
            w = ('s', cnt[0]); cnt[0] += 1
            G.add_edge(prev, w); prev = w
        G.add_edge(prev, ('v', v))
    return G

def main():
    name = sys.argv[1]; sd = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    G = build(name, sd)
    assert nx.is_biconnected(G)
    H = nx.Graph(skeleton_edges(name))
    assert nx.node_connectivity(H) >= 3 and nx.check_planarity(H)[0]
    G = nx.relabel_nodes(G, {v: i for i, v in enumerate(sorted(G.nodes(), key=str))})
    P = E22.plane_from_nx(G)
    print(name, 'sd', sd, 'Gamma: n', P.n, 'm', len(P.edges), 'nQ', P.nQ, flush=True)
    t0 = time.time()
    nQ = P.nQ; free = nQ - 1
    A = np.array([a for a, _ in P.Qedges]); B = np.array([b for _, b in P.Qedges])
    keep = []
    CH = 1 << 18
    for start in range(0, 1 << free, CH):
        idx = np.arange(start, min(start + CH, 1 << free), dtype=np.int64)
        bits = np.zeros((len(idx), nQ), dtype=np.uint8)
        for j in range(free):
            bits[:, j + 1] = (idx >> j) & 1
        mono = bits[:, A] == bits[:, B]
        lab = W.components_vec(nQ, P.Qedges, bits, mono)
        ok = mono.sum(axis=1) == nQ - W._count_distinct(lab)
        keep.append(mono[ok])
    mono = np.vstack(keep)
    print('forest colourings (tours)', mono.shape[0], f'{time.time()-t0:.0f}s', flush=True)
    st = np.zeros(mono.shape[0], dtype=np.int64)
    feats = mono.astype(np.int64)
    K = feats.shape[1]
    eq = [([1] + [0] * 9, None, F(1))]
    ub = []
    for k in range(K):
        uc = [0] * K; uc[k] = -1
        ub.append((None, uc, -F(1, 3), 1))
    kind, val = W.certify_min_t(st, feats, eq, ub)
    print(name, 'sd', sd, 'CPC(1/3):', 'PASS (exact witness, t* = 0)' if kind == 'pass' else f'{kind} t* = {val}',
          f'{time.time()-t0:.0f}s', flush=True)

if __name__ == '__main__':
    main()
