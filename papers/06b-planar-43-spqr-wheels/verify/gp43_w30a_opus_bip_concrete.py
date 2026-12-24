#!/usr/bin/env python3
"""Wave 30A (Opus): the B5 obstruction with CONCRETE compound-P children.
Each child X is an explicit 2-terminal graph (a compound P-node); its exact realisable polytope in frame P is
computed from the explicit graph (all its edges real), then used as the family of all 14 children of B5 at
e* = (0,1) (and (1,5)).  Exact U0..U3 + theta-interval, both frames.
Children:  PSS = P(S2, S2) (two parallel 2-paths);  PSE = P(S2, e);  PSSS = P(S2, S2, S2).
Mode 'face' (default 'full'): use only the face R(X) n {J = EJ = 0} with rail-chord (RJ) four-port columns.  This
is a SUBfamily of the child's true family, so a pass in face mode proves a pass with the real child; it keeps the
column count as small as for K1-typed children (the full mode can need > 50 GB).
Usage: bip_concrete.py <child> <out.json> [full|face]"""
import os, sys, json
import networkx as nx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w30a_opus_lib as L          # noqa: E402
import gp43_w22d_opus_poly as PO        # noqa: E402
import gp43_w22d_opus_e2e as E22        # noqa: E402
D = L.D
B5 = '7 bcdef,afgc,abgd,acge,adgf,aegb,bfedc'

def child_graph(name):
    G = nx.MultiGraph() if False else nx.Graph()
    # terminals 0, 1; e* = (0,1) is added as an edge; parallel paths of length 2 via new vertices
    G.add_edge(0, 1)
    nxt = 2
    paths = {'PSS': [2, 2], 'PSE': [2], 'PSSS': [2, 2, 2]}[name]
    for ln in paths:
        prev = 0
        for _ in range(ln - 1):
            G.add_edge(prev, nxt); prev = nxt; nxt += 1
        G.add_edge(prev, 1)
    return G

def main():
    name, outp = sys.argv[1], sys.argv[2]
    if name == 'PSE':
        # P(S2, e) needs a parallel real edge next to e*: build as multigraph via bundle_piece + subdivision
        P0 = D.bundle_piece(2)                      # e* = 0, children 1, 2 (parallel)
        P = L.W.substitute(P0, 1, 'S', 2)           # child 1 -> 2-path
        es = 0
    else:
        G = child_graph(name)
        P = E22.plane_from_nx(G)
        es = [i for i, e in enumerate(P.edges) if set(e) == {0, 1}][0]
    tp = D.TypedPiece(P, es, {e: 'e' for e in range(len(P.edges)) if e != es})
    V = [tuple(v) for v in PO.realisable_polytope(PO.Oracle(tp, 'P'))['vertices']]
    print(name, 'child polytope (frame P):', len(V), 'vertices', flush=True)
    mode = sys.argv[3] if len(sys.argv) > 3 else 'full'
    allow = {s: any(v[D.U[s]] for v in V) for s in ('J', 'RJ', 'EJ')}
    H = L.H_of_verts(V)
    if mode == 'face':
        H = list(H) + [([0] * 6 + [1, 0, 0], 'eq', 0), ([0] * 8 + [1], 'eq', 0)]
        allow = {'J': False, 'RJ': True, 'EJ': False}
    rep = dict(child=name, mode=mode, child_vertices=[[str(x) for x in v] for v in V])
    PB = L.W.from_plantri(B5)
    for es5 in (0, 5):
        others = [e for e in range(len(PB.edges)) if e != es5]
        tpb = D.TypedPiece(PB, es5, {e: ('fam', 'P', H, allow) for e in others})
        r = {}
        for fr in ('S', 'P'):
            us = [L.test_target(tpb, fr, u) == 'pass' for u in L.U4]
            I = L.theta_interval(tpb, fr)
            r[fr] = dict(U=us, I=L.fmt_I(I))
            if I is None:
                r[fr]['theta_phase1'] = str(L.theta_phase1(tpb, fr))
            r[fr]['U_phase1'] = [str(L.target_phase1(tpb, fr, L.U4[i])) for i in range(4) if not us[i]]
        rep[f'estar{PB.edges[es5]}'] = r
        print(name, 'B5 e*', PB.edges[es5], r, flush=True)
    json.dump(rep, open(outp, 'w'), indent=1)

if __name__ == '__main__':
    main()
