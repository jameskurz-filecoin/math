#!/usr/bin/env python3
"""Wave 30A (Opus): does the 15-edge obstruction produce a CPC(1/3) failure?
Block X = pentagonal bipyramid B5 with e* = (0,1) and all 14 other edges replaced by children of type T
(T = 'plP': long parallel bundles, family F_pl in frame P -- a concrete graph family; or 'cP': compound K1).
1. exact realisable polytope R_X in frame P (child coordinates of X when it sits in an S-chain) and frame S;
2. contexts (2-terminal pieces closed by a REAL edge e0): S(X, e), P(X, e), S(X, X), P(X, X), S(X, e, e),
   P(X, e, e), and X itself; CPC(1/3) of the whole graph <=> the piece realises some law whose four e0-corners are
   mono with probability >= 1/3 (exact LP: max t s.t. ports >= t; CPC iff t* >= 1/3).
Children of a context: X enters with family R_X in the frame its edge sees (chain -> frame P, bundle -> frame S).
Usage: bip_context.py <T> <out.json>"""
import os, sys, json
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w30a_opus_lib as L          # noqa: E402
import gp43_w22d_opus_poly as PO        # noqa: E402
import gp43_w22d_opus_xlp as XL         # noqa: E402
D = L.D
B5 = '7 bcdef,afgc,abgd,acge,adgf,aegb,bfedc'

def poly(tp, fr):
    r = PO.realisable_polytope(PO.Oracle(tp, fr))
    return [tuple(v) for v in r['vertices']]

def fam(V, fr):
    H = L.H_of_verts(V)
    allow = {'J': any(v[D.U['J']] for v in V), 'RJ': any(v[D.U['RJ']] for v in V), 'EJ': any(v[D.U['EJ']] for v in V)}
    return ('fam', fr, H, allow)

def max_port(tp):
    """exact max t: some realisable law (any states) with all four e*-corners mono with prob >= t."""
    orc = PO.Oracle(tp, 'S')
    n = orc.n
    Aub, bub, Aeq, beq = orc.Aub, list(orc.bub), orc.Aeq, list(orc.beq)
    # port rows: -(port mono) + t <= 0 ; port functionals on the 9 states via orc.M (9 x (n+1))
    rows = []
    for p in D.PORTS:
        r = -sum(int(p[s]) * orc.M[s] for s in range(9))
        rows.append(np.r_[r, [1]])
    Aub2 = np.vstack([np.hstack([Aub, np.zeros((Aub.shape[0], 1), dtype=np.int64)])] + [np.array(rows, dtype=np.int64)])
    bub2 = bub + [F(0)] * 4
    Aeq2 = np.hstack([Aeq, np.zeros((Aeq.shape[0], 1), dtype=np.int64)])
    c = [0] * (n + 1) + [-1]
    r = XL.exact_lp_min(c, Aub2, bub2, Aeq2, beq, fallback=PO.exact_lp_min_slow)
    return None if r[0] != 'opt' else -r[1]

def main():
    T, outp = sys.argv[1], sys.argv[2]
    P = L.W.from_plantri(B5)
    X = L.make(B5, 0, [T] * (len(P.edges) - 1))
    RP = poly(X, 'P'); RS = [tuple(D.rho(list(v))) for v in RP]
    print('R_X frame P vertices:', len(RP), flush=True)
    for v in RP:
        print('   ', {s: str(x) for s, x in zip(D.UST, v) if x}, flush=True)
    rep = dict(T=T, RP=[[str(x) for x in v] for v in RP])
    rep['X_alone_maxport'] = str(max_port(X))
    print('X closed by its own real e*: max port =', rep['X_alone_maxport'], flush=True)
    ctx = {}
    for kind in ('S', 'P'):
        for kids in (['X', 'e'], ['X', 'X'], ['X', 'e', 'e'], ['X', 'X', 'e']):
            k = len(kids)
            Pc = D.cycle_piece(k) if kind == 'S' else D.bundle_piece(k)
            fr = 'P' if kind == 'S' else 'S'
            tau = {e: (fam(RP if fr == 'P' else RS, fr) if t == 'X' else 'e') for e, t in zip(range(1, k + 1), kids)}
            # note: fam(...) with frame fr interprets the vertex list in that frame's coordinates
            tau = {e: (('fam', fr, L.H_of_verts(RP), fam(RP, fr)[3]) if t == 'X' else 'e') for e, t in zip(range(1, k + 1), kids)}
            tp = D.TypedPiece(Pc, 0, tau)
            mp = max_port(tp)
            name = f'{kind}({",".join(kids)})'
            ctx[name] = str(mp)
            print('context', name, 'closed by a real edge: max port =', mp, '(CPC needs >= 1/3)', flush=True)
    rep['contexts'] = ctx
    json.dump(rep, open(outp, 'w'), indent=1)

if __name__ == '__main__':
    main()
