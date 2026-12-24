#!/usr/bin/env python3
"""Wave 20A (Opus): explicit prime (R-rooted, 2|2-free) planar 4-port blocks that are NOT J-perfect.

Gamma_k = K4 with one edge e (adjacent to the reference edge e*) replaced by a path of k edges ('S') or a
bundle of k parallel edges ('P').  Y_k = M(Gamma_k) - v_{e*} is a prime block (no 2|2 split; checked below by
brute force on the closure).  We compute, exactly, the best internal-load bound for every pure state and
report the first k at which some pure two-port state needs internal load > 2/3.

Two independent code paths:
  (A) Q-side: forest 2-colourings of the radial graph (gp43_w20_opus_lib);
  (B) G-side: Wave 13A's GF(2) open-tour enumeration of the block + Wave 13A's exact TourLP.
Both return exact Fractions; they must agree.
"""
import os
import sys
import json
from fractions import Fraction as F
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w20_opus_lib as W          # noqa: E402
import gp43_w13_opus_4port_lib as L13  # noqa: E402  (read-only)


def qside(P, es):
    bits, mono, lab = W.valid_colourings(P)
    st = W.leaf_states(P, es, bits, lab)
    out = {}
    for s in range(7):
        sel = st == s
        feats, coefs = W.leaf_features(P, es, bits[sel], mono[sel], [])
        z, _ = W.exact_max_z(None, feats, coefs)
        out[s] = z            # z >= 1  <=>  state s realisable alone with every internal load <= 2/3
    return out


def block_of(P, es):
    nG, Ged = P.medial()
    rot_x = list(P.ecorners[es])
    return L13.block_from_graph(nG, Ged, rot_x, es, 'Y')


def gside(B):
    st, use = L13.tour_arrays(B)
    out = {}
    for s in range(7):
        idx = np.nonzero(st == s)[0]
        lp = L13.TourLP(st[idx], use[idx], 1)
        lp.add('eq', state_coef=[1] * 10, b=1)
        for e in range(use.shape[1]):
            uc = [0] * use.shape[1]; uc[e] = 1
            lp.add('ub', use_coef=uc, zcoef=[F(1, 3)], b=1)   # load_e <= 1 - z/3
        lp.add('ub', zcoef=[1], b=3)
        lp.cz = [F(-1)]
        r = lp.solve_exact()
        out[s] = -r['obj']
    return out


def has_22_split(B):
    """Brute force: does the closure B + x have a 4-edge cut delta(S), x notin S, S c V(B), with exactly two
    ports leaving S?  (Wave 13A Lemma 6 definition of a 2|2 split.)"""
    n = B.n
    pc = [0] * n
    for p in B.ports:
        pc[p] += 1
    for mask in range(1, (1 << n) - 1):
        inner = sum(1 for u, v in B.edges if ((mask >> u) & 1) != ((mask >> v) & 1))
        ports_in = sum(pc[v] for v in range(n) if (mask >> v) & 1)
        if ports_in == 2 and inner == 2:
            return True
    return False


def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    base = W.K4()
    es = 0
    rep = []
    for kind, e in (('S', 2), ('P', 2), ('S', 3), ('P', 1)):
        for k in range(1, K + 1):
            P = base if k == 1 else W.substitute(base, e, kind, k)
            B = block_of(P, es)
            split = has_22_split(B) if B.n <= 22 else None
            a = qside(P, es)
            b = gside(B) if len(B.edges) <= 40 else None
            if b is not None:
                assert a == b, (kind, e, k, a, b)
            worst = min(a[s] for s in range(7))
            ws = [L13.STATE_NAMES[s] for s in range(7) if a[s] == worst]
            row = dict(kind=kind, edge=list(base.edges[e]), k=k, block_vertices=B.n, prime=(split is False),
                       zstar={L13.STATE_NAMES[s]: str(a[s]) for s in range(7)}, worst=str(worst),
                       worst_states=ws, gside_agrees=b is not None,
                       J_perfect=all(a[s] >= 1 for s in range(7)))
            rep.append(row)
            print(kind, base.edges[e], 'k=%d' % k, '|Y|=%d' % B.n, 'prime' if split is False else 'SPLIT',
                  'J-perfect' if row['J_perfect'] else 'NOT J-perfect', 'worst z*=%s on %s' % (worst, ws),
                  '(G-side agrees)' if b is not None else '')
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'notes', 'grand_prize_43',
                       'wave20_opus_22_counterexample.json')
    with open(out, 'w') as fh:
        json.dump(rep, fh, indent=1)


if __name__ == '__main__':
    main()
