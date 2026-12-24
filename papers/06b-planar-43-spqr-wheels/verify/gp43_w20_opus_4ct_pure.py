#!/usr/bin/env python3
"""Wave 20A (Opus), Goal 2: can the 18 fixed 4CT partitions (Wave 5D / 14D), reweighted, conditioned and
averaged over ALL proper colouring pairs (c_X of T, c_Y of T*), realise the pure boundary states of a
cubic -qc4 atom leaf M(T) - v_{e*}?

For a simple plane triangulation T, Q = Q(T) has X = V(T), Y = F(T).  A colouring pair (c_X, c_Y) with
c_X proper on T and c_Y proper on T* and one of the 18 partitions (pairing P_X of the 4 X-colours, pairing
P_Y of the 4 Y-colours, polarity) gives a 2-colouring of V(Q).  We collect EVERY 2-colouring arising this
way ("4CT colourings"), keep those whose mono subgraph is a forest (valid tours), and solve, for each pure
leaf state s, the exact LP
        max z  s.t.  law on valid 4CT colourings in state s,  Pr[mono e] >= z/3 for every internal Q-edge e.
z* >= 1 <=> state s is realisable by reweighted 4CT colourings at load <= 2/3.  For comparison we also
solve the same LP over ALL valid colourings (the true J-perfection value).

Also reported: the exact boundary-pattern distribution of the 18 partitions for one fixed colouring pair.
"""
import os
import sys
import json
from fractions import Fraction as F
from itertools import permutations, product
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w20_opus_lib as W          # noqa: E402
import gp43_w13_opus_4port_lib as L13  # noqa: E402  (read-only)

PAIRINGS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]


def proper_colourings(n, adj):
    """All proper 4-colourings with vertex 0 -> 0 and the first vertex coloured differently -> 1, etc.
    (colour-permutation canonical form: colours appear in order of first use)."""
    order = list(range(n))
    out = []
    col = [-1] * n

    def rec(i, used):
        if i == n:
            out.append(tuple(col)); return
        v = order[i]
        bad = {col[u] for u in adj[v] if col[u] >= 0}
        for c in range(min(used + 1, 4)):
            if c not in bad:
                col[v] = c
                rec(i + 1, max(used, c + 1))
                col[v] = -1
    rec(0, 0)
    return out


def all_perms(cols):
    out = set()
    for c in cols:
        for p in permutations(range(4)):
            out.add(tuple(p[x] for x in c))
    return sorted(out)


def build(P):
    n, nf = P.n, len(P.faces)
    adjX = [set() for _ in range(n)]
    for u, v in P.edges:
        adjX[u].add(v); adjX[v].add(u)
    adjY = [set() for _ in range(nf)]
    for e in range(len(P.edges)):
        f1, f2 = P.face_of[2 * e], P.face_of[2 * e + 1]
        adjY[f1].add(f2); adjY[f2].add(f1)
    return adjX, adjY


def fourct_colourings(P):
    adjX, adjY = build(P)
    cX = proper_colourings(P.n, adjX)            # canonical up to colour permutation
    cY = all_perms(proper_colourings(len(P.faces), adjY))   # all, so relative colour choices are covered
    S = set()
    for a in cX:
        for b in cY:
            for PX, PY, pol in product(PAIRINGS, PAIRINGS, (0, 1)):
                bx = [1 if a[x] in PX[0] else 0 for x in range(P.n)]
                by = [(1 if b[y] in PY[0] else 0) ^ pol for y in range(len(P.faces))]
                bits = bx + by
                if bits[0]:
                    bits = [1 - t for t in bits]
                S.add(tuple(bits))
    return np.array(sorted(S), dtype=np.uint8), len(cX), len(cY)


def pattern_distribution(P, es):
    """Boundary-pattern law of the 18 partitions for one fixed colouring pair."""
    adjX, adjY = build(P)
    a = proper_colourings(P.n, adjX)[0]
    b = proper_colourings(len(P.faces), adjY)[0]
    u, Lq, v, Rq = P.efaces[es]
    cnt = {}
    for PX, PY, pol in product(PAIRINGS, PAIRINGS, (0, 1)):
        bit = {}
        for q in (u, v):
            bit[q] = 1 if a[q] in PX[0] else 0
        for q in (Lq, Rq):
            y = q - P.n
            bit[q] = (1 if b[y] in PY[0] else 0) ^ pol
        x_same = bit[u] == bit[v]; y_same = bit[Lq] == bit[Rq]
        if x_same and y_same:
            key = 'monoface(invalid)' if bit[u] == bit[Lq] else 'four-port'
        elif x_same:
            key = 'odd corner in Y (x1=x2, y1!=y2)'
        elif y_same:
            key = 'odd corner in X (x1!=x2, y1=y2)'
        else:
            key = 'opposite pair (x1!=x2, y1!=y2)'
        cnt[key] = cnt.get(key, 0) + F(1, 18)
    return {k: str(v) for k, v in cnt.items()}


def lp_states(P, es, bits):
    A = np.array([a for a, _ in P.Qedges]); B = np.array([b for _, b in P.Qedges])
    mono = bits[:, A] == bits[:, B]
    lab = W.components_vec(P.nQ, P.Qedges, bits, mono)
    forest = mono.sum(axis=1) == P.nQ - W._count_distinct(lab)
    bits, mono, lab = bits[forest], mono[forest], lab[forest]
    st = W.leaf_states(P, es, bits, lab)
    out = {}
    for s in range(7):
        sel = st == s
        if not sel.any():
            out[L13.STATE_NAMES[s]] = 'no column'; continue
        feats, coefs = W.leaf_features(P, es, bits[sel], mono[sel], [])
        z, _ = W.exact_max_z(None, feats, coefs)
        out[L13.STATE_NAMES[s]] = z
    return out, int(forest.sum())


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    report = []
    for n in range(4, nmax + 1):
        for gi, line in enumerate(W.plantri_lines('-a', n)):
            P = W.from_plantri(line)
            assert all(len(f) == 3 for f in P.faces)
            bits4, ncx, ncy = fourct_colourings(P)
            full = None
            if P.nQ <= 22:
                fb, fm, fl = W.valid_colourings(P)
                full = fb
            for es in range(len(P.edges)):
                r4, nv4 = lp_states(P, es, bits4)
                rf, nvf = lp_states(P, es, full) if full is not None else (None, None)
                worst4 = min((z for z in r4.values() if not isinstance(z, str)), default=None)
                fail4 = [s for s, z in r4.items() if isinstance(z, str) or z < 1]
                row = dict(n=n, graph=gi, plantri=line.split()[1], estar=list(P.edges[es]),
                           n4ct_colourings=int(len(bits4)), n4ct_valid=nv4, nvalid_all=nvf,
                           z4ct={k: str(v) for k, v in r4.items()},
                           zall={k: str(v) for k, v in rf.items()} if rf else None,
                           fourct_fails=fail4)
                if gi == 0 and es == 0:
                    row['pattern_law_18'] = pattern_distribution(P, es)
                report.append(row)
                print(f'n={n} T#{gi} e*={P.edges[es]} 4CT-colourings={len(bits4)} valid={nv4}/{nvf} '
                      f'4CT-fails={fail4} min z*(4CT)={worst4}', flush=True)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'notes', 'grand_prize_43',
                       'wave20_opus_4ct_pure.json')
    with open(out, 'w') as fh:
        json.dump(report, fh, indent=1)
    tot = len(report); bad = sum(1 for r in report if r['fourct_fails'])
    print(f'SUMMARY: {bad}/{tot} (T, e*) leaves have some pure state NOT realisable by reweighted 4CT colourings')


if __name__ == '__main__':
    main()
