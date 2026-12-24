#!/usr/bin/env python3
"""Wave 20A (Opus), Goal 2 repair: "minor 4CT" colourings for pure leaf states of M(T) - v_{e*}.

Plain 4CT partitions never make a triangle's three X-vertices one colour (Lemma 4CT-0 in the report), which
kills the pure states with an odd face corner.  Repair: 4-colour minors of T at e* = uv.
  (a) T itself                         (c_X on T,       c_Y on T*);
  (b) T/e*  (u, v merged; L, R vanish) (c_X on T/e*,    c_Y on (T/e*)*), then every choice of the bits of L, R;
  (c) T-e*  (L, R merged into a 4-face)(c_X on T - e*,  c_Y on (T - e*)* = T*/e**).
Each colouring pair is pushed through all 18 partitions.  We keep valid (mono-forest) 2-colourings and solve,
for every pure state, the exact LP max z s.t. Pr[mono e] >= z/3 on internal corners (z >= 1 <=> pass).
"""
import os
import sys
import json
from fractions import Fraction as F
from itertools import product
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w20_opus_lib as W                  # noqa: E402
import gp43_w20_opus_4ct_pure as C             # noqa: E402
import gp43_w13_opus_4port_lib as L13          # noqa: E402  (read-only)


def push18(P, cxs, cys, xmap, ymap, free_y=()):
    """cxs: colourings of an X-graph (on 'X-classes'); xmap[x] = class of vertex x.  Same for Y (ymap[f] = class
    or None for faces whose bit is free).  Returns set of 2-colourings (tuples over V(Q), vertex 0 -> 0)."""
    S = set()
    n, nf = P.n, len(P.faces)
    for a in cxs:
        for b in cys:
            for PX, PY, pol in product(C.PAIRINGS, C.PAIRINGS, (0, 1)):
                bx = [1 if a[xmap[x]] in PX[0] else 0 for x in range(n)]
                by = [None if ymap[y] is None else ((1 if b[ymap[y]] in PY[0] else 0) ^ pol) for y in range(nf)]
                frees = [y for y in range(nf) if by[y] is None]
                for fb in product((0, 1), repeat=len(frees)):
                    yy = list(by)
                    for y, t in zip(frees, fb):
                        yy[y] = t
                    bits = bx + yy
                    if bits[0]:
                        bits = [1 - t for t in bits]
                    S.add(tuple(bits))
    return S


def gen(P, es):
    n, nf = P.n, len(P.faces)
    adjX, adjY = C.build(P)
    u, v = P.edges[es]
    Lf, Rf = P.face_of[2 * es], P.face_of[2 * es + 1]
    S = set()
    # (a) T
    cX = C.proper_colourings(n, adjX)
    cY = C.all_perms(C.proper_colourings(nf, adjY))
    S |= push18(P, cX, cY, list(range(n)), list(range(nf)))
    # (b) T/e*: merge v into u
    xs = [x for x in range(n) if x != v]; xi = {x: i for i, x in enumerate(xs)}
    xmap = [xi[u] if x == v else xi[x] for x in range(n)]
    adjXc = [set() for _ in xs]
    for a_, b_ in P.edges:
        A, B = xmap[a_], xmap[b_]
        if A != B:
            adjXc[A].add(B); adjXc[B].add(A)
    ys = [y for y in range(nf) if y not in (Lf, Rf)]; yi = {y: i for i, y in enumerate(ys)}
    adjYc = [set() for _ in ys]
    for y in ys:
        for z in adjY[y]:
            if z in yi:
                adjYc[yi[y]].add(yi[z])
    for D in (Lf, Rf):          # the two other neighbours of a vanishing triangle become adjacent
        nb = [z for z in adjY[D] if z not in (Lf, Rf)]
        if len(nb) == 2 and nb[0] != nb[1]:
            adjYc[yi[nb[0]]].add(yi[nb[1]]); adjYc[yi[nb[1]]].add(yi[nb[0]])
    cXb = C.proper_colourings(len(xs), adjXc)
    cYb = C.all_perms(C.proper_colourings(len(ys), adjYc))
    ymap = [None if y in (Lf, Rf) else yi[y] for y in range(nf)]
    S |= push18(P, cXb, cYb, xmap, ymap)
    # (c) T - e*: X-adjacency without uv; merge faces L and R
    adjXd = [set(s) for s in adjX]; adjXd[u].discard(v); adjXd[v].discard(u)
    ys2 = [y for y in range(nf) if y != Rf]; yi2 = {y: i for i, y in enumerate(ys2)}
    ymap2 = [yi2[Lf] if y == Rf else yi2[y] for y in range(nf)]
    adjYd = [set() for _ in ys2]
    for y in range(nf):
        for z in adjY[y]:
            A, B = ymap2[y], ymap2[z]
            if A != B:
                adjYd[A].add(B); adjYd[B].add(A)
    cXc = C.proper_colourings(n, adjXd)
    cYc = C.all_perms(C.proper_colourings(len(ys2), adjYd))
    S |= push18(P, cXc, cYc, list(range(n)), ymap2)
    return np.array(sorted(S), dtype=np.uint8)


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    report = []
    for n in range(4, nmax + 1):
        for gi, line in enumerate(W.plantri_lines('-a', n)):
            P = W.from_plantri(line)
            for es in range(len(P.edges)):
                bits = gen(P, es)
                r, nv = C.lp_states(P, es, bits)
                fails = [s for s, z in r.items() if isinstance(z, str) or z < 1]
                worst = min((z for z in r.values() if not isinstance(z, str)), default=None)
                report.append(dict(n=n, graph=gi, estar=list(P.edges[es]), ncol=int(len(bits)), nvalid=nv,
                                   z={k: str(v) for k, v in r.items()}, fails=fails))
                print(f'n={n} T#{gi} e*={P.edges[es]} minor-4CT colourings={len(bits)} valid={nv} '
                      f'fails={fails} min z*={worst}', flush=True)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'notes', 'grand_prize_43',
                       'wave20_opus_4ct_minor.json')
    with open(out, 'w') as fh:
        json.dump(report, fh, indent=1)
    bad = sum(1 for r in report if r['fails'])
    print(f'SUMMARY: {bad}/{len(report)} leaves have a pure state not realisable by minor-4CT colourings')


if __name__ == '__main__':
    main()
