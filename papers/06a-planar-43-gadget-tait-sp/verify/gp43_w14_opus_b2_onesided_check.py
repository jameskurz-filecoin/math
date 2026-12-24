#!/usr/bin/env python3
"""Wave 14D (Opus): numerical audit of Corollary S (one-shore-subcubic supports).
Q irreducible (-qc4), w >= 0 with every Y-vertex of support degree <= 3 (X-degrees unbounded).
Law: T = any triangulation of M containing the triangle/edge on N_w(y) inside each face f_y,
c_X = any proper 4-colouring of T, c_Y = any proper 4-colouring of M*.  Claim: E[phi_w] >= W/3, and
indeed the fixed law has beta >= 1/3 on every sub-support (exact LP).  Also runs the same law with
support degree 4 allowed on Y, to show the hypothesis matters."""
import os, sys, random, collections, time
from fractions import Fraction
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w5_opus_4ct_lib as L
import gp43_w10_opus_planar43_t2_lib as T2


def tri_polygon(poly, must, rng):
    """Chords of a random triangulation of the polygon 'poly' (cyclic list) that contains every chord
    joining two cyclically consecutive 'must' corners (hence the triangle/edge on 'must')."""
    d = len(poly); chords = []
    def rand_tri(sub):                       # sub: path whose closing side sub[-1]-sub[0] is present
        if len(sub) <= 3: return
        k = rng.randrange(1, len(sub) - 1)
        if k > 1: chords.append((sub[0], sub[k])); rand_tri(sub[:k + 1])
        if k < len(sub) - 2: chords.append((sub[k], sub[-1])); rand_tri(sub[k:])
    idx = [i for i, x in enumerate(poly) if x in must]
    if len(idx) <= 1:
        rand_tri(list(poly))
    else:
        m = len(idx)
        if m >= 4:                                   # inner must-polygon also needs a triangulation
            rand_tri([poly[i] for i in idx])
        for a in range(m if m > 2 else 2):
            i, j = idx[a % m], idx[(a + 1) % m]
            arc = [poly[(i + t) % d] for t in range(((j - i) % d) + 1)]
            if len(arc) >= 3:
                if not (m == 2 and a == 1) and (j - i) % d not in (1, d - 1):
                    chords.append((arc[0], arc[-1]))
                rand_tri(arc)
    return {(min(a, b), max(a, b)) for a, b in chords}


def law(Q, w, rng):
    chords = set()
    for y in Q.Y:
        poly = Q.rot[y]
        must = {x for x in poly if w[Q.eidx(y, x)] > 0}
        chords |= tri_polygon(poly, must, rng)
    GX = sorted(set(Q.MX) | chords)
    assert len(GX) == 3 * len(Q.X) - 6, ("not a triangulation", len(GX), 3 * len(Q.X) - 6)
    cX = L.colour(Q.X, GX, rng); cY = L.colour(Q.Y, Q.MY, rng)
    for a, b in GX: assert cX[a] != cX[b]
    return GX, cX, cY


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    ns = [int(x) for x in (sys.argv[2] if len(sys.argv) > 2 else "12,14,16,18,20").split(",")]
    stat = collections.Counter(); mins = {}
    t0 = time.time()
    for n in ns:
        rots = L.plantri(["-qc4"], n)
        for gi in rng.sample(range(len(rots)), min(12, len(rots))):
            Q = L.Quad(rots[gi], f"qc4_{n}_{gi}")
            for side in (0, 1):
                if side == 1:   # swap shores by relabelling: use the same graph but treat X as Y
                    Q = L.Quad([list(r) for r in Q.rot[1:]] and rots[gi], Q.name)  # same; we swap via side choice below
                for cap in (3, 4):
                    for trial in range(3):
                        Ys = Q.Y if side == 0 else Q.X
                        w = [0] * Q.m
                        for y in Ys:
                            nb = list(Q.rot[y]); rng.shuffle(nb)
                            k = rng.choice([1, 2, 3, cap, cap])
                            for x in nb[:min(k, cap)]:
                                w[Q.eidx(y, x)] = rng.choice([1, 1, 2, 3, 7])
                        if side == 1:
                            # roles swapped: build law with X<->Y swapped by mirrored quad object
                            continue
                        GX, cX, cY = law(Q, w, rng)
                        labs = T2.labels18(Q, cX, cY)
                        W = sum(w)
                        r = T2.exact_value(Q, labs, w) / W
                        supp = [i for i in range(Q.m) if w[i] > 0]
                        lo, up, H = T2.worst_H_fixed(Q, labs, supp)
                        key = f"cap{cap}"
                        stat[key] += 1
                        if key not in mins or up < mins[key][0]:
                            mins[key] = (up, Q.name, str(r))
                        if cap == 3:
                            assert r >= Fraction(1, 3) and up >= Fraction(1, 3), ("COROLLARY S VIOLATED", Q.name, r, up)
    print(dict(stat), {k: (str(v[0]), float(v[0]), v[1]) for k, v in mins.items()}, f"[{time.time()-t0:.0f}s]")
