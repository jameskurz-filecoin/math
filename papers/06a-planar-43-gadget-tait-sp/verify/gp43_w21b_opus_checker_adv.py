#!/usr/bin/env python3
"""Wave 21B (Opus): adversarial c_Y (and H) on the checkerboard cores Q = radial(radial(K)) (exact integers).

Wave 16D evaluated the checkerboard cores with 4-6 RANDOM c_Y only.  Here c_Y is driven by Kempe moves on M*
to MAXIMISE ex (H = Q, and separately over T-compatible H), with the canonical (T, c_X) of Proposition 7.1
(T-diagonal = the K-edge in every face, V_0 -> 0, V_2 -> 2, K-faces -> 1).  Also reports, for the maximiser,
the K-part  sum_A cyc(K[Y_A])  (the quantity that must stay small).
Usage: python3 gp43_w21b_opus_checker_adv.py NK GI STEPS SEED [HMODE=full|climb]
"""
import os, sys, random, math
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault("CHECKERBOARD", "1")
import networkx as nx
import gp43_w5_opus_4ct_lib as L
import gp43_w16_opus_corr_lib as C
import gp43_w16_opus_corr_b2prime as B
from gp43_w21b_opus_perP_adv import adjacency, kempe
from gp43_w21b_opus_perR_adv import ex_beta  # noqa: F401  (kept for cross-checks)

PB = [[0 if c in P[0] else 1 for c in range(4)] for P in C.PAIRINGS]


def build(nK, gi):
    rotK = L.plantri(["-qc3"], nK)[gi]
    M = B.radial_of(rotK)
    Q = B.radial_of([list(r) for r in M.rot])
    cq = C.CQ(Q)
    Kg = nx.Graph(); Kg.add_edges_from((u, v) for u in range(len(rotK)) for v in rotK[u])
    bip = nx.bipartite.color(Kg)
    side = {v: M.side[v] for v in range(M.n)}
    cX = {x: ((0 if bip[x] == 0 else 2) if side[x] == 0 else 1) for x in Q.X}
    cq.set_triangulation({y: (0 if side[c[0]] == 0 else 1) for y, c in cq.corners.items()})
    assert C.proper(cq.T_edges(), cX) and Q.is_irreducible()
    return Q, cq, cX, side


def total_ex(Q, st, cX, cY):
    h = sum(len(xs) for xs in st.values()); S = 0
    for P in range(3):
        sx = {x: PB[P][cX[x]] for x in Q.X}
        for R in range(3):
            for sig in (0, 1):
                d = C.DSU(Q.n)
                for y, xs in st.items():
                    b = PB[R][cY[y]] ^ sig
                    ms = [x for x in xs if sx[x] == b]
                    for x in ms[1:]:
                        if not d.union(ms[0], x): S += 1
    return 2 * S - 3 * h


def kpart(Q, cq, cX, cY, side):
    """sum over the 6 Y-pairs A of cyc(K[Y_A]) (K-edges = the T-diagonals between K-vertices)."""
    import itertools
    tot = 0
    for A in itertools.combinations(range(4), 2):
        d = C.DSU(Q.n); c = 0
        for y in Q.Y:
            if cY[y] in A:
                u, v = cq.chords[y][0]
                if not d.union(u, v): c += 1
        tot += c
    return tot


def main():
    nK, gi, steps, seed = map(int, sys.argv[1:5]); hmode = sys.argv[5] if len(sys.argv) > 5 else "full"
    rng = random.Random(seed)
    Q, cq, cX, side = build(nK, gi)
    adjY = adjacency(Q.Y, Q.MY)
    cY = L.colour(Q.Y, Q.MY, rng)
    full = {y: tuple(sorted(cq.corners[y])) for y in Q.Y}
    opts = {y: C.compatible_states(cq, y) for y in Q.Y}
    st = dict(full)
    cur = total_ex(Q, st, cX, cY); best = (cur, kpart(Q, cq, cX, cY, side)); start = cur
    for it in range(steps):
        T = 6.0 * (1 - it / steps) + 0.1
        if hmode == "climb" and rng.random() < 0.5:
            y = rng.choice(Q.Y); undo = ("h", y, st[y]); st[y] = rng.choice(opts[y])
            if not any(len(xs) >= 2 for xs in st.values()):
                st[y] = undo[2]; continue
        else:
            save = dict(cY); kempe(cY, adjY, rng.choice(Q.Y), rng.randrange(4)); undo = ("y", save)
        v = total_ex(Q, st, cX, cY)
        if v >= cur or rng.random() < math.exp((v - cur) / T):
            cur = v
            if v > best[0]:
                best = (v, kpart(Q, cq, cX, cY, side))
        else:
            if undo[0] == "y": cY.clear(); cY.update(undo[1])
            else: st[undo[1]] = undo[2]
    assert C.proper(Q.MY, cY)
    print(f"checkerboard K=qc3_{nK}[{gi}] Q n={Q.n} m={Q.m} mode={hmode}: random-cY ex={start}  "
          f"adversarial max ex={best[0]}  (sum_A cyc K[Y_A] there = {best[1]})", flush=True)


if __name__ == "__main__":
    main()
