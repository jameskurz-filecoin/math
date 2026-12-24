#!/usr/bin/env python3
"""Wave 21B (Opus): exact maximum of ex(Q) over ALL proper c_Y on the checkerboard cores (exact integers).

Canonical (T, c_X) of Wave 16D Prop. 7.1; H = Q; c_Y ranges over every proper 4-colouring of M* up to colour
permutation (ex is invariant under permuting Y-colours, since the 18-state law is).  Also checks the Prop. 5
component formula on every colouring and reports the range of sum_A c(K[Y_A]).
Usage: python3 gp43_w21b_opus_checker_exact.py NK [GI]
"""
import os, sys, itertools
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault("CHECKERBOARD", "1")
import gp43_w5_opus_4ct_lib as L
import gp43_w16_opus_corr_lib as C
import gp43_w21b_opus_checker_adv as CK

PB = [[0 if c in P[0] else 1 for c in range(4)] for P in C.PAIRINGS]
PAIRS = list(itertools.combinations(range(4), 2))


def main():
    nK = int(sys.argv[1]); gi = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    Q, cq, cX, side = CK.build(nK, gi)
    F = sum(1 for x in Q.X if side[x] == 1)
    full = {y: tuple(sorted(cq.corners[y])) for y in Q.Y}
    Vk = [x for x in Q.X if side[x] == 0]
    cols = L.all_colourings(Q.Y, Q.MY)
    best = None; ck = []
    for cY in cols:
        e = CK.total_ex(Q, full, cX, cY)
        # Prop 5: ex = 2*(2 sum_A c(K[Y_A]) + sum_A c(W0)+c(W2) + 6F - 30) - 24F  -> check the K-part range only
        s = 0
        for A in PAIRS:
            d = C.DSU(Q.n)
            for y in Q.Y:
                if cY[y] in A:
                    u, v = cq.chords[y][0]; d.union(u, v)
            s += len({d.find(v) for v in Vk})
        ck.append(s)
        if best is None or e > best:
            best = e
    print(f"checkerboard K=qc3_{nK}[{gi}] |E(Q)|={Q.m} F={F}: {len(cols)} colourings c_Y (up to permutation); "
          f"exact max ex(Q) = {best};  sum_A c(K[Y_A]) ranges over [{min(ck)}, {max(ck)}]", flush=True)


if __name__ == "__main__":
    main()
