#!/usr/bin/env python3
"""Wave 14D (Opus): large-n and low-genus stress of the gadget-Tait proof checker.
  mode 'big'  : random triangulations n_X in [80, 250], random/Kempe colourings, all support modes.
  mode 'eul'  : Eulerian triangulations from plantri -b (given file of planar codes), 3-colourings and
                near-3-colourings (low gem genus = the adversarial regime for Tait-type bounds)."""
import os, sys, random, collections, time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w14_opus_b2_lib as B
import gp43_w14_opus_b2_proof_check as C
import gp43_w14_opus_b2_proof_stress as S
W10 = B.W

if __name__ == "__main__":
    mode, seed, ntr = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed); stat = collections.Counter(); worst = -10 ** 9; egs = collections.Counter()
    t0 = time.time()
    rots = None
    if mode == "eul":
        rots = W10.read_planar_code(open(sys.argv[4], "rb").read())
    for t in range(ntr):
        if mode == "big":
            n = rng.randrange(80, 251)
            T = W10.Tri(W10.random_triangulation(n, rng)); c = W10.random_colouring(T, rng)
            c = W10.kempe_shake(T, c, rng, rng.randrange(0, 200))
        else:
            T = W10.Tri(rng.choice(rots))
            c3 = None
            for cc in T.colourings(limit=200):
                if max(cc) <= 2: c3 = cc; break
            c = list(c3)
            vs = list(range(T.n)); rng.shuffle(vs)
            for x in vs[:rng.randrange(0, 4)]:
                if all(c[w] != 3 for w in T.adj[x]): c[x] = 3
            c = W10.kempe_shake(T, c, rng, rng.randrange(0, 4))
        g = B.Gem(T, c); egs[g.eg] += 1
        md = rng.choice(["random", "indep", "small", "near", "pairs", "y2heavy", "near", "small"])
        R, Wd = S.support(g, rng, md)
        r = C.check(g, R, Wd, rng)
        stat[md] += 1
        if "rhs5" in r:
            stat["full"] += 1; worst = max(worst, r["exact"])
    print(f"{mode} seed={seed} {dict(stat)} worst_exact={worst} eg_hist={dict(sorted(egs.items()))} [{time.time()-t0:.0f}s]", flush=True)
