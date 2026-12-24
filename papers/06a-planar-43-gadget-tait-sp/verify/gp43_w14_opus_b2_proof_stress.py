#!/usr/bin/env python3
"""Wave 14D (Opus): adversarial stress of the gadget-Tait proof checker on structured supports.
Modes: random, independent holes, small holes (size<=3), Y2-heavy (eps pointing into R), doubled pairs,
near-complete (1-5% unused), Eulerian near-3-colourings, double wheels, hill-climbed max-excess supports."""
import os, sys, random, collections, time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w14_opus_b2_lib as B
import gp43_w14_opus_b2_proof_check as C
W10 = B.W


def gadj(g):
    adj = [[] for _ in range(g.v)]
    for e in range(g.T.m):
        a, b = g.gE[e]; adj[a].append((b, e)); adj[b].append((a, e))
    return adj


def support(g, rng, mode):
    v = g.v; T = g.T; adj = gadj(g)
    R = set(range(v)); Wd = {}
    if mode == "random":
        return C.random_support(g, rng, rng.choice([0.3, 0.7, 0.95]), rng.choice([0, 0.1, 0.3]))
    if mode in ("indep", "small", "near"):
        O = set(); order = list(range(v)); rng.shuffle(order)
        for y in order:
            if mode == "indep":
                if all(z not in O for z, _ in adj[y]) and rng.random() < 0.8: O.add(y)
            elif mode == "small":
                if y in O or any(z in O for z, _ in adj[y]) or rng.random() > 0.5: continue
                hole = {y}
                for _ in range(rng.randrange(0, 3)):
                    cand = [z for x in hole for z, _ in adj[x] if z not in hole and z not in O
                            and all(u in hole or u not in O for u, _ in adj[z])]
                    if cand: hole.add(rng.choice(cand))
                if all(u in hole or u not in O for x in hole for u, _ in adj[x]): O |= hole
            else:
                if rng.random() < 0.04: O.add(y)
        R -= O
        # some unused become Y2, eps preferring R
        for y in list(O):
            if rng.random() < 0.4:
                es = [e for z, e in adj[y]]
                into = [e for z, e in adj[y] if z in R]
                Wd[y] = rng.choice(into) if into and rng.random() < 0.8 else rng.choice(es)
        return R, Wd
    if mode == "pairs":
        R = {y for y in range(v) if rng.random() < 0.6}
        for y in range(v):
            if y in R or y in Wd: continue
            nb = [(z, e) for z, e in adj[y] if z not in R and z not in Wd]
            if nb and rng.random() < 0.7:
                z, e = rng.choice(nb); Wd[y] = e; Wd[z] = e
        return R, Wd
    if mode == "y2heavy":
        R = {y for y in range(v) if rng.random() < 0.35}
        for y in range(v):
            if y not in R and rng.random() < 0.85:
                into = [e for z, e in adj[y] if z in R]
                Wd[y] = rng.choice(into) if into else rng.choice([e for _, e in adj[y]])
        return R, Wd
    raise ValueError(mode)


def hill(g, rng, steps=150):
    R, Wd = C.random_support(g, rng, 0.8, 0.1)
    if not R: R = {0}
    cur = W10.b2_excess(g.T, g.ep, R, Wd)[0]
    for _ in range(steps):
        y = rng.randrange(g.v); R2 = set(R); W2 = dict(Wd)
        R2.discard(y); W2.pop(y, None)
        st = rng.randrange(5)
        if st == 1: R2.add(y)
        elif st >= 2: W2[y] = g.T.fe[y][st - 2]
        if not R2: continue
        nx = W10.b2_excess(g.T, g.ep, R2, W2)[0]
        if nx >= cur: R, Wd, cur = R2, W2, nx
    return R, Wd


if __name__ == "__main__":
    seed = int(sys.argv[1]); ntr = int(sys.argv[2])
    rng = random.Random(seed); stat = collections.Counter(); worst = collections.defaultdict(lambda: -10**9)
    t0 = time.time()
    modes = ["random", "indep", "small", "near", "pairs", "y2heavy", "hill"]
    for t in range(ntr):
        fam = rng.choice(["rand", "rand", "eul", "wheel"])
        if fam == "rand":
            n = rng.choice([8, 12, 20, 30, 45, 70])
            T = W10.Tri(W10.random_triangulation(n, rng)); c = W10.random_colouring(T, rng)
            c = W10.kempe_shake(T, c, rng, rng.randrange(0, 80))
        elif fam == "eul":
            # Eulerian = double wheel with even rim, or random -b plantri unavailable: use even double wheels + shake
            k = rng.choice([4, 6, 8, 10, 14, 20, 30])
            rot = [[2 + i for i in range(k)], [2 + i for i in reversed(range(k))]]
            for i in range(k):
                rot.append([0, 2 + (i - 1) % k, 1, 2 + (i + 1) % k])
            T = W10.Tri(rot)
            c = [3, 3] + [i % 2 for i in range(k)] if rng.random() < 0.5 else W10.random_colouring(T, rng)
            if rng.random() < 0.5: c = W10.kempe_shake(T, c, rng, rng.randrange(1, 10))
        else:
            k = rng.choice([3, 5, 7, 9, 15, 25])
            rot = [[2 + i for i in range(k)], [2 + i for i in reversed(range(k))]]
            for i in range(k):
                rot.append([0, 2 + (i - 1) % k, 1, 2 + (i + 1) % k])
            T = W10.Tri(rot); c = W10.random_colouring(T, rng)
        g = B.Gem(T, c)
        mode = rng.choice(modes)
        R, Wd = hill(g, rng) if mode == "hill" else support(g, rng, mode)
        r = C.check(g, R, Wd, rng)
        stat[mode] += 1
        if "rhs5" in r:
            stat["full"] += 1
            worst[mode] = max(worst[mode], r["exact"])
    print(f"seed={seed} {dict(stat)} worst_exact={dict(worst)} [{time.time()-t0:.0f}s]", flush=True)
