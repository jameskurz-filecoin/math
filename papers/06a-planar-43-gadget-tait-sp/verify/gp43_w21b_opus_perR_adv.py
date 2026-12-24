#!/usr/bin/env python3
"""Wave 21B (Opus): is the sigma-averaged, FIXED-Y-pairing statement true?  (exact integers)

For a fixed Y-pairing R, the Y-bits are beta(y) = [c_Y(y) in block 1 of R].  beta arises from a proper
c_Y iff both classes beta^{-1}(0), beta^{-1}(1) induce bipartite subgraphs of M*.  Define
    ex_beta(H) = 6 * sum_{P, sigma} cyc(J_{P, beta xor sigma}) - 3|E(H)|,
so ex(H) = (1/3) sum_R ex_{beta_R}(H).  Annealing jointly over T-compatible H and valid beta (flip moves
checked for bipartiteness), maximising ex_beta.  If max > 0 the averaging over R is indispensable.
Usage: python3 gp43_w21b_opus_perR_adv.py QC4FILE|tri:N SEED NCASES STEPS
"""
import os, sys, random, collections
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import gp43_w5_opus_4ct_lib as L
import gp43_w16_opus_corr_lib as C

PB = [[0 if c in P[0] else 1 for c in range(4)] for P in C.PAIRINGS]


ARB = bool(int(os.environ.get("ARB", "0")))   # ARB=1: drop the bipartite-class condition (arbitrary beta)


def bip_ok(Y, adj, beta):
    if ARB:
        return True
    col = {}
    for s in Y:
        if s in col: continue
        col[s] = 0; st = [s]
        while st:
            u = st.pop()
            for v in adj[u]:
                if beta[v] != beta[u]: continue
                if v not in col:
                    col[v] = 1 - col[u]; st.append(v)
                elif col[v] == col[u]:
                    return False
    return True


def ex_beta(Q, cX, beta, st):
    h = sum(len(xs) for xs in st.values()); tot = 0
    for P in range(3):
        sx = {x: PB[P][cX[x]] for x in Q.X}
        for sig in (0, 1):
            d = C.DSU(Q.n); c = 0
            for y, xs in st.items():
                b = beta[y] ^ sig
                ms = [x for x in xs if sx[x] == b]
                for x in ms[1:]:
                    if not d.union(ms[0], x): c += 1
            tot += c
    return 6 * tot - 3 * h


def run_case(Q, rng, steps):
    cq = C.CQ(Q)
    cq.set_triangulation({y: rng.randrange(8) for y in Q.Y})
    cX = L.colour(Q.X, cq.T_edges(), rng)
    adj = collections.defaultdict(set)
    for a, b in Q.MY:
        adj[a].add(b); adj[b].add(a)
    cY = L.colour(Q.Y, Q.MY, rng)
    beta = {y: (1 if cY[y] >= 2 else 0) for y in Q.Y}
    assert bip_ok(Q.Y, adj, beta)
    opts = {y: C.compatible_states(cq, y) for y in Q.Y}
    st = {y: rng.choice(opts[y]) for y in Q.Y}
    nonempty = lambda: any(len(xs) >= 2 for xs in st.values())
    cur = ex_beta(Q, cX, beta, st) if nonempty() else -10 ** 9
    best = cur; wit = None
    for it in range(steps):
        T = 3.0 * (1 - it / steps) + 0.05
        y = rng.choice(Q.Y)
        if rng.random() < 0.35:
            beta[y] ^= 1
            if not bip_ok(Q.Y, adj, beta):
                beta[y] ^= 1; continue
            undo = ("b", y)
        else:
            undo = ("h", y, st[y]); st[y] = rng.choice(opts[y])
        v = ex_beta(Q, cX, beta, st) if nonempty() else -10 ** 9
        if v >= cur or rng.random() < pow(2.718, (v - cur) / T):
            cur = v
            if v > best:
                best = v; wit = (dict(beta), dict(st))
        else:
            if undo[0] == "b": beta[y] ^= 1
            else: st[y] = undo[2]
    nfull = sum(1 for y, xs in (wit[1].items() if wit else []) if len(xs) == 4)
    return best, nfull


def main():
    src, seed, ncases, steps = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed)
    if src.startswith("tri:") or src.startswith("poly:"):
        # tri:N  radial graphs Q(T) of plane triangulations (every Y-face a triangle: Gadget-Tait setting)
        # poly:N radial graphs of 3-connected plane graphs (plantri -pc3m3; Y-faces of mixed degree)
        import gp43_w16_opus_corr_b2prime as B
        kind, nT = src.split(":"); nT = int(nT)
        tris = L.plantri(["-m3"] if kind == "tri" else ["-pc3m3"], nT)
        def get():
            return B.radial_of(tris[rng.randrange(len(tris))])
    else:
        rots = L.read_planar_code(open(src, "rb").read())
        def get():
            Q = L.Quad(rots[rng.randrange(len(rots))])
            return C.swap_sides(Q) if rng.random() < 0.5 else Q
    best = None; hist = collections.Counter(); done = 0
    while done < ncases:
        Q = get()
        if max(len(Q.rot[y]) for y in Q.Y) > 4:
            continue
        b, nf = run_case(Q, rng, steps)
        done += 1; hist[(b, nf)] += 1
        if best is None or b > best[0]:
            best = (b, nf)
    print(f"DONE ARB={int(ARB)} {src} seed={seed} cases={done} steps={steps} max ex_beta={best[0]} (full quads in witness {best[1]}); "
          f"top: {sorted(hist.items(), reverse=True)[:6]}", flush=True)


if __name__ == "__main__":
    main()
