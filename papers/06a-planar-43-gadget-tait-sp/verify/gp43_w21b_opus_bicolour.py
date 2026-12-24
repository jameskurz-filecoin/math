#!/usr/bin/env python3
"""Wave 21B (Opus): the 36-term bicolour decomposition of the correlated-bit law (exact integers).

IDENTITY (proved in the report, re-checked here on every instance):
    sum_{18 states s} cyc(H cap F_s) = sum_{B in C(4,2) X-colour pairs} sum_{A in C(4,2) Y-colour pairs}
                                         cyc(H[X_B u Y_A]),
because F_s cap H is the disjoint union of H[X_B u Y_A] and H[X_{B^c} u Y_{A^c}], and (s -> (B,A) on
side 0 / (B^c,A^c) on side 1) hits every one of the 36 pairs exactly once.  Each edge xy of H lies in
exactly 9 of the 36 subgraphs, so CB  <=>  sum_{A,B} [6 cyc(H_AB) - |E(H_AB)|] <= 0.

Partial averages tested (each is a sufficient condition for CB if it held for every choice):
    per-B  : for each X-pair B,  w_B := sum_A [6 cyc(H_AB) - |E(H_AB)|] <= 0
    per-A  : for each Y-pair A,  w^A := sum_B [6 cyc(H_AB) - |E(H_AB)|] <= 0
    per-P  : for each X-pairing P={B,B^c},  w_B + w_{B^c} <= 0
    per-R  : for each Y-pairing R={A,A^c},  w^A + w^{A^c} <= 0
Hill-climb maximises each statistic over T-compatible H (and optionally Kempe moves on c_Y).
Usage: python3 gp43_w21b_opus_bicolour.py SRC SEED NCASES STEPS     (SRC = QC4FILE | tri:N | poly:N)
"""
import os, sys, random, itertools, collections
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import gp43_w5_opus_4ct_lib as L
import gp43_w16_opus_corr_lib as C

PAIRS = list(itertools.combinations(range(4), 2))       # 6 colour pairs


def cyc_sub(Q, st, cX, cY, B, A):
    """cyc(H[X_B u Y_A]) via the contracted form: each y in Y_A joins its H-corners coloured in B."""
    d = C.DSU(Q.n); c = 0
    for y, xs in st.items():
        if cY[y] not in A: continue
        ms = [x for x in xs if cX[x] in B]
        for x in ms[1:]:
            if not d.union(ms[0], x): c += 1
    return c


def table(Q, st, cX, cY):
    """W[B][A] = 6 cyc(H_AB) - |E(H_AB)|  (integers)."""
    W = {}
    for B in PAIRS:
        for A in PAIRS:
            e = sum(1 for y, xs in st.items() if cY[y] in A for x in xs if cX[x] in B)
            W[(B, A)] = 6 * cyc_sub(Q, st, cX, cY, B, A) - e
    return W


def stats(W):
    wB = {B: sum(W[(B, A)] for A in PAIRS) for B in PAIRS}
    wA = {A: sum(W[(B, A)] for B in PAIRS) for A in PAIRS}
    comp = lambda p: tuple(sorted(set(range(4)) - set(p)))
    return {"total": sum(W.values()),
            "perB": max(wB.values()), "perA": max(wA.values()),
            "perP": max(wB[B] + wB[comp(B)] for B in PAIRS),
            "perR": max(wA[A] + wA[comp(A)] for A in PAIRS)}


def check_identity(Q, st, cX, cY, W):
    labs = C.labelings(Q, cX, cY)
    h = sum(len(xs) for xs in st.values())
    S = 0
    for lab in labs:
        d = C.DSU(Q.n)
        for y, xs in st.items():
            ms = [x for x in xs if lab[x] == lab[y]]
            for x in ms[1:]:
                if not d.union(ms[0], x): S += 1
    # 2S - 3h = ex ;  sum W = 6 * S36 - 9h with S36 = S  =>  sum W = 3 * ex
    assert sum(W.values()) == 3 * (2 * S - 3 * h), (sum(W.values()), 2 * S - 3 * h)


def get_source(src, rng):
    if src.startswith("radfile:"):
        # radial graphs of the plane graphs stored (planar code) in a file
        import gp43_w16_opus_corr_b2prime as B
        G = L.read_planar_code(open(src[8:], "rb").read())
        return lambda: B.radial_of(G[rng.randrange(len(G))])
    if ":" in src:
        import gp43_w16_opus_corr_b2prime as B
        kind, nT = src.split(":"); nT = int(nT)
        G = L.plantri(["-m3"] if kind == "tri" else ["-pc3m3"], nT)
        return lambda: B.radial_of(G[rng.randrange(len(G))])
    rots = L.read_planar_code(open(src, "rb").read())
    def get():
        Q = L.Quad(rots[rng.randrange(len(rots))])
        return C.swap_sides(Q) if rng.random() < 0.5 else Q
    return get


def main():
    src, seed, ncases, steps = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    maxdeg = int(os.environ.get("MAXDEG", "4"))
    rng = random.Random(seed)
    get = get_source(src, rng)
    keys = ["total", "perP", "perR", "perB", "perA"]
    best = {k: None for k in keys}; done = 0
    while done < ncases:
        Q = get()
        if max(len(Q.rot[y]) for y in Q.Y) > maxdeg:
            continue
        cq = C.CQ(Q); cq.set_triangulation({y: rng.randrange(8) for y in Q.Y})
        cX = L.colour(Q.X, cq.T_edges(), rng); cY = L.colour(Q.Y, Q.MY, rng)
        opts = {y: C.compatible_states(cq, y) for y in Q.Y}
        full = {y: tuple(sorted(cq.corners[y])) for y in Q.Y}
        check_identity(Q, full, cX, cY, table(Q, full, cX, cY))
        for k in keys:
            st = {y: rng.choice(opts[y]) for y in Q.Y}
            ok = lambda: any(len(xs) >= 2 for xs in st.values())
            cur = stats(table(Q, st, cX, cY))[k] if ok() else -10 ** 9; bb = cur
            for it in range(steps):
                y = rng.choice(Q.Y); old = st[y]; st[y] = rng.choice(opts[y])
                v = stats(table(Q, st, cX, cY))[k] if ok() else -10 ** 9
                if v >= cur or rng.random() < 0.03:
                    cur = v; bb = max(bb, v)
                else:
                    st[y] = old
            best[k] = bb if best[k] is None else max(best[k], bb)
        done += 1
    print(f"DONE {src} seed={seed} cases={done} steps={steps} max over H of: " +
          " ".join(f"{k}={best[k]}" for k in keys) + "   (total = 3*ex; target <= 0)", flush=True)


if __name__ == "__main__":
    main()
