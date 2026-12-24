#!/usr/bin/env python3
"""Wave 21B (Opus): adversarial test of the FIXED-X-PAIRING (per-P) statement (exact integers).

For an X-pairing P = {B, B^c} put
    ex_P(H) = sum_{A in C(4,2)} [6 cyc(H[X_B u Y_A]) + 6 cyc(H[X_{B^c} u Y_A])] - 3|E(H)|
            = 6 * sum_{(R,sigma)} cyc(H cap F_{P,R,sigma}) - 3|E(H)|,           ex(H) = (1/3) sum_P ex_P(H).
Conjecture per-P:  ex_P(H) <= 0 for every P (and every T-saturated H, on irreducible cores).
Simulated annealing over (H, Kempe moves on c_Y in M*, Kempe moves on c_X in T, diagonal flips with
re-colouring), maximising max_P ex_P.  Reports the best value, and whether it exceeds the CB value.
Usage: python3 gp43_w21b_opus_perP_adv.py SRC SEED NCASES STEPS   (SRC = QC4FILE | tri:N | poly:N)
Env:   MAXDEG (default 4; Y-degree cap), BIPY=1 (start c_Y from a 2-colouring when M* is bipartite)
"""
import os, sys, random, math, itertools, collections
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import gp43_w5_opus_4ct_lib as L
import gp43_w16_opus_corr_lib as C
from gp43_w21b_opus_bicolour import get_source

PB = [[0 if c in P[0] else 1 for c in range(4)] for P in C.PAIRINGS]


def adjacency(nodes, edges):
    adj = {v: [] for v in nodes}
    for a, b in edges:
        adj[a].append(b); adj[b].append(a)
    return adj


def kempe(col, adj, v, other):
    a, b = col[v], other
    if a == b: return
    comp = {v}; st = [v]
    while st:
        u = st.pop()
        for w in adj[u]:
            if w not in comp and col[w] in (a, b):
                comp.add(w); st.append(w)
    for u in comp:
        col[u] = b if col[u] == a else a


def exP_all(Q, st, cX, cY):
    """returns [ex_P for P in 0..2]."""
    h = sum(len(xs) for xs in st.values()); out = []
    for P in range(3):
        sx = {x: PB[P][cX[x]] for x in Q.X}; tot = 0
        for R in range(3):
            for sig in (0, 1):
                d = C.DSU(Q.n)
                for y, xs in st.items():
                    b = PB[R][cY[y]] ^ sig
                    ms = [x for x in xs if sx[x] == b]
                    for x in ms[1:]:
                        if not d.union(ms[0], x): tot += 1
        out.append(6 * tot - 3 * h)
    return out


def run_case(Q, rng, steps):
    cq = C.CQ(Q); cq.set_triangulation({y: rng.randrange(8) for y in Q.Y})
    TE = cq.T_edges(); adjX = adjacency(Q.X, TE); adjY = adjacency(Q.Y, Q.MY)
    cX = L.colour(Q.X, TE, rng); cY = L.colour(Q.Y, Q.MY, rng)
    if os.environ.get("BIPY"):
        import networkx as nx
        G = nx.Graph(); G.add_nodes_from(Q.Y); G.add_edges_from(Q.MY)
        if nx.is_bipartite(G):
            bc = nx.bipartite.color(G); cY = {y: bc[y] for y in Q.Y}
    opts = {y: C.compatible_states(cq, y) for y in Q.Y}
    st = {y: rng.choice(opts[y]) for y in Q.Y}
    def val():
        if not any(len(xs) >= 2 for xs in st.values()): return (-10 ** 9, -10 ** 9)
        e = exP_all(Q, st, cX, cY); return (max(e), sum(e) // 3)
    cur = val(); best = cur; bestwit = None
    for it in range(steps):
        T = 4.0 * (1 - it / steps) + 0.05
        r = rng.random()
        if r < 0.15:
            sX = dict(cX); kempe(cX, adjX, rng.choice(Q.X), rng.randrange(4)); undo = ("x", sX)
        elif r < 0.35:
            sY = dict(cY); kempe(cY, adjY, rng.choice(Q.Y), rng.randrange(4)); undo = ("y", sY)
        else:
            y = rng.choice(Q.Y); undo = ("h", y, st[y]); st[y] = rng.choice(opts[y])
        v = val()
        if v[0] >= cur[0] or rng.random() < math.exp((v[0] - cur[0]) / T):
            cur = v
            if v[0] > best[0]:
                best = v; bestwit = (dict(st), dict(cX), dict(cY))
        else:
            if undo[0] == "x": cX.clear(); cX.update(undo[1])
            elif undo[0] == "y": cY.clear(); cY.update(undo[1])
            else: st[undo[1]] = undo[2]
    assert C.proper(TE, cX) and C.proper(Q.MY, cY)
    nfull = sum(1 for y, xs in (bestwit[0].items() if bestwit else []) if len(xs) >= 4)
    return best, nfull, bestwit, cq


def main():
    src, seed, ncases, steps = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    maxdeg = int(os.environ.get("MAXDEG", "4"))
    rng = random.Random(seed); get = get_source(src, rng)
    best = None; hist = collections.Counter(); done = 0
    while done < ncases:
        Q = get()
        if max(len(Q.rot[y]) for y in Q.Y) > maxdeg or not Q.is_irreducible() and not os.environ.get("NONCORE"):
            continue
        (b, exb), nf, wit, cq = run_case(Q, rng, steps)
        done += 1; hist[b] += 1
        if best is None or b > best[0]:
            best = (b, exb, nf, Q.n)
            if b > 0:
                print("VIOLATION", src, "n", Q.n, "max ex_P", b, "ex", exb, "rot", Q.rot, "wit", wit,
                      "chords", cq.chords, flush=True)
    print(f"DONE {src} seed={seed} cases={done} steps={steps} max_P ex_P={best[0]} (CB ex there {best[1]}, "
          f"full quads {best[2]}, n={best[3]}); hist={sorted(hist.items(), reverse=True)[:6]}", flush=True)


if __name__ == "__main__":
    main()
