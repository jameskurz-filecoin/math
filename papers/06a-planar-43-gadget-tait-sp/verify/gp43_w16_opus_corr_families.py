#!/usr/bin/env python3
"""Wave 16D (Opus, session 2): correlated-bit law on the requested adversarial families (exact integers).

Law CB(T): T = M plus a triangulation of every face f_y of M; cX proper on T; cY proper on M*;
the 18 product partitions.  Y-vertices of degree >= 4 have ONE bit shared by all triangles of f_y.
A subgraph H is *T-saturated* if every N_H(y) is empty, a T-edge inside f_y, or the corner set of a
T-polygon (a polygon whose cyclically consecutive corners are T-adjacent; T then triangulates it).
Level sets of w are T-saturated when T is the facewise max-min greedy triangulation (proved in the
report, Lemma 6.1).  ex(H) = 36 E[cyc(H cap F)] - 3|E(H)|; Conjecture CB_inf: ex(H) <= 0 for every
T-saturated H on every irreducible core.

Subcommands
  neck T                  double-hub necklace N_T in the twin model: exact ex(full H) over ALL colourings
  dwheel T SEED STEPS     double wheel with some rim edges removed (min degree 3, reducible): exact + SA
  stress FAMILY SEED NINST STEPS [FILE]
        FAMILY in qc4 (FILE = planar code), thick, neck, nearrad, ring, potts.
        For each instance: random weights -> facewise greedy T(w) -> random colourings;
        (a) exact E[credit_w]/W and max ex over all level sets of w (the actual law);
        (b) simulated annealing over T-saturated H with Kempe moves on cX, cY  (CB_inf test);
        (c) the same annealing over ARBITRARY corner subsets (shows what saturation buys).
"""
import itertools, math, os, random, sys, time
from fractions import Fraction
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import gp43_w5_opus_4ct_lib as L
import gp43_w16_opus_corr_lib as C


# ------------------------------------------------------------------ triangulations of the faces of M

def crosses(a, b):
    (i, j), (k, l) = a, b
    return (i < k < j < l) or (k < i < l < j)


def greedy_face_chords(Q, y, w, rng, avoid=None):
    """Facewise max-min greedy: chords of f_y by decreasing min(w(y x_i), w(y x_j)), kept if
    non-crossing; a second pass completes a triangulation.  'avoid(xa, xb)' -> prefer to skip."""
    c = list(Q.rot[y]); d = len(c)
    if d <= 3:
        return []
    pairs = [(i, j) for i in range(d) for j in range(i + 2, d) if not (i == 0 and j == d - 1)]
    sc = {p: min(w[Q.eidx(y, c[p[0]])], w[Q.eidx(y, c[p[1]])]) for p in pairs}
    tb = {p: rng.random() for p in pairs}
    order = sorted(pairs, key=lambda p: (-sc[p], tb[p]))
    chosen = []
    for rnd in (0, 1):
        for p in order:
            if p in chosen:
                continue
            if rnd == 0 and avoid is not None and avoid(c[p[0]], c[p[1]]):
                continue
            if any(crosses(p, q) for q in chosen):
                continue
            chosen.append(p)
    assert len(chosen) == d - 3
    return [(c[i], c[j]) for i, j in chosen]


class Law:
    def __init__(self, Q, chords):
        self.Q = Q
        self.chords = chords                              # y -> list of chords
        self.TE = sorted({tuple(sorted(e)) for e in Q.MX} | {tuple(sorted(e)) for y in chords for e in chords[y]})
        assert len(self.TE) == 3 * len(Q.X) - 6, "T is not a triangulation (chord duplicates?)"
        self.adj = {}
        for y in Q.Y:
            c = list(Q.rot[y]); d = len(c)
            A = set()
            for i in range(d):
                A.add(frozenset((c[i], c[(i + 1) % d])))
            for e in chords.get(y, []):
                A.add(frozenset(e))
            self.adj[y] = A
        self._states = {}

    def is_tpoly(self, y, S):
        if len(S) < 2:
            return len(S) == 0
        A = self.adj[y]
        if len(S) == 2:
            return frozenset(S) in A
        k = len(S)
        return all(frozenset((S[i], S[(i + 1) % k])) in A for i in range(k))

    def tpoly_states(self, y, cap=4000):
        if y in self._states:
            return self._states[y]
        c = list(self.Q.rot[y]); d = len(c)
        out = [()]
        if d <= 12:
            for r in range(2, d + 1):
                for S in itertools.combinations(c, r):
                    if self.is_tpoly(y, S):
                        out.append(tuple(sorted(S)))
        else:   # random T-polygons (grow triangle sets)
            rng = random.Random(y)
            seen = set(out)
            for _ in range(cap):
                r = rng.randrange(2, d + 1)
                S = tuple(x for x in c if rng.random() < r / d)
                if self.is_tpoly(y, S):
                    seen.add(tuple(sorted(S)))
            out = sorted(seen, key=lambda s: (len(s), s))
        self._states[y] = out
        return out


def arbitrary_states(Q, y):
    c = list(Q.rot[y])
    return [()] + [tuple(sorted(s)) for r in range(2, len(c) + 1) for s in itertools.combinations(c, r)]


def H_ids(Q, st):
    return sorted(Q.eidx(y, x) for y, xs in st.items() for x in xs)


def kempe(nodes, adj, col, rng):
    v = rng.choice(nodes); a = col[v]; b = rng.choice([x for x in range(4) if x != a])
    comp = {v}; stck = [v]
    while stck:
        u = stck.pop()
        for z in adj[u]:
            if z not in comp and col[z] in (a, b):
                comp.add(z); stck.append(z)
    new = dict(col)
    for u in comp:
        new[u] = b if col[u] == a else a
    return new


def adjacency(nodes, edges):
    adj = {v: set() for v in nodes}
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    return adj


def anneal(Q, law, cX, cY, rng, steps, mode, kempe_moves=True, frozenX=None):
    states = (lambda y: law.tpoly_states(y)) if mode == "tpoly" else (lambda y: arbitrary_states(Q, y))
    if mode != "tpoly":
        cache = {}
        def states(y, cache=cache):
            if y not in cache:
                cache[y] = arbitrary_states(Q, y) if len(Q.rot[y]) <= 8 else law.tpoly_states(y)
            return cache[y]
    adjX = adjacency(Q.X, law.TE); adjY = adjacency(Q.Y, Q.MY)
    st = {y: rng.choice(states(y)) for y in Q.Y}
    def val(st, cX, cY):
        H = H_ids(Q, st)
        if not H:
            return -10 ** 9
        return C.ex_true(Q, C.labelings(Q, cX, cY), H)
    cur = val(st, cX, cY); best = cur; brec = None
    for it in range(steps):
        temp = 6.0 * (1 - it / steps) + 0.05
        r = rng.random(); nst, ncX, ncY = st, cX, cY
        if r < 0.7 or not kempe_moves:
            y = rng.choice(Q.Y); nst = dict(st); nst[y] = rng.choice(states(y))
        elif r < 0.85 and frozenX is None:
            ncX = kempe(Q.X, adjX, cX, rng)
        else:
            ncY = kempe(Q.Y, adjY, cY, rng)
        v = val(nst, ncX, ncY)
        if v >= cur or rng.random() < math.exp((v - cur) / temp):
            st, cX, cY, cur = nst, ncX, ncY, v
            if cur > best:
                best = cur; brec = ({y: s for y, s in st.items() if s}, dict(cX), dict(cY))
    return best, brec


def level_sets(w):
    return sorted({x for x in w if x > 0})


def law_report(Q, law, cX, cY, w):
    labs = C.labelings(Q, cX, cY)
    W = sum(w)
    r = C.credit_value(Q, labs, w) / W
    mx = None
    for t in level_sets(w):
        H = [i for i in range(Q.m) if w[i] >= t]
        e = C.ex_true(Q, labs, H)
        mx = e if mx is None else max(mx, e)
    return r, mx


# ------------------------------------------------------------------ families

def necklace_Q(t):
    import gp43_w14_opus_greedy_stress as G
    return G.necklace(t)


def dwheel_Q(t, removed):
    """Double wheel: hubs a=0, b=1, rim y_i = 2+i (ccw).  Rim edges y_i y_{i+1} in 'removed' are deleted,
    merging (a,y_i,y_{i+1}) and (b,y_{i+1},y_i) into the quad (a,y_i,b,y_{i+1})."""
    faces = []
    for i in range(t):
        yi, yj = 2 + i, 2 + (i + 1) % t
        if i in removed:
            faces.append([0, yi, 1, yj])
        else:
            faces.append([0, yi, yj]); faces.append([1, yj, yi])
    return C.radial_quad(t + 2, faces, f"dwheel_{t}_{len(removed)}")


def cq_diag(Q, want):
    """CQ with the diagonal of each 4-face y equal to want[y] (a pair)."""
    cq = C.CQ(Q); ch = {}
    for y, c in cq.corners.items():
        if len(c) == 4:
            p = want.get(y)
            ch[y] = 0 if p is None or set(p) == {c[0], c[2]} else 1
    cq.set_triangulation(ch)
    return cq


def instances(fam, rng, arg=None):
    if fam == "qc4":
        rots = L.read_planar_code(open(arg, "rb").read())
        while True:
            Q0 = L.Quad(rots[rng.randrange(len(rots))], "qc4_%d" % len(rots[0]))
            yield (Q0 if rng.random() < 0.5 else C.swap_sides(Q0)), {}
    elif fam == "thick":
        import gp43_w14_opus_greedy_stress as G
        while True:
            for k, Lk in ((3, 2), (3, 3), (3, 4)):
                Q0 = G.thick(k, Lk)
                yield Q0, {}
                yield C.swap_sides(Q0), {}
    elif fam == "neck":
        while True:
            for t in range(5, 16):
                Q0 = necklace_Q(t)
                yield Q0, {}
                yield C.swap_sides(Q0), {}
    elif fam == "nearrad":
        import gp43_w14_opus_greedy_stress as G
        while True:
            Q0 = G.near_radial(rng.choice([10, 12, 14, 18]), rng.choice([1, 2, 3, 5, 8]), rng)
            yield (Q0 if rng.random() < 0.5 else C.swap_sides(Q0)), {}
    elif fam == "ring":
        import gp43_w5_opus_4ct_construct as R
        while True:
            for H, nm in ((R.theta_hex(), "ring_theta"), (R.hex_patch(1, 3), "ring_1x3"), (R.hex_patch(2, 2), "ring_2x2")):
                Q0, Hv, He = R.build(H, nm)
                yield Q0, {"pre": {v: 0 for v in Hv}}
                Q1 = C.swap_sides(Q0)
                # relabel trap set under the swap permutation
                y0 = Q0.Y[0]; perm = [y0] + [v for v in range(Q0.n) if v != y0]; inv = {v: i for i, v in enumerate(perm)}
                yield Q1, {"pre": {inv[v]: 0 for v in Hv}}
    elif fam == "potts":
        import importlib
        Pm = importlib.import_module("gp43_w8_neon_conjf_triang_and_potts")
        while True:
            for K in (2, 3, 4):
                for fn in ("build_potts_c4_quad", "build_potts_theta3333_irred"):
                    try:
                        out = getattr(Pm, fn)(K)
                    except Exception as ex:
                        continue
                    Q0 = out[0] if isinstance(out, tuple) else out
                    yield Q0, {}
                    yield C.swap_sides(Q0), {}


def random_weights(Q, rng):
    mode = rng.choice(["unit", "rand", "heavy", "sparse"])
    if mode == "unit":
        return [1] * Q.m, mode
    if mode == "rand":
        return [rng.randint(1, 20) for _ in range(Q.m)], mode
    if mode == "heavy":
        return [2 ** rng.randint(0, 10) for _ in range(Q.m)], mode
    return [rng.choice([0, 0, 1, 3, 9]) for _ in range(Q.m)], mode


# ------------------------------------------------------------------ subcommands

def cmd_neck(t):
    Q = necklace_Q(t)                    # X = {a, b, y_i}, Y = {x_i} (degree 4 -> correlated bit)
    a, b = 0, 1
    want = {}
    for y in Q.Y:
        c = list(Q.rot[y]); rim = [x for x in c if x not in (a, b)]
        want[y] = tuple(rim)
    cq = cq_diag(Q, want)
    TE = cq.T_edges()
    cXs = L.all_colourings(Q.X, TE)
    cYs = L.all_colourings(Q.Y, Q.MY)
    H = list(range(Q.m))
    vals = set(); n = 0
    for cX in cXs:
        assert C.proper(TE, cX)
        for cY in cYs:
            assert C.proper(Q.MY, cY)
            e = C.ex_true(Q, C.labelings(Q, cX, cY), H)
            vals.add(e); n += 1
    core = min(len(r) for r in Q.rot) >= 3 and Q.is_irreducible()
    print(f"NECK t={t}: n={Q.n} m={Q.m} core={core} colourings X={len(cXs)} Y={len(cYs)} pairs={n} "
          f"ex(full H) values={sorted(vals)}  predicted 8t-36={8 * t - 36}  "
          f"cX(a)=cX(b) in all: {all(cX[a] == cX[b] for cX in cXs)}", flush=True)


def cmd_dwheel(t, seed, steps):
    rng = random.Random(seed)
    best_all = None
    for trial in range(6):
        # remove rim edges keeping every rim vertex incident to >= 1 kept rim edge
        rem = set()
        for i in rng.sample(range(t), t):
            if i in rem:
                continue
            trial_rem = rem | {i}
            ok = all(((j - 1) % t not in trial_rem) or (j not in trial_rem) for j in range(t))
            if ok:
                rem = trial_rem
        Q = dwheel_Q(t, rem)
        want = {}
        for y in Q.Y:
            c = list(Q.rot[y])
            if len(c) == 4:
                want[y] = tuple(x for x in c if x not in (0, 1))
        cq = cq_diag(Q, want); TE = cq.T_edges()
        mind = min(len(r) for r in Q.rot); irr = Q.is_irreducible()
        chords = {y: cq.chords[y] for y in Q.Y}
        law = Law(Q, chords)
        cXs = L.all_colourings(Q.X, TE, limit=60)
        worst_full = None
        for cX in cXs:
            for _ in range(4):
                cY = L.colour(Q.Y, Q.MY, rng)
                e = C.ex_true(Q, C.labelings(Q, cX, cY), list(range(Q.m)))
                worst_full = e if worst_full is None else max(worst_full, e)
        cX = rng.choice(cXs); cY = L.colour(Q.Y, Q.MY, rng)
        sa, rec = anneal(Q, law, dict(cX), dict(cY), rng, steps, "tpoly")
        print(f"DWHEEL t={t} removed={sorted(rem)} quads={len(rem)} mindeg={mind} irreducible={irr} "
              f"max ex(full H) over {len(cXs)} cX x 4 cY = {worst_full}   SA max ex (T-saturated) = {sa}", flush=True)
        if best_all is None or sa > best_all[0]:
            best_all = (sa, sorted(rem), rec)
    print("DWHEEL BEST", best_all[0], best_all[1], flush=True)


def cmd_stress(fam, seed, ninst, steps, arg):
    rng = random.Random(seed); t0 = time.time()
    agg = {"core": [None, None, None, None, 0], "noncore": [None, None, None, None, 0]}
    for k, (Q, extra) in enumerate(instances(fam, rng, arg)):
        if k >= ninst:
            break
        core = min(len(r) for r in Q.rot) >= 3 and Q.is_irreducible()
        pre = extra.get("pre")
        w, wmode = random_weights(Q, rng)
        if all(x == 0 for x in w):
            w = [1] * Q.m
        avoid = None
        if pre:
            avoid = lambda u, v: (u in pre and v in pre)
        chords = {y: greedy_face_chords(Q, y, w, rng, avoid) for y in Q.Y}
        try:
            law = Law(Q, chords)
        except AssertionError:
            print(f"  skip {Q.name}: chord duplicates (reducible face pair)", flush=True)
            continue
        preX = {x: c for x, c in (pre or {}).items() if x in set(Q.X)}
        cX = L.colour(Q.X, law.TE, rng, pre=preX) if preX else L.colour(Q.X, law.TE, rng)
        if cX is None:
            cX = L.colour(Q.X, law.TE, rng)
        preY = {y: c for y, c in (pre or {}).items() if y in set(Q.Y)}
        cY = L.colour(Q.Y, Q.MY, rng, pre=preY) if preY else L.colour(Q.Y, Q.MY, rng)
        if cY is None:
            cY = L.colour(Q.Y, Q.MY, rng)
        assert C.proper(law.TE, cX) and C.proper(Q.MY, cY)
        r, mxl = law_report(Q, law, cX, cY, w)
        sa_t, rec_t = anneal(Q, law, dict(cX), dict(cY), rng, steps, "tpoly")
        sa_a, _ = anneal(Q, law, dict(cX), dict(cY), rng, steps // 2, "arb")
        key = "core" if core else "noncore"
        A = agg[key]
        A[0] = r if A[0] is None else min(A[0], r)
        A[1] = mxl if A[1] is None else max(A[1], mxl)
        A[2] = sa_t if A[2] is None else max(A[2], sa_t)
        A[3] = sa_a if A[3] is None else max(A[3], sa_a)
        A[4] += 1
        flag = "  <-- CB_inf VIOLATION" if (core and sa_t > 0) else ""
        print(f"  {Q.name:>22} n={Q.n:3d} maxdegY={max(len(Q.rot[y]) for y in Q.Y):2d} core={core!s:5} w={wmode:6} "
              f"E[phi]/W={str(r):>14} (~{float(r):.4f}) max_level_ex={mxl:5d}  SA_sat={sa_t:5d}  SA_arb={sa_a:5d}{flag}",
              flush=True)
        if core and sa_t > 0:
            print("  WITNESS", Q.name, rec_t, flush=True)
    for key, A in agg.items():
        if A[4]:
            print(f"SUMMARY {fam} seed={seed} {key}: instances={A[4]} min E[phi]/W={A[0]} (~{float(A[0]):.4f}) "
                  f"max level-set ex={A[1]} max SA ex T-saturated={A[2]} max SA ex arbitrary={A[3]} [{time.time()-t0:.0f}s]",
                  flush=True)


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "neck":
        cmd_neck(int(sys.argv[2]))
    elif cmd == "dwheel":
        cmd_dwheel(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif cmd == "stress":
        cmd_stress(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]),
                   sys.argv[6] if len(sys.argv) > 6 else None)
