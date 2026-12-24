#!/usr/bin/env python3
"""Wave 5D (Opus) shared library: 4CT-native product laws on plane quadrangulations.

Objects.
  Q = (X u Y, E) simple plane quadrangulation, given by a rotation system.
  M  = face-diagonal graph on X (join the two X-corners of every 4-face)   -- planar (one chord per face)
  M* = face-diagonal graph on Y                                             -- planar; M* is the plane dual of M
  A product partition is (sX, sY, sigma): side(x) = sX(x), side(y) = sY(y) xor sigma.
  F(p)  = monochromatic edges of partition p.
  credit_w(p) = max over forests T in F(p) of 2 w(T) - w(F(p))   (= w(T*) - w(D*), Kruskal).

Laws.
  mu_face(cX, cY): uniform over the 18 partitions (3 pairings of a 4-colouring cX of M) x
                   (3 pairings of a 4-colouring cY of M*) x (sigma in {0,1}).
  A *group* is a list of (labeling, prob).  beta(groups) = max over mixtures of groups
  (with free forests) of min_e coverage(e), coverage = 2 Pr[e in T] - Pr[e in F].
  By LP duality beta = min over w >= 0 of max over groups of sum_p q_p credit_w(p) / w(E).
  For ONE group (a fixed law), layer-cake makes the worst w an indicator 1_H of a subgraph.

Certificates (all exact, fractions):
  lower: rational mixture of (group, forest-tuple) columns, exact min coverage;
  upper: integer weights w (or a subgraph H) with exact max over groups of credit.
"""
import itertools, math, os, random, subprocess, sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

PLANTRI = "/tmp/plantri_dl/plantri55/plantri"
PAIRINGS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]


# ------------------------------------------------------------------ plantri / plane graphs

def read_planar_code(data):
    out, i = [], 0
    if data.startswith(b">>planar_code<<"):
        i = len(b">>planar_code<<")
    while i < len(data):
        n = data[i]; i += 1
        rot = []
        for _ in range(n):
            nb = []
            while data[i] != 0:
                nb.append(data[i] - 1); i += 1
            i += 1
            rot.append(nb)
        out.append(rot)
    return out


def plantri(args, n):
    data = subprocess.run([PLANTRI] + args + [str(n)], capture_output=True).stdout
    return read_planar_code(data)


def faces_of(rot):
    n = len(rot)
    idx = {(u, v): k for u in range(n) for k, v in enumerate(rot[u])}
    seen, faces = set(), []
    for u in range(n):
        for v in rot[u]:
            if (u, v) in seen:
                continue
            f, a, b = [], u, v
            while (a, b) not in seen:
                seen.add((a, b)); f.append(a)
                k = idx[(b, a)]
                c = rot[b][(k - 1) % len(rot[b])]
                a, b = b, c
            faces.append(f)
    return faces


class Quad:
    """Simple plane quadrangulation with X/Y sides, faces, M and M*."""

    def __init__(self, rot, name=""):
        self.rot = [list(r) for r in rot]
        self.name = name
        n = self.n = len(rot)
        self.edges = sorted({(min(u, v), max(u, v)) for u in range(n) for v in rot[u]})
        self.eid = {e: i for i, e in enumerate(self.edges)}
        self.m = len(self.edges)
        assert self.m == 2 * n - 4, (name, n, self.m)
        side = [-1] * n; side[0] = 0; st = [0]
        while st:
            u = st.pop()
            for v in rot[u]:
                if side[v] < 0:
                    side[v] = 1 - side[u]; st.append(v)
                assert side[v] != side[u], "not bipartite"
        self.side = side
        self.X = [v for v in range(n) if side[v] == 0]
        self.Y = [v for v in range(n) if side[v] == 1]
        self.faces = faces_of(rot)
        assert all(len(f) == 4 for f in self.faces) and len(self.faces) == n - 2
        MX, MY = set(), set()
        for f in self.faces:
            a, b, c, d = f
            p, q = (a, c), (b, d)
            if side[a] == 1:
                p, q = q, p
            MX.add((min(p), max(p))); MY.add((min(q), max(q)))
        self.MX, self.MY = sorted(MX), sorted(MY)

    def eidx(self, u, v):
        return self.eid[(min(u, v), max(u, v))]

    def four_cycles(self):
        """All 4-cycles as frozensets of vertices; returns (facial, nonfacial)."""
        adj = [set(r) for r in self.rot]
        cyc = set()
        for a in range(self.n):
            for b, d in itertools.combinations(sorted(adj[a]), 2):
                for c in adj[b] & adj[d]:
                    if c != a:
                        cyc.add(frozenset((a, b, c, d)))
        fac = {frozenset(f) for f in self.faces}
        return [c for c in cyc if c in fac], [c for c in cyc if c not in fac]

    def is_irreducible(self):
        """plantri -qc4 property: min degree >= 3 and every 4-cycle is a face."""
        return min(len(r) for r in self.rot) >= 3 and not self.four_cycles()[1]


# ------------------------------------------------------------------ colourings

def colour(nodes, edges, rng=None, pre=None, avoid=None, tries=200):
    """Proper 4-colouring of a planar graph by randomized DSatur backtracking.
    pre: dict of fixed colours.  avoid: dict v -> set of forbidden colours."""
    rng = rng or random.Random(0)
    adj = {v: set() for v in nodes}
    for u, v in edges:
        if u != v:
            adj[u].add(v); adj[v].add(u)
    pre = dict(pre or {}); avoid = avoid or {}
    for attempt in range(tries):
        col = dict(pre)
        order_noise = {v: rng.random() for v in nodes}
        sys.setrecursionlimit(10000)
        budget = [20000]

        def pick():
            best, bk = None, None
            for v in nodes:
                if v in col:
                    continue
                used = {col[u] for u in adj[v] if u in col} | avoid.get(v, set())
                key = (len(used), len(adj[v]), order_noise[v])
                if bk is None or key > bk:
                    best, bk = v, key
            return best

        def rec():
            budget[0] -= 1
            if budget[0] < 0:
                return False
            v = pick()
            if v is None:
                return True
            used = {col[u] for u in adj[v] if u in col} | avoid.get(v, set())
            cs = [c for c in range(4) if c not in used]
            rng.shuffle(cs)
            for c in cs:
                col[v] = c
                if rec():
                    return True
                del col[v]
            return False
        if rec():
            return col
    return None


def all_colourings(nodes, edges, limit=None):
    """All proper 4-colourings up to permutation of colours (canonical: first-occurrence order)."""
    nodes = list(nodes)
    adj = {v: set() for v in nodes}
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    # order by BFS for pruning
    order, seen = [], set()
    for s in sorted(nodes, key=lambda v: -len(adj[v])):
        if s in seen:
            continue
        q = [s]; seen.add(s)
        while q:
            u = q.pop(0); order.append(u)
            for w in sorted(adj[u], key=lambda v: -len(adj[v])):
                if w not in seen:
                    seen.add(w); q.append(w)
    out, col = [], {}

    def rec(i, k):
        if limit and len(out) >= limit:
            return
        if i == len(order):
            out.append(dict(col)); return
        v = order[i]
        used = {col[u] for u in adj[v] if u in col}
        for c in range(min(4, k + 1)):
            if c not in used:
                col[v] = c
                rec(i + 1, max(k, c + 1))
                del col[v]
    rec(0, 0)
    return out


def splits_of(colouring):
    """The 3 bipartitions induced by the pairings of a 4-colouring: list of dict v->0/1."""
    return [{v: (0 if c in P[0] else 1) for v, c in colouring.items()} for P in PAIRINGS]


def product_group(Q, cX, cY):
    """mu_face style group: 18 labelings, prob 1/18 each."""
    labs = []
    for sX in splits_of(cX):
        for sY in splits_of(cY):
            for sig in (0, 1):
                lab = [0] * Q.n
                for x in Q.X: lab[x] = sX[x]
                for y in Q.Y: lab[y] = sY[y] ^ sig
                labs.append(tuple(lab))
    return [(l, Fraction(1, 18)) for l in labs]


# ------------------------------------------------------------------ credit / forests

class DSU:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, a):
        while self.p[a] != a:
            self.p[a] = self.p[self.p[a]]; a = self.p[a]
        return a

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        self.p[a] = b; return True


def mono(Q, lab):
    return [i for i, (u, v) in enumerate(Q.edges) if lab[u] == lab[v]]


def max_forest(Q, lab, w):
    """Kruskal max-weight forest inside F(lab); returns list of edge ids (only w>0 edges)."""
    F = [i for i in mono(Q, lab) if w[i] > 0]
    F.sort(key=lambda i: -w[i])
    d = DSU(Q.n); T = []
    for i in F:
        u, v = Q.edges[i]
        if d.union(u, v):
            T.append(i)
    return T


def credit(Q, lab, w):
    F = mono(Q, lab)
    T = max_forest(Q, lab, w)
    return 2 * sum(w[i] for i in T) - sum(w[i] for i in F)


def rank_sub(Q, eids):
    d = DSU(Q.n); r = 0
    for i in eids:
        u, v = Q.edges[i]
        if d.union(u, v):
            r += 1
    return r


def group_ratio_on_H(Q, group, H):
    """Exact sum_p q_p (2 rank(F_p cap H) - |F_p cap H|) / |H|  (unweighted, layer-cake core)."""
    Hs = set(H); tot = Fraction(0)
    for lab, q in group:
        FH = [i for i in mono(Q, lab) if i in Hs]
        tot += q * (2 * rank_sub(Q, FH) - len(FH))
    return tot / len(Hs)


def group_value(Q, group, w):
    return sum(q * credit(Q, lab, w) for lab, q in group)


# ------------------------------------------------------------------ LP: beta over mixtures of groups

def column(Q, group, w):
    """Best forest per partition of the group under w; returns coverage vector (Fractions)."""
    a = [Fraction(0)] * Q.m
    for lab, q in group:
        for i in mono(Q, lab):
            a[i] -= q
        for i in max_forest(Q, lab, w):
            a[i] += 2 * q
    return a


def beta_lp(Q, groups, max_iter=300, tol=1e-10, exact=True, seed=0):
    """max over laws on (group, forest-tuple) columns of min_e coverage.
    Returns dict with float value, exact lower (law) and exact upper (integer weights)."""
    rng = random.Random(seed)
    m = Q.m
    cols, colg = [], []
    seen = set()

    def add(g, w):
        a = column(Q, groups[g], w)
        key = (g, tuple(a))
        if key not in seen:
            seen.add(key); cols.append(a); colg.append(g); return True
        return False
    for g in range(len(groups)):
        add(g, [1.0] * m)
        add(g, [rng.random() for _ in range(m)])
    val = None
    for it in range(max_iter):
        k = len(cols)
        A = np.array([[float(x) for x in a] for a in cols]).T  # m x k
        c = np.zeros(k + 1); c[k] = -1.0
        Aub = np.hstack([-A, np.ones((m, 1))])
        Aeq = np.zeros((1, k + 1)); Aeq[0, :k] = 1.0
        res = linprog(c, A_ub=Aub, b_ub=np.zeros(m), A_eq=Aeq, b_eq=[1.0],
                      bounds=[(0, None)] * k + [(None, None)], method="highs")
        lam, t = res.x[:k], res.x[k]
        w = np.maximum(-res.ineqlin.marginals, 0.0)
        w = w / w.sum() if w.sum() > 0 else np.ones(m) / m
        # pricing
        best, bg = -1e9, None
        for g in range(len(groups)):
            v = float(group_value(Q, [(l, float(q)) for l, q in groups[g]], list(w)))
            if v > best:
                best, bg = v, g
        val = t
        if best <= t + tol:
            break
        added = add(bg, list(w))
        # also add a perturbed column for robustness
        add(bg, list(w + 1e-7 * np.array([rng.random() for _ in range(m)])))
        if not added:
            break
    out = {"float": float(val), "iters": it + 1, "ncols": len(cols)}
    if not exact:
        out["w"] = list(w)
        return out
    # exact lower bound: rationalize lambda
    D = 10 ** 9
    # clip tiny negative solver noise to 0 so the rounded vector is a genuine probability law
    lamq = [Fraction(max(0, int(round(x * D))), D) for x in lam]
    s = sum(lamq)
    assert s > 0
    lamq = [x / s for x in lamq]
    assert all(x >= 0 for x in lamq) and sum(lamq) == 1
    cov = [sum(lamq[j] * cols[j][e] for j in range(len(cols)) if lamq[j]) for e in range(m)]
    out["lower"] = min(cov)
    out["law"] = [(colg[j], lamq[j]) for j in range(len(cols)) if lamq[j]]
    # exact upper bound: integer weights from dual
    iw = integer_weights(w)
    up = max(group_value(Q, gr, iw) for gr in groups) / Fraction(sum(iw))
    out["upper"] = up
    out["w_int"] = iw
    if len(groups) == 1:
        # layer cake: best level set of w is an exact subgraph certificate
        bestH, bestr = None, None
        for th in sorted(set(w)):
            if th <= 1e-12:
                continue
            H = [i for i in range(m) if w[i] >= th - 1e-12]
            r = group_ratio_on_H(Q, groups[0], H)
            if bestr is None or r < bestr:
                bestr, bestH = r, H
        out["H"] = bestH; out["H_ratio"] = bestr
        out["upper"] = min(out["upper"], bestr)
    # tighten lower bound by exact re-solve if near-tight
    if out["upper"] - out["lower"] > 0 and out["upper"] - out["lower"] < Fraction(1, 10 ** 5):
        ex = exact_resolve(cols, lam, m)
        if ex is not None and ex[1] > out["lower"]:
            out["lower"] = ex[1]
    return out


def integer_weights(w, denom=2000):
    fr = [Fraction(float(x)).limit_denominator(denom) for x in w]
    Lc = 1
    for f in fr:
        Lc = Lc * f.denominator // math.gcd(Lc, f.denominator)
    iw = [int(f * Lc) for f in fr]
    g = 0
    for x in iw:
        g = math.gcd(g, x)
    g = g or 1
    iw = [x // g for x in iw]
    if sum(iw) == 0:
        iw = [1] * len(w)
    return iw


def exact_resolve(cols, lam, m, tol=1e-9):
    """Solve the active system exactly (sympy) to get an exact optimal law."""
    import sympy
    J = [j for j in range(len(cols)) if lam[j] > tol]
    cov = [sum(lam[j] * float(cols[j][e]) for j in J) for e in range(m)]
    beta = min(cov)
    T = [e for e in range(m) if cov[e] <= beta + 1e-7]
    syms = sympy.symbols(f"p0:{len(J)}")
    b = sympy.Symbol("b")
    eqs = [sum(syms) - 1] + [sum(sympy.Rational(cols[j][e].numerator, cols[j][e].denominator) * syms[i]
                                 for i, j in enumerate(J)) - b for e in T]
    sol = sympy.linsolve(eqs, list(syms) + [b])
    if not sol:
        return None
    sol = list(sol)[0]
    free = set().union(*[s.free_symbols for s in sol])
    sub = {}
    for s in free:
        if s == b:
            sub[s] = sympy.Rational(Fraction(beta).limit_denominator(10 ** 6))
        else:
            sub[s] = sympy.Rational(Fraction(lam[J[syms.index(s)]]).limit_denominator(10 ** 6))
    vals = [sympy.Rational(x.subs(sub)) for x in sol[:-1]]
    law = {J[i]: Fraction(int(vals[i].p), int(vals[i].q)) for i in range(len(J))}
    if any(v < 0 for v in law.values()) or sum(law.values()) != 1:
        return None
    covx = [sum(law[j] * cols[j][e] for j in law) for e in range(m)]
    return law, min(covx)


# ------------------------------------------------------------------ Neon's weight-adapted mu18(w)

def pair_graph_greedy(Q, side_nodes, w, planar_check=None):
    """Neon Wave 4E: greedily add pairs (u,v) of the given side in descending order of
    sum_{z in N(u) cap N(v)} min(w(zu), w(zv)), keeping planarity (positive scores only)."""
    import networkx as nx
    S = set(side_nodes)
    ps = {}
    for z in range(Q.n):
        if z in S:
            continue
        nb = [(u, w[Q.eidx(z, u)]) for u in Q.rot[z]]
        for (u1, w1), (u2, w2) in itertools.combinations(nb, 2):
            sc = min(w1, w2)
            if sc > 1e-12:
                k = (min(u1, u2), max(u1, u2))
                ps[k] = ps.get(k, 0.0) + sc
    H = nx.Graph(); H.add_nodes_from(side_nodes)
    for (u, v), _ in sorted(ps.items(), key=lambda kv: (-kv[1], kv[0])):
        H.add_edge(u, v)
        if not nx.check_planarity(H)[0]:
            H.remove_edge(u, v)
    return list(H.edges())


def mu18w_group(Q, w, rng=None):
    rng = rng or random.Random(0)
    GX = pair_graph_greedy(Q, Q.X, w)
    GY = pair_graph_greedy(Q, Q.Y, w)
    cX = colour(Q.X, GX, rng)
    cY = colour(Q.Y, GY, rng)
    return product_group(Q, cX, cY), (GX, GY, cX, cY)


def fmt(x):
    return f"{x} (~{float(x):.5f})"
