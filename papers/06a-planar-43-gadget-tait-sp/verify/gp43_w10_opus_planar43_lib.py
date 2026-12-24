#!/usr/bin/env python3
"""Wave 10A (Opus) library: subset Tait inequality B2(H) <= 1/12 on radial graphs Q(T).

Conventions (all integer arithmetic).
  T      simple plane triangulation, rotation system rot (n_X vertices).
  faces  triangles of T (= Y-vertices of Q(T) = vertices of cubic dual G = T*).
  c      proper 4-colouring of T.  Pairing P in {0,1,2}: T_P = edges whose endpoint
         colours lie in the same block of P.  Every triangle has exactly ONE edge in T_P.
  H <= Q(T) is described by its support pattern (degree-1 Y-vertices only help, so ignored):
         Y3 = triangles with all 3 Q-edges in H        (|E_H| += 3, support all 3 T-edges)
         Y2 = triangle -> chosen T-edge (2 Q-edges)    (|E_H| += 2, support that edge)
  U = T-edges with >= 1 support, D = T-edges with 2 supports.
  Neon's bound   36 * B2(H) * |E_H| = 2|D| + 6 sum_P [cyc(U cap T_P) + cyc(D cap T_P)]
  Target         excess(H) := 2|D| + 6 sum_P [...] - 3|E_H|  <= 0.
  True quantity  36 * E_{18}[cyc(H cap F_s)] - 3|E_H| <= 0  (needs a colouring cY of T*).
"""
import itertools, os, random, subprocess, sys
from fractions import Fraction

PLANTRI = "/tmp/plantri_dl/plantri55/plantri"
PAIRINGS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
PBLOCK = [[0 if c in P[0] else 1 for c in range(4)] for P in PAIRINGS]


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


class DSU:
    __slots__ = ("p",)

    def __init__(self, n):
        self.p = list(range(n))

    def find(self, x):
        p = self.p
        while p[x] != x:
            p[x] = p[p[x]]; x = p[x]
        return x

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        self.p[a] = b
        return True


def cyc(nv, edges):
    d = DSU(nv); r = 0
    for u, v in edges:
        if d.union(u, v):
            r += 1
    return len(edges) - r


class Tri:
    """Simple plane triangulation with faces, edges, edge->faces, dual adjacency."""

    def __init__(self, rot, name=""):
        self.rot = [list(r) for r in rot]
        self.name = name
        self.n = len(rot)
        self.faces = faces_of(rot)
        assert all(len(f) == 3 for f in self.faces), "not a triangulation"
        self.f = len(self.faces)
        assert self.f == 2 * self.n - 4
        self.edges = sorted({(min(u, v), max(u, v)) for u in range(self.n) for v in rot[u]})
        self.eid = {e: i for i, e in enumerate(self.edges)}
        self.m = len(self.edges)
        self.ef = [[] for _ in range(self.m)]          # edge -> its 2 faces
        self.fe = []                                    # face -> its 3 edge ids
        for fi, (a, b, c) in enumerate(self.faces):
            es = [self.eid[(min(x, y), max(x, y))] for x, y in ((a, b), (b, c), (c, a))]
            self.fe.append(es)
            for e in es:
                self.ef[e].append(fi)
        assert all(len(x) == 2 for x in self.ef)
        self.adj = [set(r) for r in rot]

    def colourings(self, limit=None, mod_perm=True):
        """All proper 4-colourings (modulo S4 if mod_perm). Backtracking in BFS order."""
        order = []
        seen = {0}; q = [0]
        while q:
            u = q.pop(0); order.append(u)
            for v in self.rot[u]:
                if v not in seen:
                    seen.add(v); q.append(v)
        pos = {v: i for i, v in enumerate(order)}
        back = [[w for w in self.rot[v] if pos[w] < pos[v]] for v in order]
        col = [-1] * self.n
        out = []

        def rec(i, maxc):
            if limit is not None and len(out) >= limit:
                return
            if i == len(order):
                out.append(list(col)); return
            v = order[i]
            used = {col[w] for w in back[i]}
            top = min(3, maxc + 1) if mod_perm else 3
            for c in range(top + 1):
                if c not in used:
                    col[v] = c
                    rec(i + 1, max(maxc, c))
                    col[v] = -1
        rec(0, -1)
        return out

    def edge_pairing(self, col):
        """ep[e] = the unique pairing P with e in T_P."""
        ep = []
        for (u, v) in self.edges:
            cu, cv = col[u], col[v]
            ep.append(next(P for P in range(3) if PBLOCK[P][cu] == PBLOCK[P][cv]))
        return ep


def support_counts(T, Y3, Y2):
    sup = [0] * T.m
    for fi in Y3:
        for e in T.fe[fi]:
            sup[e] += 1
    for fi, e in Y2.items():
        assert e in T.fe[fi] and fi not in Y3
        sup[e] += 1
    return sup


def b2_excess(T, ep, Y3, Y2):
    """Return (excess, lhs36, rhs36) with excess = lhs36 - rhs36 (target: excess <= 0)."""
    sup = support_counts(T, Y3, Y2)
    U = [[] for _ in range(3)]; Dd = [[] for _ in range(3)]
    nD = 0
    for e in range(T.m):
        if sup[e] >= 1:
            U[ep[e]].append(T.edges[e])
            if sup[e] == 2:
                Dd[ep[e]].append(T.edges[e]); nD += 1
    s = sum(cyc(T.n, U[P]) + cyc(T.n, Dd[P]) for P in range(3))
    lhs = 2 * nD + 6 * s
    rhs = 9 * len(Y3) + 6 * len(Y2)
    return lhs - rhs, lhs, rhs


# ----------------------------------------------------------------- true E[cyc] on Q(T)

def dual_colouring(T, rng=None, limit_tries=200):
    """Random proper 4-colouring of the cubic dual T* (vertices = faces)."""
    rng = rng or random.Random(0)
    nb = [set() for _ in range(T.f)]
    for e in range(T.m):
        a, b = T.ef[e]
        nb[a].add(b); nb[b].add(a)
    for _ in range(limit_tries):
        order = list(range(T.f)); rng.shuffle(order)
        col = [-1] * T.f
        ok = True
        # greedy with random order then repair via backtracking-lite (cubic => degeneracy 3 so greedy works)
        for v in order:
            used = {col[w] for w in nb[v] if col[w] >= 0}
            free = [c for c in range(4) if c not in used]
            if not free:
                ok = False; break
            col[v] = rng.choice(free)
        if ok:
            return col
    raise RuntimeError("no dual colouring")


def true_excess(T, cX, cY, Hset):
    """Hset: set of (x, face) Q-edges.  Returns 36*E18[cyc(H cap F_s)] - 3|H| (integer)."""
    tot = 0
    nv = T.n + T.f
    Hl = list(Hset)
    for P in range(3):
        sX = [PBLOCK[P][c] for c in cX]
        for R in range(3):
            sY0 = [PBLOCK[R][c] for c in cY]
            for sig in (0, 1):
                F = [(x, T.n + fi) for (x, fi) in Hl if sX[x] == (sY0[fi] ^ sig)]
                tot += cyc(nv, F)
    # E = tot/18 ; 36*E = 2*tot
    return 2 * tot - 3 * len(Hl)


def H_from_support(T, Y3, Y2):
    H = set()
    for fi in Y3:
        for x in T.faces[fi]:
            H.add((x, fi))
    for fi, e in Y2.items():
        u, v = T.edges[e]
        H.add((u, fi)); H.add((v, fi))
    return H


# ----------------------------------------------------------------- local search for max excess

def random_support(T, rng, p3, p2):
    Y3, Y2 = set(), {}
    for fi in range(T.f):
        r = rng.random()
        if r < p3:
            Y3.add(fi)
        elif r < p3 + p2:
            Y2[fi] = rng.choice(T.fe[fi])
    return Y3, Y2


def hill_climb(T, ep, rng, Y3=None, Y2=None, steps=400, p3=0.6, p2=0.2, temp=0.0):
    if Y3 is None:
        Y3, Y2 = random_support(T, rng, p3, p2)
    cur = b2_excess(T, ep, Y3, Y2)[0]
    best = (cur, set(Y3), dict(Y2))
    for _ in range(steps):
        fi = rng.randrange(T.f)
        oY3, oY2 = set(Y3), dict(Y2)
        # move: set face fi to a random state among {0, Y3, Y2(e1..e3)}
        st = rng.randrange(5)
        Y3.discard(fi); Y2.pop(fi, None)
        if st == 1:
            Y3.add(fi)
        elif st >= 2:
            Y2[fi] = T.fe[fi][st - 2]
        nxt = b2_excess(T, ep, Y3, Y2)[0]
        if nxt >= cur or (temp > 0 and rng.random() < pow(2.718, (nxt - cur) / temp)):
            cur = nxt
            if cur > best[0]:
                best = (cur, set(Y3), dict(Y2))
        else:
            Y3, Y2 = oY3, oY2
    return best


# ----------------------------------------------------------------- random large triangulations & colourings

def rot_from_faces(n, faces):
    """Build rotation system from oriented triangle list (each face (a,b,c) counter-clockwise)."""
    nxt = {}
    for (a, b, c) in faces:
        # around vertex a, after neighbour b comes c (consistent orientation)
        nxt[(a, b)] = c; nxt[(b, c)] = a; nxt[(c, a)] = b
    rot = []
    for v in range(n):
        start = next(u for (x, u) in nxt if x == v)
        r = [start]; u = nxt[(v, start)]
        while u != start:
            r.append(u); u = nxt[(v, u)]
        rot.append(r)
    return rot


def random_triangulation(n, rng, flips=None, maxdeg_bias=0.0):
    """Random simple plane triangulation: random vertex insertions into faces, then random flips."""
    faces = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]
    for v in range(4, n):
        i = rng.randrange(len(faces)); a, b, c = faces.pop(i)
        faces += [(a, b, v), (b, c, v), (c, a, v)]
    flips = 10 * n if flips is None else flips
    for _ in range(flips):
        # pick edge (a,b) with faces (a,b,c) and (b,a,d); flip to (c,d)
        i = rng.randrange(len(faces)); a, b, c = faces[i]
        k = rng.randrange(3); a, b, c = [(a, b, c), (b, c, a), (c, a, b)][k]
        j = next(j for j, f in enumerate(faces) if (b, a) in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0])))
        f = faces[j]; d = [x for x in f if x not in (a, b)][0]
        if c == d:
            continue
        # degree check: a and b must keep degree >= 3; c-d must not already be an edge
        adj_c = {x for g in faces if c in g for x in g}
        if d in adj_c:
            continue
        deg_a = len({x for g in faces if a in g for x in g}) - 1
        deg_b = len({x for g in faces if b in g for x in g}) - 1
        if deg_a <= 3 or deg_b <= 3:
            continue
        faces[i] = (a, d, c); faces[j] = (b, c, d)
    return rot_from_faces(n, faces)


def random_colouring(T, rng, tries=400, pre=None):
    """Random proper 4-colouring of T via randomized DSatur with backtracking (budgeted)."""
    import sys as _s
    _s.setrecursionlimit(100000)
    n = T.n
    for _ in range(tries):
        col = [-1] * n
        if pre:
            for v, c in pre.items():
                col[v] = c
        budget = [20000]

        def rec():
            budget[0] -= 1
            if budget[0] < 0:
                return False
            best, bs = -1, -1
            for v in range(n):
                if col[v] < 0:
                    s = len({col[w] for w in T.adj[v] if col[w] >= 0})
                    if s > bs:
                        best, bs = v, s
            if best < 0:
                return True
            used = {col[w] for w in T.adj[best] if col[w] >= 0}
            cs = [c for c in range(4) if c not in used]; rng.shuffle(cs)
            for c in cs:
                col[best] = c
                if rec():
                    return True
            col[best] = -1
            return False
        if rec():
            return col
    return None


def kempe_shake(T, col, rng, steps=50):
    """Random Kempe-chain switches (preserve properness)."""
    col = list(col)
    for _ in range(steps):
        v = rng.randrange(T.n); a = col[v]; b = rng.choice([c for c in range(4) if c != a])
        comp = {v}; st = [v]
        while st:
            u = st.pop()
            for w in T.adj[u]:
                if w not in comp and col[w] in (a, b):
                    comp.add(w); st.append(w)
        for u in comp:
            col[u] = b if col[u] == a else a
    return col


def bridges_of(nv, edges):
    """Return set of indices of bridge edges in multigraph (Tarjan, iterative)."""
    adj = [[] for _ in range(nv)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i)); adj[v].append((u, i))
    disc = [-1] * nv; low = [0] * nv; t = 0; br = set()
    for s in range(nv):
        if disc[s] >= 0:
            continue
        stack = [(s, -1, iter(adj[s]))]; disc[s] = low[s] = t; t += 1
        while stack:
            u, pe, it = stack[-1]
            adv = False
            for v, i in it:
                if i == pe:
                    continue
                if disc[v] < 0:
                    disc[v] = low[v] = t; t += 1
                    stack.append((v, i, iter(adj[v]))); adv = True; break
                low[u] = min(low[u], disc[v])
            if not adv:
                stack.pop()
                if stack:
                    p = stack[-1][0]
                    low[p] = min(low[p], low[u])
                    if low[u] > disc[p]:
                        br.add(pe)
    return br
