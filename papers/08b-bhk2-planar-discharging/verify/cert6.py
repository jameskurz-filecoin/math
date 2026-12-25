"""Exact Fraction certificates for reducible configurations in planar graphs of girth >= 6."""
import itertools
from fractions import Fraction as Fr

import networkx as nx
import numpy as np
from scipy.optimize import linprog

from eng3 import packs

G0 = 6


def _bitcount(arr):
    if hasattr(np, "bitwise_count"):
        return np.bitwise_count(arr)
    return np.array([bin(int(x)).count("1") for x in arr], dtype=np.int64)


class Cfg:
    def __init__(s, deg, E):
        s.deg, s.E, s.r = deg, E, len(deg)
        s.N = [1 << v for v in range(s.r)]
        for a, b in E:
            assert not s.N[a] >> b & 1
            s.N[a] |= 1 << b
            s.N[b] |= 1 << a
        s.o = [deg[v] - bin(s.N[v]).count("1") + 1 for v in range(s.r)]
        assert all(x in (0, 1) for x in s.o), (deg, E, s.o)
        G = nx.Graph()
        G.add_nodes_from(range(s.r))
        G.add_edges_from(E)
        s.G = G
        s.D = dict(nx.all_pairs_shortest_path_length(G))
        s.pk = packs(s.N, s.r)

    def pats(s):
        big = [v for v in range(s.r) if s.deg[v] >= 3]

        def rec(i, X):
            if i == len(big):
                yield [v for v in range(s.r) if not X >> v & 1]
                return
            yield from rec(i + 1, X)
            if not s.N[big[i]] & X:
                yield from rec(i + 1, X | 1 << big[i])

        yield from rec(0, 0)


def lp(c, T, groups, compat, tight=0.0):
    T = set(T)
    m = len(groups)
    r = c.r
    gm = [sum(1 << v for v in g) for g in groups]
    gi = {v: i for i, g in enumerate(groups) for v in g}
    cols = []
    und = []
    for A in c.pk:
        u = sum(1 << v for v in T if not A & c.N[v])
        if any(u >> v & 1 and not c.o[v] for v in range(r)):
            continue
        cols.append(A)
        und.append(u)
    J = len(cols)
    if not J:
        return None
    A_ = np.array(cols, dtype=np.int64)
    u_ = np.array(und, dtype=np.int64)
    ch = np.array([(u_ & g) != 0 for g in gm]).reshape(m, J).astype(float)
    miss = np.array([((u_ & g) == 0) & ((A_ & g) == 0) for g in gm]).reshape(m, J).astype(float)
    rows = []
    b = []

    def add(l, e, z, k):
        rows.append(np.r_[l, e, z])
        b.append(k - tight)

    Z = np.zeros
    I = np.eye(max(m, r))
    for g in range(m):
        z = Z(r)
        z[list(groups[g])] = 1
        add(-2 * ch[g], -2 * I[g][:m], z, 0)
        add(-miss[g], I[g][:m], Z(r), 0)
    for v in range(r):
        nb = np.array([1.0 if (c.N[v] >> y & 1 and y != v) else 0.0 for y in range(r)])
        z0 = I[v][:r]
        l = miss[gi[v]] if c.o[v] else Z(J)
        e = -I[gi[v]][:m] if c.o[v] else Z(m)
        add(l, e, nb + z0, 2)
        add(l / 4, e / 4, nb / 4 + z0, 1)
    K = nx.Graph()
    K.add_nodes_from(range(m))
    K.add_edges_from(compat)
    cl = [S for S in nx.find_cliques(K) if len(S) > 1]
    for S in cl:
        add(ch[S].sum(0), I[S].sum(0)[:m], Z(r), 1)
    obj = np.r_[-(_bitcount(A_) + ch.sum(0)), -np.ones(m), np.ones(r)]
    s = linprog(
        -obj,
        A_ub=np.array(rows),
        b_ub=b,
        A_eq=[np.r_[np.ones(J), Z(m + r)]],
        b_eq=[1],
        bounds=[(0, None)] * (J + m) + [((0, 1) if v in T else (0, 0)) for v in range(r)],
        method="highs-ds",
    )
    if s.status != 0:
        return None
    return -s.fun, cols, s.x, J, m, cl


def check(c, T, groups, compat, lam, e, z):
    """Pure Fraction check directly from the Reduction Lemma definitions."""
    T = set(T)
    r = c.r
    m = len(groups)
    if sum(lam.values()) != 1 or min(lam.values()) < 0 or min(e, default=0) < 0:
        return False
    P = [Fr(x) for x in e]
    Y = [-Fr(x) for x in e]
    cost = sum(e, Fr(0))
    for A, l in lam.items():
        S = [v for v in range(r) if A >> v & 1]
        dom = set(S)
        for v in S:
            dom |= set(c.G[v])
        U = [v for v in T if v not in dom]
        cost += l * len(S)
        if any(c.o[v] == 0 for v in U):
            return False
        for i, g in enumerate(groups):
            if any(v in g for v in U):
                P[i] += l
                cost += l
            elif not any(v in g for v in S):
                Y[i] += l
    if min(Y, default=0) < 0:
        return False
    if any(z[v] < 0 or z[v] > 1 or (v not in T and z[v] != 0) for v in range(r)):
        return False
    gi = {v: i for i, g in enumerate(groups) for v in g}
    if any((v in gi) != (c.o[v] == 1) for v in range(r)):
        return False
    for i, g in enumerate(groups):
        if sum(z[v] for v in g) > 2 * P[i]:
            return False
    for v in range(r):
        y = Y[gi[v]] if c.o[v] else 0
        q = sum(z[x] for x in c.G[v]) + y
        if z[v] + q > 2 or z[v] + q / 4 > 1:
            return False
    K = nx.Graph()
    K.add_nodes_from(range(m))
    K.add_edges_from(compat)
    for S in nx.find_cliques(K):
        if sum(P[i] for i in S) > 1 and len(S) > 1:
            return False
    return sum(z) >= cost


def rnd(c, T, groups, compat, res, den):
    v, cols, x, J, m, cl = res
    q = lambda t: Fr(t).limit_denominator(den)
    lam = {A: q(x[j]) for j, A in enumerate(cols) if x[j] > 1e-10}
    s = sum(lam.values())
    k = max(lam, key=lam.get)
    lam[k] += 1 - s
    e = [q(max(0, t)) for t in x[J : J + m]]
    z = [q(max(0, t)) for t in x[J + m :]]
    return (lam, e, z) if check(c, T, groups, compat, lam, e, z) else None


def leaf(c, T, groups, compat):
    r = lp(c, T, groups, compat)
    if r is None or r[0] < -1e-9:
        return None, (None if r is None else r[0])
    if r[0] > 1e-4:
        r2 = lp(c, T, groups, compat, 1e-6)
        if r2 is not None:
            w = rnd(c, T, groups, compat, r2, 10**9)
            if w:
                return w, r[0]
    for d in (60, 1000, 10**5, 10**6, 10**9, 10**11):
        w = rnd(c, T, groups, compat, r, d)
        if w:
            return w, r[0]
    return None, r[0]


def bnb(c, T, cap=4000, store=None):
    """Returns (ok, leaves, minslack, failing groups)."""
    H = [v for v in range(c.r) if c.o[v]]
    ok0 = lambda g, h: all(c.D[x].get(y, 99) >= G0 - 2 for x in g for y in h)
    st = [([(v,) for v in H], frozenset())]
    n = 0
    ms = 9
    while st:
        groups, forb = st.pop()
        n += 1
        if n > cap:
            return False, n, ms, ("cap", groups)
        comp = [
            (i, j)
            for i, j in itertools.combinations(range(len(groups)), 2)
            if ok0(groups[i], groups[j]) and frozenset((groups[i], groups[j])) not in forb
        ]
        w, s = leaf(c, T, groups, comp)
        if w:
            ms = min(ms, s)
            if store is not None:
                store.append((T, groups, comp, w))
            continue
        if not comp:
            return False, n, ms, (s, groups)
        r = lp(c, T, groups, [])
        if r is None:
            return False, n, ms, ("inf", groups)
        _, cols, x, J, m, _ = r
        P = x[J : J + m].copy()
        for j, A in enumerate(cols):
            if x[j] > 1e-12:
                for i, g in enumerate(groups):
                    if any(v in T and not A & c.N[v] for v in g):
                        P[i] += x[j]
        i, j = max(comp, key=lambda q: P[q[0]] + P[q[1]])
        g = tuple(sorted(groups[i] + groups[j]))
        rest = [h for t, h in enumerate(groups) if t not in (i, j)]
        f2 = set()
        for F_ in forb:
            f2.add(frozenset(g if h in (groups[i], groups[j]) else h for h in F_))
        st.append((rest + [g], frozenset(f2)))
        st.append((groups, frozenset(forb | {frozenset((groups[i], groups[j]))})))
    return True, n, ms, None
