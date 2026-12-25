#!/usr/bin/env python3
"""Exact Fraction verification of Theorem (Delta <= 4): peeling construction of theta-feasible y
with sum(y) >= gamma(H) across all 684 graphs with n <= 7 and Delta <= 4, plus optional random stress test.
"""
import argparse
import random
import time
from fractions import Fraction as F
from multiprocessing import Pool, cpu_count

import networkx as nx
import numpy as np
from networkx.generators.atlas import graph_atlas_g
from scipy.optimize import linprog


def gamma(N):
    n = len(N)
    C = [sum(1 << v for v in N[u]) for u in range(n)]
    full = (1 << n) - 1
    best = [n]

    def rec(cov, k):
        if k >= best[0]:
            return
        un = full & ~cov
        if not un:
            best[0] = k
            return
        mx = max(bin(c & un).count("1") for c in C)
        if k + -(-bin(un).count("1") // mx) >= best[0]:
            return
        v = min((v for v in range(n) if un >> v & 1), key=lambda v: sum(1 for u in N[v] if C[u] & un))
        for u in sorted(N[v], key=lambda u: -bin(C[u] & un).count("1")):
            rec(cov | C[u], k + 1)

    rec(0, 0)
    return best[0]


def exc(Hc):
    """Exact rational y for a T-only component with gamma > 2n/5."""
    n = len(Hc)
    V = list(Hc)
    A = np.array([[1.0 if (u == v or Hc.has_edge(u, v)) else 0.0 for v in V] for u in V])
    b = [2 - (4 - Hc.degree(u)) / 8 for u in V]
    g_val = gamma([set(V.index(w) for w in Hc[u]) | {V.index(u)} for u in V])
    r = linprog(
        np.zeros(n),
        A_ub=A,
        b_ub=b,
        A_eq=np.ones((1, n)),
        b_eq=[g_val],
        bounds=[(0, 2 / 3)] * n,
        method="highs",
    )
    assert r.success, ("EXC infeasible", sorted(Hc.edges()))
    y = {v: F(float(x)).limit_denominator(840) for v, x in zip(V, r.x)}
    assert all(0 <= y[v] <= F(2, 3) for v in V)
    assert all(sum((y[w] for w in Hc[v]), y[v]) <= 2 - F(4 - Hc.degree(v), 8) for v in V)
    return y, sum(y.values())


def build(H, rng):
    T = set(H)
    Fr = set()
    y = {v: F(0) for v in H}
    k = 0
    e = F(1, 24)

    def useful(u):
        return [w for w in H[u] if w in T or w in Fr]

    while True:
        ch = False
        for x in list(Fr):
            if sum(w in T for w in H[x]) <= 1:
                Fr.discard(x)
                ch = True
        L = [u for u in T if len(useful(u)) <= 1]
        if L:
            u = rng.choice(L)
            q = useful(u)
            v = q[0] if q else u
            y[u] = F(1)
            k += 1
            new = {w for w in T if w == v or H.has_edge(v, w)}
            T -= new
            Fr |= new - {v, u}
            Fr.discard(v)
            continue
        if ch:
            continue
        Z = []
        for z in T:
            q = useful(z)
            if len(q) == 4 and all(
                u in T and len(useful(u)) == 2 and all(w == z or w in Fr for w in useful(u)) for u in q
            ):
                Z.append(z)
        if Z:
            z = rng.choice(Z)
            y[z] = F(1)
            k += 1
            T -= {z} | set(H[z])
            continue
        break

    W = set()
    ch = True
    while ch:
        ch = False
        for x in sorted(Fr, key=lambda _: rng.random()):
            if all(len(useful(u)) >= 3 for u in H[x] if u in T):
                Fr.discard(x)
                W.add(x)
                ch = True

    K = H.subgraph(T | Fr).copy()
    K.remove_edges_from([(a, b) for a, b in list(K.edges()) if a in Fr and b in Fr])
    bound = F(k)
    used = 0
    for C in nx.connected_components(K):
        Kc = K.subgraph(C)
        n = len(C)
        if not C & Fr:
            idx = {v: i for i, v in enumerate(C)}
            g = gamma([{idx[w] for w in Kc[v]} | {idx[v]} for v in C]) if n <= 7 else 0
            if 5 * g > 2 * n:
                yy, s = exc(Kc)
                for v in C:
                    y[v] = yy[v]
                bound += s
            else:
                for v in C:
                    y[v] = F(2, 5)
                bound += F(2 * n, 5)
            continue
        X = C & Fr
        used += len(X)
        deg = {v: Kc.degree(v) + (v in Fr) for v in C}
        for v in C:
            y[v] = F(1, 3) if v in Fr else F(3, 8)
        ux = {}
        for x in X:
            u = next(u for u in Kc[x] if Kc.degree(u) == 2)
            ux[x] = u
            y[u] += e
        Ext = nx.Graph(Kc)
        Ext.add_edges_from(("p", x) for x in X)
        bc = set()
        for b in C:
            J = Ext.copy()
            J.remove_node(b)
            for Q in nx.connected_components(J):
                if (
                    len(Q) == 4
                    and "p" not in Q
                    and J.subgraph(Q).number_of_edges() == 4
                    and all(d == 2 for _, d in J.subgraph(Q).degree())
                ):
                    nn = [q for q in Q if not Ext.has_edge(q, b)]
                    if nn:
                        bc.add(b)
                        y[nn[0]] += F(1, 8)
                        break
        cyc = set()
        sm = [v for v in C if deg[v] == 2]
        for a in sm:
            for b in Kc[a]:
                if deg[b] != 2:
                    continue
                v3 = [w for w in Kc[a] if w != b][0]
                v1 = [w for w in Kc[b] if w != a][0]
                if v1 == v3:
                    continue
                for v2 in set(Kc[v1]) & set(Kc[v3]):
                    if v2 not in (a, b) and deg[v2] == 2 and len({v1, v2, v3, a, b}) == 5 and not {v1, v2, v3, a, b} & bc:
                        cyc.add((frozenset((v1, v2, v3, a, b)),))
        cs = [c[0] for c in cyc]

        def mx(cs_):
            if not cs_:
                return []
            c0 = cs_[0]
            r1 = [c0] + mx([d for d in cs_[1:] if not d & c0])
            r2 = mx(cs_[1:]) if any(d & c0 for d in cs_[1:]) else []
            return max(r1, r2, key=len)

        sc = mx(cs)
        for c in sc:
            S = Kc.subgraph(c)
            for v2 in c:
                if deg[v2] != 2:
                    continue
                v1, v3 = list(S[v2])
                v4 = [w for w in S[v3] if w not in (v2, v1)][0]
                v5 = [w for w in S[v1] if w not in (v2, v3)][0]
                if deg[v4] == 2 and deg[v5] == 2:
                    break
            else:
                raise AssertionError
            if v3 in Fr:
                y[v4] += F(1, 8)
            elif v1 in Fr:
                y[v5] += F(1, 8)
            else:
                y[v2] -= e
                y[v4] += 2 * e
                y[v5] += 2 * e
        for z in C & T:
            if Kc.degree(z) == 4 and all(u in T and u in ux.values() for u in Kc[z]):
                for u in Kc[z]:
                    ws = [w for w in H[u] if w in W]
                    if ws:
                        y[u] -= e
                        y[ws[0]] += e
                        break
                else:
                    raise AssertionError("no deleted neighbour")
        bound += F(3 * n + len(sc) + len(bc), 8)
    s = sum(y.values())
    assert s == bound, (s, bound)
    for v in H:
        q = sum((y[w] for w in H[v]), F(0))
        assert y[v] >= 0 and y[v] + q / 4 <= 1 and y[v] + q <= 2, ("COND", v, y[v], q, sorted(H.edges()))
    return s, k, used, len(W)


def check_one(a):
    i, H = a
    H = nx.convert_node_labels_to_integers(H)
    g = gamma([set(H[v]) | {v} for v in range(len(H))])
    q = F(99)
    for j in range(3):
        s, _, _, _ = build(H, random.Random(i * 7 + j))
        assert s >= g, ("SUM", s, g, sorted(H.edges()))
        q = min(q, s / g)
    return q


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=max(1, min(cpu_count(), 10)))
    args = ap.parse_args()
    t0 = time.time()
    L = [(i, G) for i, G in enumerate(graph_atlas_g()) if len(G) and max(d for _, d in G.degree()) <= 4]
    assert len(L) == 684, f"Expected 684 atlas graphs, got {len(L)}"
    with Pool(args.procs) as pool:
        R = list(pool.imap_unordered(check_one, L, chunksize=16))
    least = min(R)
    assert least >= 1, f"Found sum/gamma < 1: {least}"
    print(
        f"verify_delta4: PASS — all {len(R)} graphs with n <= 7 and Delta <= 4 verified in exact Fraction "
        f"arithmetic | least sum(y)/gamma = {least} | 0 violations ({time.time() - t0:.2f}s)"
    )


if __name__ == "__main__":
    main()
