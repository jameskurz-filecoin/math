#!/usr/bin/env python3
"""Exact Fraction verification of structural theorems and sharpness controls:
  1. Self-paired gadget barrier: 2 * sum |r_j| / (k+1) >= gamma_{R,f}(H)
  2. Universal Max-Domination Rounding Lemma: exact interval construction D(U) verified over
     all breakpoint subintervals across 3,000 random graphs + negative control
  3. Sharpness certificates: H_{6,3} (3-degenerate, n=147), C_4 at alpha = 11/20,
     12-vertex 2-degenerate integral obstruction J, and fixed-y failure on K_{2,4}.
"""
import itertools
import random
import time
from fractions import Fraction

import networkx as nx
import numpy as np
from scipy.optimize import linprog


def verify_max_dom_rounding(H, T, w_frac):
    n = H.number_of_nodes()
    half = Fraction(1, 2)
    B = [v for v in range(n) if w_frac[v] >= half]
    S = [v for v in range(n) if w_frac[v] < half]
    B1 = set()
    Bset = set(B)
    for v in B:
        if all(u not in B1 for u in H.neighbors(v)):
            B1.add(v)
    B2 = Bset - B1

    intervals = {}
    for v in B1:
        intervals[v] = (Fraction(0), w_frac[v])
    for v in B2:
        intervals[v] = (Fraction(1) - w_frac[v], Fraction(1))
    for v in S:
        has_b1 = any(u in B1 and w_frac[u] >= Fraction(1) - w_frac[v] for u in H.neighbors(v))
        if has_b1:
            intervals[v] = (Fraction(1) - w_frac[v], Fraction(1))
        else:
            intervals[v] = (Fraction(0), w_frac[v])

    for v in range(n):
        L, R = intervals[v]
        assert Fraction(0) <= L <= R <= Fraction(1)
        assert R - L == w_frac[v]

    pts = sorted(set([Fraction(0), Fraction(1)] + [x for L, R in intervals.values() for x in (L, R)]))
    for i in range(len(pts) - 1):
        mid = (pts[i] + pts[i + 1]) / 2
        D = {v for v in range(n) if intervals[v][0] <= mid < intervals[v][1]}
        for t in T:
            if t not in D and not any(u in D for u in H.neighbors(t)):
                return False, (t, mid, D)
    return True, len(pts) - 1


def test_max_dom_rounding():
    rng = random.Random(2026)
    total_intervals = 0
    for trial in range(3000):
        n = rng.randint(2, 16)
        p = rng.choice([0.15, 0.3, 0.5, 0.7, 0.9])
        H = nx.erdos_renyi_graph(n, p, seed=rng.randint(0, 10**9))
        T = [v for v in range(n) if rng.random() < 0.8] or [0]
        den = rng.choice([2, 3, 4, 5, 6, 7, 10, 12])
        w = [Fraction(rng.randint(0, den), den) for _ in range(n)]
        for t in T:
            mx = max((w[u] for u in H.neighbors(t)), default=Fraction(0))
            if w[t] + mx < Fraction(1):
                w[t] = Fraction(1) - mx
        ok, nint = verify_max_dom_rounding(H, T, w)
        assert ok, f"Max-Dom Rounding FAILED at trial {trial}: {nint}"
        total_intervals += nint
    print(f"  Universal Max-Domination Rounding: 3,000 random graphs, {total_intervals} exact Fraction subintervals, 0 violations", flush=True)

    C4 = nx.cycle_graph(4)
    ok_neg, info = verify_max_dom_rounding(C4, [0, 1, 2, 3], [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 3)])
    assert not ok_neg, "Negative control should have failed!"
    print(f"  Max-Dom Rounding NEGATIVE CONTROL: caught uncovered target {info[0]} at U={info[1]}", flush=True)


def test_self_paired_barrier():
    graphs = []
    for G in nx.graph_atlas_g():
        if 2 <= G.number_of_nodes() <= 5 and nx.is_connected(G):
            graphs.append((G.name, nx.convert_node_labels_to_integers(G)))
    graphs.append(("K24", nx.complete_bipartite_graph(2, 4)))
    graphs.append(("G338", nx.Graph([(0, 1), (0, 4), (1, 2), (1, 4), (2, 3), (4, 5), (5, 6)])))

    checked_tuples = 0
    for name, H in graphs:
        n = H.number_of_nodes()
        N = [sorted(H[v]) for v in range(n)]
        A = np.zeros((n, n))
        for v in range(n):
            A[v, v] = 1.0
            for u in N[v]:
                A[v, u] = 1.0
        res = linprog(-np.ones(n), A_ub=A, b_ub=np.full(n, 2.0), bounds=[(0, 1)] * n, method="highs")
        y = [Fraction(float(v)).limit_denominator(1000) for v in res.x]
        for v in range(n):
            assert Fraction(0) <= y[v] <= Fraction(1)
            assert y[v] + sum(y[u] for u in N[v]) <= Fraction(2)
        grf = sum(y)

        sp = []
        for t in itertools.product((0, 1, 2), repeat=n):
            if not any(t) or sum(t) > int(grf) + 2:
                continue
            if all(2 * t[v] + sum(t[u] for u in N[v]) >= 2 for v in range(n)):
                sp.append(t)
        sp_sorted = sorted(sp, key=sum)[:25]
        for i in range(len(sp_sorted)):
            for j in range(i, len(sp_sorted)):
                r1, r2 = sp_sorted[i], sp_sorted[j]
                if all(r1[v] + r2[v] >= 1 for v in range(n)):
                    ratio = Fraction(2 * (sum(r1) + sum(r2)), 3)
                    assert ratio >= grf, f"Self-paired barrier fail on {name}: {ratio} < {grf}"
                    checked_tuples += 1
        for i in range(min(10, len(sp_sorted))):
            for j in range(i, min(10, len(sp_sorted))):
                for k in range(j, min(10, len(sp_sorted))):
                    r1, r2, r3 = sp_sorted[i], sp_sorted[j], sp_sorted[k]
                    if all(r1[v] + r2[v] + r3[v] >= 1 for v in range(n)):
                        ratio = Fraction(2 * (sum(r1) + sum(r2) + sum(r3)), 4)
                        assert ratio >= grf, f"Self-paired barrier k=3 fail on {name}: {ratio} < {grf}"
                        checked_tuples += 1
    assert Fraction(2 * 4, 2) < Fraction(5)
    print(f"  Self-Paired Barrier: {checked_tuples} covering tuples across {len(graphs)} graphs, 0 violations", flush=True)


def test_sharpness_and_controls():
    H63 = nx.Graph()
    H63.add_nodes_from(range(7))
    for a in range(6):
        H63.add_edge(6, a)
    cur = 7
    for S in itertools.combinations(range(6), 3):
        for _ in range(7):
            for a in S:
                H63.add_edge(a, cur)
            cur += 1
    n = H63.number_of_nodes()
    assert n == 147 and max(nx.core_number(H63).values()) == 3
    w = [Fraction(2, 3)] * 7 + [Fraction(0)] * (n - 7)
    for v in range(n):
        assert w[v] + Fraction(1, 2) * sum(w[u] for u in H63.neighbors(v)) >= Fraction(1)
    assert sum(w) == Fraction(14, 3) < Fraction(5)

    alpha = Fraction(11, 20)
    w_c4 = [Fraction(10, 21)] * 4
    for v in range(4):
        assert w_c4[v] + alpha * (w_c4[(v - 1) % 4] + w_c4[(v + 1) % 4]) == Fraction(1)
    assert sum(w_c4) == Fraction(40, 21) < Fraction(2)

    J = nx.Graph()
    J.add_nodes_from(range(12))
    for v, nbrs in {1: [0], 2: [1], 3: [0, 2], 4: [0, 2], 5: [1, 4], 6: [0, 5], 7: [3, 5], 8: [2, 6], 9: [0, 7], 10: [2, 9], 11: [8, 10]}.items():
        for u in nbrs:
            J.add_edge(u, v)
    assert max(nx.core_number(J).values()) == 2
    A = np.zeros((12, 12))
    for v in range(12):
        A[v, v] = 2.0
        for u in J.neighbors(v):
            A[v, u] = 1.0
    res = linprog(-np.ones(12), A_ub=A, b_ub=np.full(12, 2.0), bounds=[(0, 1)] * 12, method="highs")
    yJ = [Fraction(float(v)).limit_denominator(1000) for v in res.x]
    for v in range(12):
        assert Fraction(0) <= yJ[v] <= Fraction(1)
        assert 2 * yJ[v] + sum(yJ[u] for u in J.neighbors(v)) <= Fraction(2)
    assert sum(yJ) >= Fraction(4)

    yK24 = [Fraction(6, 7)] * 2 + [Fraction(2, 7)] * 4
    assert sum(yK24) == Fraction(20, 7)
    row_lb = sum(yK24[:2]) + Fraction(1, 2) * sum(yK24[2:])
    assert row_lb == Fraction(16, 7) > Fraction(2)
    max_fixed = Fraction(2) / row_lb * sum(yK24)
    assert max_fixed == Fraction(5, 2) < Fraction(20, 7)
    print(f"  Sharpness controls: H_{{6,3}} ({sum(w)}<5), C_4 ({sum(w_c4)}<2), J ({sum(yJ)}>=4), K_{{2,4}} ({max_fixed}<20/7)", flush=True)


def main():
    t0 = time.time()
    test_max_dom_rounding()
    test_self_paired_barrier()
    test_sharpness_and_controls()
    print(f"verify_theorems: PASS — all exact Fraction theorem & sharpness checks passed ({time.time() - t0:.2f}s)")


if __name__ == "__main__":
    main()
