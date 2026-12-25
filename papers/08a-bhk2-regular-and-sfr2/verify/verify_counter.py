#!/usr/bin/env python3
"""Explicit counterexamples to the stronger product inequality gamma_2(G □ H) >= gamma(G) * gamma_2(H)
at H = C_4 and H = P_4.

Verifies cell-by-cell {2}-domination of f on G □ H, and computes exact optimal gamma(G)
and gamma_2(H) via HiGHS MILP (scipy.optimize.milp) with zero gap.
"""
import itertools

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix


def C4():
    return 4, [(0, 1), (1, 2), (2, 3), (3, 0)]


def P4():
    return 4, [(0, 1), (1, 2), (2, 3)]


def nb(n, E):
    A = [{v} for v in range(n)]
    for a, b in E:
        A[a].add(b)
        A[b].add(a)
    return A


def check(nG, EG, rows, H):
    nh, EH = H
    A = nb(nG, EG)
    B = nb(nh, EH)
    for g in range(nG):
        for h in range(nh):
            s = sum(rows[g][k] for k in B[h]) + sum(rows[x][h] for x in A[g] if x != g)
            if s < 2:
                return False
    return True


def dom_milp(nG, EG, demand=1):
    """Exact optimal demand-domination number via HiGHS MILP."""
    A = nb(nG, EG)
    rows_i, cols_j, vals = [], [], []
    for g in range(nG):
        for a in A[g]:
            rows_i.append(g)
            cols_j.append(a)
            vals.append(1.0)
    M = csc_matrix((vals, (rows_i, cols_j)), shape=(nG, nG))
    c = np.ones(nG)
    constraints = LinearConstraint(M, lb=np.full(nG, float(demand)), ub=np.full(nG, np.inf))
    bounds = Bounds(lb=np.zeros(nG), ub=np.full(nG, float(demand)))
    integrality = np.ones(nG, dtype=int)
    res = milp(c=c, constraints=constraints, bounds=bounds, integrality=integrality)
    assert res.success and res.status == 0, f"MILP failed: {res.message}"
    val = int(round(res.fun))
    assert abs(res.fun - val) < 1e-7
    return val


def gC4(N, K=1):
    E = [(2 * i, 2 * i + 1) for i in range(N)]
    rows = [(1, 0, 1, 0)] * N + [(0, 1, 0, 1)] * N
    n = 2 * N
    for p in itertools.combinations(range(N), 2):
        for q in itertools.combinations(range(N, 2 * N), 2):
            for _ in range(K):
                E += [(n, v) for v in p + q]
                rows.append((0,) * 4)
                n += 1
    return n, E, rows


def gP4(N, W):
    E = [(2 * i, 2 * i + 1) for i in range(N)]
    rows = [(1, 0, 1, 1)] * N + [(1, 1, 0, 1)] * N + [(0, 1, 1, 0)] * W
    n = 2 * N + W
    E += [(0, 2 * N + i) for i in range(W)]
    X = range(N)
    Y = range(N, 2 * N)
    Wv = range(2 * N, 2 * N + W)
    C = itertools.combinations
    T = [(a, b, c) for a in X for b in Y for c in Wv]
    T += [p + q for A, B in ((X, Y), (X, Wv), (Y, Wv)) for p in C(A, 2) for q in C(B, 2)]
    for t in T:
        E += [(n, v) for v in t]
        rows.append((0,) * 4)
        n += 1
    return n, E, rows


def main():
    violations = 0
    for H, fam, sizes in (
        (C4, gC4, ((6,), (8,), (10,))),
        (P4, gP4, ((4, 2), (6, 3), (8, 4), (10, 5))),
    ):
        g2 = dom_milp(*H(), demand=2)
        for a in sizes:
            n, E, r = fam(*a)
            assert check(n, E, r, H()), f"{H.__name__}{a}: f is not {{2}}-dominating!"
            w = sum(map(sum, r))
            g1 = dom_milp(n, E, demand=1)
            viol = w < g1 * g2
            if viol:
                violations += 1
            print(
                f"  {H.__name__} {a}: |V(G)|={n:4d}, |E|={len(E):5d}, weight(f)={w:2d}, "
                f"gamma(G)={g1:2d}, gamma_2(H)={g2}, gamma(G)*gamma_2(H)={g1 * g2:2d}"
                + ("  [gamma_2(G □ H) < gamma(G)*gamma_2(H)]" if viol else "")
            )
    assert violations >= 4, f"Expected multiple product-bound violations, got {violations}"
    print(f"verify_counter: PASS — verified {violations} explicit refutations of gamma_2(G □ H) >= gamma(G)*gamma_2(H) across C_4 and P_4.")


if __name__ == "__main__":
    main()
