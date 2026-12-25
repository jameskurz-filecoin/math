#!/usr/bin/env python3
"""Standalone exact Fraction dual certification refuting Bridge (B1): SFR_2(H) >= gamma_{R,f}(H)
even for FULL EXACT set-level SFR_2 (all 2^n - 1 nonempty subsets S, exact min(1, c(u)/def_t(u)) server charge)
on:
  - G338 (n=7, 2-degenerate outerplanar, Delta=3): gamma_{R,f} = 5, SFR_2 <= 167/34 < 5
  - H8   (n=8, 2-degenerate outerplanar, Delta=3): gamma_{R,f} = 6, SFR_2 <= 45/8  < 6
  - Tree8 (n=8, 1-degenerate tree, Delta=3):       gamma_{R,f} = 6, SFR_2 <= 151/26 < 6
Also verifies exact rational primal+dual certificates for gamma_{R,f}(H) and negative controls (C_4, P_5).
Zero OR-Tools dependency; uses only standard scipy/numpy/networkx + exact Python Fractions.
"""
import itertools
import time
from fractions import Fraction

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def get_graph_info(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return [sorted(adj[v]) for v in range(n)]


def verify_gamma_rf_exact(n, edges, y_frac, x_frac, z_frac):
    """Verify gamma_{R,f}(H) = sum(y) = sum(2x + z) in exact Fraction arithmetic."""
    N = get_graph_info(n, edges)
    assert len(y_frac) == n and len(x_frac) == n and len(z_frac) == n
    for v in range(n):
        assert Fraction(0) <= y_frac[v] <= Fraction(1), f"y cap fail at {v}"
        s = y_frac[v] + sum(y_frac[u] for u in N[v])
        assert s <= Fraction(2), f"y N[v] fail at {v}: {s}"
    for v in range(n):
        assert x_frac[v] >= 0 and z_frac[v] >= 0
        s = x_frac[v] + sum(x_frac[u] for u in N[v]) + z_frac[v]
        assert s >= Fraction(1), f"dual cover fail at {v}: {s}"
    pval = sum(y_frac)
    dval = sum(2 * x_frac[v] + z_frac[v] for v in range(n))
    assert pval == dval, f"duality gap: {pval} != {dval}"
    return pval


def _sfr_seed_rows(n, edges):
    """Identify active seed rows via the relaxed SFR_2 LP (only used to select the witness row subset;
    the actual upper bound is certified independently in exact Fraction arithmetic across all 2^n - 1 subsets!).
    """
    N = get_graph_info(n, edges)
    rows = [t for t in itertools.product((0, 1, 2), repeat=n) if any(t)]
    info = []
    for t in rows:
        nb = [sum(t[k] for k in N[v]) for v in range(n)]
        supp = sum(1 << v for v in range(n) if t[v])
        D2 = sum(1 << v for v in range(n) if not t[v] and nb[v] >= 2)
        de = {v: 2 - t[v] - nb[v] for v in range(n) if t[v] + nb[v] < 2}
        info.append((supp, D2, de))
    maxS = None if n <= 7 else 1
    Ss = [S for S in range(1, 1 << n) if maxS is None or bin(S).count("1") <= maxS]
    I, J, V, b = [], [], [], []
    nr = 0
    mu = {S: i for i, S in enumerate(Ss)}
    nv = len(Ss)

    def le(co, rhs):
        nonlocal nr
        for j, v in co:
            I.append(nr)
            J.append(j)
            V.append(v)
        b.append(rhs)
        nr += 1

    T = {}
    give = {}
    cl = {S: [k for k, (s, D, d) in enumerate(info) if (S & ~D) == 0] for S in Ss}
    for S in Ss:
        for k in cl[S]:
            de = info[k][2]
            if not de:
                continue
            for u in de:
                give[k, S, u] = nv
                nv += 1
            for u in de:
                if (S, u) not in T:
                    T[S, u] = nv
                    nv += 1
                le([(give[k, S, u], 1 / de[u]), (T[S, u], -1)], 0)
            le([(give[k, S, u], 1) for u in de] + [(mu[S], -1)], 0)
    rowc = [[] for _ in rows]
    for k, (s, D, de) in enumerate(info):
        t = rows[k]
        for S in Ss:
            if S & s:
                rowc[k].append((mu[S], 1))
                continue
            isR = (S & ~D) == 0
            z = nv
            nv += 1
            rowc[k].append((z, 1))
            if isR:
                le([(mu[S], 1)] + [(give[k, S, u], -0.5) for u in de] + [(z, -1)], 0)
            co = [(T[S, u], 0.5 * t[u]) for u in range(n) if t[u] and (S, u) in T]
            if co:
                le(co + [(z, -1)], 0)
    for k in range(len(rows)):
        le(rowc[k], sum(rows[k]))
    c = np.zeros(nv)
    c[: len(Ss)] = -1
    A = coo_matrix((V, (I, J)), shape=(nr, nv)).tocsr()
    rT = linprog(c, A_ub=A, b_ub=b, method="highs")
    assert rT.success
    duals = -rT.ineqlin.marginals[-len(rows) :]
    idx = [k for k in range(len(rows)) if duals[k] > 1e-7 or sum(rows[k]) <= 2]
    return [rows[k] for k in sorted(set(idx))]


def build_exact_sfr_lp_on_rows(n, edges, row_list, maxS=None):
    N = get_graph_info(n, edges)
    info = []
    for t in row_list:
        nb = [sum(t[k] for k in N[v]) for v in range(n)]
        supp = sum(1 << v for v in range(n) if t[v])
        D2 = sum(1 << v for v in range(n) if not t[v] and nb[v] >= 2)
        de = {v: 2 - t[v] - nb[v] for v in range(n) if t[v] + nb[v] < 2}
        info.append((supp, D2, de))
    Ss = [S for S in range(1, 1 << n) if maxS is None or bin(S).count("1") <= maxS]
    mu = {S: i for i, S in enumerate(Ss)}
    nv = len(Ss)
    cl = {S: [k for k, (s, D, d) in enumerate(info) if (S & ~D) == 0] for S in Ss}
    give = {}
    constraints = []
    for S in Ss:
        for k in cl[S]:
            de = info[k][2]
            if not de:
                continue
            for u in de:
                give[k, S, u] = nv
                nv += 1
            constraints.append(([(give[k, S, u], Fraction(1)) for u in de] + [(mu[S], Fraction(-1))], Fraction(0)))
    for k, (s, D, de) in enumerate(info):
        t = row_list[k]
        rowc = []
        for S in Ss:
            if S & s:
                rowc.append((mu[S], Fraction(1)))
                continue
            isR = (S & ~D) == 0
            z = nv
            nv += 1
            rowc.append((z, Fraction(1)))
            if isR:
                constraints.append(
                    ([(mu[S], Fraction(1))] + [(give[k, S, u], Fraction(-1, 2)) for u in de] + [(z, Fraction(-1))], Fraction(0))
                )
            for q in cl[S]:
                d2 = info[q][2]
                co = [(give[q, S, u], Fraction(1, 2) * min(Fraction(1), Fraction(t[u], d2[u]))) for u in d2 if t[u]]
                if co:
                    constraints.append((co + [(z, Fraction(-1))], Fraction(0)))
        constraints.append((rowc, Fraction(sum(t))))
    return Ss, nv, constraints


def verify_exact_sfr_dual(n, edges, row_list, maxS=None, max_den=2000):
    """Exact Fraction weak-duality verification decomposed per subset S in 1..(1<<n)-1."""
    N = get_graph_info(n, edges)
    info = []
    for t in row_list:
        nb = [sum(t[k] for k in N[v]) for v in range(n)]
        supp = sum(1 << v for v in range(n) if t[v])
        D2 = sum(1 << v for v in range(n) if not t[v] and nb[v] >= 2)
        de = {v: 2 - t[v] - nb[v] for v in range(n) if t[v] + nb[v] < 2}
        info.append((supp, D2, de))

    Ss, nv, constraints = build_exact_sfr_lp_on_rows(n, edges, row_list, maxS=maxS)
    nr = len(constraints)
    I, J, V, b = [], [], [], []
    for r_i, (co, rhs) in enumerate(constraints):
        for j, v in co:
            I.append(r_i)
            J.append(j)
            V.append(float(v))
        b.append(float(rhs))
    c = np.zeros(nv)
    c[: len(Ss)] = -1.0
    A = coo_matrix((V, (I, J)), shape=(nr, nv)).tocsr()
    res = linprog(c, A_ub=A, b_ub=b, method="highs")
    assert res.success, res.message

    row_c_idx = [r_i for r_i, (_, rhs) in enumerate(constraints) if rhs > 0]
    assert len(row_c_idx) == len(row_list)
    marginals = -res.ineqlin.marginals
    raw_alpha = [max(0.0, float(marginals[r_i])) for r_i in row_c_idx]

    alphas = [Fraction(a).limit_denominator(max_den) for a in raw_alpha]
    active_k = [k for k in range(len(row_list)) if alphas[k] > 0]
    act_rows = [row_list[k] for k in active_k]
    act_info = [info[k] for k in active_k]
    act_alpha = [alphas[k] for k in active_k]

    min_lam = Fraction(10**9)
    worst_S = None
    K = len(act_rows)
    for S in Ss:
        hit = [k for k in range(K) if (S & act_info[k][0]) != 0]
        miss = [k for k in range(K) if (S & act_info[k][0]) == 0]
        clS = [k for k in miss if (S & ~act_info[k][1]) == 0]
        clS_set = set(clS)

        z_idx = {k: i for i, k in enumerate(miss)}
        nvS = len(miss)
        g_idx = {}
        for q in clS:
            for u in act_info[q][2]:
                g_idx[q, u] = nvS
                nvS += 1

        II, JJ, VV, bb = [], [], [], []
        rn = 0
        p_row = {}
        r_row = {}
        for q in clS:
            p_row[q] = rn
            II.append(rn)
            JJ.append(z_idx[q])
            VV.append(-1.0)
            for u in act_info[q][2]:
                II.append(rn)
                JJ.append(g_idx[q, u])
                VV.append(-0.5)
            bb.append(-1.0)
            rn += 1
            if act_info[q][2]:
                for u in act_info[q][2]:
                    II.append(rn)
                    JJ.append(g_idx[q, u])
                    VV.append(1.0)
                bb.append(1.0)
                rn += 1
        for k in miss:
            tk = act_rows[k]
            for q in clS:
                d2 = act_info[q][2]
                co = [(g_idx[q, u], 0.5 * min(1.0, tk[u] / d2[u])) for u in d2 if tk[u]]
                if co:
                    r_row[k, q] = rn
                    II.append(rn)
                    JJ.append(z_idx[k])
                    VV.append(-1.0)
                    for j, v in co:
                        II.append(rn)
                        JJ.append(j)
                        VV.append(v)
                    bb.append(0.0)
                    rn += 1
        cS = np.zeros(nvS)
        for k in miss:
            cS[z_idx[k]] = float(act_alpha[k])
        if rn == 0:
            lam_S = sum(act_alpha[k] for k in hit)
        else:
            AS = coo_matrix((VV, (II, JJ)), shape=(rn, nvS)).tocsr()
            resS = linprog(cS, A_ub=AS, b_ub=bb, method="highs")
            assert resS.success
            mS = -resS.ineqlin.marginals
            p_f = {q: Fraction(max(0.0, float(mS[p_row[q]]))).limit_denominator(max_den) for q in clS}
            r_f = {(k, q): Fraction(max(0.0, float(mS[r_row[k, q]]))).limit_denominator(max_den) for (k, q) in r_row}
            for k in miss:
                tot_k = (p_f[k] if k in clS_set else Fraction(0)) + sum(r_f[k, q] for q in clS if (k, q) in r_f)
                if tot_k > act_alpha[k]:
                    scale = act_alpha[k] / tot_k
                    if k in clS_set:
                        p_f[k] *= scale
                    for q in clS:
                        if (k, q) in r_f:
                            r_f[k, q] *= scale
            for k in miss:
                tot_k = (p_f[k] if k in clS_set else Fraction(0)) + sum(r_f[k, q] for q in clS if (k, q) in r_f)
                assert tot_k <= act_alpha[k]
            beta_f = {}
            for q in clS:
                d2 = act_info[q][2]
                if not d2:
                    beta_f[q] = Fraction(0)
                else:
                    mx = Fraction(0)
                    for u, du in d2.items():
                        val_u = Fraction(1, 2) * p_f[q]
                        for k in miss:
                            if (k, q) in r_f and act_rows[k][u]:
                                val_u -= Fraction(1, 2) * min(Fraction(1), Fraction(act_rows[k][u], du)) * r_f[k, q]
                        if val_u > mx:
                            mx = val_u
                    beta_f[q] = mx
            lam_S = sum(act_alpha[k] for k in hit) + sum(p_f[q] - beta_f[q] for q in clS)
        if lam_S < min_lam:
            min_lam = lam_S
            worst_S = S

    num = sum(act_alpha[k] * sum(act_rows[k]) for k in range(K))
    exact_ub = num / min_lam
    return exact_ub, num, min_lam, worst_S, [(act_rows[k], str(act_alpha[k])) for k in range(K)]


def main():
    t_all = time.time()
    G338_E = [(0, 1), (0, 4), (1, 2), (1, 4), (2, 3), (4, 5), (5, 6)]
    grf_g338 = verify_gamma_rf_exact(
        7,
        G338_E,
        [Fraction(1), Fraction(0), Fraction(1), Fraction(1), Fraction(0), Fraction(1), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    )
    H8_E = [(0, 5), (0, 6), (1, 2), (1, 4), (2, 6), (2, 7), (3, 7), (4, 6)]
    grf_h8 = verify_gamma_rf_exact(
        8,
        H8_E,
        [Fraction(1), Fraction(1), Fraction(0), Fraction(1), Fraction(1), Fraction(1), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0)] * 8,
    )
    T8_E = [(0, 4), (0, 5), (1, 4), (1, 6), (2, 3), (3, 4), (3, 7)]
    grf_t8 = verify_gamma_rf_exact(
        8,
        T8_E,
        [Fraction(1), Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0)] * 8,
    )

    for name, n, E, grf in [("G338", 7, G338_E, grf_g338), ("H8", 8, H8_E, grf_h8), ("Tree8", 8, T8_E, grf_t8)]:
        t0 = time.time()
        seed_rows = _sfr_seed_rows(n, E)
        ub, num, min_lam, worst_S, cert = verify_exact_sfr_dual(n, E, seed_rows, maxS=None, max_den=2000)
        assert ub < grf, f"{name} failed to certify < grf: {ub} vs {grf}"
        print(
            f"  CERTIFIED FULL EXACT SFR_2({name}) <= {ub} ({float(ub):.6f}) < {grf} = gamma_Rf({name}) "
            f"(all {(1 << n) - 1} subsets, {len(cert)} active dual rows, {time.time() - t0:.2f}s)",
            flush=True,
        )

    for name, n, E, expected in [
        ("C4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], Fraction(8, 3)),
        ("P5", 5, [(0, 1), (1, 2), (2, 3), (3, 4)], Fraction(4)),
    ]:
        seed_rows = _sfr_seed_rows(n, E)
        ub, num, min_lam, worst_S, cert = verify_exact_sfr_dual(n, E, seed_rows, maxS=None, max_den=2000)
        assert ub >= expected, f"Control {name} got impossible UB {ub} < {expected}!"
        print(f"  CONTROL {name}: exact dual UB = {ub} >= {expected}", flush=True)

    print(f"verify_b1_refutation: PASS — all 3 Bridge (B1) refutations + 2 controls verified ({time.time() - t_all:.2f}s)")


if __name__ == "__main__":
    main()
