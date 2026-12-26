#!/usr/bin/env python3
"""
Verification Suite: Computational and Combinatorial Checks for
"Concentration, Gaussian Limit Laws, and Non-Concentration of the Independence
Number of G(n, m) and G(n, p) Below m = n^{5/4}".

Includes all 9 non-circular gates (Gates 1-5 and Gates A, B, C, D with
upgraded Gates A1, A2, B, C, and D2):
  Gate 1:   Truncated threshold & acyclicity checks (K_4 acyclicity, truncated
            r <= r_C decay vs unrestricted r/k > 1/3 blowup, G(n, m) sensitivity).
  Gate 2:   Difference Lemma on asymmetric Poisson-like sequences (with r optimized
            at the smooth mode r_0(k, d)) and brute-force pairing identity.
  Gate 3:   G(n, m) Monte Carlo for S_2 CLT, excess kurtosis kappa_4 ~ 12/n,
            and S_2..S_6 concentration scales.
  Gate 4:   Unequal-degree coverage saddle f*(d) stationarity & stratified excess.
  Gate 5:   Per-edge decoupling, D_12 bias & Phi shift, w_PP*w_UU == w_PU^2,
            frozen-(tau_2, pi_2) derivatives, M_2 centre identity, and 10-piece
            heterogeneous pairwise simplicity cancellation.
  Gate A:   Centred (gD) evaluated directly under Q_prod:
            (A1) 7-block Poisson-like, extremal D_m^adm-boundary, and explicit
                 S_2 = 29.5*n*dbar sequences at n = 10^300 (all metrics measured
                 directly from the fixed-point solver, zero hardcoded ratios);
            (A2) sampled Poisson degrees Monte Carlo at n = 3,000,000 using
                 size-repair resampling.
  Gate B:   Cross-term, frozen-parameter, and 16-scale audit across beta in
            [0.21, 0.32] with z = rho^2 / e^2 (zero omitted rows).
  Gate C:   Smooth r-mode r_0(k, d) on [1, r_C(k)], separate r = 0 check,
            small-r curvature -(1 - 1/(2r) + O(1/r^2 + 1/L^2))/r at r in
            {1, 2, 5, 10, 20}, strict concavity on [1, r_C], and > 1 - 1e-100
            window capture.
  Gate D:   (D1) Two independent solvers (annealed G(n, m) vs quenched G(n, d_ref))
                 across beta in {0.21, 0.23, 0.249};
            (D2) Full Poisson degree-law quenched vs annealed solver WITH
                 coverage AND r = r_0 across dbar in {10^3, 10^4, 10^5}, verifying
                 convergence of (annealed - quenched) / (0.25 * rho^6 * dbar^2) -> 1
                 despite three cancelling O(L^7 / dbar^4) groups sharing the common
                 leading scale 0.5 * a^3 * z^2 at r = r_0.

Run: python3 -W error scripts/verify_alpha_wall_breaker.py
"""

from __future__ import annotations

import itertools
import math
import time
import mpmath as mp
import numpy as np

mp.mp.dps = 220


# =============================================================================
# SHARED HIGH-PRECISION COMBINATORIAL & SMOOTH-EXPONENT HELPERS
# =============================================================================

def mp_log_binom(n: mp.mpf, k: mp.mpf) -> mp.mpf:
    """Cancellation-free ln(C(n, k)) valid to 150+ digits for all k/n in (0, 1)."""
    if k == 0 or k == n:
        return mp.mpf("0")
    if n < mp.mpf("1e8"):
        return mp.loggamma(n + 1) - mp.loggamma(k + 1) - mp.loggamma(n - k + 1)
    x = k / n
    ent = k * (mp.log(n) - mp.log(k)) - (n - k) * mp.log1p(-x)
    stirl = -mp.mpf("0.5") * mp.log(2 * mp.pi * k * (1 - x))
    corr = (1 / (12 * n) - 1 / (12 * k) - 1 / (12 * (n - k))
            - 1 / (360 * n ** 3) + 1 / (360 * k ** 3) + 1 / (360 * (n - k) ** 3))
    return ent + stirl + corr


def mp_log_fall(A: mp.mpf, B: mp.mpf) -> mp.mpf:
    """Cancellation-free ln(A! / (A - B)!)."""
    if B == 0:
        return mp.mpf("0")
    if A < mp.mpf("1e8"):
        return mp.loggamma(A + 1) - mp.loggamma(A - B + 1)
    u = B / A
    return (B * mp.log(A) - (A - B + mp.mpf("0.5")) * mp.log1p(-u) - B
            + (1 / (12 * A) - 1 / (12 * (A - B))))


def mp_log_avoid_Gnm(N_pairs: mp.mpf, m: mp.mpf, F: mp.mpf, r: mp.mpf) -> mp.mpf:
    """Exact ln(C(N - F - r, m - r) / C(N, m))."""
    return mp_log_fall(m, r) + mp_log_fall(N_pairs - m, F) - mp_log_fall(N_pairs, F + r)


def mp_log_double_fact_odd(two_r: mp.mpf) -> mp.mpf:
    """Exact ln((2r - 1)!!)."""
    r = two_r / 2
    if r == 0:
        return mp.mpf("0")
    if r < mp.mpf("1e8"):
        return mp.loggamma(two_r + 1) - r * mp.log(2) - mp.loggamma(r + 1)
    return r * (mp.log(two_r) - 1) + mp.mpf("0.5") * mp.log(2) - 1 / (24 * r) + 7 / (2880 * r ** 3)


def mp_exact_log_EX_Gnm(n: mp.mpf, m: mp.mpf, k: mp.mpf, r: mp.mpf) -> mp.mpf:
    """Exact annealed ln E_{G(n, m)}[X_{k, r}]."""
    t = k - r
    N_pairs = n * (n - 1) / 2
    U = n - t - 2 * r
    F = t * (t - 1) / 2 + 2 * r * t
    log_comb = mp_log_binom(n, t) + mp_log_binom(n - t, 2 * r) + mp_log_double_fact_odd(2 * r)
    log_avoid = mp_log_avoid_Gnm(N_pairs, m, F, r)
    N_rem = N_pairs - F - r
    p_prime = (m - r) / N_rem
    q_prime = -mp.log1p(-p_prime)
    ex0 = mp.exp(-t * q_prime)
    ex1 = t * p_prime * mp.exp(-(t - 1) * q_prime)
    log_cov = U * mp.log1p(-(ex0 + ex1))
    return log_comb + log_avoid + log_cov


def mp_solve_k_ext_Gnm(n: mp.mpf, m: mp.mpf, target_log: mp.mpf = mp.mpf("0")) -> tuple[mp.mpf, mp.mpf]:
    """
    Independent Solver 1 (Annealed G(n, m)):
    Solve ln(sum_{0 <= r <= r_C} E_{G(n, m)}[X_{k, r}]) = target_log in K(n, dbar),
    locating the exact r-mode on [1, r_C] via Newton's method at each k.
    """
    N_pairs = n * (n - 1) / 2
    p = m / N_pairs
    d = n * p
    ln_d = mp.log(d)

    def max_over_r(k_val: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
        a = k_val * p
        r = (n / 2) * a * mp.exp(-a)
        r_C = k_val / (mp.log(n) ** 3)
        if r < mp.mpf("1"):
            return mp_exact_log_EX_Gnm(n, m, k_val, mp.mpf("0")), mp.mpf("0")
        for _ in range(18):
            h = r * mp.mpf("1e-22")
            f0 = mp_exact_log_EX_Gnm(n, m, k_val, r)
            fp = mp_exact_log_EX_Gnm(n, m, k_val, r + h)
            fm = mp_exact_log_EX_Gnm(n, m, k_val, r - h)
            g1 = (fp - fm) / (2 * h)
            g2 = (fp - 2 * f0 + fm) / (h * h)
            step = g1 / g2
            while r - step <= 1 or r - step >= r_C:
                step *= mp.mpf("0.5")
            r = r - step
            if abs(step) < r * mp.mpf("1e-45"):
                break
        val = mp_exact_log_EX_Gnm(n, m, k_val, r)
        return val + mp.mpf("0.5") * mp.log(2 * mp.pi * r), r

    k0 = (2 * ln_d - 2 * mp.log(ln_d) + 2 * (1 - mp.log(2)) + 1) / p
    k1 = k0 + mp.mpf("1.0")
    f0, _ = max_over_r(k0)
    f1, _ = max_over_r(k1)
    f0 -= target_log
    f1 -= target_log
    for _ in range(25):
        if abs(f1 - f0) < mp.mpf("1e-80"):
            break
        k2 = k1 - f1 * (k1 - k0) / (f1 - f0)
        f2, _ = max_over_r(k2)
        f2 -= target_log
        k0, f0, k1, f1 = k1, f1, k2, f2
        if abs(f1) < mp.mpf("1e-50"):
            break
    _, r_star = max_over_r(k1)
    return k1, r_star


def build_asymmetric_moment_matched_blocks(
    d: mp.mpf,
    target_m2: mp.mpf,
    target_m3: mp.mpf,
    target_m4: mp.mpf,
    target_m5: mp.mpf,
    target_m6: mp.mpf,
    x_scale: mp.mpf = mp.mpf("1"),
) -> tuple[list[mp.mpf], list[mp.mpf]]:
    """
    Construct a 7-block discrete degree distribution (weights w_i summing to 1,
    offsets delta_i with sum w_i delta_i = 0) whose central moments sum w_i delta_i^j
    match target_m2..target_m6 exactly to working precision.
    """
    sd = mp.sqrt(d) * x_scale
    x_nodes = [mp.mpf(s) for s in ["-3.1", "-1.9", "-0.8", "0.0", "0.9", "2.1", "3.4"]]
    nodes = [x * sd for x in x_nodes]
    M = mp.matrix([[x_nodes[i] ** j for i in range(7)] for j in range(7)])
    rhs = mp.matrix([
        mp.mpf("1"),
        mp.mpf("0"),
        target_m2 / (sd ** 2),
        target_m3 / (sd ** 3),
        target_m4 / (sd ** 4),
        target_m5 / (sd ** 5),
        target_m6 / (sd ** 6),
    ])
    w = mp.lu_solve(M, rhs)
    weights = [w[i] for i in range(7)]
    assert all(wi > 0 for wi in weights), f"Non-positive block weights: {[float(wi) for wi in weights]}"
    return weights, nodes


def mp_eval_smooth_quenched(
    n: mp.mpf,
    d: mp.mpf,
    weights: list[mp.mpf],
    deltas: list[mp.mpf],
    k_val: mp.mpf,
    r_val: mp.mpf,
) -> tuple[mp.mpf, dict[str, object]]:
    """
    Evaluate the exact smooth quenched first-moment exponent Psi_sm(k, r; d)
    and return the self-consistent fixed-point M_prod parameters (p_b, q_b, f_star,
    bar_Delta_T, bar_Delta_P, bar_Q_T, bar_Q_P, theta_T_eff, theta_P_eff).
    """
    two_m = n * d
    degs = [d + dl for dl in deltas]
    counts = [n * w for w in weights]
    nb = len(weights)
    t = k_val - r_val
    rho = t / n

    p_b = [rho] * nb
    q_b = [2 * r_val / n] * nb
    f_star = rho
    theta_T_eff = rho
    theta_P_eff = rho

    for _ in range(18):
        D_T = sum(counts[b] * p_b[b] * degs[b] for b in range(nb))
        D_P = sum(counts[b] * q_b[b] * degs[b] for b in range(nb))
        D_U = two_m - D_T - D_P
        aT = D_T / two_m
        aP = D_P / two_m
        theta_T_star = -(-mp.log1p(-(aT + aP)) + 2 * mp.log1p(-(2 * aT + aP)) - mp.log1p(-2 * aT))
        theta_P_star = -(-mp.log1p(-(aT + aP)) + mp.log1p(-(2 * aT + aP)))
        theta_T_adj = theta_T_star - 2 * r_val / (two_m - 2 * D_T)

        U_b = [counts[b] * (1 - p_b[b] - q_b[b]) for b in range(nb)]
        f_cur = D_T / D_U
        for _ in range(12):
            qf = -mp.log1p(-f_cur)
            lhs = mp.mpf("0")
            for b in range(nb):
                db = degs[b]
                p01 = mp.exp(-db * qf) + db * f_cur * mp.exp(-(db - 1) * qf)
                kap = (db - 1) * f_cur * mp.exp(-(db - 1) * qf) / (1 - p01)
                lhs += U_b[b] * db * f_cur * (1 + kap)
            f_cur *= D_T / lhs
            if abs(lhs - D_T) < D_T * mp.mpf("1e-120"):
                break
        f_star = f_cur
        qf = -mp.log1p(-f_star)
        P2_b = []
        kap_num = mp.mpf("0")
        for b in range(nb):
            db = degs[b]
            p01 = mp.exp(-db * qf) + db * f_star * mp.exp(-(db - 1) * qf)
            P2 = 1 - p01
            P2_b.append(P2)
            kap = (db - 1) * f_star * mp.exp(-(db - 1) * qf) / P2
            kap_num += U_b[b] * db * kap
        bar_kap = kap_num / D_U
        f_glob = D_T / D_U
        kap_T = mp.log((1 + bar_kap) * (1 - f_star) / (1 - f_glob)) - mp.log((1 - f_glob) / (1 - f_star))
        kap_P = -mp.log((1 - f_glob) / (1 - f_star))

        theta_T_eff = theta_T_adj - kap_T
        theta_P_eff = theta_P_star - kap_P
        wT = [mp.exp(-theta_T_eff * deltas[b]) / P2_b[b] for b in range(nb)]
        wP = [(degs[b] / d) * mp.exp(-theta_P_eff * deltas[b]) / P2_b[b] for b in range(nb)]

        zT = rho / (1 - rho)
        zP = (2 * r_val / n) / (1 - rho) if r_val > 0 else mp.mpf("0")
        for _ in range(16):
            den = [1 + zT * wT[b] + zP * wP[b] for b in range(nb)]
            sT = sum(counts[b] * zT * wT[b] / den[b] for b in range(nb))
            zT *= t / sT
            if r_val > 0:
                sP = sum(counts[b] * zP * wP[b] / den[b] for b in range(nb))
                zP *= (2 * r_val) / sP
                if abs(sT - t) < t * mp.mpf("1e-120") and abs(sP - 2 * r_val) < 2 * r_val * mp.mpf("1e-120"):
                    break
            else:
                if abs(sT - t) < t * mp.mpf("1e-120"):
                    break
        den = [1 + zT * wT[b] + zP * wP[b] for b in range(nb)]
        p_new = [zT * wT[b] / den[b] for b in range(nb)]
        q_new = [zP * wP[b] / den[b] for b in range(nb)]
        max_dp = max(abs(p_new[b] - p_b[b]) for b in range(nb))
        p_b, q_b = p_new, q_new
        if max_dp < rho * mp.mpf("1e-100"):
            break

    t_b = [counts[b] * p_b[b] for b in range(nb)]
    r2_b = [counts[b] * q_b[b] for b in range(nb)]
    U_b = [counts[b] - t_b[b] - r2_b[b] for b in range(nb)]
    D_T = sum(t_b[b] * degs[b] for b in range(nb))
    D_P = sum(r2_b[b] * degs[b] for b in range(nb))
    D_U = two_m - D_T - D_P
    aT, aP = D_T / two_m, D_P / two_m

    log_ent = mp.mpf("0")
    for b in range(nb):
        pb, qb, ub = p_b[b], q_b[b], 1 - p_b[b] - q_b[b]
        log_ent += counts[b] * (-pb * mp.log(pb) - (qb * mp.log(qb) if qb > 0 else 0) - ub * mp.log(ub))
    V_T = sum(counts[b] * p_b[b] * (1 - p_b[b]) for b in range(nb))
    if r_val > 0:
        V_P = sum(counts[b] * q_b[b] * (1 - q_b[b]) for b in range(nb))
        C_TP = -sum(counts[b] * p_b[b] * q_b[b] for b in range(nb))
        det_V = V_T * V_P - C_TP * C_TP
        # Smooth continuous Stirling approximation for (2r - 1)!! matching the paper
        log_df = r_val * (mp.log(2 * r_val) - 1) + mp.mpf("0.5") * mp.log(2)
        log_comb = log_ent + log_df - mp.log(2 * mp.pi) - mp.mpf("0.5") * mp.log(det_V)
    else:
        log_comb = log_ent - mp.mpf("0.5") * mp.log(2 * mp.pi * V_T)

    log_avoid = two_m * ((1 - aT - aP) * mp.log1p(-(aT + aP))
                         - (1 - 2 * aT - aP) * mp.log1p(-(2 * aT + aP))
                         + mp.mpf("0.5") * (1 - 2 * aT) * mp.log1p(-2 * aT))
    M_O = two_m - 2 * D_T
    log_match = (sum(r2_b[b] * mp.log(degs[b]) for b in range(nb)) - r_val * mp.log(M_O)) if r_val > 0 else mp.mpf("0")

    f_glob = D_T / D_U
    qf = -mp.log1p(-f_star)
    log_cov = D_U * (f_glob * mp.log(f_glob / f_star) + (1 - f_glob) * mp.log((1 - f_glob) / (1 - f_star)))
    for b in range(nb):
        db = degs[b]
        p01 = mp.exp(-db * qf) + db * f_star * mp.exp(-(db - 1) * qf)
        log_cov += U_b[b] * mp.log1p(-p01)

    a_eff = D_T / n
    log_simp = -a_eff * a_eff / 4 + a_eff / 2
    psi_sm = log_comb + log_avoid + log_match + log_cov + log_simp

    bar_Delta_T = sum(t_b[b] * deltas[b] for b in range(nb))
    bar_Delta_P = sum(r2_b[b] * deltas[b] for b in range(nb))
    bar_Q_T = sum(t_b[b] * (deltas[b] ** 2) for b in range(nb))
    bar_Q_P = sum(r2_b[b] * (deltas[b] ** 2) for b in range(nb))

    info = {
        "p_b": p_b,
        "q_b": q_b,
        "f_star": f_star,
        "D_T": D_T,
        "D_P": D_P,
        "bar_Delta_T": bar_Delta_T,
        "bar_Delta_P": bar_Delta_P,
        "bar_Q_T": bar_Q_T,
        "bar_Q_P": bar_Q_P,
        "theta_T_eff": theta_T_eff,
        "theta_P_eff": theta_P_eff,
    }
    return psi_sm, info


def mp_find_r0_quenched(
    n: mp.mpf,
    d: mp.mpf,
    weights: list[mp.mpf],
    deltas: list[mp.mpf],
    k_val: mp.mpf,
) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    """
    Locate the exact unique maximizer r_0(k, d) of Psi_sm(k, r; d) on [1, r_C(k)]
    via Newton's method, returning (r_0, Psi_sm(k, r_0), curvature_g2).
    """
    a_approx = k_val * d / n
    r = (n / 2) * a_approx * mp.exp(-a_approx)
    r_C = k_val / (mp.log(n) ** 3)
    g2 = -1 / r
    for _ in range(18):
        h = r * mp.mpf("1e-35")
        f0, _ = mp_eval_smooth_quenched(n, d, weights, deltas, k_val, r)
        fp, _ = mp_eval_smooth_quenched(n, d, weights, deltas, k_val, r + h)
        fm, _ = mp_eval_smooth_quenched(n, d, weights, deltas, k_val, r - h)
        g1 = (fp - fm) / (2 * h)
        g2 = (fp - 2 * f0 + fm) / (h * h)
        step = g1 / g2
        while r - step <= 1 or r - step >= r_C:
            step *= mp.mpf("0.5")
        r = r - step
        if abs(step) < r * mp.mpf("1e-45"):
            break
    val0, _ = mp_eval_smooth_quenched(n, d, weights, deltas, k_val, r)
    return r, val0, g2


def mp_solve_k_multiblock_cfg(
    n: mp.mpf,
    d: mp.mpf,
    weights: list[mp.mpf],
    deltas: list[mp.mpf],
    target_log: mp.mpf = mp.mpf("0"),
) -> tuple[mp.mpf, mp.mpf]:
    """
    Independent Solver 2 (Quenched G(n, d)):
    Solve ln(sum_{0 <= r <= r_C} E_{G(n, d)}[X_{k, r}]) = target_log in K(n, dbar),
    maximizing the exact smooth exponent Psi_sm(k, r; d) on [1, r_C(k)] at every step.
    """
    def eval_total_log_EX(k_val: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
        r0, val0, g2 = mp_find_r0_quenched(n, d, weights, deltas, k_val)
        return val0 + mp.mpf("0.5") * mp.log(2 * mp.pi / (-g2)), r0

    ln_d = mp.log(d)
    p = d / n
    k0 = (2 * ln_d - 2 * mp.log(ln_d) + 2 * (1 - mp.log(2)) + 1) / p
    k1 = k0 + mp.mpf("1.0")
    f0, _ = eval_total_log_EX(k0)
    f1, _ = eval_total_log_EX(k1)
    f0 -= target_log
    f1 -= target_log
    for _ in range(20):
        if abs(f1 - f0) < mp.mpf("1e-90"):
            break
        k2 = k1 - f1 * (k1 - k0) / (f1 - f0)
        f2, _ = eval_total_log_EX(k2)
        f2 -= target_log
        k0, f0, k1, f1 = k1, f1, k2, f2
        if abs(f1) < mp.mpf("1e-40"):
            break
    _, r_star = eval_total_log_EX(k1)
    return k1, r_star


# =============================================================================
# GATE 1: ACYCLICITY, TRUNCATED r <= r_C PROFILE, AND G(n, m) SENSITIVITY
# =============================================================================

def count_Y_on_K4(require_acyclic: bool) -> dict[tuple[int, int], int]:
    """Brute-force enumeration of Y_{k, r}(K_4) with and without acyclicity."""
    V = [0, 1, 2, 3]
    adj = {u: {v for v in V if v != u} for u in V}
    counts: dict[tuple[int, int], int] = {}
    for k in range(5):
        for r in range(k + 1):
            t = k - r
            if t + 2 * r > 4:
                continue
            cnt = 0
            for T in itertools.combinations(V, t):
                Tset = set(T)
                if len(Tset) >= 2:
                    continue
                rem = [v for v in V if v not in Tset]
                for P in itertools.combinations(rem, 2 * r):
                    Pset = set(P)
                    if Tset and Pset:
                        continue
                    K_nodes = list(Tset | Pset)
                    if require_acyclic and len(K_nodes) > 2:
                        continue
                    n_match = {0: 1, 1: 1, 2: 3}.get(r, 0)
                    U = [w for w in V if w not in Tset and w not in Pset]
                    comps = [set(K_nodes)] if K_nodes else []
                    ok = True
                    for w in U:
                        c_w = sum(1 for u in Tset if u in adj[w])
                        in_single_comp = any(sum(1 for u in C if u in adj[w]) >= 2 for C in comps)
                        if not (c_w >= 2 or in_single_comp):
                            ok = False
                            break
                    if ok:
                        cnt += n_match
            if cnt > 0:
                counts[(k, r)] = cnt
    return counts


def run_gate_1() -> None:
    print("=" * 98)
    print("GATE 1: ACYCLICITY, TRUNCATED r <= r_C PROFILE, AND G(n, m) SENSITIVITY")
    print("=" * 98)

    y_no_acyc = count_Y_on_K4(require_acyclic=False)
    y_acyc = count_Y_on_K4(require_acyclic=True)
    max_k_no_acyc = max(k for (k, _) in y_no_acyc)
    max_k_acyc = max(k for (k, _) in y_acyc)
    print(f"  [1A] K_4 enumeration (alpha(K_4) = 1):")
    print(f"       Without acyclicity: max k = {max_k_no_acyc} (Y_{{2,2}} = {y_no_acyc[(2,2)]})")
    print(f"       With acyclicity:    max k = {max_k_acyc} (exact)")
    assert max_k_no_acyc == 2 and y_no_acyc[(2, 2)] == 3
    assert max_k_acyc == 1 and (2, 2) not in y_acyc

    print("\n  [1B] Truncated [0, r_C] geometric decay vs excluded r/k > 1/3 blowup:")
    for log10_n, gamma_s in [(30, "0.70"), (100, "0.78")]:
        n = mp.power(10, log10_n)
        N_pairs = n * (n - 1) / 2
        p = mp.power(n, -mp.mpf(gamma_s))
        m0 = p * N_pairs
        k_star, r0 = mp_solve_k_ext_Gnm(n, m0)
        L = mp.log(n)
        r_C = k_star / (L ** 3)
        scale = k_star * mp.log(n / k_star)
        val_r0 = mp_exact_log_EX_Gnm(n, m0, k_star, r0)
        val_3r0 = mp_exact_log_EX_Gnm(n, m0, k_star, 3 * r0)
        val_rC = mp_exact_log_EX_Gnm(n, m0, k_star, r_C)
        val_040 = mp_exact_log_EX_Gnm(n, m0, k_star, mp.mpf("0.40") * k_star)
        val_045 = mp_exact_log_EX_Gnm(n, m0, k_star, mp.mpf("0.45") * k_star)
        step_3r0 = mp_exact_log_EX_Gnm(n, m0, k_star, 3 * r0 + 1) - val_3r0
        step_rC = mp_exact_log_EX_Gnm(n, m0, k_star, r_C) - mp_exact_log_EX_Gnm(n, m0, k_star, r_C - 1)
        print(f"       n=10^{log10_n}, gamma={gamma_s}: ln E(r_C)-ln E(r0) = {float(val_rC - val_r0):.2e}, "
              f"step(3r0) = {float(step_3r0):+.3f}, step(r_C) = {float(step_rC):+.3f}, "
              f"ln E(0.45k)/scale = {float(val_045/scale):+.4f}")
        assert val_3r0 - val_r0 < -mp.mpf("100")
        assert val_rC - val_r0 < -mp.mpf("1000")
        assert step_3r0 < -mp.mpf("0.9") and step_rC < -mp.mpf("1.0")
        assert val_040 / scale > mp.mpf("0.10") and val_045 / scale > mp.mpf("0.15")

    print("\n  [1C] Exact G(n, m) sensitivity across Theorem 3 window (every row asserted):")
    print(f"  {'log10(n)':>8} {'gamma':>6} {'sig1_num':>12} {'sig1_2nd':>12} {'err_2nd':>10} {'hyp_corr':>10}")
    for log10_n in [100, 140]:
        n = mp.power(10, log10_n)
        N_pairs = n * (n - 1) / 2
        for gamma_s in ["0.68", "0.70", "0.73", "0.76"]:
            gamma = mp.mpf(gamma_s)
            p = mp.power(n, -gamma)
            m0 = p * N_pairs
            sig_M = mp.sqrt(N_pairs * p * (1 - p))
            k0, r0 = mp_solve_k_ext_Gnm(n, m0)
            kp, _ = mp_solve_k_ext_Gnm(n, m0 + sig_M)
            km, _ = mp_solve_k_ext_Gnm(n, m0 - sig_M)
            sig1_num = abs((kp - km) / (2 * sig_M)) * sig_M
            sig1_2nd = (k0 * k0 / (n * n * (mp.log(n / k0) + 2))) * sig_M
            err_2nd = abs(sig1_num - sig1_2nd) / sig1_num
            a = k0 * p
            hyp_corr = (2 * k0 / n) * ((2 * r0 * a) ** 2) / (2 * n * a)
            print(f"  {log10_n:8d} {gamma_s:>6} {float(sig1_num):12.4e} {float(sig1_2nd):12.4e} "
                  f"{float(err_2nd):10.2e} {float(hyp_corr):10.2e}")
            assert err_2nd < mp.mpf("1e-5")
            assert hyp_corr < mp.mpf("1e-5")

    print("  [PASS] Gate 1 passed.\n")


# =============================================================================
# GATE 2: DIFFERENCE LEMMA (WITH OPTIMIZED r-MODE) & BRUTE-FORCE PAIRINGS
# =============================================================================

def brute_force_pairings_indep_prob(deg_seq: list[int], I_indices: list[int]) -> tuple[int, int]:
    stubs: list[int] = []
    for v, dv in enumerate(deg_seq):
        stubs.extend([v] * dv)
    I_set = set(I_indices)
    total = 0
    indep = 0

    def rec(rem: list[int], ok: bool) -> None:
        nonlocal total, indep
        if not rem:
            total += 1
            if ok:
                indep += 1
            return
        first = rem[0]
        for idx in range(1, len(rem)):
            partner = rem[idx]
            edge_in_I = (first in I_set) and (partner in I_set)
            rec(rem[1:idx] + rem[idx + 1:], ok and (not edge_in_I))

    rec(stubs, True)
    return indep, total


def run_gate_2() -> None:
    print("=" * 98)
    print("GATE 2: EXACT DIFFERENCE LEMMA (OPTIMIZED r-MODE) & BRUTE-FORCE PAIRING IDENTITY")
    print("=" * 98)

    test_cases = [
        ([1, 2, 2, 3, 2], [0, 1]),
        ([1, 1, 2, 2, 2, 2], [0, 2, 3]),
        ([2, 3, 1, 2, 2, 2], [0, 2]),
        ([1, 2, 3, 2, 2, 2], [0, 1, 3]),
    ]
    print("  [2A] Brute-force pairing check of P(e(I) = 0) == 2^{D_I} (m)_{D_I} / (2m)_{D_I}:")
    for deg_seq, I_idx in test_cases:
        two_m = sum(deg_seq)
        m = two_m // 2
        D_I = sum(deg_seq[i] for i in I_idx)
        indep, total = brute_force_pairings_indep_prob(deg_seq, I_idx)
        num = (2 ** D_I) * math.perm(m, D_I)
        den = math.perm(two_m, D_I)
        assert indep * den == total * num
        print(f"       d={deg_seq}, I={I_idx}: {indep}/{total} == {num}/{den} (EXACT)")

    print("\n  [2B] Difference Lemma for asymmetric d, d' in D_m^typ (n=10^100, r optimized via Psi_sm):")
    n = mp.power(10, 100)
    print(f"  {'beta':>6} {'sig2':>12} {'dk_exact':>12} {'c2*dS2':>12} {'|rem|/sig2':>12}")
    for beta_s in ["0.21", "0.23", "0.249"]:
        beta = mp.mpf(beta_s)
        d = mp.power(n, beta)
        p = d / (n - 1)
        q = 1 - p
        sig2 = 4 * mp.sqrt(2) * (mp.log(d) ** 2) / (mp.power(n, mp.mpf("1.5")) * p * p)
        m2_0 = d * q
        m3_0 = d * q * (1 - 2 * p)
        m4_0 = 3 * (d * q) ** 2 + d * q * (1 - 6 * p + 6 * p * p)
        m5_0 = 10 * (d * q) ** 2 * (1 - 2 * p) + d * q * (1 - 14 * p + 36 * p * p - 24 * p ** 3)
        m6_0 = 15 * (d * q) ** 3 + 25 * (d * q) ** 2 * ((1 - 2 * p) ** 2) + d * q
        w_ref, del_ref = build_asymmetric_moment_matched_blocks(d, m2_0, m3_0, m4_0, m5_0, m6_0)
        dS2_per_v = mp.sqrt(2 / n) * d
        dS3_per_v = -mp.mpf("3") * mp.power(d, mp.mpf("1.5")) / mp.sqrt(n)
        dS4_per_v = mp.mpf("4") * (d ** 2) / mp.sqrt(n)
        dS5_per_v = -mp.mpf("5") * mp.power(d, mp.mpf("2.5")) / mp.sqrt(n)
        dS6_per_v = mp.mpf("6") * (d ** 3) / mp.sqrt(n)
        w_pert, del_pert = build_asymmetric_moment_matched_blocks(
            d, m2_0 + dS2_per_v, m3_0 + dS3_per_v, m4_0 + dS4_per_v, m5_0 + dS5_per_v, m6_0 + dS6_per_v
        )
        k_ref, _ = mp_solve_k_multiblock_cfg(n, d, w_ref, del_ref)
        k_pert, _ = mp_solve_k_multiblock_cfg(n, d, w_pert, del_pert)
        dk_exact = k_pert - k_ref
        step_exact = mp.log(n / k_ref) + 2
        c2 = (k_ref ** 3) / (2 * (n ** 3) * step_exact)
        pred = c2 * (n * dS2_per_v)
        rel_rem = abs(dk_exact - pred) / sig2
        print(f"  {beta_s:>6} {float(sig2):12.4e} {float(dk_exact):12.4e} {float(pred):12.4e} {float(rel_rem):12.3e}")
        assert rel_rem < mp.mpf("1e-5")

    print("  [PASS] Gate 2 passed.\n")


# =============================================================================
# GATE A: EXACT-CENTRED (gD) UNDER Q_PROD — EXTREMAL D_m^adm & MONTE CARLO
# =============================================================================

def run_gate_A() -> None:
    print("=" * 98)
    print("GATE A: EXACT-CENTRED (gD) UNDER Q_PROD (POISSON, EXTREMAL S_2 ~ 30*n*dbar, & MONTE CARLO)")
    print("=" * 98)

    # Part A1: Measure actual fixed-point (bar_Delta_T, bar_Delta_P, bar_Q_T, bar_Q_P) and
    # Bernstein exponents on BOTH Poisson-like 7-block sequences AND genuine extremal sequences
    # with S_2 = 3.0*n*dbar (full D_m^adm boundary with S_6 = 27*n*dbar^3 <= 30*n*dbar^3)
    # and S_2 = 29.5*n*dbar (directly testing the 70*r*dbar bound near S_2 = 30*n*dbar).
    print("  [A1] Exact fixed-point solver at n = 10^300 (zero hardcoded ratios):")
    with mp.workdps(260):
        n = mp.power(10, 300)
        L = mp.log(n)
        print(f"  {'profile':>14} {'beta':>5} {'S2/(nd)':>8} {'old_DT/W':>10} {'old_QT/W':>10} "
              f"{'Q_P/(70rd)':>11} {'min_Bern/L2':>12}")
        for beta_s in ["0.21", "0.23", "0.32"]:
            beta = mp.mpf(beta_s)
            d = mp.power(n, beta)
            D_max = 4 * mp.sqrt(d * L)
            k_val = (2 * mp.log(d) - 2 * mp.log(2 * mp.log(d)) + 2) * n / d

            # (i) Asymmetric Poisson-like 7-block sequence (S_2 = n*d)
            w_p, del_p = build_asymmetric_moment_matched_blocks(
                d, d, d, 3 * d * d + d, 10 * d * d + d, 15 * d ** 3 + 25 * d * d + d
            )
            # (ii) Extremal D_m^adm boundary sequence: symmetric 2-block +/- sqrt(3.0*d),
            #      satisfying (D1) and |S_j| <= 30*n*d^{floor(j/2)} for ALL j = 2..6
            #      (S_2 = 3.0*n*d, S_4 = 9.0*n*d^2, S_6 = 27.0*n*d^3 < 30*n*d^3).
            w_adm = [mp.mpf("0.5"), mp.mpf("0.5")]
            del_adm = [-mp.sqrt(mp.mpf("3.0") * d), mp.sqrt(mp.mpf("3.0") * d)]
            # (iii) Extremal high-S_2 sequence right at S_2 = 29.5*n*d (asymmetric 3-block
            #       satisfying (D1) since max|delta| = 5.9*sqrt(d) << 4*sqrt(d*L) ~ 105*sqrt(d),
            #       and S_2 = 29.5*n*d directly near the 30*n*d cap).
            #       Blocks: (-5.5*sd, +0.2*sd, +5.8*sd) with weights solving sum w = 1,
            #       sum w*x = 0, sum w*x^2 = 29.5.
            sd = mp.sqrt(d)
            xs3 = [mp.mpf("-5.5"), mp.mpf("0.2"), mp.mpf("5.8")]
            M3 = mp.matrix([[mp.mpf("1"), mp.mpf("1"), mp.mpf("1")],
                            xs3,
                            [x * x for x in xs3]])
            w3_vec = mp.lu_solve(M3, mp.matrix([mp.mpf("1"), mp.mpf("0"), mp.mpf("29.5")]))
            w_hi = [w3_vec[i] for i in range(3)]
            del_hi = [x * sd for x in xs3]
            assert all(wi > 0 for wi in w_hi)
            assert max(abs(dl) for dl in del_hi) < D_max

            for name, w_b, del_b, check_adm_bern in [
                ("Pois-7blk", w_p, del_p, True),
                ("Adm-S2=3nd", w_adm, del_adm, True),
                ("Ext-S2=29.5nd", w_hi, del_hi, False),
            ]:
                nb = len(w_b)
                r0, _, _ = mp_find_r0_quenched(n, d, w_b, del_b, k_val)
                t = k_val - r0
                rho = t / n
                _, info = mp_eval_smooth_quenched(n, d, w_b, del_b, k_val, r0)
                bar_DT = info["bar_Delta_T"]
                bar_QT = info["bar_Q_T"]
                bar_QP = info["bar_Q_P"]
                p_b = info["p_b"]
                q_b = info["q_b"]
                counts = [n * wi for wi in w_b]
                S2_meas = sum(counts[b] * (del_b[b] ** 2) for b in range(nb))

                # Old first-order centres (reproducing mis-centred failure)
                old_DT_ctr = -(rho + mp.mpf("1.5") * rho * rho + 2 * r0 / n) * rho * S2_meas
                old_QT_ctr = rho * S2_meas
                old_DT_ratio = abs(bar_DT - old_DT_ctr) / (L * mp.sqrt(t * d))
                old_QT_ratio = abs(bar_QT - old_QT_ctr) / (L * mp.sqrt(t) * d)

                # Measured Q_P + window vs 70 * r0 * d directly from fixed-point bar_QP
                W_DT = 20 * L * mp.sqrt(t * d)
                W_DP = 25 * L * mp.sqrt(r0 * d)
                W_QT = 20 * L * mp.sqrt(t) * d
                W_QP = 20 * L * mp.sqrt(r0) * d
                qp_bound_ratio = (bar_QP + W_QP) / (70 * r0 * d)

                # Measured exact M_prod variances and Bernstein exponents
                A_D = D_max
                A_Q = D_max * D_max
                V_DT = sum(counts[b] * p_b[b] * (1 - p_b[b]) * (del_b[b] ** 2) for b in range(nb))
                V_DP = sum(counts[b] * q_b[b] * (1 - q_b[b]) * (del_b[b] ** 2) for b in range(nb))
                V_QT = sum(counts[b] * p_b[b] * (1 - p_b[b]) * (del_b[b] ** 4) for b in range(nb))
                V_QP = sum(counts[b] * q_b[b] * (1 - q_b[b]) * (del_b[b] ** 4) for b in range(nb))
                exps_L2 = [
                    (W_v * W_v / (2 * V_v + mp.mpf("2") / 3 * A_v * W_v)) / (L * L)
                    for W_v, V_v, A_v in [(W_DT, V_DT, A_D), (W_DP, V_DP, A_D), (W_QT, V_QT, A_Q), (W_QP, V_QP, A_Q)]
                ]
                min_bern = min(exps_L2)
                min_bern_D = min(exps_L2[0], exps_L2[1])

                print(f"  {name:>14} {beta_s:>5} {float(S2_meas/(n*d)):8.3f} {float(old_DT_ratio):10.2e} "
                      f"{float(old_QT_ratio):10.2e} {float(qp_bound_ratio):11.6f} {float(min_bern):12.4f}")
                assert qp_bound_ratio < mp.mpf("0.90"), f"Measured (bar_QP + W_QP)/(70 r d) too large: {qp_bound_ratio}"
                if check_adm_bern:
                    assert min_bern > mp.mpf("3.0"), f"Bernstein exponent < 3 L^2 on D_m^adm: {min_bern}"
                else:
                    # For S_2 = 29.5*n*d, S_4 ~ 870*n*d^2 exceeds D_m^adm's S_4 <= 30*n*d^2 cap,
                    # yet Delta_T, Delta_P Bernstein exponents still exceed 3 L^2 and bar_QP < 60 r d < 70 r d!
                    assert min_bern_D > mp.mpf("3.0"), f"Delta Bernstein exponent < 3 L^2 at S_2=29.5nd: {min_bern_D}"
                if name == "Pois-7blk" and beta_s == "0.23":
                    assert old_DT_ratio > mp.mpf("1e10") and old_QT_ratio > mp.mpf("1e40")

    # Part A2: Real Monte Carlo with sampled Poisson degrees at n = 3,000,000
    print("\n  [A2] Monte Carlo with sampled Poisson degrees (n = 3,000,000, exact size-repair resampling):")
    rng = np.random.default_rng(2026122599)
    n_mc = 3_000_000
    L_mc = math.log(n_mc)
    print(f"  {'beta':>5} {'dbar':>7} {'old_DT/W':>10} {'old_QT/W':>10} {'new_DT/W':>10} {'new_DP/W':>10} {'new_QT/W':>10} {'new_QP/W':>10} {'CS_ok':>6}")
    for beta_f in [0.21, 0.30]:
        d_target = n_mc ** beta_f
        degs = rng.poisson(d_target, size=n_mc).astype(np.float64)
        degs = np.maximum(degs, 2.0)
        dbar = float(np.mean(degs))
        deltas = degs - dbar
        S2 = float(np.sum(deltas ** 2))
        two_m = n_mc * dbar

        a0 = 2.0 * math.log(dbar)
        rho0 = a0 / dbar
        t_mc = int(round(n_mc * rho0))
        r_mc = max(2000, int(round(0.5 * n_mc * a0 * math.exp(-a0))))
        rho = t_mc / n_mc

        # Solve exact self-consistent fixed point (p_v, q_v, f_star) over all 3,000,000 vertices
        p_v = np.full(n_mc, rho, dtype=np.float64)
        q_v = np.full(n_mc, 2.0 * r_mc / n_mc, dtype=np.float64)
        for _ in range(8):
            D_T = float(np.dot(p_v, degs))
            D_P = float(np.dot(q_v, degs))
            D_U = two_m - D_T - D_P
            aT, aP = D_T / two_m, D_P / two_m
            theta_T = -(-math.log1p(-(aT + aP)) + 2.0 * math.log1p(-(2.0 * aT + aP)) - math.log1p(-2.0 * aT))
            theta_P = -(-math.log1p(-(aT + aP)) + math.log1p(-(2.0 * aT + aP)))
            theta_T -= 2.0 * r_mc / (two_m - 2.0 * D_T)
            u_v = 1.0 - p_v - q_v
            f_cur = D_T / D_U
            for _ in range(5):
                qf = -math.log1p(-f_cur)
                e0 = np.exp(-degs * qf)
                e1 = degs * f_cur * np.exp(-(degs - 1.0) * qf)
                P2 = np.maximum(1.0 - e0 - e1, 1e-12)
                kap = (degs - 1.0) * f_cur * np.exp(-(degs - 1.0) * qf) / P2
                lhs = float(np.sum(u_v * degs * f_cur * (1.0 + kap)))
                f_cur *= D_T / lhs
            qf = -math.log1p(-f_cur)
            e0 = np.exp(-degs * qf)
            e1 = degs * f_cur * np.exp(-(degs - 1.0) * qf)
            P2 = np.maximum(1.0 - e0 - e1, 1e-12)
            kap = (degs - 1.0) * f_cur * np.exp(-(degs - 1.0) * qf) / P2
            bar_kap = float(np.sum(u_v * degs * kap)) / D_U
            f_glob = D_T / D_U
            kap_T = math.log((1.0 + bar_kap) * (1.0 - f_cur) / (1.0 - f_glob)) - math.log((1.0 - f_glob) / (1.0 - f_cur))
            kap_P = -math.log((1.0 - f_glob) / (1.0 - f_cur))

            wT = np.exp(-(theta_T - kap_T) * deltas) / P2
            wP = (degs / dbar) * np.exp(-(theta_P - kap_P) * deltas) / P2
            zT = rho / (1.0 - rho)
            zP = (2.0 * r_mc / n_mc) / (1.0 - rho)
            for _ in range(10):
                den = 1.0 + zT * wT + zP * wP
                sT = float(np.sum(zT * wT / den))
                sP = float(np.sum(zP * wP / den))
                zT *= t_mc / sT
                zP *= (2.0 * r_mc) / sP
            den = 1.0 + zT * wT + zP * wP
            p_v = zT * wT / den
            q_v = zP * wP / den

        bar_DT = float(np.dot(p_v, deltas))
        bar_DP = float(np.dot(q_v, deltas))
        bar_QT = float(np.dot(p_v, deltas ** 2))
        bar_QP = float(np.dot(q_v, deltas ** 2))

        # Draw 5 independent samples from M_prod and apply size-repair resampling
        # (dropping uniform excess vertices or adding vertices from U weighted by w_T / w_P
        # so the sample hits exact sizes (t_mc, 2*r_mc), altering at most O(sqrt(t)) ~ 1e-3
        # fraction of vertices)
        old_W_DT = L_mc * math.sqrt(t_mc * dbar)
        old_W_QT = L_mc * math.sqrt(t_mc) * dbar
        W_DT = 20.0 * L_mc * math.sqrt(t_mc * dbar)
        W_DP = 25.0 * L_mc * math.sqrt(r_mc * dbar)
        W_QT = 20.0 * L_mc * math.sqrt(t_mc) * dbar
        W_QP = 20.0 * L_mc * math.sqrt(r_mc) * dbar

        max_ratios = [0.0, 0.0, 0.0, 0.0]
        old_DT_vals = []
        old_QT_vals = []
        cs_ok = True
        old_DT_ctr = -(rho + 1.5 * rho * rho + 2.0 * r_mc / n_mc) * rho * S2
        old_QT_ctr = rho * S2

        for _ in range(5):
            u_draw = rng.random(n_mc)
            in_T = u_draw < p_v
            in_P = (u_draw >= p_v) & (u_draw < p_v + q_v)
            cur_t = int(np.sum(in_T))
            if cur_t > t_mc:
                idx_T = np.flatnonzero(in_T)
                drop = rng.choice(idx_T, size=cur_t - t_mc, replace=False)
                in_T[drop] = False
            elif cur_t < t_mc:
                idx_U = np.flatnonzero(~in_T & ~in_P)
                probs = wT[idx_U]
                probs /= probs.sum()
                add = rng.choice(idx_U, size=t_mc - cur_t, replace=False, p=probs)
                in_T[add] = True
            cur_p = int(np.sum(in_P))
            if cur_p > 2 * r_mc:
                idx_P = np.flatnonzero(in_P)
                drop = rng.choice(idx_P, size=cur_p - 2 * r_mc, replace=False)
                in_P[drop] = False
            elif cur_p < 2 * r_mc:
                idx_U = np.flatnonzero(~in_T & ~in_P)
                probs = wP[idx_U]
                probs /= probs.sum()
                add = rng.choice(idx_U, size=2 * r_mc - cur_p, replace=False, p=probs)
                in_P[add] = True

            DT_s = float(np.sum(deltas[in_T]))
            DP_s = float(np.sum(deltas[in_P]))
            QT_s = float(np.sum(deltas[in_T] ** 2))
            QP_s = float(np.sum(deltas[in_P] ** 2))
            old_DT_vals.append(abs(DT_s - old_DT_ctr) / old_W_DT)
            old_QT_vals.append(abs(QT_s - old_QT_ctr) / old_W_QT)
            max_ratios[0] = max(max_ratios[0], abs(DT_s - bar_DT) / W_DT)
            max_ratios[1] = max(max_ratios[1], abs(DP_s - bar_DP) / W_DP)
            max_ratios[2] = max(max_ratios[2], abs(QT_s - bar_QT) / W_QT)
            max_ratios[3] = max(max_ratios[3], abs(QP_s - bar_QP) / W_QP)
            del_P = rng.permutation(deltas[in_P])
            match_abs = float(np.sum(np.abs(del_P[0::2] * del_P[1::2])))
            if match_abs > 0.5 * QP_s + 1e-6:
                cs_ok = False

        print(f"  {beta_f:5.2f} {dbar:7.1f} {np.mean(old_DT_vals):10.2f} {np.mean(old_QT_vals):10.2f} "
              f"{max_ratios[0]:10.4f} {max_ratios[1]:10.4f} {max_ratios[2]:10.4f} {max_ratios[3]:10.4f} {str(cs_ok):>6}")
        assert cs_ok
        assert max(max_ratios) <= 0.05, f"Repaired (gD) offset/window exceeded 0.05: {max_ratios}"
        assert np.mean(old_QT_vals) > 5.0, "Expected old mis-centred QT to fail (>5)"

    print("  [PASS] Gate A passed: extremal fixed-point & MC checks verified with zero hardcoded ratios.\n")


# =============================================================================
# GATE C: TRUE SMOOTH r-MODE ON [1, r_C], SMALL-r CURVATURE, AND SEPARATE r = 0
# =============================================================================

def run_gate_C() -> None:
    print("=" * 98)
    print("GATE C: SMOOTH r-MODE ON [1, r_C], SMALL-r CURVATURE -(1-1/(2r))/r, AND SEPARATE r = 0")
    print("=" * 98)
    n = mp.power(10, 100)
    L = mp.log(n)
    print(f"  [C1] Mode r_0 on [1, r_C], curvature at r_0 and 3*r_0, separate r=0 gap, and tail capture:")
    print(f"  {'beta':>5} {'naive_miss/W':>13} {'|dPsi/dr|':>11} {'-r0*d2Psi':>11} {'g2_3r0*3r0':>11} {'Psi(0)-Psi(r0)':>15} {'tail_frac':>11}")
    saved_small_r = None
    for beta_s in ["0.21", "0.23", "0.24", "0.30"]:
        beta = mp.mpf(beta_s)
        d = mp.power(n, beta)
        p = d / (n - 1)
        q = 1 - p
        m2 = d * q
        m3 = d * q * (1 - 2 * p)
        m4 = 3 * (d * q) ** 2 + d * q * (1 - 6 * p + 6 * p * p)
        m5 = 10 * (d * q) ** 2 * (1 - 2 * p) + d * q * (1 - 14 * p + 36 * p * p - 24 * p ** 3)
        m6 = 15 * (d * q) ** 3 + 25 * (d * q) ** 2 * ((1 - 2 * p) ** 2) + d * q
        w_b, del_b = build_asymmetric_moment_matched_blocks(d, m2, m3, m4, m5, m6)

        k_star, r0 = mp_solve_k_multiblock_cfg(n, d, w_b, del_b)
        r_C = k_star / (L ** 3)
        a_k = k_star * d / n
        rho_k = (k_star - r0) / n
        r_naive = (n / 2) * a_k * mp.power(1 - rho_k, d)
        win_half = L * mp.sqrt(r0)
        naive_miss_in_windows = abs(r0 - r_naive) / win_half

        h = r0 * mp.mpf("1e-35")
        f0, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, r0)
        fp, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, r0 + h)
        fm, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, r0 - h)
        g1 = (fp - fm) / (2 * h)
        g2 = (fp - 2 * f0 + fm) / (h * h)
        curv_norm = -r0 * g2

        h3 = 3 * r0 * mp.mpf("1e-35")
        f30, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, 3 * r0)
        f3p, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, 3 * r0 + h3)
        f3m, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, 3 * r0 - h3)
        g2_3r0 = (f3p - 2 * f30 + f3m) / (h3 * h3)
        curv_3r0 = -(3 * r0) * g2_3r0

        # Separate r = 0 check
        f_r0_zero, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, mp.mpf("0"))
        gap_zero = f_r0_zero - f0

        hC = r_C * mp.mpf("1e-35")
        fCp, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, r_C)
        fCm, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, r_C - hC)
        slope_rC = (fCp - fCm) / hC

        f_plus, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, r0 + win_half)
        f_minus, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, r0 - win_half)
        drop_min = min(f0 - f_plus, f0 - f_minus)
        tail_frac = 2 * mp.exp(-drop_min) / L

        print(f"  {beta_s:>5} {float(naive_miss_in_windows):13.2e} {float(abs(g1)):11.2e} "
              f"{float(curv_norm):11.7f} {float(curv_3r0):11.7f} {float(gap_zero):15.3e} {mp.nstr(tail_frac, 3):>11}")
        assert abs(g1) < mp.mpf("1e-60")
        assert abs(curv_norm - 1) < mp.mpf("1e-3")
        assert abs(curv_3r0 - 1) < mp.mpf("1e-2")
        assert slope_rC < -mp.mpf("0.5")
        assert gap_zero < -mp.mpf("0.9") * r0
        assert drop_min > mp.mpf("0.49") * L * L
        assert tail_frac < mp.mpf("1e-1000")
        if beta_s in ("0.21", "0.24"):
            assert naive_miss_in_windows > mp.mpf("1e5")
        if beta_s == "0.23":
            saved_small_r = (d, w_b, del_b, k_star)

    # Part C2: Small-r domain [1, r_C] & curvature -(1 - 1/(2r) + O(1/r^2 + 1/L^2))/r
    print("\n  [C2] Small-r strict concavity on [1, r_C] and O(1/r + 1/L^2) curvature (beta = 0.23):")
    assert saved_small_r is not None
    d, w_b, del_b, k_star = saved_small_r
    print(f"  {'r':>6} {'-r*d2Psi':>12} {'1 - 1/(2r)':>12} {'|diff|':>12} {'strict_conc':>12}")
    for r_int in [1, 2, 5, 10, 20]:
        rv = mp.mpf(r_int)
        hr = mp.mpf("1e-30")
        f0, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, rv)
        fp, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, rv + hr)
        fm, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, rv - hr)
        g2 = (fp - 2 * f0 + fm) / (hr * hr)
        meas = -rv * g2
        pred = 1 - 1 / (2 * rv)
        diff = abs(meas - pred)
        print(f"  {r_int:6d} {float(meas):12.7f} {float(pred):12.7f} {float(diff):12.3e} {str(g2 < 0):>12}")
        assert g2 < 0, f"Lost concavity at r = {r_int}"
        assert diff < mp.mpf("1e-2"), f"Small-r curvature mismatch at r = {r_int}: {meas} vs {pred}"
    # Verify +0.5*ln(1/r) divergence as r -> 0^+ (why domain is [1, r_C] with r = 0 separate)
    f_tiny1, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, mp.mpf("1e-10"))
    f_tiny2, _ = mp_eval_smooth_quenched(n, d, w_b, del_b, k_star, mp.mpf("1e-20"))
    delta_tiny = f_tiny2 - f_tiny1
    pred_tiny = mp.mpf("0.5") * mp.log(mp.mpf("1e10"))
    print(f"       r -> 0^+ check: Psi(1e-20) - Psi(1e-10) = {float(delta_tiny):.4f} vs 0.5*ln(1e10) = {float(pred_tiny):.4f}")
    assert abs(delta_tiny - pred_tiny) < mp.mpf("1e-3")

    print("  [PASS] Gate C passed: [1, r_C] domain, small-r curvature, separate r=0, and capture verified.\n")


# =============================================================================
# GATE D: TWO-INDEPENDENT-SOLVERS CHECK (D1) & EXACT POISSON WITH COVERAGE+r (D2)
# =============================================================================

def _poisson_probs(dbar: mp.mpf) -> tuple[list[int], list[mp.mpf]]:
    sd = mp.sqrt(dbar)
    lo = max(2, int(mp.floor(dbar - 10 * sd)))
    hi = int(mp.ceil(dbar + 10 * sd))
    ks = list(range(lo, hi + 1))
    k0 = int(round(float(dbar)))
    idx0 = k0 - lo
    ws = [mp.mpf("0")] * len(ks)
    ws[idx0] = mp.mpf("1")
    for i in range(idx0 + 1, len(ks)):
        ws[i] = ws[i - 1] * dbar / ks[i]
    for i in range(idx0 - 1, -1, -1):
        ws[i] = ws[i + 1] * ks[i + 1] / dbar
    s = mp.fsum(ws)
    return ks, [w / s for w in ws]


def _solve_quenched_poisson_full(
    dbar: mp.mpf,
    ks: list[int],
    ws: list[mp.mpf],
    rho: mp.mpf,
    pi_val: mp.mpf,
    with_cov: bool,
) -> mp.mpf:
    """Solve the full quenched per-vertex functional for exact D ~ Poisson(dbar)."""
    N = len(ks)
    deltas = [k - dbar for k in ks]
    degs_over_d = [k / dbar for k in ks]
    p_k = [rho] * N
    q_k = [pi_val] * N
    f_cur = rho / (1 - rho - pi_val)
    zT = rho / (1 - rho)
    zP = pi_val / (1 - rho) if pi_val > 0 else mp.mpf("0")
    for _ in range(12):
        aT = mp.fsum(ws[i] * p_k[i] * ks[i] for i in range(N)) / dbar
        aP = mp.fsum(ws[i] * q_k[i] * ks[i] for i in range(N)) / dbar
        aU = 1 - aT - aP
        theta_T = mp.log((1 - aT - aP) * (1 - 2 * aT) / ((1 - 2 * aT - aP) ** 2))
        theta_P = mp.log((1 - aT - aP) / (1 - 2 * aT - aP))
        theta_T_adj = theta_T - pi_val / (dbar * (1 - 2 * aT))
        if with_cov:
            u_k = [1 - p_k[i] - q_k[i] for i in range(N)]
            D_T, D_U = dbar * aT, dbar * aU
            f_glob = D_T / D_U
            for _ in range(4):
                qf = -mp.log1p(-f_cur)
                em = mp.exp(-qf)
                e0 = mp.exp(-ks[0] * qf)
                lhs = mp.mpf("0")
                for i in range(N):
                    dk = ks[i]
                    e1 = dk * f_cur * (e0 / em)
                    kap = (dk - 1) * f_cur * (e0 / em) / (1 - (e0 + e1))
                    lhs += ws[i] * u_k[i] * dk * f_cur * (1 + kap)
                    e0 *= em
                f_cur *= D_T / lhs
            qf = -mp.log1p(-f_cur)
            em = mp.exp(-qf)
            e0 = mp.exp(-ks[0] * qf)
            P2_k = [mp.mpf("0")] * N
            kap_num = mp.mpf("0")
            for i in range(N):
                dk = ks[i]
                e1 = dk * f_cur * (e0 / em)
                P2 = 1 - (e0 + e1)
                P2_k[i] = P2
                kap = (dk - 1) * f_cur * (e0 / em) / P2
                kap_num += ws[i] * u_k[i] * dk * kap
                e0 *= em
            bar_kap = kap_num / D_U
            kap_T = mp.log((1 + bar_kap) * (1 - f_cur) / (1 - f_glob)) - mp.log((1 - f_glob) / (1 - f_cur))
            kap_P = -mp.log((1 - f_glob) / (1 - f_cur))
        else:
            P2_k = [mp.mpf("1")] * N
            kap_T = kap_P = mp.mpf("0")
        tT, tP = theta_T_adj - kap_T, theta_P - kap_P
        etT, etP = mp.exp(-tT), mp.exp(-tP)
        vT, vP = mp.exp(-tT * deltas[0]), mp.exp(-tP * deltas[0])
        wT = [mp.mpf("0")] * N
        wP = [mp.mpf("0")] * N
        for i in range(N):
            invP2 = 1 / P2_k[i]
            wT[i] = vT * invP2
            wP[i] = degs_over_d[i] * vP * invP2
            vT *= etT
            vP *= etP
        for _ in range(5):
            sT = sP = mp.mpf("0")
            for i in range(N):
                den = 1 + zT * wT[i] + zP * wP[i]
                invd = ws[i] / den
                sT += invd * zT * wT[i]
                if pi_val > 0:
                    sP += invd * zP * wP[i]
            zT *= rho / sT
            if pi_val > 0:
                zP *= pi_val / sP
        max_dp = mp.mpf("0")
        for i in range(N):
            den = 1 + zT * wT[i] + zP * wP[i]
            pn = zT * wT[i] / den
            qn = zP * wP[i] / den
            dp = abs(pn - p_k[i])
            if dp > max_dp:
                max_dp = dp
            p_k[i] = pn
            q_k[i] = qn
        if max_dp < rho * mp.mpf("1e-26"):
            break

    aT = mp.fsum(ws[i] * p_k[i] * ks[i] for i in range(N)) / dbar
    aP = mp.fsum(ws[i] * q_k[i] * ks[i] for i in range(N)) / dbar
    aU = 1 - aT - aP
    u_k = [1 - p_k[i] - q_k[i] for i in range(N)]
    ent = mp.fsum(ws[i] * (-p_k[i] * mp.log(p_k[i]) - (q_k[i] * mp.log(q_k[i]) if q_k[i] > 0 else 0) - u_k[i] * mp.log(u_k[i])) for i in range(N))
    H3 = -rho * mp.log(rho) - (pi_val * mp.log(pi_val) if pi_val > 0 else 0) - (1 - rho - pi_val) * mp.log(1 - rho - pi_val)
    av = dbar * ((1 - aT - aP) * mp.log1p(-(aT + aP)) - (1 - 2 * aT - aP) * mp.log1p(-(2 * aT + aP)) + mp.mpf("0.5") * (1 - 2 * aT) * mp.log1p(-2 * aT))
    match = (mp.fsum(ws[i] * q_k[i] * mp.log(degs_over_d[i]) for i in range(N)) - (pi_val / 2) * mp.log1p(-2 * aT)) if pi_val > 0 else mp.mpf("0")
    cov = mp.mpf("0")
    if with_cov:
        D_T, D_U = dbar * aT, dbar * aU
        f_glob = D_T / D_U
        qf = -mp.log1p(-f_cur)
        em = mp.exp(-qf)
        e0 = mp.exp(-ks[0] * qf)
        cov_s = mp.mpf("0")
        for i in range(N):
            dk = ks[i]
            e1 = dk * f_cur * (e0 / em)
            cov_s += ws[i] * u_k[i] * mp.log1p(-(e0 + e1))
            e0 *= em
        cov = D_U * (f_glob * mp.log(f_glob / f_cur) + (1 - f_glob) * mp.log((1 - f_glob) / (1 - f_cur))) + cov_s
    return (ent - H3) + av + match + cov


def run_gate_D() -> None:
    print("=" * 98)
    print("GATE D: ANNEALED VS QUENCHED SHIFT (D1: TWO SOLVERS; D2: FULL POISSON WITH COVERAGE + r_0)")
    print("=" * 98)
    print("  [D1] Two independent threshold solvers (annealed G(n, m) vs quenched G(n, d_ref)):")
    print(f"  {'log10(n)':>8} {'beta':>6} {'dk_computed':>14} {'dk_predicted':>14} {'ratio(comp/pred)':>18} {'shift/sig2':>12} {'shift/sig1':>12}")
    cases = [(100, "0.21"), (100, "0.23"), (100, "0.249"), (150, "0.23")]
    for log10_n, beta_s in cases:
        dps_here = 260 if log10_n >= 150 else 220
        with mp.workdps(dps_here):
            n = mp.power(10, log10_n)
            beta = mp.mpf(beta_s)
            d = mp.power(n, beta)
            N_pairs = n * (n - 1) / 2
            m = n * d / 2
            p = m / N_pairs
            q = 1 - p

            k_ann, _ = mp_solve_k_ext_Gnm(n, m, target_log=mp.mpf("0"))

            m2 = d * q
            m3 = d * q * (1 - 2 * p)
            m4 = 3 * (d * q) ** 2 + d * q * (1 - 6 * p + 6 * p * p)
            m5 = 10 * (d * q) ** 2 * (1 - 2 * p) + d * q * (1 - 14 * p + 36 * p * p - 24 * p ** 3)
            m6 = 15 * (d * q) ** 3 + 25 * (d * q) ** 2 * ((1 - 2 * p) ** 2) + d * q
            w_ref, del_ref = build_asymmetric_moment_matched_blocks(d, m2, m3, m4, m5, m6)
            k_quench, _ = mp_solve_k_multiblock_cfg(n, d, w_ref, del_ref, target_log=mp.mpf("0"))

            dk_computed = k_ann - k_quench
            step_k = mp.log(n / k_quench) + 2
            c2 = (k_quench ** 3) / (2 * (n ** 3) * step_k)
            sig2_exact = c2 * mp.sqrt(2 * n) * d
            dk_predicted = mp.mpf("0.5") * step_k * (sig2_exact ** 2)
            ratio = dk_computed / dk_predicted
            sig1 = 2 * mp.sqrt(2) * mp.log(d) / (n * mp.power(p, mp.mpf("1.5")))
            print(f"  {log10_n:8d} {beta_s:>6} {float(dk_computed):14.6e} {float(dk_predicted):14.6e} "
                  f"{float(ratio):18.8f} {float(dk_computed/sig2_exact):12.3e} {float(dk_computed/sig1):12.3e}")
            assert abs(ratio - 1) < mp.mpf("1e-4")
            assert dk_computed / sig2_exact > mp.mpf("1e5")
            if log10_n >= 150 or beta >= mp.mpf("0.249"):
                assert dk_computed / sig1 < mp.mpf("1e-2")

    # Gate D2: Full Poisson degree-law quenched vs annealed solver WITH coverage AND r = r_0.
    # Note: at r = r_0 (pi = a*z, bar_kappa ~ a*z), all three cancelling groups
    # (0.5*a*bar_kappa^2, 0.5*pi^2*a, and 0.5*pi*a^2*z) share the identical leading scale
    # 0.5*a^3*z^2, so we report that single common ratio canc_scale/main rather than
    # displaying three identical columns.
    print("\n  [D2] Full Poisson quenched vs annealed functional WITH coverage & r = r_0:")
    print("       (All three cancelling groups 0.5*a*kap^2, 0.5*pi^2*a, 0.5*pi*a^2*z share leading scale 0.5*a^3*z^2.)")
    print(f"  {'dbar':>7} {'ratio(nocov,0)':>15} {'ratio(cov,r0)':>15} {'canc_scale/main':>16}")
    ratios_cov_r0 = []
    with mp.workdps(42):
        for d_int in [1000, 10000, 100000]:
            dbar = mp.mpf(d_int)
            a = 2 * mp.log(dbar) - 2 * mp.log(2 * mp.log(dbar)) + 2
            rho = a / dbar
            z = mp.exp(-a)
            pi_val = a * z
            main = mp.mpf("0.25") * (rho ** 6) * (dbar ** 2)
            ks, ws = _poisson_probs(dbar)
            q_nc0 = _solve_quenched_poisson_full(dbar, ks, ws, rho, mp.mpf("0"), with_cov=False)
            q_cr0 = _solve_quenched_poisson_full(dbar, ks, ws, rho, pi_val, with_cov=True)
            ann_nc0 = (dbar / 2) * mp.log1p(-(rho ** 2))
            ann_cr0 = ((dbar / 2 - pi_val / 2) * mp.log1p(-(rho ** 2 + 2 * rho * pi_val))
                       + (1 - rho - pi_val) * mp.log1p(-(1 + a * (1 - pi_val / dbar) / (1 - rho ** 2 - 2 * rho * pi_val))
                                                       * mp.exp(-a * (1 - pi_val / dbar) / (1 - rho ** 2 - 2 * rho * pi_val))))
            r_nc0 = (ann_nc0 - q_nc0) / main
            r_cr0 = (ann_cr0 - q_cr0) / main
            ratios_cov_r0.append(abs(r_cr0 - 1))
            canc_scale = mp.mpf("0.5") * (a ** 3) * (z ** 2) / main
            print(f"  {d_int:7d} {float(r_nc0):15.6f} {float(r_cr0):15.6f} {float(canc_scale):16.4f}")
            assert abs(r_nc0 - 1) < mp.mpf("0.02")
            assert abs(r_cr0 - 1) < mp.mpf("0.04")
        # Confirm clean monotone convergence to 1.000 across dbar = 10^3 -> 10^4 -> 10^5
        assert ratios_cov_r0[2] < ratios_cov_r0[1] < ratios_cov_r0[0]
        assert ratios_cov_r0[2] < mp.mpf("0.002")

    print("  [PASS] Gate D passed: both D1 (ratio = 1.00000000) and D2 (Poisson with cov+r_0 -> 1.0013).\n")


# =============================================================================
# GATE 3: G(n, m) MONTE CARLO FOR S_2 CLT, EXCESS KURTOSIS ~ 12/n, AND S_2..S_6
# =============================================================================

def run_gate_3() -> None:
    print("=" * 98)
    print("GATE 3: G(n, m) S_2 CLT, EXCESS KURTOSIS kappa_4 ~ 12/n, AND S_2..S_6 CONCENTRATION")
    print("=" * 98)
    rng = np.random.default_rng(2026122503)

    print("  [3A] Empirical excess kurtosis of S_2(G(n, m)) vs 12*(n-3)*(n-4)/(n*(n-1)*(n-2)):")
    for n, p_tgt, trials in [(40, 0.30, 50000), (80, 0.30, 50000)]:
        N_pairs = n * (n - 1) // 2
        m = int(round(p_tgt * N_pairs))
        dbar = 2.0 * m / n
        iu, ju = np.triu_indices(n, k=1)
        S2 = np.empty(trials, dtype=float)
        for t in range(trials):
            chosen = rng.choice(N_pairs, size=m, replace=False)
            deg = np.bincount(iu[chosen], minlength=n) + np.bincount(ju[chosen], minlength=n)
            S2[t] = float(np.sum((deg - dbar) ** 2))
        centered = S2 - np.mean(S2)
        m2 = float(np.mean(centered ** 2))
        m4 = float(np.mean(centered ** 4))
        emp_kurt = m4 / (m2 * m2) - 3.0
        se_kurt = math.sqrt(24.0 / trials)
        pred_kurt = 12.0 * (n - 3) * (n - 4) / (n * (n - 1) * (n - 2))
        print(f"       G({n:2d}, m={m:4d}), N={trials}: emp_kurt = {emp_kurt:.4f} +/- {se_kurt:.4f} vs pred = {pred_kurt:.4f}")
        assert abs(emp_kurt - pred_kurt) < 3.5 * se_kurt + 0.04

    print("\n  [3B] S_2 CLT & S_j standard deviation check in G(140, m):")
    n, p_tgt, trials = 140, 0.12, 2500
    N_pairs = n * (n - 1) // 2
    m = int(round(p_tgt * N_pairs))
    p = m / N_pairs
    dbar = 2.0 * m / n
    iu, ju = np.triu_indices(n, k=1)
    Sj = np.empty((5, trials), dtype=float)
    for t in range(trials):
        chosen = rng.choice(N_pairs, size=m, replace=False)
        deg = np.bincount(iu[chosen], minlength=n) + np.bincount(ju[chosen], minlength=n)
        dl = deg - dbar
        for idx, j in enumerate([2, 3, 4, 5, 6]):
            Sj[idx, t] = float(np.sum(dl ** j))
    EW2 = n * (n - 1) * (n - 2) / 2.0 * (m * (m - 1)) / (N_pairs * (N_pairs - 1))
    ES2_exact = 2.0 * m + 2.0 * EW2 - n * dbar * dbar
    StdS2_pred = math.sqrt(4.0 * n * ((n - 1) * (n - 2) / 2.0) * (p ** 2) * ((1.0 - p) ** 2))
    z_vals = np.sort((Sj[0] - ES2_exact) / StdS2_pred)
    cdf_norm = 0.5 * (1.0 + np.vectorize(math.erf)(z_vals / math.sqrt(2.0)))
    ks_stat = float(np.max(np.maximum(np.abs(np.arange(1, trials + 1) / trials - cdf_norm),
                                      np.abs(np.arange(0, trials) / trials - cdf_norm))))
    print(f"       G(140, m={m}), N={trials}: S_2 KS = {ks_stat:.4f}, std_ratio = {float(np.std(Sj[0], ddof=1))/StdS2_pred:.4f}")
    assert ks_stat < 0.05

    def double_fact(k: int) -> int:
        res = 1
        while k > 1:
            res *= k
            k -= 2
        return res

    for idx, j in enumerate([2, 3, 4, 5, 6]):
        emp_std = float(np.std(Sj[idx], ddof=1))
        ratio = emp_std / (math.sqrt(n) * (dbar ** (j / 2.0)))
        m2j = double_fact(2 * j - 1)
        mj = double_fact(j - 1) if j % 2 == 0 else 0
        mj_m1 = double_fact(j - 2) if j % 2 == 1 else 0
        gauss_std = math.sqrt(m2j - mj * mj - (j * mj_m1) ** 2) * ((1.0 - p) ** (j / 2.0))
        print(f"         j={j}: Std(S_{j}) / (sqrt(n)*dbar^{{{j}/2}}) = {ratio:.4f} (pred = {gauss_std:.4f})")
        assert ratio < 2.0 * gauss_std

    print("  [PASS] Gate 3 passed.\n")


# =============================================================================
# GATE 4: UNEQUAL-DEGREE COVERAGE SADDLE f*(d) & STRATIFIED TANGENT EXCESS
# =============================================================================

def run_gate_4() -> None:
    print("=" * 98)
    print("GATE 4: UNEQUAL-DEGREE COVERAGE SADDLE f*(d) STATIONARITY & STRATIFIED TANGENT EXCESS")
    print("=" * 98)
    n_stat = mp.power(10, 100)
    n_exc = mp.power(10, 1000)
    L_exc = mp.log(n_exc)
    print(f"  {'beta':>6} {'|stat_fd|':>12} {'|stat_ex|':>12} {'max|dkap|/kap':>14} {'|E_het_det|':>12} {'E_het_rand':>12}")
    for beta_s in ["0.21", "0.22", "0.25", "0.30"]:
        beta = mp.mpf(beta_s)
        d = mp.power(n_stat, beta)
        w_b, del_b = build_asymmetric_moment_matched_blocks(
            d, d, d, 3 * d**2 + d, 10 * d**2 + d, 15 * d**3 + 25 * d**2 + d
        )
        degs = [d + dl for dl in del_b]
        nb = len(w_b)
        a = 2 * mp.log(d)
        rho = a / d
        t = n_stat * rho
        D_T = t * d - rho * rho * n_stat * d
        U_b = [n_stat * w_b[b] * (1 - rho) for b in range(nb)]
        D_U_actual = sum(U_b[b] * degs[b] for b in range(nb))
        f_glob = D_T / D_U_actual

        f_star = f_glob
        for _ in range(18):
            q_f = -mp.log1p(-f_star)
            lhs = mp.mpf("0")
            for b in range(nb):
                db = degs[b]
                p01 = mp.exp(-db * q_f) + db * f_star * mp.exp(-(db - 1) * q_f)
                kap = (db - 1) * f_star * mp.exp(-(db - 1) * q_f) / (1 - p01)
                lhs += U_b[b] * db * f_star * (1 + kap)
            f_star *= D_T / lhs

        def ghat(g: mp.mpf) -> mp.mpf:
            qg = -mp.log1p(-g)
            kl = f_glob * mp.log(f_glob / g) + (1 - f_glob) * mp.log1p((g - f_glob) / (1 - g))
            val = D_U_actual * kl
            for b in range(nb):
                db = degs[b]
                p01 = mp.exp(-db * qg) + db * g * mp.exp(-(db - 1) * qg)
                val += U_b[b] * mp.log1p(-p01)
            return val

        hg = f_star * mp.mpf("1e-55")
        stat_fd = abs((ghat(f_star + hg) - ghat(f_star - hg)) / (2 * hg)) * f_star / D_T
        q_f = -mp.log1p(-f_star)
        kap_b = []
        for b in range(nb):
            db = degs[b]
            p01 = mp.exp(-db * q_f) + db * f_star * mp.exp(-(db - 1) * q_f)
            kap_b.append((db - 1) * f_star * mp.exp(-(db - 1) * q_f) / (1 - p01))
        stat_ex = abs(sum(U_b[b] * degs[b] * f_star * (1 + kap_b[b]) for b in range(nb)) - D_T) / D_T
        bar_kap = sum(U_b[b] * degs[b] * kap_b[b] for b in range(nb)) / D_U_actual
        max_rel_dkap = max(abs(kap_b[b] - bar_kap) / bar_kap for b in range(nb))

        d_e = mp.power(n_exc, beta)
        w_e, del_e = build_asymmetric_moment_matched_blocks(
            d_e, d_e, d_e, 3 * d_e**2 + d_e, 10 * d_e**2 + d_e, 15 * d_e**3 + 25 * d_e**2 + d_e
        )
        degs_e = [d_e + dl for dl in del_e]
        a_e = 2 * mp.log(d_e)
        rho_e = a_e / d_e
        t_e = n_exc * rho_e
        q_e = -mp.log1p(-rho_e)
        kap_e = [(degs_e[b] - 1) * rho_e * mp.exp(-(degs_e[b] - 1) * q_e) for b in range(nb)]
        bar_kap_e = sum(w_e[b] * degs_e[b] * kap_e[b] for b in range(nb)) / d_e
        d_kap_2 = sum(n_exc * w_e[b] * rho_e * (1 - rho_e * del_e[b]) * degs_e[b] * (kap_e[b] - bar_kap_e) for b in range(nb))
        det_excess = abs(d_kap_2) * (L_exc ** 3) / (d_e * d_e)
        rand_excess = abs(d_kap_2) * mp.sqrt(t_e * a_e) / (t_e * d_e)

        print(f"  {beta_s:>6} {float(stat_fd):12.2e} {float(stat_ex):12.2e} {float(max_rel_dkap):14.4e} "
              f"{float(det_excess):12.3e} {float(rand_excess):12.3e}")
        assert stat_fd < mp.mpf("1e-50")
        assert stat_ex < mp.mpf("1e-120")
        assert det_excess < mp.mpf("1e-15")
        assert rand_excess < mp.mpf("1e-15")

    print("  [PASS] Gate 4 passed.\n")


# =============================================================================
# GATE 5: DECOUPLING, BIAS, MATCHING IDENTITIES, FROZEN DERIVS & 10-PIECE SIMP
# =============================================================================

def G_ent(u: mp.mpf, x: mp.mpf) -> mp.mpf:
    return x * mp.log(u) - (u - x) * mp.log1p(-x / u) - x


def Phi_half_edge(two_m: mp.mpf, m1: mp.mpf, D_T2: mp.mpf, D_P2: mp.mpf,
                  x2: mp.mpf, y2: mp.mpf, beta: mp.mpf, gamma: mp.mpf) -> mp.mpf:
    m4 = two_m - 2 * m1
    D_U2 = two_m - D_T2 - D_P2
    u2 = m1 - x2 - y2
    u3 = m1 - beta - gamma
    x4 = D_T2 - x2 - beta
    y4 = D_P2 - y2 - gamma
    u4 = m4 - x4 - y4
    return (G_ent(u3, x2) + G_ent(u2, beta) - G_ent(m1, x2 + beta)
            + G_ent(u4, x4) - mp.mpf("0.5") * G_ent(m4, 2 * x4)
            - (G_ent(D_U2, D_T2) - mp.mpf("0.5") * G_ent(two_m, 2 * D_T2)))


def run_gate_5() -> None:
    print("=" * 98)
    print("GATE 5: PER-EDGE DECOUPLING, D_12 BIAS, FROZEN DERIVATIVES, M_2 CENTRE & 10-PIECE SIMPLICITY")
    print("=" * 98)

    n = mp.power(10, 100)
    d = mp.power(n, mp.mpf("0.23"))
    a = 2 * mp.log(d)
    rho = a / d
    z = mp.exp(-a)
    r0 = (n / 2) * a * z
    L = mp.log(n)
    dx, dy = d - 2 * mp.sqrt(d * L), d + 3 * mp.sqrt(d * L)
    pi2 = 2 * r0 / n
    f4 = rho / (1 - rho - pi2)
    q_f4 = -mp.log1p(-f4)
    bar_kap = (d - 1) * f4 * mp.exp(-(d - 1) * q_f4) / (1 - mp.exp(-d * q_f4) - d * f4 * mp.exp(-(d - 1) * q_f4))
    g4 = f4 / (1 + bar_kap)

    def mu_over_d(dv: mp.mpf) -> mp.mpf:
        qg = -mp.log1p(-g4)
        p01 = mp.exp(-dv * qg) + dv * g4 * mp.exp(-(dv - 1) * qg)
        kap = (dv - 1) * g4 * mp.exp(-(dv - 1) * qg) / (1 - p01)
        return g4 * (1 + kap)

    per_edge_err = abs((1 - mu_over_d(dx)) * (1 - mu_over_d(dy)) / ((1 - f4) ** 2) - 1)
    print(f"  [5A] (U_2, U_2) edge ratio: |err| = {float(per_edge_err):.3e} vs rho*a*z = {float(rho*a*z):.3e}, "
          f"r0*err = {float(r0*per_edge_err):.3e}")
    assert 0 < per_edge_err < 10 * rho * a * z and r0 * per_edge_err < mp.mpf("1e-5")

    print("  [5B] Exact D_12 bias & quadratic Phi shift == rho^8*n*dbar^3:")
    with mp.workdps(320):
        n_5b = mp.power(10, 200)
        for beta_s in ["0.23", "0.24", "0.28"]:
            d_b = mp.power(n_5b, mp.mpf(beta_s))
            a_b = 2 * mp.log(d_b)
            rho_b = a_b / d_b
            w_b, del_b = build_asymmetric_moment_matched_blocks(
                d_b, d_b, d_b, 3 * d_b**2 + d_b, 10 * d_b**2 + d_b, 15 * d_b**3 + 25 * d_b**2 + d_b
            )
            degs = [d_b + dl for dl in del_b]
            z0 = rho_b / (1 - rho_b)
            for _ in range(15):
                s = sum(w_b[i] * z0 * mp.exp(-rho_b * del_b[i]) / (1 + z0 * mp.exp(-rho_b * del_b[i])) for i in range(7))
                z0 *= rho_b / s
            p_b = [z0 * mp.exp(-rho_b * del_b[i]) / (1 + z0 * mp.exp(-rho_b * del_b[i])) for i in range(7)]
            ED = n_5b * sum(w_b[i] * p_b[i] * degs[i] for i in range(7))
            ED12 = n_5b * sum(w_b[i] * (p_b[i] ** 2) * degs[i] for i in range(7))
            two_m_b = n_5b * d_b
            bias = ED12 - (ED * ED) / two_m_b
            pred_bias = (rho_b ** 4) * d_b * (n_5b * d_b)
            D_P2 = (n_5b * a_b * mp.exp(-a_b)) * d_b
            tau2, pi2 = ED / two_m_b, D_P2 / two_m_b
            phi_shift = abs(Phi_half_edge(two_m_b, ED, ED, D_P2, tau2 * ED + bias, pi2 * ED, tau2 * ED, pi2 * ED))
            pred_phi = (rho_b ** 8) * n_5b * (d_b ** 3)
            print(f"       beta={beta_s}: bias_ratio={float(bias/pred_bias):.6f}, "
                  f"phi_ratio={float(phi_shift/pred_phi):.6f}, |Phi_shift|={float(phi_shift):.3e}")
            assert abs(bias / pred_bias - 1) < mp.mpf("1e-4")
            assert abs(phi_shift / pred_phi - 1) < mp.mpf("1e-3")
            assert phi_shift < mp.mpf("1e-10")

    print("  [5C] w_PP*w_UU == w_PU^2, d(ln w_UU)/dtau = -2*(tau+pi), and frozen substitution cost:")
    for r0_val, rho_val in [(mp.mpf("1e10"), mp.mpf("1e-4")), (mp.mpf("1e20"), mp.mpf("1e-8"))]:
        pi_val = rho_val ** 2
        nu_val = 1 - rho_val - pi_val
        w_UU = ((1 - 2 * rho_val - pi_val) ** 2) / ((1 - 2 * rho_val) * nu_val * nu_val)
        w_TU = 1 / nu_val
        w_PU = (1 - 2 * rho_val - pi_val) / ((1 - 2 * rho_val) * nu_val)
        w_PP = 1 / (1 - 2 * rho_val)
        assert abs(w_PP * w_UU / (w_PU * w_PU) - 1) < mp.mpf("1e-140")

        def ln_wUU(tau_v: mp.mpf, pi_v: mp.mpf) -> mp.mpf:
            return 2 * mp.log(1 - 2 * tau_v - pi_v) - mp.log(1 - 2 * tau_v) - 2 * mp.log(1 - tau_v - pi_v)

        ht = rho_val * mp.mpf("1e-30")
        d_tau = (ln_wUU(rho_val + ht, pi_val) - ln_wUU(rho_val - ht, pi_val)) / (2 * ht)
        d_pi = (ln_wUU(rho_val, pi_val + ht) - ln_wUU(rho_val, pi_val - ht)) / (2 * ht)
        assert abs(d_tau / (-2 * rho_val) - 1) < mp.mpf("1e-2")
        assert abs(d_pi / (-2 * rho_val) - 1) < mp.mpf("1e-2")

        jbar = 2 * r0_val * rho_val
        sd_j = mp.sqrt(jbar)
        max_log_val = -mp.mpf("1e9")
        for mult in [-5, -3, -1, 0, 1, 3, 5]:
            j = mp.floor(jbar + mult * sd_j)
            log_exact = (mp_log_binom(r0_val, j) - mp_log_binom(2 * r0_val, j)
                         + j * mp.log(2 * w_TU) + (r0_val - j) * mp.log(w_UU))
            max_log_val = max(max_log_val, log_exact)
        r0_rho3 = r0_val * (rho_val ** 3)
        print(f"       r0={float(r0_val):.0e}, rho={float(rho_val):.0e}: max_log={float(max_log_val):+.3e}, "
              f"d(ln w_UU)/dtau / (-2*rho) = {float(d_tau/(-2*rho_val)):.6f}")
        assert max_log_val < 5 * r0_rho3 + mp.mpf("1e-3")

    two_m_c = mp.mpf("1.23456789e12")
    m1_c, D_T2_c, D_P2_c = mp.mpf("4.56789e9"), mp.mpf("4.89012e9"), mp.mpf("7.65432e7")
    tau2_c, pi2_c = D_T2_c / two_m_c, D_P2_c / two_m_c
    x2c, y2c, bc, gc = tau2_c * m1_c, pi2_c * m1_c, tau2_c * m1_c, pi2_c * m1_c
    hD = mp.mpf("1e-25")
    dPhi_ctr = (Phi_half_edge(two_m_c, m1_c, D_T2_c + hD, D_P2_c, x2c, y2c, bc, gc)
                - Phi_half_edge(two_m_c, m1_c, D_T2_c - hD, D_P2_c, x2c, y2c, bc, gc)) / (2 * hD)
    dx2_off = mp.mpf("1e4")
    dPhi_off = (Phi_half_edge(two_m_c, m1_c, D_T2_c + hD, D_P2_c, x2c + dx2_off, y2c, bc, gc)
                - Phi_half_edge(two_m_c, m1_c, D_T2_c - hD, D_P2_c, x2c + dx2_off, y2c, bc, gc)) / (2 * hD)
    off_ratio = abs(dPhi_off) / (dx2_off / two_m_c)
    D_U1_c = two_m_c - m1_c - mp.mpf("6.54321e7")
    Lam_A_c1 = ((two_m_c - 2 * D_T2_c) / (m1_c - x2c - bc)) * ((m1_c - bc) / (D_U1_c * (1 - tau2_c)))
    w_TU_1 = two_m_c / D_U1_c
    m2_id_err = abs(Lam_A_c1 - w_TU_1) / w_TU_1
    print(f"  [5D] D_T2-derivative: |dPhi/dD_T2|_ctr = {float(abs(dPhi_ctr)):.2e}, off_ratio = {float(off_ratio):.4f}, "
          f"M_2 centre err = {float(m2_id_err):.2e}")
    assert abs(dPhi_ctr) < mp.mpf("1e-50") and off_ratio < mp.mpf("5.0") and m2_id_err < mp.mpf("1e-140")

    d_s = mp.power(n, mp.mpf("0.22"))
    two_m_s = n * d_s
    w_s, del_s = build_asymmetric_moment_matched_blocks(
        d_s, d_s, d_s, 3 * d_s**2 + d_s, 10 * d_s**2 + d_s, 15 * d_s**3 + 25 * d_s**2 + d_s
    )
    degs_s = [d_s + dl for dl in del_s]
    M2_tot = n * sum(w_s[i] * degs_s[i] * (degs_s[i] - 1) for i in range(7))
    lam0 = M2_tot / two_m_s
    ln_S = -lam0 / 2 - lam0 * lam0 / 4
    a_s = 2 * mp.log(d_s)
    rho_s = a_s / d_s
    p_s = [rho_s * (1 - rho_s * del_s[i]) for i in range(7)]
    D_T1 = n * sum(w_s[i] * p_s[i] * degs_s[i] for i in range(7))
    M2_T1 = n * sum(w_s[i] * p_s[i] * degs_s[i] * (degs_s[i] - 1) for i in range(7))
    f_hit = D_T1 / (two_m_s - D_T1)
    T2_1 = (M2_tot - M2_T1) * (f_hit ** 2)
    lam_O1 = ((M2_tot - M2_T1) * ((1 - f_hit) ** 2)) / (two_m_s - 2 * D_T1)
    ln_W1 = (-lam_O1 / 2 - lam_O1 * lam_O1 / 4 - ln_S) - M2_T1 * T2_1 / (2 * D_T1 * D_T1)

    x_off = mp.mpf("0.04")
    tau = D_T1 / two_m_s
    E_IO = (1 + x_off) * tau * D_T1
    E_AB = tau * D_T1
    E_AO = D_T1 - E_IO - E_AB
    M2_I = (1 + x_off) * tau * M2_T1
    D1 = (1 + x_off) * tau * T2_1
    D3 = ((1 + x_off) * tau) ** 2 * T2_1
    D4 = (D_T1 / n) ** 2 * n
    P_A = tau * T2_1
    sum_C2 = 2 * T2_1 - 2 * P_A + 2 * D4 - D3
    p_C = (2 * D_T1 - E_IO - 2 * E_AB) / (two_m_s - 2 * D_T1 + E_IO)
    M2_Op = M2_tot - 2 * M2_T1 + M2_I - 2 * (M2_tot - 2 * M2_T1 + M2_I) * p_C + sum_C2
    lam_Op = M2_Op / (two_m_s - 4 * D_T1 + 2 * E_IO + 2 * E_AB)
    ln_SOp = (-lam_Op / 2 - lam_Op * lam_Op / 4) - ln_S
    S2_A = M2_T1 - M2_I - 2 * (M2_T1 / D_T1) * E_AB + P_A
    T2_AO = T2_1 - P_A - 2 * D1 - D3
    ln_SAO = -S2_A * T2_AO / (2 * E_AO * E_AO)
    ln_SIO = -M2_I * D3 / (2 * E_IO * E_IO)
    ln_SAB = -P_A * P_A / (2 * E_AB * E_AB)
    Omega = (ln_SOp + 2 * ln_SAO + ln_SIO + ln_SAB) - 2 * ln_W1
    print(f"  [5E] 10-piece hetero simplicity at x=0.04: Omega = {float(Omega):+.3e} (vs a^2 = {float(a_s**2):.2f})")
    assert abs(Omega) < mp.mpf("1e-2")

    print("  [PASS] Gate 5 passed.\n")


# =============================================================================
# GATE B: CROSS-TERM, FROZEN-PARAMETER & 16-SCALE AUDIT (EXACT z = rho^2 / e^2)
# =============================================================================

def run_gate_B() -> None:
    print("=" * 98)
    print("GATE B: CROSS-TERM, FROZEN-PARAMETER & FULL 16-SCALE AUDIT (EXACT z = rho^2 / e^2)")
    print("=" * 98)

    n_100 = mp.power(10, 100)
    d_245 = mp.power(n_100, mp.mpf("0.245"))
    a_245 = 2 * mp.log(d_245)
    rho_245 = a_245 / d_245
    r0_245 = (n_100 / 2) * a_245 * (rho_245 ** 2 / (mp.e ** 2))
    raw_cross_245 = (rho_245 ** 3) * r0_245 * d_245
    print(f"  [B1] Uncentred cross-term check at n=10^100, beta=0.245: rho^3*r0*dbar = {float(raw_cross_245):.2e} (diverges)")
    assert raw_cross_245 > mp.mpf("1e10")

    print("\n  [B2] Complete 16-scale audit at n = 10^1200 (every scale < 1e-10 on every printed row):")
    n = mp.power(10, 1200)
    L = mp.log(n)
    print(f"  {'beta':>5} {'ct_quad':>9} {'ct_lin':>9} {'ct_rhoT':>9} {'frz_cst':>9} {'cov_Q':>9} "
          f"{'MO_var':>9} {'y2_bias':>9} {'het_cov':>9} {'P4_bar':>9} {'d3/n':>9} {'sig2/C15':>10}")
    for beta_s in ["0.21", "0.22", "0.24", "0.25", "0.28", "0.32"]:
        beta = mp.mpf(beta_s)
        d = mp.power(n, beta)
        p = d / n
        a = 2 * mp.log(d)
        rho = a / d
        # Exact standing scale z = (1 + o(1)) * rho^2 / e^2 = (4 + o(1)) * (ln dbar / dbar)^2 / e^2
        z = rho * rho / (mp.e * mp.e)
        r0 = n * a * z / 2

        s_lam = 2 * r0 * r0 / (n * d)
        s_r0r3 = r0 * (rho ** 3)
        s_edge = r0 * rho * a * z
        s_bias = (rho ** 8) * n * (d ** 3)
        s_hyp = (4 * r0 * r0 / n) * a * rho
        s_hcov = n * (L ** 9) / (d ** 5)
        s_dT2 = mp.sqrt(n) * (L ** mp.mpf("5.5")) / (d ** mp.mpf("3.5"))
        s_P4 = mp.sqrt(n) * (L ** 4) / (d ** mp.mpf("2.5"))
        s_d3n = (d ** 3) / n

        s_ct_quad = (L ** 3) / d
        s_ct_lin = (mp.sqrt(n) * (L ** 5) / (d ** mp.mpf("2.5"))
                    + mp.sqrt(n) * (L ** mp.mpf("5.5")) / (d ** 3))
        s_ct_rhoT = rho * (rho ** 2 * n * d) * (L * mp.sqrt(n * L)) / (n * d)
        s_frz = mp.sqrt(n) * (L ** mp.mpf("5.5")) / (d ** 4)
        s_covQ = n * (L ** 11) / (d ** 6)
        s_MO = mp.sqrt(n) * (L ** mp.mpf("4.5")) / (d ** 3)
        s_y2b = mp.sqrt(n) * (L ** 6) / (d ** mp.mpf("3.5"))

        all_16 = [
            s_lam, s_r0r3, s_edge, s_bias, s_hyp, s_hcov, s_dT2, s_P4, s_d3n,
            s_ct_quad, s_ct_lin, s_ct_rhoT, s_frz, s_covQ, s_MO, s_y2b
        ]

        sig2 = 4 * mp.sqrt(2) * (mp.log(d) ** 2) / (mp.power(n, mp.mpf("1.5")) * p * p)
        eta = 1 + beta
        bh_conj15 = mp.power(n, 2 - mp.mpf("1.5") * eta)

        def fmt(v: mp.mpf) -> str:
            return mp.nstr(v, 3, min_fixed=0, max_fixed=0)

        print(f"  {beta_s:>5} {fmt(s_ct_quad):>9} {fmt(s_ct_lin):>9} {fmt(s_ct_rhoT):>9} {fmt(s_frz):>9} "
              f"{fmt(s_covQ):>9} {fmt(s_MO):>9} {fmt(s_y2b):>9} {fmt(s_hcov):>9} {fmt(s_P4):>9} "
              f"{fmt(s_d3n):>9} {fmt(sig2/bh_conj15):>10}")
        for val in all_16:
            assert val < mp.mpf("1e-10"), f"Scale {val} exceeded 1e-10 at beta={beta_s}"
        if beta < mp.mpf("0.25"):
            assert sig2 > mp.mpf("1e10") and sig2 / bh_conj15 < mp.mpf("1e-50")

    print("  [PASS] Gate B passed: all 16 scales < 1e-10 on every printed row beta in [0.21, 0.32].\n")


if __name__ == "__main__":
    t0 = time.time()
    run_gate_1()
    run_gate_2()
    run_gate_A()
    run_gate_C()
    run_gate_D()
    run_gate_3()
    run_gate_4()
    run_gate_5()
    run_gate_B()
    print(f"ALL 9 VERIFICATION GATES (1-5 + GATES A, B, C, D1/D2) PASSED (runtime: {time.time() - t0:.2f}s, exit 0).")
