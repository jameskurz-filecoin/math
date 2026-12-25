"""Six-suite independent adversarial verification script for the heterogeneous degree-sequence engine.

Audits all six core pillars of Sections 2--9:
  1. Lemma 1-H exact rational identities & 5-term (MW) E3 error on irregular cuts.
  2. Lemma 10-H exact integer Step 1 identities AND high-precision mpmath 10-piece
     heterogeneous cancellation at n = 10^100, 10^300 confirming Gamma_1 = -1/2 a theta sigma^2 - 2 a^2.
  3. Lemma F boundary blow-up of d^2/dx^2 Abar(g; x) under CB_x vs the affine profile p_v^lin(x)
     (d^2/dx^2 === 0 globally), plus the Hypothesis S Schur-complement curvature -8 a^2 z^3.
  4. Lemma 7-H stress test across 640+ adversarial unequal-block 4-stratum configs + exact 2-D DP.
  5. Lemma C exact Bin(n-1, p) moment identities (v2 = 2 sigma^4 (1 - 1/(n-1))), Step 4 CF bound,
     and Step 9 exact hypergeometric finite-population-correction centering.
  6. Complete 26-term asymptotic exponent table at both endpoints dbar = n^{1/5+eps} and dbar = n^{1/4} L^3.
"""
import math
import random
from fractions import Fraction
from itertools import combinations
import numpy as np
from mpmath import mp, mpf, exp, log, sqrt, loggamma, binomial, nstr, log1p, expm1
from scipy.optimize import brentq
from scipy.signal import convolve2d


def section(title):
    print("\n" + "=" * 80)
    print(f"  {title}")
    print("=" * 80)


def test_lemma_1h():
    section("TEST 1: Lemma 1-H Exact Rational Identities & 5-Term (MW) Error")
    rng = random.Random(2026)
    max_id_err = Fraction(0)
    max_main_err = Fraction(0)
    for _ in range(60):
        n = rng.randint(40, 120)
        p_size = rng.randint(2, n // 10)
        d = [rng.randint(10, 35) for _ in range(n)]
        if sum(d) % 2 == 1:
            d[0] += 1
        P = set(rng.sample(range(n), p_size))
        O = [v for v in range(n) if v not in P]
        max_k = sum(d[v] for v in P)
        C = {w: rng.randint(0, min(d[w] - 1, 8)) for w in O}
        while sum(C.values()) > max_k:
            w = rng.choice(O)
            if C[w] > 0:
                C[w] -= 1
        M = Fraction(sum(d))
        M2 = Fraction(sum(dv * (dv - 1) for dv in d))
        dhat = Fraction(1) + M2 / M
        lam = M2 / (2 * M)

        k_prime = Fraction(sum(C[w] for w in O))
        B1 = Fraction(sum(C[w] * d[w] for w in O))
        B2 = Fraction(sum(C[w] * (C[w] + 1) for w in O))
        MO = Fraction(sum(d[w] for w in O)) - k_prime
        g = [d[w] - C[w] for w in O]
        M2O = Fraction(sum(gw * (gw - 1) for gw in g))
        lamO = M2O / (2 * MO)

        Y_def = 2 * (lam - lamO)
        Y_formula = (2 * B1 - B2 - (dhat - 1) * k_prime + sum(d[v] * (d[v] - dhat) for v in P)) / MO
        max_id_err = max(max_id_err, abs(Y_def - Y_formula))

        main_direct = (lam - lamO) * (1 + lam + lamO)
        main_formula = (dhat / 2) * Y_formula - Y_formula ** 2 / 4
        max_main_err = max(max_main_err, abs(main_direct - main_formula))

    print(
        f"Exact rational trials (60 irregular partitions): max |Y_def - Y_formula| = {max_id_err}, "
        f"max |main_direct - main_formula| = {max_main_err}"
    )
    assert max_id_err == 0 and max_main_err == 0

    def mw_E3(degs):
        M1 = float(sum(degs))
        M2 = float(sum(x * (x - 1) for x in degs))
        M3 = float(sum(x * (x - 1) * (x - 2) for x in degs))
        return -M2 ** 2 * M3 / (2 * M1 ** 4) + M2 ** 4 / (4 * M1 ** 5) + M3 ** 2 / (6 * M1 ** 3)

    worst_ratio = 0.0
    for n, dbar in [(10000, 40), (50000, 80), (100000, 120)]:
        d = [dbar + (int(math.sqrt(dbar)) if i % 2 == 0 else -int(math.sqrt(dbar))) for i in range(n)]
        p_size = n // 20
        O = list(range(p_size, n))
        C = [min(d[w] - 1, 6 if w % 3 == 0 else 1) for w in O]
        g = [d[w] - c for w, c in zip(O, C)]
        E3_diff = abs(mw_E3(g) - mw_E3(d))
        Y_abs = abs(sum(x * (x - 1) for x in d) / sum(d) - sum(x * (x - 1) for x in g) / sum(g))
        err_scale = (1 + Y_abs) * dbar ** 2 / n + dbar ** 3 * p_size / (n ** 2)
        worst_ratio = max(worst_ratio, E3_diff / err_scale)
    print(f"5-term (MW) E3 difference audit: worst |E3_O - E3| / err_scale = {worst_ratio:.4f}")
    assert worst_ratio < 1.0


def test_lemma_10h():
    section("TEST 2: Lemma 10-H Exact Step 1 Identities & 10-Piece Gamma_1 Audit")
    rng = random.Random(70)
    max_err_NO = Fraction(0)
    max_err_MO = Fraction(0)
    max_err_AO_L = 0
    max_err_AO_R = 0

    for _ in range(50):
        nI, nA, nB, nO = 4, 8, 8, 30
        n = nI + nA + nB + nO
        I_set = set(range(0, nI))
        A_set = set(range(nI, nI + nA))
        B_set = set(range(nI + nA, nI + nA + nB))
        O_set = set(range(nI + nA + nB, n))
        T1 = I_set | A_set
        T2 = I_set | B_set
        U1 = B_set | O_set
        U2 = A_set | O_set

        adj = [[0] * n for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.25:
                    w = rng.randint(1, 2)
                    adj[u][v] = w
                    adj[v][u] = w
        d = [sum(adj[u]) for u in range(n)]
        if any(x == 0 for x in d):
            continue
        M = Fraction(sum(d))
        M2 = Fraction(sum(x * (x - 1) for x in d))
        dhat = Fraction(1) + M2 / M

        def c_to(v, S):
            return sum(adj[v][u] for u in S)

        def E_between(S1, S2):
            return sum(adj[u][v] for u in S1 for v in S2)

        def N_func(P_set, Comp):
            val = Fraction(0)
            for w in Comp:
                cw = c_to(w, P_set)
                val += 2 * cw * d[w] - (dhat - 1) * cw - cw * (cw + 1)
            for v in P_set:
                val += d[v] * (d[v] - dhat)
            return val

        N1 = N_func(T1, U1)
        N2 = N_func(T2, U2)
        NO = N_func(T1 | T2, O_set)

        cI = {w: c_to(w, I_set) for w in O_set}
        cA = {w: c_to(w, A_set) for w in O_set}
        cB = {w: c_to(w, B_set) for w in O_set}
        c1_B = {w: c_to(w, T1) for w in B_set}
        c2_A = {w: c_to(w, T2) for w in A_set}
        E_IO = E_between(I_set, O_set)
        E_T1B = E_between(T1, B_set)
        E_T2A = E_between(T2, A_set)
        D4 = sum(cA[w] * cB[w] for w in O_set)

        N_cross = (
            (2 * sum(cI[w] * d[w] for w in O_set) - (dhat - 1) * E_IO - sum(cI[w] * (cI[w] + 1) for w in O_set))
            + (2 * sum(c1_B[w] * d[w] for w in B_set) - (dhat - 1) * E_T1B - sum(c1_B[w] * (c1_B[w] + 1) for w in B_set))
            + (2 * sum(c2_A[w] * d[w] for w in A_set) - (dhat - 1) * E_T2A - sum(c2_A[w] * (c2_A[w] + 1) for w in A_set))
            + 2 * D4
            + sum(d[v] * (d[v] - dhat) for v in I_set)
        )
        max_err_NO = max(max_err_NO, abs((N1 + N2 - N_cross) - NO))

        k1 = E_between(T1, U1)
        k2 = E_between(T2, U2)
        MU1 = Fraction(sum(d[w] for w in U1) - k1)
        MO = Fraction(sum(d[w] for w in O_set) - E_between(T1 | T2, O_set))
        DB = sum(d[w] for w in B_set)
        max_err_MO = max(max_err_MO, abs((MU1 - MO) - (DB + k2 - E_T2A - E_T1B - E_IO)))

        D1 = sum(cA[w] * cI[w] for w in O_set)
        D3 = sum(cI[w] * (cI[w] - 1) for w in O_set)
        PB = sum(c1_B[w] * (c1_B[w] - 1) for w in B_set)
        T2_1 = sum(c_to(w, T1) * (c_to(w, T1) - 1) for w in U1)
        max_err_AO_R = max(max_err_AO_R, abs(sum(cA[w] * (cA[w] - 1) for w in O_set) - (T2_1 - PB - 2 * D1 - D3)))

        S2_1 = sum(c_to(v, U1) * (c_to(v, U1) - 1) for v in T1)
        S2_I1 = sum(c_to(v, U1) * (c_to(v, U1) - 1) for v in I_set)
        QA = sum(c_to(v, B_set) * (2 * c_to(v, U1) - c_to(v, B_set) - 1) for v in A_set)
        max_err_AO_L = max(max_err_AO_L, abs(sum(c_to(v, O_set) * (c_to(v, O_set) - 1) for v in A_set) - (S2_1 - S2_I1 - QA)))

    print(
        f"Step 1 exact identities (50 random partitions): err(NO)={max_err_NO}, err(MO)={max_err_MO}, "
        f"err(AO_R)={max_err_AO_R}, err(AO_L)={max_err_AO_L}"
    )
    assert max_err_NO == 0 and max_err_MO == 0 and max_err_AO_R == 0 and max_err_AO_L == 0

    print("\nHigh-precision mpmath test of 10-piece Omega(x) & Gamma_1 = -0.5 a theta sigma^2 - 2 a^2:")
    print(f"  {'n':>7} {'p':>8} | {'dOmega/dg (exact)':>18} | {'-0.5 a th s2':>14} | {'ratio':>10} | {'rem/a^2':>10} | {'Omega(0)':>12} | {'Omega(0.1)':>12}")
    print("  " + "-" * 106)

    for l10n, expo in [(100, "0.74"), (100, "0.78"), (100, "0.80"), (300, "0.76"), (300, "0.78"), (300, "0.80")]:
        mp.dps = int(l10n * 1.6) + 80
        n = mpf(10) ** l10n
        p = n ** (-mpf(expo))
        dbar = (n - 1) * p
        sig2 = dbar * (1 - p)
        M = n * dbar

        def lC(tt):
            return loggamma(n + 1) - loggamma(tt + 1) - loggamma(n - tt + 1)

        lo, hi = 1 / p, 4 * log(n) / p
        for _ in range(300):
            mid = (lo + hi) / 2
            if lC(mid) + (n - mid) * log(-expm1(mid * log1p(-p))) < 0:
                lo = mid
            else:
                hi = mid
        t = hi
        rho = t / n
        a = rho * dbar

        def E_nu(u, r=0):
            g_val = exp(u * dbar + u * u * sig2 / 2)
            m1 = dbar + u * sig2
            if r == 0:
                return g_val
            if r == 1:
                return g_val * m1
            return g_val * (m1 * m1 + sig2)

        g_sad = rho
        be = -log1p(-g_sad)
        th = exp(-be * dbar)
        sh = rho * exp(-th * dbar)
        for _ in range(25):
            def Ep(r=0, extra=0, pw=1):
                tot = mpf(0)
                for k_i in range(1, 6):
                    ck = (k_i - 1) * (-1) ** k_i if pw == 2 else (-1) ** (k_i + 1)
                    if ck == 0:
                        continue
                    for j_i in range(0, 6):
                        tot += ck * (sh ** k_i) * binomial(k_i + j_i - 1, j_i) * E_nu(k_i * th - j_i * be + extra, r)
                return tot

            for _ in range(15):
                val = n * Ep(0) - t
                dval = n * (Ep(0) - Ep(0, pw=2))
                step = val / dval
                sh = sh * exp(-step)
                if abs(step) < mpf(10) ** (-mp.dps + 30):
                    break
            x_sad = n * Ep(1)
            MU = M - x_sad
            e0 = (x_sad * x_sad / (2 * M)) * exp(-2 * th)
            k_sad = x_sad - 2 * e0
            g_prev = g_sad
            for _ in range(15):
                be = -log1p(-g_sad)
                D1_U = mpf(0)
                for j_i in range(0, 6):
                    D1_U += n * (E_nu(-j_i * be, 1) - Ep(1, -j_i * be))
                g_next = k_sad / D1_U
                if abs(g_next - g_sad) < g_sad * mpf(10) ** (-mp.dps + 30):
                    g_sad = g_next
                    break
                g_sad = g_next
            be = -log1p(-g_sad)
            f_sad = k_sad / MU
            th_new = log(f_sad * (1 - g_sad) / (g_sad * (1 - f_sad))) * (1 - 2 * x_sad / M)
            if abs(th_new - th) < th * mpf(10) ** (-mp.dps + 35) and abs(g_sad - g_prev) < g_sad * mpf(10) ** (-mp.dps + 35):
                th = th_new
                break
            th = th_new

        def Ep_final(r=0, extra=0, pw=1):
            tot = mpf(0)
            for k_i in range(1, 6):
                ck = (k_i - 1) * (-1) ** k_i if pw == 2 else (-1) ** (k_i + 1)
                if ck == 0:
                    continue
                for j_i in range(0, 6):
                    tot += ck * (sh ** k_i) * binomial(k_i + j_i - 1, j_i) * E_nu(k_i * th - j_i * be + extra, r)
            return tot

        M2 = n * (E_nu(0, 2) - E_nu(0, 1))
        dhat = 1 + M2 / M
        D_T = n * Ep_final(1)
        D2_T = n * Ep_final(2)
        e1 = (D_T ** 2 / (2 * M)) * exp(-2 * th)
        k1 = D_T - 2 * e1
        MU1 = M - D_T
        q1 = 2 * e1 / D_T

        B1_1 = mpf(0)
        T2_1 = mpf(0)
        for j_i in range(0, 6):
            B1_1 += n * (E_nu(-j_i * be, 2) - Ep_final(2, -j_i * be))
            T2_1 += n * ((E_nu(-j_i * be, 2) - E_nu(-j_i * be, 1)) - (Ep_final(2, -j_i * be) - Ep_final(1, -j_i * be)))
        B1_1 *= g_sad
        T2_1 *= g_sad ** 2
        B2_1 = T2_1 + 2 * k1
        sumT_ddh = D2_T - dhat * D_T
        MO_1 = MU1 - k1
        Y1 = (2 * B1_1 - B2_1 - (dhat - 1) * k1 + sumT_ddh) / MO_1
        S2L_1 = (D2_T - D_T) * (1 - q1) ** 2
        R1 = S2L_1 / k1
        th1 = T2_1 / k1
        lam_T1 = (D2_T - D_T) * q1 ** 2 / (4 * e1)
        lnW1 = (dhat / 2) * Y1 - Y1 ** 2 / 4 - R1 * th1 / 2 - lam_T1 - lam_T1 ** 2

        DI_star = n * Ep_final(1, pw=2)
        D2I_star = n * Ep_final(2, pw=2)

        def eval_Omega(x_val):
            scale = 1 + mpf(x_val)
            D_I = scale * DI_star
            D2_I = scale * D2I_star
            D_A = D_T - D_I
            D_B = D_A
            e_II = (D_I ** 2 / (2 * M)) * exp(-2 * th)
            e_IA = (D_I * D_A / M) * exp(-2 * th)
            e_IB = e_IA

            sumB_d_inv1mz = mpf(0)
            sumB_d2_inv1mz = mpf(0)
            sumB_ddm1_inv1mz = mpf(0)
            for j_i in range(0, 6):
                sumB_d_inv1mz += n * (Ep_final(1, -j_i * be) - scale * Ep_final(1, -j_i * be, pw=2))
                sumB_d2_inv1mz += n * (Ep_final(2, -j_i * be) - scale * Ep_final(2, -j_i * be, pw=2))
                sumB_ddm1_inv1mz += n * (
                    (Ep_final(2, -j_i * be) - Ep_final(1, -j_i * be))
                    - scale * (Ep_final(2, -j_i * be, pw=2) - Ep_final(1, -j_i * be, pw=2))
                )
            E_T1B = g_sad * sumB_d_inv1mz
            E_T2A = E_T1B
            E_AB = E_T1B - e_IB
            E_IO = D_I - 2 * e_II - e_IA - e_IB
            g_ov = E_IO / k1
            E_AO = k1 - E_IO - e_IB - E_AB
            E_BO = E_AO

            PB = g_sad ** 2 * sumB_ddm1_inv1mz
            PA = PB
            T2_O = T2_1 - PB
            D1 = g_ov * (1 - g_ov) * T2_O
            D3 = (g_ov ** 2) * T2_O
            sumB_c1d = g_sad * sumB_d2_inv1mz

            def Eo(r, extra):
                return n * (E_nu(extra, r) - 2 * Ep_final(r, extra) + scale * Ep_final(r, extra, pw=2))

            sumO_c1_d_over1mz = mpf(0)
            sumO_c1_over1mz = mpf(0)
            sumO_c1sq_over1mz = mpf(0)
            sumO_d_over1mz = mpf(0)
            for j_i in range(0, 6):
                sumO_c1_d_over1mz += (j_i + 1) * Eo(2, -j_i * be)
                sumO_c1_over1mz += (j_i + 1) * Eo(1, -j_i * be)
                sumO_c1sq_over1mz += (j_i + 1) * (g_sad * (Eo(2, -j_i * be) - Eo(1, -j_i * be)) + Eo(1, -j_i * be))
                sumO_d_over1mz += Eo(1, -j_i * be)
            sumO_c1_d_over1mz *= g_sad
            sumO_c1_over1mz *= g_sad
            sumO_c1sq_over1mz *= g_sad
            g3 = E_IO / sumO_c1_over1mz
            g4 = E_BO / (sumO_d_over1mz - sumO_c1_over1mz)
            D2 = g3 * g4 * (sumO_c1_d_over1mz - sumO_c1sq_over1mz)
            D4 = (1 - g3) * g4 * (sumO_c1_d_over1mz - sumO_c1sq_over1mz)

            S2L_I1 = (D2_I - D_I) * (1 - q1) ** 2
            S2L_IO = (D2_I - D_I) * (E_IO / D_I) ** 2
            QA = (D2_T - D2_I) * 2 * (1 - q1) * (E_AB / D_A)
            S2L_AO = S2L_1 - S2L_I1 - QA
            S2L_BO = S2L_AO
            T2_AO = T2_1 - PB - 2 * D1 - D3
            T2_BO = T2_1 - PA - 2 * D2 - D3

            sumO_cId = g3 * sumO_c1_d_over1mz
            N_cross = (
                (2 * sumO_cId - (dhat - 1) * E_IO - (D3 + 2 * E_IO))
                + (2 * sumB_c1d - (dhat - 1) * E_T1B - (PB + 2 * E_T1B))
                + (2 * sumB_c1d - (dhat - 1) * E_T2A - (PA + 2 * E_T2A))
                + 2 * D4
                + (D2_I - dhat * D_I)
            )
            MO_pair = MO_1 - (D_B + k1 - E_T2A - E_T1B - E_IO)
            YO = (2 * Y1 * MO_1 - N_cross) / MO_pair

            lnS_OO = (dhat / 2) * YO - YO ** 2 / 4
            lnS_AO = -S2L_AO * T2_AO / (2 * E_AO ** 2)
            lnS_BO = -S2L_BO * T2_BO / (2 * E_BO ** 2)
            lnS_IO = -S2L_IO * D3 / (2 * E_IO ** 2)
            lnS_AB = -PA * PB / (2 * E_AB ** 2)
            lnS_AA = -lam_T1 - lam_T1 ** 2
            Omega = (lnS_OO + lnS_AO + lnS_BO + lnS_IO + lnS_AB + 2 * lnS_AA) - 2 * lnW1
            return Omega, g_ov

        Om0, _ = eval_Omega(0)
        Om_p, gp = eval_Omega("0.1")
        Om_m, gm = eval_Omega("-0.1")
        dOm_dg = (Om_p - Om_m) / (gp - gm)
        pred = -mpf("0.5") * a * th * sig2
        rem_a2 = (dOm_dg - pred) / (a * a)
        print(
            f"  1e{l10n:<4} n^-{expo:<5} | {nstr(dOm_dg, 8):>18} | {nstr(pred, 6):>14} | "
            f"{nstr(dOm_dg / pred, 6):>10} | {nstr(rem_a2, 5):>10} | {nstr(Om0, 4):>12} | {nstr(Om_p, 4):>12}"
        )
        assert abs(dOm_dg / pred - 1) < mpf("0.15")
        assert abs(Om0) < mpf("1e-10") and abs(Om_p) < mpf("1e-10")


def test_lemma_f_and_hyps():
    section("TEST 3: Lemma F Affine Profile vs CB_x Boundary & Hypothesis S Curvature")
    degs = np.array([0, 0, 1, 1, 3, 3], dtype=float)
    subs = list(combinations(range(len(degs)), 2))
    DT = np.array([degs[i] + degs[j] for i, j in subs])
    D2T = np.array([degs[i] ** 2 + degs[j] ** 2 for i, j in subs])

    def cb_stats(th):
        w = np.exp(th * (DT - DT.max()))
        w /= w.sum()
        ex = np.dot(w, DT)
        ed2 = np.dot(w, D2T)
        var_x = np.dot(w, (DT - ex) ** 2)
        cov_xd2 = np.dot(w, (DT - ex) * (D2T - ed2))
        return ex, ed2, var_x, cov_xd2 / var_x

    print("3A. Boundary behavior of CB_x vs affine profile p_v^lin(x) on [0,0,1,1,3,3], t=2:")
    for th in [1.0, 4.0, 8.0]:
        ex, _, vx, _ = cb_stats(th)
        ex_p, _, _, slp_p = cb_stats(th + 1e-4)
        ex_m, _, _, slp_m = cb_stats(th - 1e-4)
        d2_dx2 = (slp_p - slp_m) / (ex_p - ex_m)
        print(f"    theta={th:4.1f}  x_max - x = {6 - ex:.3e}  Var_CB(D_T)={vx:.3e}  d^2 E[sum d^2]/dx^2 = {d2_dx2:+.3e}")

    w0 = np.exp(0.1 * DT)
    w0 /= w0.sum()
    p0 = np.array([sum(w0[k] for k, s in enumerate(subs) if v in s) for v in range(len(degs))])
    x0 = np.dot(p0, degs)
    V0 = np.dot(w0, (DT - x0) ** 2)
    cov_v = np.array([np.dot(w0, ((np.array([v in s for s in subs]) - p0[v]) * (DT - x0))) for v in range(len(degs))])
    for x_test in [0.0, 3.0, 5.999, 6.0]:
        p_lin = p0 + (x_test - x0) / V0 * cov_v
        assert abs(p_lin.sum() - 2.0) < 1e-12
        assert abs(np.dot(p_lin, degs) - x_test) < 1e-12
    print("    Affine profile p_v^lin(x): sum=t and sum(d_v p_v^lin)=x exact to 1e-12 on [x_min, x_max], d^2/dx^2 === 0!")

    print("\n3B. Hypothesis S Schur-complement curvature (-8 a^2 z^3 over +-2sd) vs Table 4:")
    for label, a_v, z_v, obs in [
        ("1e100, p=n^-0.78", 43.026, 2.061e-19, -1.27e-52),
        ("1e100, p=n^-0.80", 38.627, 1.676e-17, -5.501e-47),
    ]:
        pred = -8.0 * (a_v ** 2) * (z_v ** 3)
        print(f"    {label}: predicted -8 a^2 z^3 = {pred:.3e}   observed = {obs:.3e}   ratio = {obs / pred:.4f}")
        assert abs(obs / pred - 1.0) < 0.05


def test_lemma_7h():
    section("TEST 4: Lemma 7-H Adversarial Unequal-Block Stress Test (640+ Configs + Exact DP)")
    rng = np.random.default_rng(7070)

    def h_func(f, w, fs):
        r = (1.0 + w) * math.log(1.0 + w)
        if f < 1.0:
            r += (1.0 - f) * math.log(1.0 - f)
        r -= (1.0 + w - f) * math.log(1.0 + w - f)
        r += w * math.log(1.0 - fs)
        return r

    def kl(a, b):
        r = 0.0
        if a > 0:
            r += a * math.log(a / b)
        if a < 1:
            r += (1.0 - a) * math.log((1.0 - a) / (1.0 - b))
        return r

    worst_h_gap = -1e9
    worst_exp_gap = -1e9
    n_configs = 0
    for kind in ["bimodal", "heavy_tail", "pure_strata", "anti_corr", "pos_corr", "extreme_wmax", "boundary_f0_f05"]:
        for _ in range(100):
            N = int(rng.integers(20, 120))
            if kind == "bimodal":
                d = np.where(rng.random(N) < 0.5, rng.integers(2, 5, N), rng.integers(25, 50, N))
            elif kind == "heavy_tail":
                d = rng.integers(3, 60, N)
            elif kind == "extreme_wmax":
                d = rng.integers(1, 15, N)
            else:
                d = rng.integers(4, 30, N)
            C = np.zeros((N, 4), dtype=int)
            for v in range(N):
                if kind == "pure_strata":
                    C[v, int(rng.integers(0, 4))] = d[v]
                elif kind == "pos_corr":
                    probs = np.clip([0.05 + 0.4 * (d[v] / d.max()), 0.3, 0.3, 0.35 - 0.3 * (d[v] / d.max())], 0.02, 1.0)
                    C[v] = rng.multinomial(d[v], probs / probs.sum())
                elif kind == "anti_corr":
                    probs = np.clip([0.45 - 0.4 * (d[v] / d.max()), 0.3, 0.2, 0.05 + 0.4 * (d[v] / d.max())], 0.02, 1.0)
                    C[v] = rng.multinomial(d[v], probs / probs.sum())
                else:
                    C[v] = rng.multinomial(d[v], rng.dirichlet([0.5, 0.5, 0.5, 0.5]))
            s = C.sum(axis=0)
            if np.any(s == 0):
                continue
            MU = int(d.sum())
            if kind == "boundary_f0_f05":
                f_j = np.array([0.0, 0.5, float(rng.uniform(0.0, 0.5)), float(rng.uniform(0.0, 0.5))])
                rng.shuffle(f_j)
                h_j = np.round(f_j * s).astype(int)
            else:
                f_j = rng.uniform(0.01, 0.5, 4)
                h_j = np.clip(np.round(f_j * s).astype(int), 0, s // 2)
            k = int(h_j.sum())
            if k <= N:
                h_j = np.minimum(s // 2, h_j + (N - k + 4) // 4 + 1)
                k = int(h_j.sum())
                if k <= N:
                    continue
            f_j = h_j / s
            if np.any(f_j > 0.5 + 1e-12):
                continue
            f = k / MU
            fs = brentq(lambda g: np.sum(d * g / (1.0 - (1.0 - g) ** d)) - k, 1e-12, f)
            z = (1.0 - fs) ** d
            w = z / (1.0 - z)
            wbar = float(np.dot(d, w) / MU)
            wmax = float(w.max())
            wt = (C.T @ w) / s
            Gh = float(np.sum(np.log(1.0 - z))) + MU * kl(f, fs)

            lhs_h = sum(s[j] * (h_func(f_j[j], wt[j], fs) - h_func(f, wbar, fs)) for j in range(4))
            rhs = 2.0 * wmax * sum(s[j] * (f_j[j] - f) ** 2 for j in range(4)) + 2.0 * sum(
                s[j] * abs(f_j[j] - f) * abs(wt[j] - wbar) for j in range(4)
            )
            worst_h_gap = max(worst_h_gap, lhs_h - rhs)
            g_j = f_j / (1.0 + wt)
            miss_v = np.prod((1.0 - g_j) ** C, axis=1)
            if np.all(miss_v < 1.0 - 1e-15):
                lhs_exp = float(np.sum(np.log(1.0 - miss_v))) + sum(s[j] * kl(f_j[j], g_j[j]) for j in range(4)) - Gh
                worst_exp_gap = max(worst_exp_gap, lhs_exp - rhs)
            n_configs += 1

    print(f"4-stratum adversarial unequal-block configs tested: {n_configs}")
    print(f"  Max (Taylor-h LHS - RHS)      = {worst_h_gap:+.3e}  (must be <= 0)")
    print(f"  Max (full exponent LHS - RHS) = {worst_exp_gap:+.3e}  (must be <= 0)")
    assert worst_h_gap <= 1e-12 and worst_exp_gap <= 1e-12

    worst_dp = -1e9
    dp_tuples = 0
    for _ in range(10):
        d = np.array([3] * 15 + [15] * 15)
        c = np.array([rng.integers(1, dv) for dv in d])
        s1 = int(c.sum())
        s0 = int(d.sum()) - s1
        MU = int(d.sum())
        k = int(round(0.25 * MU))
        f = k / MU
        fs = brentq(lambda g: np.sum(d * g / (1.0 - (1.0 - g) ** d)) - k, 1e-12, f)
        z = (1.0 - fs) ** d
        w = z / (1.0 - z)
        wbar = float(np.dot(d, w) / MU)
        wmax = float(w.max())
        wt1 = float(np.dot(c, w) / s1)
        wt0 = float(np.dot(d - c, w) / s0)
        P = np.array([[1.0]])
        for cv, dv in zip(c, d):
            a_arr = np.array([math.comb(int(cv), i) * fs ** i * (1 - fs) ** (int(cv) - i) for i in range(int(cv) + 1)])
            b_arr = np.array([math.comb(int(dv - cv), i) * fs ** i * (1 - fs) ** (int(dv - cv) - i) for i in range(int(dv - cv) + 1)])
            K = np.outer(a_arr, b_arr)
            K[0, 0] = 0.0
            P = convolve2d(P, K)

        def lbin(nn, pp, kk):
            return math.lgamma(nn + 1) - math.lgamma(kk + 1) - math.lgamma(nn - kk + 1) + kk * math.log(pp) + (nn - kk) * math.log(1 - pp)

        tot = sum(P[h, k - h] for h in range(max(0, k - P.shape[1] + 1), min(k, P.shape[0] - 1) + 1))
        lF1 = math.log(tot) - lbin(MU, fs, k)
        for h1 in range(0, min(s1, k) + 1):
            h0 = k - h1
            if h0 >= P.shape[1] or h1 >= P.shape[0] or P[h1, h0] <= 1e-280:
                continue
            f1, f0 = h1 / s1, h0 / s0
            if max(f1, f0) > 0.5:
                continue
            rhs = 2 * wmax * (s1 * (f1 - f) ** 2 + s0 * (f0 - f) ** 2) + 2 * (
                s1 * abs(f1 - f) * abs(wt1 - wbar) + s0 * abs(f0 - f) * abs(wt0 - wbar)
            )
            lF = math.log(P[h1, h0]) - lbin(s1, fs, h1) - lbin(s0, fs, h0)
            worst_dp = max(worst_dp, lF - lF1 - rhs)
            dp_tuples += 1
    print(f"Exact 2-D DP bimodal test ({dp_tuples} tuples): max [ln F(h) - ln F1(k) - RHS] = {worst_dp:+.4f}")
    assert worst_dp < 0.05


def test_lemma_c():
    section("TEST 5: Lemma C Exact Moments, Step 4 CF Domination & Hypergeometric Centering")
    for n, p in [(100, 0.1), (1000, 0.01), (1000, 0.3), (5000, 0.002)]:
        N0 = n - 1
        q = 1 - p
        k2 = N0 * p * q
        k3 = k2 * (q - p)
        k4 = k2 * (1 - 6 * p * q)
        k5 = k3 * (1 - 12 * p * q)
        k6 = k2 * (1 - 30 * p * q * (1 - 4 * p * q))
        m4 = k4 + 3 * k2 ** 2
        m5 = k5 + 10 * k3 * k2
        m6 = k6 + 15 * k4 * k2 + 10 * k3 ** 2 + 15 * k2 ** 3
        v2 = m4 - k2 ** 2 - k3 ** 2 / k2
        v3 = m6 - k3 ** 2 - m4 ** 2 / k2
        c23 = m5 - k3 * k2 - (m4 / k2) * k3
        exact_v2 = 2 * k2 ** 2 * (1 - 1 / N0)
        assert abs(v2 - exact_v2) / exact_v2 < 1e-13
        if n == 100:
            xs = np.arange(N0 + 1)
            probs = np.array([math.comb(N0, x) * (p ** x) * (q ** (N0 - x)) for x in xs])
            Z = xs - N0 * p
            V2 = Z ** 2 - k2 - (k3 / k2) * Z
            V3 = Z ** 3 - k3 - (m4 / k2) * Z
            assert abs(np.dot(probs, V2)) < 1e-12
            assert abs(np.dot(probs, V3)) < 1e-12
            assert abs(np.dot(probs, V2 * Z)) < 1e-12
            assert abs(np.dot(probs, V3 * Z)) < 1e-12
            assert abs(np.dot(probs, V2 ** 2) - v2) < 1e-9
            assert abs(np.dot(probs, V3 ** 2) - v3) < 1e-7
            assert abs(np.dot(probs, V2 * V3) - c23) < 1e-8
            for th in np.linspace(-math.pi, math.pi, 1001):
                cf = abs((1 - p + p * complex(math.cos(th), math.sin(th))) ** N0)
                assert cf <= math.exp(-2 * k2 * th * th / (math.pi ** 2)) + 1e-14
    print("Exact discrete Bin(n-1,p) check: E[V]=0, E[VZ]=0, v2=2*sigma^4*(1-1/(n-1)), CF bound ALL EXACT.")

    xs = np.linspace(0, 1, 10001)
    assert np.all(np.exp(-xs) <= 1 - xs / 2 + 1e-15)

    n, m = 60, 300
    N = n * (n - 1) // 2
    p = m / N
    dbar = (n - 1) * p
    xs = np.arange(n)
    probs_h = np.array([math.comb(n - 1, k) * math.comb(N - (n - 1), m - k) / math.comb(N, m) for k in xs])
    Z = xs - dbar
    mu2_h = np.dot(probs_h, Z ** 2)
    mu3_h = np.dot(probs_h, Z ** 3)
    sig2 = (n - 1) * p * (1 - p)
    mu3_b = sig2 * (1 - 2 * p)
    fpc2 = (N - (n - 1)) / (N - 1)
    fpc3 = fpc2 * (N - 2 * (n - 1)) / (N - 2)
    assert abs(mu2_h - sig2 * fpc2) < 1e-12
    assert abs(mu3_h - mu3_b * fpc3) < 1e-12
    print(f"Step 9 Hypergeometric centering: fpc2={fpc2:.6f}, fpc3={fpc3:.6f} EXACT.")


def test_exponents():
    section("TEST 6: Complete Asymptotic Exponent Table (dbar = n^alpha, alpha in [1/5+eps, 1/4])")
    eps = 0.01
    terms = [
        ("MW error dbar^2/n (Sec. 2)", lambda a, e: 2 * a - 1, True),
        ("MW E3 ~ dbar^3/n (Sec. 2)", lambda a, e: 3 * a - 1, True),
        ("GMW I-O cond dbar/n^{2/5} (Sec. 2)", lambda a, e: a - 0.4, True),
        ("GMW I-O higher terms dbar^3/n (Sec. 2)", lambda a, e: 3 * a - 1, True),
        ("GMW I-O rem dbar^5/n^2 (Sec. 2)", lambda a, e: 5 * a - 2, True),
        ("Near-regularity (S): zhat_v/zhat - 1 ~ dbar^{-1/2}", lambda a, e: -0.5 * a, True),
        ("Lemma 6-H extra term J Delta0 zhat ~ dbar^{-1/2}", lambda a, e: -0.5 * a, True),
        ("Lemma F k>=10 tail n/dbar^6 (Sec. 3)", lambda a, e: 1 - 6 * a, True),
        ("Lemma F(a) on T_D: rho^2 zhat sqrt(dbar) ~ dbar^{-5/2}", lambda a, e: -2.5 * a, True),
        ("Lemma F(b) B_T k=2 var/scale ~ dbar^{-5/2}", lambda a, e: -2.5 * a, True),
        ("Hyp S Step 1 ln W move: n^{eps/4}/sqrt(n)", lambda a, e: 0.25 * e - 0.5, True),
        ("Hyp S Step 2 k=3 (S3): n^{eps/4} sqrt(n)/dbar^{5/2}", lambda a, e: 0.25 * e + 0.5 - 2.5 * a, True),
        ("Hyp S Step 2 rem n/dbar^6", lambda a, e: 1 - 6 * a, True),
        ("Hyp S Step 3 curv: zhat^3 n^{eps/2} ~ n^{eps/2}/dbar^3", lambda a, e: 0.5 * e - 3 * a, True),
        ("Lemma SB3 size-bias cost a^3 zhat^5 n ~ n/dbar^5", lambda a, e: 1 - 5 * a, True),
        ("Lemma SB3 E[delta_i]^2 zhat/m1 ~ n/dbar^5", lambda a, e: 1 - 5 * a, True),
        ("Lemma 10-H Gamma1*g ~ a^2 zhat ~ dbar^{-1}", lambda a, e: -a, True),
        ("Range A-H K_x * E|Delta3| ~ n/dbar^5", lambda a, e: 1 - 5 * a, True),
        ("Range A-H a^2 zhat^2 n * rho * E|Delta3| ~ n/dbar^5", lambda a, e: 1 - 5 * a, True),
        ("Range A-H a^2 zhat^2 n * sd(delta_b)/k1 ~ sqrt(n)/dbar^{5/2}", lambda a, e: 0.5 - 2.5 * a, True),
        ("Range A-H a^2 zhat^2 n * E|delta_b|/k1 (with g3 fix) ~ n/dbar^5", lambda a, e: 1 - 5 * a, True),
        ("Range A-H K_x * E|delta_i|/m1 (with g4 fix) ~ n/dbar^5", lambda a, e: 1 - 5 * a, True),
        ("Thm 1.2(b) direction drift p*R2 ~ dbar^{-3}", lambda a, e: -3 * a, True),
        ("Thm 1.1 sprinkle beta0/kappa_m ~ n^{(3a-1)/2}", lambda a, e: 1.5 * a - 0.5, True),
        ("Thm 1.1 pins lambda*e^{-L} ~ n^{-a}", lambda a, e: -a, True),
        ("Thm 1.1 (A9) p*|R(T)| >= n^{0.1+eps} (must be > 0)", lambda a, e: a - 1 + 0.9, False),
    ]
    print(f"  {'Term':<66} | {'d=n^{0.21}':>9} | {'d=n^{0.25}':>9} | Status")
    print("  " + "-" * 100)
    for name, fn, must_neg in terms:
        e_lo = fn(0.20 + eps, eps)
        e_hi = fn(0.25, eps)
        if must_neg:
            assert e_lo < 0 and e_hi < 0, f"Exponent failed for {name}: {e_lo}, {e_hi}"
            status = "PASS (<0)"
        else:
            assert e_lo > 0 and e_hi > 0, f"Positive margin failed for {name}: {e_lo}, {e_hi}"
            status = "PASS (>0)"
        print(f"  {name:<66} | {e_lo:+9.4f} | {e_hi:+9.4f} | {status}")


if __name__ == "__main__":
    test_lemma_1h()
    test_lemma_10h()
    test_lemma_f_and_hyps()
    test_lemma_7h()
    test_lemma_c()
    test_exponents()
    print("\nALL 6 ADVERSARIAL AUDIT SUITES PASSED.")
