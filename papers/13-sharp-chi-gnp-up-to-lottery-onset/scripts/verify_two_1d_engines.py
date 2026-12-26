#!/usr/bin/env python3
"""
Deterministic Verification Suite 2:
The Two 1D Light-Table Engines (Engine 1: Row-Aware 1D Conditioned-Sum Backward
Induction; Engine 2: 1D Leak-Free Transposition Switching + Chebyshev Association)
and Their Overlap Across [n^{-0.15}, (ln n)^{-3}].

Author: James Kurz (Independent Researcher).
Runs cleanly under `python3 -W error`.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction

import numpy as np


def binom_pmf_frac(b: int, x: Fraction) -> list[Fraction]:
    return [Fraction(math.comb(b, m)) * (x**m) * ((1 - x) ** (b - m)) for m in range(b + 1)]


def check_1_exact_krawtchouk_walsh_cumulants() -> None:
    print("=== Check 1: Exact Fraction Krawtchouk-Walsh Identities & All-Orders Cumulant Reduction ===")
    # 1A: All 5 identities of Lemma 3.2 on b = 0..8 and 6 rational x values
    x_vals = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5), Fraction(4, 5), Fraction(2, 7), Fraction(9, 10)]
    ident_checks = 0
    for b in range(0, 9):
        for x in x_vals:
            sig2 = x * (1 - x)
            pmf = binom_pmf_frac(b, x)
            Z = [m - x * b for m in range(b + 1)]
            Q = [Z[m] ** 2 - (1 - 2 * x) * Z[m] - sig2 * b for m in range(b + 1)]

            # Square completion + symmetry
            t_f, g_f = Fraction(3, 100), Fraction(2, 100)
            for m in range(b + 1):
                z_rev = (b - m) - (1 - x) * b
                q_rev = z_rev**2 - (1 - 2 * (1 - x)) * z_rev - sig2 * b
                assert Q[m] == q_rev
                lhs = t_f * Fraction(m * (m - 1), 2) + g_f * Fraction((b - m) * (b - m - 1), 2)
                rhs = (
                    (t_f + g_f) / 2 * Q[m]
                    + (t_f * x - g_f * (1 - x)) * (b - 1) * Z[m]
                    + (t_f * x * x + g_f * (1 - x) * (1 - x)) * Fraction(b * (b - 1), 2)
                )
                assert lhs == rhs
                ident_checks += 1

            def E(arr: list[Fraction]) -> Fraction:
                return sum((p * v for p, v in zip(pmf, arr)), Fraction(0))

            c2 = Fraction(b * (b - 1), 2)
            c3 = Fraction(b * (b - 1) * (b - 2), 6)
            c4 = Fraction(b * (b - 1) * (b - 2) * (b - 3), 24)
            assert E(Q) == 0
            assert E([Z[m] * Q[m] for m in range(b + 1)]) == 0
            eq2 = E([Q[m] ** 2 for m in range(b + 1)])
            assert eq2 == 4 * (sig2**2) * c2
            assert E([Z[m] ** 2 * Q[m] for m in range(b + 1)]) == eq2
            assert E([Z[m] * Q[m] ** 2 for m in range(b + 1)]) == 8 * (sig2**2) * (1 - 2 * x) * c2
            assert E([Q[m] ** 3 for m in range(b + 1)]) == 8 * (sig2**2) * (6 * sig2 * c3 + ((1 - 2 * x) ** 2) * c2)
            assert E([Z[m] ** 3 * Q[m] for m in range(b + 1)]) == 12 * (sig2**2) * (1 - 2 * x) * c2
            ez2 = E([Z[m] ** 2 for m in range(b + 1)])
            ez2q = E([Z[m] ** 2 * Q[m] for m in range(b + 1)])
            ez4q = E([Z[m] ** 4 * Q[m] for m in range(b + 1)])
            k_z4_q = ez4q - 6 * ez2 * ez2q
            assert k_z4_q == (sig2**2) * (28 - 144 * sig2) * c2
            eq4 = E([Q[m] ** 4 for m in range(b + 1)])
            k4_q = eq4 - 3 * eq2 * eq2
            assert k4_q == 1152 * (sig2**4) * c4 + 864 * (sig2**3) * ((1 - 2 * x) ** 2) * c3 + 16 * (sig2**2) * (
                1 - 6 * sig2 + 6 * sig2 * sig2
            ) * c2

    # 1B: All-orders cumulant reduction kappa(Z^r, Q) / (sig^4 C(b,2)) independent of b for r = 1..6
    # Compute joint cumulant via exact series expansion of d/du|_{u=0} ln E[e^{s Z + u Q}] = E[Q e^{s Z}] / E[e^{s Z}]
    # Specifically, coefficients of s^r / r! in A(s) / B(s) where A(s) = sum E[Z^k Q] s^k/k!, B(s) = sum E[Z^k] s^k/k!.
    for x in [Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)]:
        sig2 = x * (1 - x)
        polys: dict[int, Fraction] = {}
        for b in [2, 3, 4, 5, 6, 8]:
            pmf = binom_pmf_frac(b, x)
            Z = [m - x * b for m in range(b + 1)]
            Q = [Z[m] ** 2 - (1 - 2 * x) * Z[m] - sig2 * b for m in range(b + 1)]
            a_coef = [sum((pmf[m] * (Z[m] ** r) * Q[m] for m in range(b + 1)), Fraction(0)) / math.factorial(r) for r in range(7)]
            b_coef = [sum((pmf[m] * (Z[m] ** r) for m in range(b + 1)), Fraction(0)) / math.factorial(r) for r in range(7)]
            # Power series division q_coef = a_coef / b_coef (b_coef[0] = 1)
            q_coef: list[Fraction] = []
            for r in range(7):
                val = a_coef[r]
                for j in range(1, r + 1):
                    val -= b_coef[j] * q_coef[r - j]
                q_coef.append(val)
            c2 = Fraction(b * (b - 1), 2)
            for r in range(1, 7):
                kap = q_coef[r] * math.factorial(r)
                pr = kap / ((sig2**2) * c2)
                if r not in polys:
                    polys[r] = pr
                else:
                    assert polys[r] == pr, f"b-dependence detected at r={r}, b={b}: {pr} != {polys[r]}"
    print(f"  Verified {ident_checks} exact square-completion checks + all 5 cumulant identities + r=1..6 zero-C(b,3) reduction.")


def psi2(b: int, B: int) -> float:
    if b <= B:
        return 0.5 * b * (b - 1)
    return 0.5 * B * (B - 1) + (B - 1) * (b - B)


def check_2_worst_gamma_overcap_contraction() -> None:
    print("=== Check 2: Worst-gamma' Over-Cap Contraction Lemma (C_B in {3, 12}) ===")
    for C_B, kappa in [(3, 0.99), (12, 0.25)]:
        worst_ratio = -float("inf")
        n_tests = 0
        for rho in [3, 6, 12, 24, 40]:
            s_max = 50 * C_B * rho
            t = 1e-4 / (C_B * C_B * rho * rho)
            theta_p = math.expm1(t)
            D_star = 3.0 * C_B * rho * theta_p
            for x in [0.1, 0.25, 0.5, 0.75] if C_B == 12 else [0.1, 0.25, 0.5]:
                if x > 1.0 / (1.0 + kappa):
                    continue
                # Enforce exact Lemma 3.3 hypotheses: kappa*s_max <= a_i <= s_max and n_{i+1} >= kappa*s_max
                a_i = s_max if x >= 0.5 else int(round(kappa * s_max))
                n_i = int(round(a_i / x))
                n_ip1 = n_i - a_i
                if n_ip1 < int(round(kappa * s_max)):
                    continue
                x_eff = a_i / n_i
                B_i = math.ceil(C_B * rho * n_i / s_max)
                B = math.ceil(C_B * rho * n_ip1 / s_max)
                if B >= s_max or B < rho:
                    continue
                # Worst allowed gamma': min(5/4 * theta' * x / (1-x), D_* / (B - 1))
                gamma_p = min(1.25 * theta_p * x_eff / (1.0 - x_eff), D_star / max(1, B - 1))
                gamma_i = (
                    gamma_p * (n_ip1 * (n_ip1 - 1)) / (n_i * (n_i - 1))
                    + theta_p * (a_i * (a_i - 1)) / (n_i * (n_i - 1))
                )
                # Test transition (b = B+1, B_i) and super-cap (b = B_i+1, B_i+20, s_max)
                b_list = sorted(set([B + 1, min(s_max, B_i), min(s_max, B_i + 1), min(s_max, B_i + 20), s_max]))
                for b in b_list:
                    if b <= B:
                        continue
                    v = max(0, b - B_i)
                    # Exact Binomial expectation of exp(E(Y))
                    m_arr = np.arange(0, b + 1, dtype=np.int64)
                    # Log Binomial PMF
                    ln_b = math.lgamma(b + 1)
                    ln_pmf = np.array(
                        [
                            ln_b
                            - math.lgamma(int(m) + 1)
                            - math.lgamma(b - int(m) + 1)
                            + int(m) * math.log(x_eff)
                            + (b - int(m)) * math.log(1.0 - x_eff)
                            for m in m_arr
                        ]
                    )
                    E_vals = np.array(
                        [
                            t * (min(int(m), rho) * (min(int(m), rho) - 1) / 2.0)
                            + gamma_p * psi2(b - int(m), B)
                            - gamma_i * psi2(b, B_i)
                            for m in m_arr
                        ]
                    )
                    tot_log = ln_pmf + E_vals
                    m_max = float(np.max(tot_log))
                    ln_exp = m_max + math.log(float(np.sum(np.exp(tot_log - m_max))))
                    denom = theta_p * (0.5 * rho * rho + 1.5 * rho * x_eff * v)
                    ratio = ln_exp / denom
                    worst_ratio = max(worst_ratio, ratio)
                    assert ratio <= -1.0, f"Over-cap contraction failed: C_B={C_B}, rho={rho}, b={b}, ratio={ratio}"
                    n_tests += 1
        print(f"  C_B={C_B:2d}: {n_tests:3d} worst-gamma' exact Binomial tests, worst ratio = {worst_ratio:.4f} (need <= -1.0)")


def check_3_sparse_dense_fft_ratio_and_m1() -> None:
    print("=== Check 3: Sparse & Dense Exact FFT Ratio Test + M1 Column-Mean Split ===")
    # 3A: Exact discrete FFT ratio test across mu_i in {0.01, 0.05, 0.20, 1.00, 5.00}
    configs = [
        (0.01, 10, 1000),
        (0.05, 20, 400),
        (0.20, 30, 150),
        (1.00, 40, 40),
        (5.00, 40, 8),
    ]
    for mu_target, b_max, m_rem in configs:
        x = 1.0 / m_rem
        # Build unbalanced mixed column vector (including sparse b_j = 2 columns!)
        b_small = 2
        b_hi = b_max
        # Choose number of columns so total sum gives a_i integer
        # Mix 50% b_hi and 50% b_small columns
        n_pairs = max(10, int(round(20.0 * m_rem / (b_hi + b_small))))
        b_vec = [b_hi] * n_pairs + [b_small] * n_pairs
        n_i = sum(b_vec)
        a_i = max(2, int(round(x * n_i)))
        x = a_i / n_i
        sig2_i = a_i * (1.0 - x)
        mu_eff = x * b_hi

        ratios = []
        for t in [1e-2, 1e-3, 1e-4]:
            gamma_p = t * x / (1.0 - x) * 1.1  # slight nonzero delta_lin
            delta_lin = t * x - gamma_p * (1.0 - x)
            # Compute exact Binomial PMFs for b_hi and b_small
            pmf_base = {}
            E_base = {}
            for b in (b_hi, b_small):
                m_arr = np.arange(0, b + 1, dtype=np.float64)
                ln_b = math.lgamma(b + 1)
                p_arr = np.array(
                    [
                        math.exp(
                            ln_b
                            - math.lgamma(int(m) + 1)
                            - math.lgamma(b - int(m) + 1)
                            + int(m) * math.log(x)
                            + (b - int(m)) * math.log(1.0 - x)
                        )
                        for m in m_arr
                    ]
                )
                Z = m_arr - x * b
                Q = Z * Z - (1.0 - 2.0 * x) * Z - x * (1.0 - x) * b
                E_arr = 0.5 * (t + gamma_p) * Q + delta_lin * (b - 1) * Z
                pmf_base[b] = p_arr
                E_base[b] = E_arr

            # Solve for alpha* so sum E[Y_tilde] = a_i
            alpha = 0.0
            for _ in range(25):
                mean_tot = 0.0
                var_tot = 0.0
                for b in (b_hi, b_small):
                    m_arr = np.arange(0, b + 1, dtype=np.float64)
                    w = pmf_base[b] * np.exp(E_base[b] - alpha * m_arr)
                    w /= np.sum(w)
                    mu_b = float(np.sum(m_arr * w))
                    var_b = float(np.sum((m_arr - mu_b) ** 2 * w))
                    mean_tot += n_pairs * mu_b
                    var_tot += n_pairs * var_b
                diff = mean_tot - a_i
                alpha += diff / var_tot
                if abs(diff) < 1e-13:
                    break

            # Exact FFT for P(sum Y_tilde = a_i) and P(sum Y = a_i)
            fft_len = 1 << int(math.ceil(math.log2(n_i + 64)))
            cf_y = np.ones(fft_len // 2 + 1, dtype=np.complex128)
            cf_yt = np.ones(fft_len // 2 + 1, dtype=np.complex128)
            v_tilde = 0.0
            for b in (b_hi, b_small):
                m_arr = np.arange(0, b + 1, dtype=np.float64)
                p0 = np.zeros(fft_len, dtype=np.float64)
                p0[: b + 1] = pmf_base[b]
                cf_y *= np.fft.rfft(p0) ** n_pairs

                wt = pmf_base[b] * np.exp(E_base[b] - alpha * m_arr)
                wt /= np.sum(wt)
                mu_b = float(np.sum(m_arr * wt))
                v_tilde += n_pairs * float(np.sum((m_arr - mu_b) ** 2 * wt))
                pt = np.zeros(fft_len, dtype=np.float64)
                pt[: b + 1] = wt
                cf_yt *= np.fft.rfft(pt) ** n_pairs

            p_den = float(np.fft.irfft(cf_y, n=fft_len)[a_i])
            p_num = float(np.fft.irfft(cf_yt, n=fft_len)[a_i])
            r_pred = math.sqrt(sig2_i / v_tilde)
            err_ratio = abs((p_num / p_den) / r_pred - 1.0)
            ratios.append(err_ratio)

        # Verify strict linear scaling in t (no 1/Sigma_i^2 floor!)
        ratio_drop_1 = ratios[0] / ratios[1]
        ratio_drop_2 = ratios[1] / ratios[2]
        assert ratio_drop_2 > 8.5, f"Unexpected floor at mu={mu_eff}: {ratios}"
        scaled = ratios[-1] / (1e-4 * mu_eff / sig2_i)
        assert scaled < 0.2
        print(
            f"  mu_i={mu_eff:5.2f} (Sigma_i={sig2_i:5.1f}): err(1e-2)={ratios[0]:.3e}, "
            f"err(1e-4)={ratios[2]:.3e}, decade_drop={ratio_drop_2:.2f}x, err/(t*mu/Sigma)={scaled:.5f}"
        )

    # 3B: M1 column-mean check: sup |kappa_u(Z^6, H)| / (t * mu_j * (1 + mu_j^2) * sigma_j^2)
    max_m1_const = 0.0
    for x in [0.005, 0.02, 0.1, 0.5]:
        for b in [2, 5, 20, 100]:
            mu_j = x * b
            sig2 = x * (1.0 - x) * b
            t = min(1e-3, 0.05 / max(1.0, mu_j * mu_j))
            m_arr = np.arange(0, b + 1, dtype=np.float64)
            ln_b = math.lgamma(b + 1)
            pmf = np.array(
                [
                    math.exp(
                        ln_b
                        - math.lgamma(int(m) + 1)
                        - math.lgamma(b - int(m) + 1)
                        + int(m) * math.log(x)
                        + (b - int(m)) * math.log(1.0 - x)
                    )
                    for m in m_arr
                ]
            )
            Z = m_arr - mu_j
            Q = Z * Z - (1.0 - 2.0 * x) * Z - sig2
            H = t * Q
            # Exact u-derivative of 6th cumulant at u = 0.5 via small finite difference
            for u in [0.0, 0.5, 1.0]:
                eps = 1e-6

                def k6(uu: float) -> float:
                    w = pmf * np.exp(uu * H)
                    w /= np.sum(w)
                    mu_u = float(np.sum(m_arr * w))
                    zc = m_arr - mu_u
                    m2 = float(np.sum(w * zc**2))
                    m3 = float(np.sum(w * zc**3))
                    m4 = float(np.sum(w * zc**4))
                    m5 = float(np.sum(w * zc**5))
                    m6 = float(np.sum(w * zc**6))
                    # Exact 6th cumulant from central moments
                    return m6 - 15 * m4 * m2 - 10 * m3 * m3 + 30 * (m2**3)

                dk6 = (k6(u + eps) - k6(u - eps)) / (2 * eps)
                norm = abs(dk6) / (t * mu_j * (1.0 + mu_j * mu_j) * sig2)
                max_m1_const = max(max_m1_const, norm)
    assert max_m1_const < 150.0, f"M1 constant too large: {max_m1_const}"
    print(f"  M1 column-mean split verified: sup |kappa_u(Z^6, H)| / (t*mu_j*(1+mu_j^2)*sig_j^2) = {max_m1_const:.2f}")


def check_4_engine2_mc_and_overlap() -> None:
    print("=== Check 4: Engine 2 Centered Bilinear Identity, Direct Monte Carlo (2,500 perms), & Overlap Exponents ===")
    rng = np.random.default_rng(20261225)
    # 4A: 500 heterogeneous margin checks of centered bilinear identity and E[Q_0] = 0
    max_id_err = 0.0
    for _ in range(500):
        k = 12
        n = 60
        a = rng.multinomial(n, np.ones(k) / k)
        b = rng.multinomial(n, np.ones(k) / k)
        F1 = float(np.sum(a * (a - 1) // 2))
        F2 = float(np.sum(b * (b - 1) // 2))
        lam = F1 * F2 / (n * (n - 1) / 2.0)
        row_of = np.repeat(np.arange(k), a)
        col_of = np.repeat(np.arange(k), b)
        perm = rng.permutation(n)
        L = np.zeros((k, k), dtype=np.int64)
        np.add.at(L, (row_of, col_of[perm]), 1)
        x = a - 1.0
        y = b - 1.0
        xb = 2.0 * F1 / n
        yb = 2.0 * F2 / n
        Q0 = float(np.sum(L * np.outer(x - xb, y - yb)))
        lhs = float(np.sum(L * np.outer(x, y)))
        rhs = 2.0 * lam * (n - 1) + Q0
        max_id_err = max(max_id_err, abs(lhs - rhs))
    assert max_id_err < 1e-10
    print(f"  500 heterogeneous centered bilinear identity checks: max_err = {max_id_err:.2e}")

    # 4B: Direct Monte Carlo test (2,500 permutations per margin type)
    k = 5000
    n_trials = 2500
    margin_specs = [
        ("balanced", np.full(k, 5, dtype=np.int64), np.full(k, 5, dtype=np.int64)),
        (
            "heterogeneous",
            rng.integers(2, 9, size=k, dtype=np.int64),
            None,
        ),
        (
            "bimodal",
            np.concatenate([np.full(k // 2, 2, dtype=np.int64), np.full(k - k // 2, 8, dtype=np.int64)]),
            np.concatenate([np.full(k // 2, 3, dtype=np.int64), np.full(k - k // 2, 7, dtype=np.int64)]),
        ),
    ]
    for label, a_arr, b_arr in margin_specs:
        if b_arr is None:
            # Make b_arr heterogeneous with exact same sum as a_arr
            b_arr = a_arr.copy()
            rng.shuffle(b_arr)
        n_p = int(np.sum(a_arr))
        F1 = float(np.sum(a_arr * (a_arr - 1) // 2))
        F2 = float(np.sum(b_arr * (b_arr - 1) // 2))
        lam = F1 * F2 / (n_p * (n_p - 1) / 2.0)
        row_of = np.repeat(np.arange(k, dtype=np.int64), a_arr)
        col_of = np.repeat(np.arange(k, dtype=np.int64), b_arr)

        n2_vals = np.empty(n_trials, dtype=np.int64)
        ok_vals = np.empty(n_trials, dtype=bool)
        for tr in range(n_trials):
            perm = rng.permutation(n_p)
            keys = row_of * k + col_of[perm]
            keys.sort()
            # Count duplicates (runs of equal keys)
            diffs = np.diff(keys)
            eq = diffs == 0
            # Any run of length >= 3 means two adjacent eq's are True
            has_ge3 = bool(np.any(eq[:-1] & eq[1:]))
            ok_vals[tr] = not has_ge3
            n2_vals[tr] = int(np.sum(eq)) if not has_ge3 else 0

        res_str = []
        for t in [0.1, 0.3]:
            vals = np.where(ok_vals, np.exp(t * n2_vals), 0.0)
            target = math.exp(lam * math.expm1(t))
            ratio = float(np.mean(vals)) / target
            se = float(np.std(vals, ddof=1) / math.sqrt(n_trials)) / target
            assert ratio <= 1.0 + 3.5 * se, f"Engine 2 MC exceeded 1: {label}, t={t}, {ratio} +/- {se}"
            res_str.append(f"t={t}: {ratio:.4f}+/-{se:.4f}")
        print(f"  Engine 2 MC ({label:13s}, {n_trials} perms, lambda={lam:.2f}): " + ", ".join(res_str))

    # 4C: Exact overlap exponents across [n^{-0.15}, (ln n)^{-3}] and natural edge beta < 3/16
    for beta in [0.15, 0.1875]:
        r0_exp = 4 * beta - 1.0  # s^4 / n = n^{4 beta - 1}, need < -0.25
        leak_exp = 3 * beta - 1.0  # s^3 / n = n^{3 beta - 1}, need < 0
        mcd_exp = 1.0 - 2 * beta  # n / s^2 vs t C_max ~ n^beta
        print(
            f"  Engine 2 exponent check beta={beta:.4f}: "
            f"r0=3 exp={r0_exp:.4f} (need <= -0.25), leak exp={leak_exp:.4f}, "
            f"McD={mcd_exp:.4f} vs t*C_max={beta:.4f}"
        )
        assert r0_exp <= -0.25 + 1e-12 and leak_exp < 0 and mcd_exp > beta


def main() -> None:
    t0 = time.perf_counter()
    check_1_exact_krawtchouk_walsh_cumulants()
    check_2_worst_gamma_overcap_contraction()
    check_3_sparse_dense_fft_ratio_and_m1()
    check_4_engine2_mc_and_overlap()
    dt = time.perf_counter() - t0
    print(f"\nALL CHECKS IN SUITE 2 PASSED CLEANLY in {dt:.2f}s.")


if __name__ == "__main__":
    main()
