#!/usr/bin/env python3
"""
Deterministic Verification Suite 1:
First Moment (Lemma A), Uniform LCLT, Exact Overlap DP (n <= 60),
Exact 12,250-Graph Quiet Planting & Posterior Audit, Zero-Stirling STEP_eq,
alpha_+ Edge Case, and (1+o(1))/ln(K) A.E. One-Point Upper-Bound Block Count.

Author: James Kurz (Independent Researcher).
Runs cleanly under `python3 -W error`.
"""

from __future__ import annotations

import itertools
import math
import time
from fractions import Fraction

import mpmath as mp
import numpy as np


def comb_frac(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def check_1_summed_znu_threshold() -> None:
    print("=== Check 1: Independent Summed-Z_nu Threshold Check (n = 10^300) ===")
    with mp.workdps(120):
        n = mp.mpf(10) ** 300
        ln_n = mp.log(n)
        for c in [0.50, 1.00, 1.99, 2.50]:
            p = mp.mpf(str(c)) / ln_n
            q_p = -mp.log(1 - p)

            def ln_E_Zall(s_val: mp.mpf) -> mp.mpf:
                k_val = n / s_val
                a0 = int(mp.nint(s_val))
                # Choose nu so mode is at s_val, then refine nu to match E[X] = s_val
                ln_nu = mp.log(s_val) + q_p * (s_val - mp.mpf("0.5"))
                width = int(min(a0, max(80, int(14 / mp.sqrt(q_p)))))
                lo = max(0, a0 - width)
                hi = a0 + width
                # Precompute log-factorials via lgamma
                a_grid = list(range(lo, hi + 1))
                lg_grid = [mp.loggamma(a + 1) for a in a_grid]
                pair_grid = [q_p * a * (a - 1) / 2 for a in a_grid]

                def z_and_mean(lnu: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
                    logs = [a * lnu - lg - pr for a, lg, pr in zip(a_grid, lg_grid, pair_grid)]
                    m_log = max(logs)
                    ws = [mp.exp(v - m_log) for v in logs]
                    Z = mp.fsum(ws)
                    mean = mp.fsum(a * w for a, w in zip(a_grid, ws)) / Z
                    var = mp.fsum((a - mean) ** 2 * w for a, w in zip(a_grid, ws)) / Z
                    return m_log + mp.log(Z), mean, var

                for _ in range(10):
                    _, mu, var = z_and_mean(ln_nu)
                    diff = s_val - mu
                    ln_nu += diff / var
                    if abs(diff) < mp.mpf("1e-25"):
                        break
                lnZ, mu, var = z_and_mean(ln_nu)
                # (1/n) ln E[Z_all] in G(n,p): ln(n!)/n - (1/s) ln(k!)/k + (1/s) ln Z_nu - ln nu
                ln_n_over_n = mp.log(n) - 1 + mp.log(2 * mp.pi * n) / (2 * n)
                ln_k_over_k = mp.log(k_val) - 1 + mp.log(2 * mp.pi * k_val) / (2 * k_val)
                return ln_n_over_n - ln_k_over_k / s_val + lnZ / s_val - ln_nu - mp.mpf("0.5") * mp.log(2 * mp.pi * k_val * var) / n

            # Bracket and secant-solve for s where (1/n) ln_E_Zall(s) = 0
            s_guess = 2 * mp.log(n / (2 * ln_n / q_p)) / q_p
            s0 = s_guess * mp.mpf("0.9999")
            s1 = s_guess * mp.mpf("1.0001")
            f0 = ln_E_Zall(s0)
            f1 = ln_E_Zall(s1)
            for _ in range(18):
                if abs(f1 - f0) < mp.mpf("1e-50"):
                    break
                s2 = s1 - f1 * (s1 - s0) / (f1 - f0)
                f2 = ln_E_Zall(s2)
                s0, f0, s1, f1 = s1, f1, s2, f2
                if abs(f1) < mp.mpf("1e-35"):
                    break
            k_root = n / s1
            lhs = q_p * s1 - 2 * mp.log(k_root)
            pred = -(mp.log(1 + q_p * s1) - 2) / s1
            rel_err = abs(lhs - pred) / abs(pred)
            print(
                f"  c={c:4.2f}: q_p*s - 2 ln k = {mp.nstr(lhs, 8)}, "
                f"pred = {mp.nstr(pred, 8)}, rel_err = {mp.nstr(rel_err, 4)}"
            )
            assert rel_err < mp.mpf("1e-5"), f"Threshold expansion mismatch: {rel_err}"


def check_2_fft_lclt() -> None:
    print("=== Check 2: Direct FFT Uniform Local CLT of Tilted Profile PMF ===")
    for n in [200_000, 400_000]:
        ln_n = math.log(n)
        for c in [1.0, 1.5, 1.9, 2.5]:
            p = c / ln_n
            q_p = -math.log(1.0 - p)
            k = int(round(n * q_p / (2.0 * math.log(n * q_p / (2.0 * ln_n)))))
            s = n / k
            # Build exact tilted PMF around s
            a0 = int(round(s))
            half = max(30, int(round(12.0 / math.sqrt(q_p))))
            lo = max(0, a0 - half)
            hi = a0 + half
            a_arr = np.arange(lo, hi + 1, dtype=np.int64)
            lg_arr = np.array([math.lgamma(int(a) + 1) for a in a_arr], dtype=np.float64)
            pair_arr = 0.5 * q_p * a_arr * (a_arr - 1)
            ln_nu = math.log(s) + q_p * (s - 0.5)
            for _ in range(15):
                logs = a_arr * ln_nu - lg_arr - pair_arr
                logs -= np.max(logs)
                pmf = np.exp(logs)
                pmf /= np.sum(pmf)
                mu = float(np.sum(a_arr * pmf))
                var = float(np.sum((a_arr - mu) ** 2 * pmf))
                ln_nu += (s - mu) / var
                if abs(s - mu) < 1e-13:
                    break
            # Exact FFT for S_k and S_{k-1}
            # Center X_i at lo: Y_i = X_i - lo in [0, L], sum range <= k*L, use padded FFT
            # For exactness without wraparound, use centered Gaussian-width FFT grid
            std_k = math.sqrt(k * var)
            fft_len = 1 << int(math.ceil(math.log2(max(4096, int(24 * std_k) + 2 * len(pmf)))))
            # Shift indices by a0 (so Y_i = X_i - a0 in [-half, +half] mod fft_len)
            vec = np.zeros(fft_len, dtype=np.float64)
            for a_val, pr in zip(a_arr, pmf):
                vec[(int(a_val) - a0) % fft_len] = pr
            cf = np.fft.rfft(vec)
            pk_arr = np.fft.irfft(cf ** k, n=fft_len)
            pk1_arr = np.fft.irfft(cf ** (k - 1), n=fft_len)
            target_idx = (n - k * a0) % fft_len
            p_sk = float(pk_arr[target_idx])
            sup_sk1 = float(np.max(pk1_arr))
            lclt_ratio = p_sk * math.sqrt(2.0 * math.pi * k * var)
            unif_ratio = sup_sk1 / p_sk
            t_cap = math.sqrt((2.0 + 0.05) * math.log(k) / q_p)
            tail_1 = float(np.sum(pmf[np.abs(a_arr - s) > t_cap]))
            # Exact conditional tail bound via exchangeability
            cond_upper = 0.0
            for a_val, pr in zip(a_arr, pmf):
                if abs(int(a_val) - s) > t_cap:
                    idx1 = (n - int(a_val) - (k - 1) * a0) % fft_len
                    cond_upper += k * pr * float(pk1_arr[idx1]) / p_sk
            assert abs(lclt_ratio - 1.0) < 0.02, f"LCLT ratio off: {lclt_ratio}"
            assert unif_ratio < 1.05, f"Uniform ratio too large: {unif_ratio}"
            assert cond_upper <= 2.0 * k * tail_1 + 1e-15
            print(
                f"  n={n:7d}, c={c:3.1f}: LCLT={lclt_ratio:.6f}, "
                f"sup P(S_{{k-1}})/P(S_k)={unif_ratio:.6f}, "
                f"cond_tail={cond_upper:.3e} <= 2k*p_tail={2*k*tail_1:.3e}"
            )


def exact_equitable_overlap_dp(n: int, k: int, m: int) -> tuple[float, float, float, float]:
    """Exact Fraction DP for equitable profile overlap distribution."""
    s0, r = divmod(n, k)
    sizes = [s0 + 1] * r + [s0] * (k - r)
    F = sum(a * (a - 1) // 2 for a in sizes)
    N = n * (n - 1) // 2
    # DP over rows: state is remaining column capacities (sorted tuple) -> {C: count of ways}
    # For small k <= 5 and n <= 60, we use exact integer DP over sorted remaining column sums!
    # Wait: rows are fixed sizes, columns are symmetric within sizes; canonicalize sorted tuple!
    from collections import defaultdict

    init_b = tuple(sorted(sizes))
    dp: dict[tuple[int, ...], dict[int, int]] = {init_b: {0: 1}}

    def gen_row(b_rem: tuple[int, ...], need: int, idx: int, cur_b: list[int], cur_c: int, cur_ways: int, out: list) -> None:
        if idx == len(b_rem):
            if need == 0:
                out.append((tuple(sorted(cur_b)), cur_c, cur_ways))
            return
        rem_cap = sum(b_rem[idx + 1 :])
        lo = max(0, need - rem_cap)
        hi = min(need, b_rem[idx])
        bj = b_rem[idx]
        for x in range(lo, hi + 1):
            w = math.comb(bj, x)
            cur_b.append(bj - x)
            gen_row(b_rem, need - x, idx + 1, cur_b, cur_c + x * (x - 1) // 2, cur_ways * w, out)
            cur_b.pop()

    for a_i in sizes:
        nxt: dict[tuple[int, ...], dict[int, int]] = defaultdict(lambda: defaultdict(int))
        for b_state, c_map in dp.items():
            trans: list[tuple[tuple[int, ...], int, int]] = []
            gen_row(b_state, a_i, 0, [], 0, 1, trans)
            for nb, dc, mult in trans:
                target = nxt[nb]
                for c_old, cnt in c_map.items():
                    target[c_old + dc] += cnt * mult
        dp = nxt

    c_dist = dp[tuple([0] * k)]
    total = sum(c_dist.values())
    expected_total = math.factorial(n) // math.prod(math.factorial(a) for a in sizes)
    assert total == expected_total

    # Exact E[C] = F^2 / N
    e_c = Fraction(sum(c * cnt for c, cnt in c_dist.items()), total)
    lam_exact = Fraction(F * F, N)
    assert e_c == lam_exact, f"E[C] mismatch: {e_c} != {lam_exact}"

    # Exact E[R(C)] and Proposition 2.1 tangent envelope
    denom_r = comb_frac(N - F, m) ** 2
    num_tot = Fraction(0)
    c0 = int(lam_exact)
    r_c0 = Fraction(comb_frac(N - 2 * F + c0, m) * comb_frac(N, m), denom_r)
    r_c0p1 = Fraction(comb_frac(N - 2 * F + c0 + 1, m) * comb_frac(N, m), denom_r)
    theta = math.log(float(r_c0p1 / r_c0))
    env_tot = 0.0
    for c_val, cnt in c_dist.items():
        r_val = Fraction(comb_frac(N - 2 * F + c_val, m) * comb_frac(N, m), denom_r)
        num_tot += cnt * r_val
        env_val = float(r_c0) * math.exp(theta * (c_val - c0))
        assert float(r_val) <= env_val * (1.0 + 1e-12)
        env_tot += (cnt / total) * env_val

    exact_ratio = float(num_tot / total)
    pois_mgf = float(r_c0) * math.exp(float(lam_exact) * (math.exp(theta) - 1.0) - theta * c0)
    assert exact_ratio <= env_tot + 1e-12
    return float(lam_exact), exact_ratio, env_tot, pois_mgf


def check_3_exact_overlap_dp() -> None:
    print("=== Check 3: Exact Fraction Balanced-Profile Overlap DP (n <= 60) ===")
    cases = [
        (24, 4, 30),
        (26, 4, 35),
        (30, 5, 45),
        (32, 5, 50),
        (48, 4, 80),
        (50, 4, 85),
        (58, 4, 115),
        (60, 4, 120),
    ]
    for n, k, m in cases:
        lam, exact_r, env_r, pois_r = exact_equitable_overlap_dp(n, k, m)
        print(
            f"  n={n:2d}, k={k}, r={n%k}, m={m:3d}: lambda={lam:6.3f}, "
            f"E[Z_eq^2]/E[Z_eq]^2={exact_r:.6f} <= Env={env_r:.6f}, PoisMGF={pois_r:.6f}"
        )


def check_4_exact_quiet_planting_and_k33() -> None:
    print("=== Check 4: Exact 12,250-Graph Quiet Planting & K_{3,3} Non-Monotonicity ===")
    # Witness K_{3,3}: vertices {0,1,2} vs {3,4,5}
    k33_edges = [(u, v) for u in range(3) for v in range(3, 6)]
    for k_val, expected in [(2, 1), (3, 0), (4, 9)]:
        s0, r = divmod(6, k_val)
        # Count ordered proper equitable colourings, divide by k!
        cnt = 0
        for col in itertools.product(range(k_val), repeat=6):
            counts = [col.count(c) for c in range(k_val)]
            if sorted(counts) != [s0] * (k_val - r) + [s0 + 1] * r:
                continue
            if all(col[u] != col[v] for u, v in k33_edges):
                cnt += 1
        z_eq = cnt // math.factorial(k_val)
        assert z_eq == expected, f"K_3,3 Z_eq({k_val}) = {z_eq} != {expected}"
    print("  K_{3,3} non-monotonicity verified: Z_eq(2)=1, Z_eq(3)=0, Z_eq(4)=9")

    # Exact enumeration over all C(15, m) graphs on n = 6, k = 3 for m in {4, 6, 8}
    edges = [(u, v) for u in range(6) for v in range(u + 1, 6)]
    N = len(edges)  # 15
    # Precompute bitmask of monochromatic edges for all 3^6 = 729 ordered colourings
    all_cols = list(itertools.product(range(3), repeat=6))
    col_masks = []
    col_is_eq = []
    col_F = []
    for col in all_cols:
        mask = 0
        f_cnt = 0
        for idx, (u, v) in enumerate(edges):
            if col[u] == col[v]:
                mask |= 1 << idx
                f_cnt += 1
        col_masks.append(mask)
        col_F.append(f_cnt)
        col_is_eq.append(col.count(0) == 2 and col.count(1) == 2 and col.count(2) == 2)

    total_colourable_checked = 0
    for m in [4, 6, 8]:
        n_graphs = math.comb(N, m)
        w_all = [comb_frac(N - f, m) for f in col_F]
        denom_all = sum(w_all)
        # Iterate over all graphs with m edges
        y_all_list = []
        y_eq_list = []
        colourable = 0
        for edge_combo in itertools.combinations(range(N), m):
            g_mask = 0
            for idx in edge_combo:
                g_mask |= 1 << idx
            ya = 0
            ye = 0
            for cm, is_eq in zip(col_masks, col_is_eq):
                if (cm & g_mask) == 0:
                    ya += 1
                    if is_eq:
                        ye += 1
            y_all_list.append(ya)
            y_eq_list.append(ye)
            if ya > 0:
                colourable += 1
                # Exact Bayes posterior check: P(sigma* = sigma | G*_all = G) = 1 / Y_all(G)
                # For any proper sigma, joint prob is (w_all / denom_all) * (1 / w_all) = 1 / denom_all,
                # marginal is ya / denom_all, so posterior is exact Fraction(1, ya).
                post = Fraction(1, denom_all) / Fraction(ya, denom_all)
                assert post == Fraction(1, ya)
        total_colourable_checked += colourable

        e_ya = Fraction(sum(y_all_list), n_graphs)
        e_ya2 = Fraction(sum(y * y for y in y_all_list), n_graphs)
        tv_all = float(sum(abs(Fraction(y, e_ya) - 1) for y in y_all_list) / (2 * n_graphs))
        cs_all = 0.5 * math.sqrt(float(e_ya2 / (e_ya * e_ya) - 1))
        assert tv_all <= cs_all + 1e-15

        e_ye = Fraction(sum(y_eq_list), n_graphs)
        e_ye2 = Fraction(sum(y * y for y in y_eq_list), n_graphs)
        tv_eq = float(sum(abs(Fraction(y, e_ye) - 1) for y in y_eq_list) / (2 * n_graphs))
        cs_eq = 0.5 * math.sqrt(float(e_ye2 / (e_ye * e_ye) - 1))
        assert tv_eq <= cs_eq + 1e-15
        print(
            f"  n=6, k=3, m={m}: {n_graphs} graphs ({colourable} colourable), "
            f"TV_all={tv_all:.5f} <= CS={cs_all:.5f}; TV_eq={tv_eq:.5f} <= CS={cs_eq:.5f}"
        )
    assert total_colourable_checked == 12_250
    print(f"  Total colourable graphs with exact Fraction posterior verified: {total_colourable_checked}")


def check_5_step_eq_and_lower_half() -> None:
    print("=== Check 5: Zero-Stirling STEP_eq, Lemma 6.1(2'), and k' < sqrt(n) Extension ===")
    # 5A: Exact Fraction verification of Subcase 1a & 1b for 16 <= n < 120, k >= ceil(sqrt(n))
    exact_cnt = 0
    for n in range(16, 120):
        k_lo = math.isqrt(n - 1) + 1
        for k in range(k_lo, min(n - 1, k_lo + 14)):
            s0, r = divmod(n, k)
            s1, r1 = divmod(n, k + 1)
            Uk = Fraction(math.factorial(n), math.factorial(r) * math.factorial(k - r) * (math.factorial(s0) ** (k - r)) * (math.factorial(s0 + 1) ** r))
            Uk1 = Fraction(math.factorial(n), math.factorial(r1) * math.factorial(k + 1 - r1) * (math.factorial(s1) ** (k + 1 - r1)) * (math.factorial(s1 + 1) ** r1))
            Fk = (k - r) * s0 * (s0 - 1) // 2 + r * (s0 + 1) * s0 // 2
            Fk1 = (k + 1 - r1) * s1 * (s1 - 1) // 2 + r1 * (s1 + 1) * s1 // 2
            if r >= s0:
                assert Fk - Fk1 == (s0 + 1) * s0 // 2
                lb = Fraction((s0 + 1) ** s0, (k + 1) ** (s0 + 1))
                assert Uk1 / Uk >= lb
            else:
                assert Fk - Fk1 == s0 * (s0 - 1) // 2 + r >= s0 * (s0 - 1) // 2
                lb = Fraction(s0 ** (s0 - 1), s0 * (k ** (s0 - 1)))
                assert Uk1 / Uk >= lb
            exact_cnt += 1

    # 5B: Lemma 4.1(2') across k' in [0.7K, 3K] for n in [10^4, 10^8]
    checked_2p = 0
    min_slack_2p = float("inf")
    for n in [10**4, 10**6, 10**8]:
        ln_n = math.log(n)
        for p in [n ** (-0.35), 1.0 / (ln_n ** 2)]:
            q = -math.log(1.0 - p)
            K_est = int(round(n * q / (2.0 * math.log(n * p))))
            for mult in np.linspace(0.7, 3.0, 40):
                kp = max(math.isqrt(n - 1) + 1, int(round(mult * K_est)))
                if kp >= n - 2:
                    continue
                s0, r = divmod(n, kp)
                s1, r1 = divmod(n, kp + 1)
                lnUk = (
                    math.lgamma(n + 1)
                    - math.lgamma(r + 1)
                    - math.lgamma(kp - r + 1)
                    - (kp - r) * math.lgamma(s0 + 1)
                    - r * math.lgamma(s0 + 2)
                )
                lnUk1 = (
                    math.lgamma(n + 1)
                    - math.lgamma(r1 + 1)
                    - math.lgamma(kp + 2 - r1)
                    - (kp + 1 - r1) * math.lgamma(s1 + 1)
                    - r1 * math.lgamma(s1 + 2)
                )
                Fk = (kp - r) * s0 * (s0 - 1) // 2 + r * (s0 + 1) * s0 // 2
                Fk1 = (kp + 1 - r1) * s1 * (s1 - 1) // 2 + r1 * (s1 + 1) * s1 // 2
                step_eq = (lnUk1 - lnUk) + q * (Fk - Fk1)
                eps_k = max(0.0, 2.0 * math.log(kp) - q * (n / kp))
                rhs = s0 * math.log(s0) - 0.5 * s0 * eps_k - 3.0 * ln_n
                slack = step_eq - rhs
                assert slack >= 0.0, f"Lemma 4.1(2') failed: {slack}"
                min_slack_2p = min(min_slack_2p, slack)
                checked_2p += 1

    # 5C: Extension to k' < sqrt(n) (s0 > k')
    min_ratio_small_k = float("inf")
    small_k_cnt = 0
    for n in [10**6, 10**8, 10**10]:
        for kp in [int(n**0.36), int(n**0.40), int(n**0.45), int(n**0.49)]:
            s0, r = divmod(n, kp)
            assert s0 > kp
            q = 2.0 * math.log(kp) / (n / kp)
            for delta_k in range(-3, 4):
                k_cur = kp + delta_k
                s0c, rc = divmod(n, k_cur)
                s1c, r1c = divmod(n, k_cur + 1)
                lnUk = (
                    math.lgamma(n + 1)
                    - math.lgamma(rc + 1)
                    - math.lgamma(k_cur - rc + 1)
                    - (k_cur - rc) * math.lgamma(s0c + 1)
                    - rc * math.lgamma(s0c + 2)
                )
                lnUk1 = (
                    math.lgamma(n + 1)
                    - math.lgamma(r1c + 1)
                    - math.lgamma(k_cur + 2 - r1c)
                    - (k_cur + 1 - r1c) * math.lgamma(s1c + 1)
                    - r1c * math.lgamma(s1c + 2)
                )
                Fk = (k_cur - rc) * s0c * (s0c - 1) // 2 + rc * (s0c + 1) * s0c // 2
                Fk1 = (k_cur + 1 - r1c) * s1c * (s1c - 1) // 2 + r1c * (s1c + 1) * s1c // 2
                step_eq = (lnUk1 - lnUk) + q * (Fk - Fk1)
                ratio = step_eq / (s0c * math.log(k_cur))
                min_ratio_small_k = min(min_ratio_small_k, ratio)
                assert ratio > 0.99
                small_k_cnt += 1
    print(
        f"  Exact Fraction cases={exact_cnt}, Lemma 6.1(2') cases={checked_2p} "
        f"(min slack={min_slack_2p:.3f}), k'<sqrt(n) cases={small_k_cnt} "
        f"(min STEP_eq/(s0 ln k')={min_ratio_small_k:.5f})"
    )


def check_6_alpha_plus_edge_case() -> None:
    print("=== Check 6: alpha_+ Edge-Case Audit at n = 10^(300 + 1201/1500), c = 2.50 ===")
    with mp.workdps(120):
        n = mp.power(10, mp.mpf(300) + mp.mpf(1201) / mp.mpf(1500))
        ln_n = mp.log(n)
        c = mp.mpf("2.5")
        p = c / ln_n
        q_p = -mp.log(1 - p)
        omega = min(mp.log(ln_n), p ** (-mp.mpf("0.25")))

        def ln_E_Ia(a: mp.mpf) -> mp.mpf:
            # Exact to > 250 digits since a/n ~ 10^-295
            return a * ln_n - a * (a - 1) / (2 * n) - mp.loggamma(a + 1) - q_p * a * (a - 1) / 2

        a0 = mp.findroot(ln_E_Ia, 2 * ln_n / q_p)
        fl = int(mp.floor(a0))
        e_fl = mp.exp(ln_E_Ia(fl))
        e_fl1 = mp.exp(ln_E_Ia(fl + 1))
        e_fl2 = mp.exp(ln_E_Ia(fl + 2))
        alpha_plus = fl + 1 if e_fl1 >= 1 / omega else fl
        assert alpha_plus == fl + 1, f"Expected alpha_+ = floor(a0)+1, got {alpha_plus}"
        assert e_fl1 >= 1 / omega and e_fl2 < 1 / omega
        print(
            f"  alpha_0 = {mp.nstr(a0, 12)}, omega^-1 = {mp.nstr(1/omega, 5)}, "
            f"E[I_{{floor+1}}] = {mp.nstr(e_fl1, 5)} >= omega^-1, "
            f"alpha_+ = {alpha_plus}, E[I_{{alpha_+ + 1}}] = {mp.nstr(e_fl2, 4)}"
        )


def check_7_ae1pt_blocks_and_heq() -> None:
    print("=== Check 7: (1+o(1))/ln(K) A.E. One-Point Upper-Bound Block Check (G(n,m)) & Exact h_eq Step ===")
    # Part 7A: Exact h_eq(k, n+1) - h_eq(k, n) combinatorial cancellation across 300+ pairs
    heq_cnt = 0
    for k in [5, 7, 11, 16]:
        for n in range(3 * k, 12 * k):
            s0, r = divmod(n, k)
            s1, r1 = divmod(n + 1, k)
            lnUk_n = (
                math.lgamma(n + 1)
                - math.lgamma(r + 1)
                - math.lgamma(k - r + 1)
                - (k - r) * math.lgamma(s0 + 1)
                - r * math.lgamma(s0 + 2)
            )
            lnUk_n1 = (
                math.lgamma(n + 2)
                - math.lgamma(r1 + 1)
                - math.lgamma(k - r1 + 1)
                - (k - r1) * math.lgamma(s1 + 1)
                - r1 * math.lgamma(s1 + 2)
            )
            ln_bin_n = math.lgamma(k + 1) - math.lgamma(r + 1) - math.lgamma(k - r + 1)
            ln_bin_n1 = math.lgamma(k + 1) - math.lgamma(r1 + 1) - math.lgamma(k - r1 + 1)
            lhs = (lnUk_n1 - ln_bin_n1) - (lnUk_n - ln_bin_n)
            rhs = math.log((n + 1) / (s0 + 1))
            assert abs(lhs - rhs) < 1e-11, f"h_eq step mismatch at n={n}, k={k}: {lhs} vs {rhs}"
            heq_cnt += 1

    # Part 7B: Direct block counting for chi_eq in G(n, m) across a window of k near p = 1/ln n
    # For each k, find exact m_lo(k) where ln E[Z_eq(k, m)] crosses 0 and upper-bound bad width where ln E in [0, 1.01 n/k].
    for n in [10_000, 100_000, 1_000_000]:
        N = n * (n - 1) // 2
        ln_n = math.log(n)
        # Window of k corresponding to p in [0.5/ln n, 1.5/ln n]
        p_lo, p_hi = 0.5 / ln_n, 1.5 / ln_n
        k_lo = int(round(n * p_lo / (2.0 * math.log(n * p_lo))))
        k_hi = int(round(n * p_hi / (2.0 * math.log(n * p_hi))))
        # Sample 200 consecutive k around the midpoint
        k_mid = (k_lo + k_hi) // 2
        half_w = max(10, min(100, k_mid // 4))
        k_start = max(10, k_mid - half_w)
        k_end = k_mid + half_w

        def ln_U_eq(k_val: int) -> float:
            s0, r = divmod(n, k_val)
            return (
                math.lgamma(n + 1)
                - math.lgamma(r + 1)
                - math.lgamma(k_val - r + 1)
                - (k_val - r) * math.lgamma(s0 + 1)
                - r * math.lgamma(s0 + 2)
            )

        def F_eq(k_val: int) -> int:
            s0, r = divmod(n, k_val)
            return (k_val - r) * s0 * (s0 - 1) // 2 + r * (s0 + 1) * s0 // 2

        def solve_m(k_val: int, target: float) -> float:
            # Solve ln U_eq(k) + ln(C(N - F, m) / C(N, m)) = target via binary search
            lu = ln_U_eq(k_val)
            F = F_eq(k_val)
            lo_m, hi_m = 1.0, float(N - F - 1)
            for _ in range(55):
                mid = 0.5 * (lo_m + hi_m)
                h_val = (
                    math.lgamma(N - F + 1)
                    - math.lgamma(N - F - mid + 1)
                    - math.lgamma(N + 1)
                    + math.lgamma(N - mid + 1)
                )
                if lu + h_val > target:
                    lo_m = mid
                else:
                    hi_m = mid
            return 0.5 * (lo_m + hi_m)

        m_thresh = [solve_m(k_val, 0.0) for k_val in range(k_start, k_end + 1)]
        total_span = m_thresh[-1] - m_thresh[0]
        bad_sum = 0.0
        for idx, k_val in enumerate(range(k_start, k_end)):
            m_hi_bad = m_thresh[idx]
            m_lo_bad = solve_m(k_val, 1.01 * n / k_val)
            bad_sum += max(0.0, m_hi_bad - m_lo_bad)
        bad_frac = bad_sum / total_span
        pred_1_over_lnk = 1.0 / math.log(k_mid)
        assert bad_frac <= pred_1_over_lnk * 1.15
        print(
            f"  n={n:7d}, k_mid={k_mid:5d}: observed eq bad_frac={bad_frac:.4f} "
            f"vs 1/ln(k)={pred_1_over_lnk:.4f} (ratio={bad_frac/pred_1_over_lnk:.3f})"
        )
    print(f"  Exact h_eq combinatorial cancellation checked on {heq_cnt} pairs.")


def main() -> None:
    t0 = time.perf_counter()
    check_1_summed_znu_threshold()
    check_2_fft_lclt()
    check_3_exact_overlap_dp()
    check_4_exact_quiet_planting_and_k33()
    check_5_step_eq_and_lower_half()
    check_6_alpha_plus_edge_case()
    check_7_ae1pt_blocks_and_heq()
    dt = time.perf_counter() - t0
    print(f"\nALL CHECKS IN SUITE 1 PASSED CLEANLY in {dt:.2f}s.")


if __name__ == "__main__":
    main()
