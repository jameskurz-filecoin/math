#!/usr/bin/env python3
"""
Deterministic Verification Suite 3:
Unified N_{0.25} Overlap Landscape (0.03/0.15/0.15 H_off split, 0.441 q_p),
Sharp p* = 2/ln(n) Breakdown Bracket (c = 1.99 vs c = 2.01), and Honest
dps = 800 Full-Spectrum Order-of-Magnitude & Finite-n Onset Audit
with rho_DP = max(r_0 - 1, ceil(sqrt(ln n))).

Author: James Kurz (Independent Researcher).
Runs cleanly under `python3 -W error`.
"""

from __future__ import annotations

import math
import time

import mpmath as mp
import numpy as np


def h_bin(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log(x) - (1.0 - x) * math.log(1.0 - x)


def check_1_unified_n025_constants() -> None:
    print("=== Check 1: Unified N_{0.25} Region II & III Constants (0.03/0.15/0.15 split, 0.441 q_p) ===")
    # 1A: H_off threshold: 3 (ln k)^2 k^{-share} <= 1 (share = 0.03 vs 0.01)
    lnk_003_one = next(x for x in range(50, 3000) if 3.0 * (x**2) * math.exp(-0.03 * x) <= 1.0)
    lnk_001_one = next(x for x in range(50, 3000) if 3.0 * (x**2) * math.exp(-0.01 * x) <= 1.0)
    assert lnk_003_one < 500 and lnk_001_one > 1500
    print(f"  H_off threshold 3(ln k)^2 k^-share <= 1: share=0.03 -> ln k >= {lnk_003_one} (vs {lnk_001_one} for 0.01)")

    # 1B: Subregion II-A coupled exponent F(gamma, zeta, eta) <= -0.01(gamma+zeta) with 0.15 weights
    max_F_ratio = -float("inf")
    grid = np.linspace(0.0, 1.0, 101)
    for g in grid:
        for z in grid:
            if g + z < 1.0 / 6.0 or g + z > 1.0:
                continue
            for eta in [0.0, g + z, 1.0]:
                F = g * (g + z) - 0.86 * g - 0.86 * max(0.0, g + z - eta) - 0.15 * (z + eta)
                max_F_ratio = max(max_F_ratio, F / (g + z))
    assert abs(max_F_ratio - (-0.01)) < 1e-12
    print(f"  II-A max F/(gamma+zeta) with 0.15 weights = {max_F_ratio:.6f}")

    # 1C: Subregion II-B I_2 exponent with 0.15 weights and I_3* = (0.96, 0.02, 0.02)
    max_I2 = -float("inf")
    for g_tot in np.linspace(0.1001, 1.0, 400):
        for z in np.linspace(0.0, g_tot, 100):
            gL = g_tot - z
            for eta in np.linspace(0.0, 0.1, 41):
                if g_tot > 0.96 and z < 0.02 and eta < 0.02:
                    continue
                val = -gL * (1.0 - g_tot) - 0.15 * (z + eta)
                max_I2 = max(max_I2, val)
    assert abs(max_I2 - (-0.0030)) < 1e-4
    print(f"  II-B I_2 max k-exponent per s = {max_I2:.6f}")

    # 1D: Subregion II-B I_3* constants
    hb04 = h_bin(0.04)
    # B(gL, alpha) = gL ln(alpha/gL) + gL + hb04 - 0.02 ln(alpha) on [0.94, 1] x (0, 0.25]
    max_B = -float("inf")
    for gL in np.linspace(0.94, 1.0, 121):
        for alpha in np.linspace(0.01, 0.25, 121):
            B_val = gL * math.log(alpha / gL) + gL + hb04 - 0.02 * math.log(alpha)
            max_B = max(max_B, B_val)
    # II-B(i) at L_alpha >= 2.4: -(gL - 0.02)*2.4 + 2*gL - gL ln(gL) + hb04
    max_IIBi = max(-(gL - 0.02) * 2.4 + 2.0 * gL - gL * math.log(gL) + hb04 for gL in np.linspace(0.94, 1.0, 200))
    base_IIBii = -0.054 * math.exp(-2.4)
    assert abs(hb04 - 0.167944) < 1e-5
    assert abs(max_B - (-0.109284)) < 1e-5
    assert abs(max_IIBi - (-0.101893)) < 1e-5
    assert abs(base_IIBii - (-0.004899)) < 1e-5
    print(f"  II-B I_3*: H_bin(0.04)={hb04:.6f}, max B={max_B:.6f}, II-B(i)={max_IIBi:.6f}, II-B(ii) base={base_IIBii:.6f}")

    # 1E: Region III N_{0.25} constants
    secant = 1.0 - math.log(0.25)
    giant_c = (0.25 * math.log(0.25)) / 0.75
    g2_max = max(giant_c * (0.85 + 0.15 * th) + math.sqrt(th) / 3.0 for th in np.linspace(0.0, 1.0, 1001))
    r_over_k_max = 0.75 / 0.85  # < 0.8824 -> 0.5 * r/k < 0.4412
    assert abs(secant - 2.386294) < 1e-5 and secant < 3.0
    assert abs(giant_c - (-0.462098)) < 1e-5
    assert abs(g2_max - (-0.128765)) < 1e-5
    assert 0.5 * r_over_k_max > 0.441 and 0.5 * r_over_k_max < 0.4412
    print(
        f"  Region III N_0.25: secant={secant:.6f} < 3, giant_c={giant_c:.6f}, "
        f"G2_max={g2_max:.6f}, h>n/2 sqrt coeff={0.5*r_over_k_max:.6f} (0.441+)"
    )


def solve_threshold_mp(n: mp.mpf, p: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    """Solve true first-moment threshold ln E[Z_all] = 0 via Laplace formula at high precision."""
    q_p = -mp.log(1 - p)
    ln_n = mp.log(n)
    # Initial guess
    s_val = 2 * mp.log(n * q_p / (2 * ln_n)) / q_p
    for _ in range(25):
        k_val = n / s_val
        # Lemma A(2) exact expansion: q_p s = 2 ln k + q_p - (2 ln k - 2 + ln(q_p s + 1))/s
        s_new = (2 * mp.log(k_val) + q_p - (2 * mp.log(k_val) - 2 + mp.log(q_p * s_val + 1)) / s_val) / q_p
        if abs(s_new - s_val) < mp.mpf("1e-50"):
            s_val = s_new
            break
        s_val = s_new
    k_val = n / s_val
    return k_val, s_val, q_p


def check_2_breakdown_bracket() -> None:
    print("=== Check 2: Sharp Breakdown Bracket at c = 1.99 vs c = 2.01 (n = 10^10000) ===")
    with mp.workdps(120):
        n = mp.mpf(10) ** 10000
        ln_n = mp.log(n)
        for c in [1.99, 2.01]:
            p = mp.mpf(str(c)) / ln_n
            k, s, q_p = solve_threshold_mp(n, p)
            ln_k = mp.log(k)
            q_lnk = q_p * ln_k
            t_max = mp.sqrt(2 * ln_k / q_p)
            one_g = -1 + q_p * t_max / 2
            # Independence threshold alpha_0
            def ln_E_I(a: mp.mpf) -> mp.mpf:
                return a * ln_n - a * (a - 1) / (2 * n) - mp.loggamma(a + 1) - q_p * a * (a - 1) / 2

            a0 = mp.findroot(ln_E_I, 2 * (ln_n - mp.log(2 * ln_n / q_p) + 1) / q_p)
            ap = int(mp.floor(a0))
            # N_{alpha_+} ~ k * (2 pi / q_p)^{-1/2} exp(-q_p (ap - s)^2 / 2)
            ln_Nap = ln_k - mp.mpf("0.5") * mp.log(2 * mp.pi / q_p) - q_p * (ap - s) ** 2 / 2
            ln_shift = ln_Nap - mp.log(s * ln_k)
            print(
                f"  c={c:4.2f}: q_p*ln k = {mp.nstr(q_lnk, 7)}, 1G(t_max)/s = {mp.nstr(one_g, 6)}, "
                f"ln(N_a+)/ln n = {mp.nstr(ln_Nap/ln_n, 6)}, ln(shift_K)/ln n = {mp.nstr(ln_shift/ln_n, 6)}"
            )
            if c < 2.0:
                assert one_g < 0 and ln_Nap < 0
            else:
                assert one_g > 0 and ln_Nap > 0 and ln_shift > 0

        # Also check Var(I_{a+})/E[I_{a+}] - 1 at n = 10^300, c = 2.50
        n3 = mp.mpf(10) ** 300
        ln_n3 = mp.log(n3)
        p3 = mp.mpf("2.5") / ln_n3
        q3 = -mp.log(1 - p3)
        a0_3 = mp.findroot(
            lambda a: a * ln_n3 - a * (a - 1) / (2 * n3) - mp.loggamma(a + 1) - q3 * a * (a - 1) / 2,
            2 * (ln_n3 - mp.log(2 * ln_n3 / q3) + 1) / q3,
        )
        ap3 = int(mp.floor(a0_3))
        e_iap = mp.exp(ap3 * ln_n3 - ap3 * (ap3 - 1) / (2 * n3) - mp.loggamma(ap3 + 1) - q3 * ap3 * (ap3 - 1) / 2)
        t2 = (ap3**4) * p3 * e_iap / (n3**2)
        t_top = ap3 * (n3 - ap3) * mp.exp(-q3 * (ap3 - 1))
        assert t2 + t_top < mp.mpf("1e-250")
        print(f"  n=10^300, c=2.50: Var(I_a+)/E[I_a+] - 1 <= {mp.nstr(t2 + t_top, 4)}")


def check_3_honest_full_spectrum_table() -> None:
    print("=== Check 3: Honest dps = 800 Full-Spectrum Audit at n = 10^600 (rho_DP = max(r0-1, ceil(sqrt(ln n)))) ===")
    print("  NOTE: E1_scale and E2_scale are asymptotic ORDER-OF-MAGNITUDE scales (implicit constants omitted);")
    print("        R2 II-B(ii)/n, R3 G2/rs, and Case A margin are exact evaluated inequality expressions.")
    with mp.workdps(800):
        n = mp.mpf(10) ** 600
        ln_n = mp.log(n)
        sqrt_ln_n = int(mp.ceil(mp.sqrt(ln_n)))  # 38 at n = 10^600
        p_rows = [
            ("n^-0.65", n ** mp.mpf("-0.65")),
            ("n^-0.50", n ** mp.mpf("-0.50")),
            ("n^-1/2 ln n", n ** mp.mpf("-0.50") * ln_n),
            ("n^-0.35", n ** mp.mpf("-0.35")),
            ("n^-0.20", n ** mp.mpf("-0.20")),
            ("n^-0.15", n ** mp.mpf("-0.15")),
            ("n^-0.10", n ** mp.mpf("-0.10")),
            ("(ln n)^-3", ln_n ** (-3)),
            ("(ln n)^-2", ln_n ** (-2)),
            ("0.50/ln n", mp.mpf("0.50") / ln_n),
            ("1.50/ln n", mp.mpf("1.50") / ln_n),
            ("1.99/ln n", mp.mpf("1.99") / ln_n),
        ]
        print(
            f"  {'p':12s} | {'r0':>9s} | {'rho_D':>9s} | {'|q*s-2lnk|':>10s} | "
            f"{'E1_scale':>10s} | {'E2_scale':>10s} | {'IIBii/n':>8s} | {'R3_G2/rs':>8s} | {'Engine':>10s}"
        )
        print("  " + "-" * 107)
        for label, p in p_rows:
            k, s, q_p = solve_threshold_mp(n, p)
            ln_k = mp.log(k)
            t_cap = mp.sqrt(mp.mpf("2.0025") * ln_k / q_p)
            s_max = s + t_cap
            mu_max = (s_max * s_max) / n
            # Compute exact r0
            if mu_max > 10:
                # Asymptotic exact formula via Lambert W: k^2 (e^4 mu)^r / r! <= n^{-1/4}
                r0 = int(mp.ceil(mp.exp(5) * mu_max))
                while 2 * ln_k + r0 * (4 + mp.log(mu_max)) - mp.loggamma(r0 + 1) > -mp.mpf("0.25") * ln_n:
                    r0 = int(r0 * 1.05) + 1
            else:
                r0 = 3
                while 2 * ln_k + r0 * (4 + mp.log(mu_max)) - mp.loggamma(r0 + 1) > -mp.mpf("0.25") * ln_n:
                    r0 += 1
            rho_d = max(r0 - 1, sqrt_ln_n)
            diff_qs = abs(q_p * s - 2 * ln_k)

            # Order-of-magnitude scales (clearly labeled!)
            e1_active = p <= ln_n ** (-3) * mp.mpf("1.0001")
            e2_active = p >= n ** mp.mpf("-0.15") * mp.mpf("0.9999")
            e1_str = "---"
            e2_str = "---"
            if e1_active:
                e1_scale = p * rho_d * ln_n + p * (ln_n**2) + (p * rho_d * rho_d) / s + (ln_k**4) / k
                e1_str = mp.nstr(e1_scale, 3)
                assert e1_scale < 1
            if e2_active:
                e2_scale = p * (s_max**4) / n + p * s_max / (ln_n**2)
                e2_str = mp.nstr(e2_scale, 3)
                assert e2_scale < 1

            # Exact evaluated II-B(ii)/n and R3 G2/rs
            iibii = -mp.mpf("0.054") * mp.exp(-mp.mpf("2.4")) + q_p / mp.mpf("0.432")
            g2_rs = (mp.mpf("0.25") * mp.log(mp.mpf("0.25")) / mp.mpf("0.75")) + mp.sqrt(q_p * ln_k / 18)
            assert iibii < 0 and g2_rs < 0

            eng = "BOTH (OVL)" if (e1_active and e2_active) else ("E1" if e1_active else "E2")
            r0_s = f"{r0:.1e}" if r0 > 99999 else str(r0)
            rh_s = f"{rho_d:.1e}" if rho_d > 99999 else str(rho_d)
            print(
                f"  {label:12s} | {r0_s:>9s} | {rh_s:>9s} | {mp.nstr(diff_qs, 3):>10s} | "
                f"{e1_str:>10s} | {e2_str:>10s} | {float(iibii):8.5f} | {float(g2_rs):8.4f} | {eng:>10s}"
            )

        # Explicit finite-n onset check for Case A with rho_DP = ceil(sqrt(ln n)):
        # At top edge p = (ln n)^{-3}, ln k = ln n - 3 ln ln n - ln(2 ln k);
        # Case A margin 0.0095 * rho_DP * ln k - 0.5 * ln(2 pi n) - 2 turns positive by ln n = 3000.
        ln_n_onset = mp.mpf(3000)
        rho_onset = int(mp.ceil(mp.sqrt(ln_n_onset)))
        p_onset = ln_n_onset ** (-3)
        k_onset, _, _ = solve_threshold_mp(mp.exp(ln_n_onset), p_onset)
        case_a_margin = mp.mpf("0.0095") * rho_onset * mp.log(k_onset) - mp.mpf("0.5") * (
            ln_n_onset + mp.log(2 * mp.pi)
        ) - 2
        assert case_a_margin > 0
        print(
            f"  Finite-n Case A onset check (rho_DP = ceil(sqrt(ln n))): at p=(ln n)^-3, ln n = 3000 (rho_DP={rho_onset}), "
            f"margin = +{float(case_a_margin):.2f} > 0 (full E1 range positive around ln n ~ 10^4)."
        )


def main() -> None:
    t0 = time.perf_counter()
    check_1_unified_n025_constants()
    check_2_breakdown_bracket()
    check_3_honest_full_spectrum_table()
    dt = time.perf_counter() - t0
    print(f"\nALL CHECKS IN SUITE 3 PASSED CLEANLY in {dt:.2f}s.")


if __name__ == "__main__":
    main()
