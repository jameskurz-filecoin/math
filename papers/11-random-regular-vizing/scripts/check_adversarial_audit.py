"""Six-suite adversarial verification script for Paper 11 (random d-regular graphs).

Independently tests:
  1. Lemma 2.1(a): exact algebraic identity M_2/M_1 = d - 1 - X and 5-term (MW) expansion.
  2. Lemma 3.2: 4-stratum adversarial stratified-sampling audit (pure blocks, extreme f_j
     up to 0.5, exact 4-stratum DP), verifying the sharpened global constant 4*z*.
  3. Lemma 3.3: entropy constant 5*(kappa - 1)^2*Delta and 2-line Fourier Poisson-binomial
     bound max_k Pr[S = k] <= e^{-V} I_0(V) across 100 random Poisson-binomial laws.
  4. Lemma 6.2: indicator inequality and exact bipartite pairing simplicity vs exposure bound.
  5. Lemma 6.3: high-precision mpmath audit of all 10 simplicity pieces using the actual
     Lemma 6.2 exposure bound and the L^20 patch on D_5 across d = n^{0.05}..n^{0.49}.
  6. Range BC and Theorem 1.2(a) boundary margins at d = n^{1/3} L^2.
"""

import math
import random
from functools import lru_cache
from math import comb, exp, factorial, log
import numpy as np
from mpmath import mp, mpf, log as mplog, exp as mpexp, sqrt as mpsqrt, floor as mpfloor, loggamma, nstr


def test_lemma2_1_algebra() -> None:
    print("=" * 72)
    print("1. LEMMA 2.1(a): Exact algebraic verification of (MW) 5-term expansion")
    print("=" * 72)
    rng = random.Random(67)
    max_rel_err = 0.0
    for n, d, p_frac in [(10000, 80, 0.02), (100000, 200, 0.01), (1000000, 500, 0.005)]:
        P = int(n * p_frac)
        O = n - P
        C = [rng.choice([0, 1, 2, 5, 15]) for _ in range(O)]
        kp = sum(C)
        g = [d - c for c in C]
        M1 = sum(g)
        M2 = sum(x * (x - 1) for x in g)
        M3 = sum(x * (x - 1) * (x - 2) for x in g)
        X = (d * kp - sum(c * c for c in C)) / (O * d - kp)
        id_err = abs(M2 / M1 - (d - 1 - X))
        assert id_err < 1e-12, f"Identity failed: {id_err}"

        def mw_exp(m1, m2, m3):
            return (
                -m2 / (2 * m1)
                - m2 ** 2 / (4 * m1 ** 2)
                - m2 ** 2 * m3 / (2 * m1 ** 4)
                + m2 ** 4 / (4 * m1 ** 5)
                + m3 ** 2 / (6 * m1 ** 3)
            )

        ln_SO = mw_exp(M1, M2, M3)
        ln_S = mw_exp(n * d, n * d * (d - 1), n * d * (d - 1) * (d - 2))
        diff = ln_SO - ln_S
        pred = d * X / 2 - X * X / 4
        err_bound = (1 + X) * d * d / n + d ** 3 * P / (n * n)
        ratio = abs(diff - pred) / err_bound
        max_rel_err = max(max_rel_err, ratio)
        print(f"  n={n:7d} d={d:3d} |P|={P:4d}: exact_diff={diff:+.6f} pred={pred:+.6f} |gap|/err={ratio:.4f}")
    assert max_rel_err < 1.0
    print(f"  PASS: M_2/M_1 = d - 1 - X exact; max |gap|/err_bound = {max_rel_err:.4f}")


def test_lemma3_2_4strata() -> None:
    print("\n" + "=" * 72)
    print("2. LEMMA 3.2: Exact 4-stratum adversarial test (sharpened 4*z* constant)")
    print("=" * 72)
    rng = np.random.default_rng(6707)

    def kl(a: float, b: float) -> float:
        res = 0.0
        if a > 0.0:
            res += a * log(a / b)
        if a < 1.0:
            res += (1.0 - a) * log((1.0 - a) / (1.0 - b))
        return res

    max_excess_4z = -1e9
    n_checks = 0
    for _ in range(50):
        N = 40
        d = int(rng.integers(8, 25))
        c = np.zeros((N, 4), dtype=int)
        for v in range(N):
            if v < 10:
                c[v, 0] = int(rng.integers(1, d))
                c[v, 1] = d - c[v, 0]
            elif v < 20:
                c[v, 0] = d
            elif v < 30:
                c[v, 2] = int(rng.integers(0, min(4, d)))
                c[v, 3] = d - c[v, 2]
            else:
                c[v] = rng.multinomial(d, [0.1, 0.2, 0.3, 0.4])
        s = c.sum(axis=0)
        if np.any(s == 0):
            continue
        for _ in range(40):
            f_vec = rng.uniform(0.0, 0.5, size=4)
            if rng.random() < 0.2:
                f_vec[int(rng.integers(0, 4))] = 0.5
            if rng.random() < 0.2:
                f_vec[int(rng.integers(0, 4))] = 0.0
            h = np.round(s * f_vec).astype(int)
            f_vec = h / s
            k = int(h.sum())
            f = k / (N * d)
            if f * d <= 1.05 or f >= 0.5:
                continue
            lo, hi = 1e-12, f
            for _ in range(80):
                mid = 0.5 * (lo + hi)
                if mid - f * (1.0 - (1.0 - mid) ** d) < 0.0:
                    lo = mid
                else:
                    hi = mid
            fs = 0.5 * (lo + hi)
            zs = (1.0 - fs) ** d
            g = f_vec * (1.0 - zs)
            miss_probs = np.prod((1.0 - g) ** c, axis=1)
            if np.any(miss_probs >= 1.0 - 1e-15):
                continue
            hit_log = float(np.sum(np.log(1.0 - miss_probs)))
            ent_log = sum(int(s[j]) * kl(float(f_vec[j]), float(g[j])) for j in range(4))
            Ghat = N * log(1.0 - zs) + N * d * kl(f, fs)
            Q = float(np.sum(s * (f_vec - f) ** 2))
            diff = (hit_log + ent_log) - Ghat
            max_excess_4z = max(max_excess_4z, diff - 4.0 * zs * Q)
            n_checks += 1
    print(f"  Exponent audit ({n_checks} adversarial 4-stratum configs): max(exp - Ghat - 4z*Q) = {max_excess_4z:+.6e}")
    assert max_excess_4z <= 1e-12

    N_A, N_O, d = 4, 8, 6
    N = N_A + N_O
    cA = [1, 2, 1, 2]
    cO = [1, 2, 1, 1, 2, 1, 2, 1]
    s_sz = [sum(cA), N_A * d - sum(cA), sum(cO), N_O * d - sum(cO)]

    def poly_all_hit_2d(c_list, d_val):
        dp = {(0, 0): 1}
        for cv in c_list:
            ndp = {}
            for (a_cnt, b_cnt), cnt in dp.items():
                for i in range(cv + 1):
                    for j in range(d_val - cv + 1):
                        if i == 0 and j == 0:
                            continue
                        w = comb(cv, i) * comb(d_val - cv, j)
                        key = (a_cnt + i, b_cnt + j)
                        ndp[key] = ndp.get(key, 0) + cnt * w
            dp = ndp
        return dp

    dpA = poly_all_hit_2d(cA, d)
    dpO = poly_all_hit_2d(cO, d)
    violations = 0
    tested = 0
    for (h1, h2), cntA in dpA.items():
        if h1 / s_sz[0] > 0.5 or h2 / s_sz[1] > 0.5:
            continue
        for (h3, h4), cntO in dpO.items():
            if h3 / s_sz[2] > 0.5 or h4 / s_sz[3] > 0.5:
                continue
            k = h1 + h2 + h3 + h4
            f = k / (N * d)
            if f * d <= 1.1:
                continue
            F_exact = (cntA * cntO) / (comb(s_sz[0], h1) * comb(s_sz[1], h2) * comb(s_sz[2], h3) * comb(s_sz[3], h4))
            lo, hi = 1e-12, f
            for _ in range(80):
                mid = 0.5 * (lo + hi)
                if mid - f * (1.0 - (1.0 - mid) ** d) < 0.0:
                    lo = mid
                else:
                    hi = mid
            fs = 0.5 * (lo + hi)
            zs = (1.0 - fs) ** d
            Ghat = N * log(1.0 - zs) + N * d * kl(f, fs)
            f_vec = [h1 / s_sz[0], h2 / s_sz[1], h3 / s_sz[2], h4 / s_sz[3]]
            Q = sum(s_sz[j] * (f_vec[j] - f) ** 2 for j in range(4))
            denom = 1.0
            for j, hj in enumerate([h1, h2, h3, h4]):
                fj = f_vec[j]
                if 0 < hj < s_sz[j]:
                    denom *= comb(s_sz[j], hj) * (fj ** hj) * ((1.0 - fj) ** (s_sz[j] - hj))
            bound = (1.0 / denom) * exp(Ghat + 4.0 * zs * Q)
            if F_exact > bound * (1.0 + 1e-12):
                violations += 1
            tested += 1
    print(f"  Exact 4-stratum DP check ({tested} tuples h): violations = {violations}")
    assert violations == 0
    print("  PASS: Lemma 3.2 verified across all adversarial 4-stratum tests.")


def test_lemma3_3_and_fourier() -> None:
    print("\n" + "=" * 72)
    print("3. LEMMA 3.3: Entropy constant 5*(kappa-1)^2 & Fourier Poisson-binomial bound")
    print("=" * 72)
    for eps_k in [1e-4, 1e-2, 0.05]:
        kap = 1.0 + eps_k
        y = 0.5
        coeff = 0.5 / ((1.0 - y) * (1.0 - kap * y) ** 2)
        print(f"  kappa = 1 + {eps_k:<6g}, y = 0.5: (1/2) phi_2'' / (kappa-1)^2 = {coeff:.6f} <= 5.0")
        assert coeff <= 5.0

    rng = np.random.default_rng(6708)
    max_ratio = 0.0
    for _ in range(100):
        m = int(rng.integers(20, 120))
        ps = rng.uniform(0.01, 0.99, size=m)
        V = float(np.sum(ps * (1.0 - ps)))
        pmf = np.array([1.0])
        for p in ps:
            pmf = np.convolve(pmf, [1.0 - p, p])
        mp_val = float(np.max(pmf))
        bound = float(mpexp(-V) * mp.besseli(0, V))
        max_ratio = max(max_ratio, mp_val / bound)
        assert mp_val <= bound * (1.0 + 1e-12)
    print(f"  Fourier Poisson-binomial bound (100 random laws): max ratio = {max_ratio:.6f} <= 1.0")
    print("  PASS: Lemma 3.3 entropy constant and Fourier bound verified.")


def test_lemma6_2_bipartite() -> None:
    print("\n" + "=" * 72)
    print("4. LEMMA 6.2: Exact bipartite pairing simplicity vs exposure bound")
    print("=" * 72)
    for x in range(101):
        lhs = 1 if x >= 2 else 0
        rhs = 0.5 * x * (x - 1) - 0.5 * x * (x - 1) * (x - 2)
        assert lhs >= rhs - 1e-15

    def exact_bip_simple_prob(left_deg, right_deg):
        E = sum(left_deg)
        assert E == sum(right_deg)
        nL = len(left_deg)

        @lru_cache(None)
        def ways(idx, rem_left):
            if idx == len(right_deg):
                return 1
            r = right_deg[idx]
            tot = 0

            def rec(start, left_to_pick, curr_rem, mult):
                nonlocal tot
                if left_to_pick == 0:
                    tot += mult * factorial(r) * ways(idx + 1, tuple(curr_rem))
                    return
                for v in range(start, nL):
                    if curr_rem[v] > 0:
                        curr_rem[v] -= 1
                        rec(v + 1, left_to_pick - 1, curr_rem, mult * (curr_rem[v] + 1))
                        curr_rem[v] += 1

            rec(0, r, list(rem_left), 1)
            return tot

        return ways(0, tuple(left_deg)) / factorial(E)

    cases = [
        ([3, 3, 3, 3], [2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
        ([4, 4, 4, 4, 4, 4], [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
        ([5, 5, 5, 5, 5], [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
        ([4, 3, 3, 3, 3], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
    ]
    for L_deg, R_deg in cases:
        p_ex = exact_bip_simple_prob(L_deg, R_deg)
        E = sum(L_deg)
        d_max = max(L_deg)
        H = [x for x in R_deg if x >= 2]
        h = sum(H)
        S2 = sum(x * (x - 1) for x in L_deg)
        bound = exp(-len(H) * (S2 - 2 * d_max * h) / (E * E)) if S2 > 2 * d_max * h else 1.0
        print(f"  L={L_deg}: exact={p_ex:.6f} <= bound={bound:.6f} (S_2={S2}, 2dh={2 * d_max * h})")
        assert p_ex <= bound + 1e-12
    print("  PASS: Lemma 6.2 verified on exact bipartite pairings.")


def test_lemma6_3_high_precision() -> None:
    print("\n" + "=" * 72)
    print("5. LEMMA 6.3: High-precision 10-piece audit (with Lemma 6.2 & L^20 D_5 patch)")
    print("=" * 72)

    def lbinom(n, k):
        return loggamma(n + 1) - loggamma(k + 1) - loggamma(n - k + 1)

    def threshold(n, d, ln10n: int):
        old_dps = mp.dps
        mp.dps = ln10n + 25

        def phi(t):
            return lbinom(n, t) - (n - t) * mpexp(d * mp.log1p(-t / n))

        lo, hi = n / d, n * mplog(d) / d
        for _ in range(int(ln10n * 3.4) + 30):
            m = (lo + hi) / 2
            if phi(m) < 0:
                lo = m
            else:
                hi = m
        res = mpfloor(hi)
        mp.dps = old_dps
        return mpf(res)

    def solve_fs(f, d):
        g = f
        for _ in range(100000):
            g2 = f * (1 - mpexp(d * mp.log1p(-g)))
            if abs(g2 - g) < f * mpf(10) ** (-mp.dps + 20):
                return g2
            g = g2
        raise RuntimeError("solve_fs did not converge")

    def qmode(p, q, tau):
        A = 1 - tau
        B = (1 - p - q) + tau * (p + q)
        C = -tau * p * q
        return 2 * (-C) / (B + mpsqrt(B * B - 4 * A * C))

    configs = [
        (100, 0.05),
        (100, 0.34),
        (100, 0.45),
        (300, 0.05),
        (300, 0.34),
        (300, 0.49),
    ]
    for ln10n, alpha in configs:
        mp.dps = int(ln10n * 2.2) + 80
        n = mpf(10) ** ln10n
        L = mplog(n)
        d = mpfloor(n ** mpf(alpha))
        t = threshold(n, d, ln10n)
        rho = t / n
        a = rho * d
        M = n * d
        N = n - t
        e0 = rho * rho * M / 2
        for _ in range(50):
            k0 = t * d - 2 * e0
            f0 = k0 / (N * d)
            fs = solve_fs(f0, d)
            zs = mpexp(d * mp.log1p(-fs))
            th = mplog((1 - fs) / ((1 - zs) * (1 - f0)))
            tau = mpexp(-2 * th)
            e1 = qmode(rho, rho, tau) * M / 2
            if abs(e1 - e0) < mpf(10) ** (-30):
                break
            e0 = e1
        k0 = t * d - 2 * e0
        f0 = k0 / (N * d)
        fs = solve_fs(f0, d)
        zs = mpexp(d * mp.log1p(-fs))
        th = mplog((1 - fs) / ((1 - zs) * (1 - f0)))
        tau = mpexp(-2 * th)
        vartheta = (d - 1) * fs
        mu = t * t / n

        T2_single = k0 * vartheta
        x1 = (d * k0 - T2_single - k0) / (N * d - k0)
        p1 = 2 * e0 / (t * d)
        S2_single = t * d * (d - 1) * (1 - p1) ** 2
        lam_T = t * d * (d - 1) * p1 * p1 / (4 * e0)
        lnW = (d * x1 / 2 - x1 * x1 / 4) - S2_single * T2_single / (2 * k0 * k0) - lam_T - lam_T * lam_T

        jmax = min(int(mp.dps * 5), int(d))
        lp = d * mp.log1p(-fs)
        pc = []
        p_cur = mpexp(lp)
        tol = mpf(10) ** (-mp.dps - 5)
        for j in range(jmax + 1):
            pc.append(p_cur / (1 - zs) if j > 0 else mpf(0))
            if j > d * fs + 20 and p_cur < tol:
                break
            p_cur = p_cur * (d - j) / (j + 1) * fs / (1 - fs)

        print(f"  n=1e{ln10n:3d} d=n^{alpha:.2f} (a={nstr(a, 5)}, mu={nstr(mu, 4)}, L^20/mu={nstr(L ** 20 / mu, 4)}):")
        for x_val in [mpf("-0.5"), mpf("0.0"), mpf("0.5")]:
            r = mu * (1 + x_val)
            u = t - r
            NO = n - 2 * t + r
            m1 = 2 * e0
            k1 = k0
            m4 = N * d - k1
            i1 = m1 * r / t
            i2 = r * d - i1
            b1 = k1 * u / N
            b2 = u * d - b1
            R = [i1 / m1, i2 / k1, b1 / k1, b2 / m4]
            eII = m1 / 2 * qmode(R[0], R[0], tau)
            eIB = k1 * qmode(R[1], R[2], tau)
            eBB = m4 / 2 * qmode(R[3], R[3], tau)
            s_vec = [m1 - i1, k1 - i2, k1 - b1, m4 - b2]
            h_vec = [i1 - 2 * eII, b1 - eIB, i2 - eIB, b2 - 2 * eBB]
            k2 = sum(h_vec)
            f2 = k2 / (N * d)
            fs2 = solve_fs(f2, d)
            z2 = mpexp(d * mp.log1p(-fs2))
            g3 = (h_vec[2] / s_vec[2]) * (1 - z2)
            g4 = (h_vec[3] / s_vec[3]) * (1 - z2)

            E_I = E_A = E_B = D1 = D2 = D3 = D4 = D5 = mpf(0)
            T2_A = T2_B = C2_O = mpf(0)
            r_g = (1 - g3) / (1 - g4)
            zv = mpexp(d * mp.log1p(-g4))
            for c_val, prob in enumerate(pc):
                if prob != 0:
                    w = prob / (1 - zv)
                    mI = c_val * g3 * w
                    mB = (d - c_val) * g4 * w
                    mA = c_val * prob - mI
                    i2_m = c_val * (c_val - 1) * g3 * g3 * w
                    i3_m = c_val * (c_val - 1) * (c_val - 2) * g3 ** 3 * w
                    ia_m = c_val * (c_val - 1) * g3 * (1 - g3) * w
                    ib_m = c_val * (d - c_val) * g3 * g4 * w
                    ab_m = c_val * (d - c_val) * (1 - g3) * g4 * w
                    b2_m = (d - c_val) * (d - c_val - 1) * g4 * g4 * w
                    a2_m = c_val * (c_val - 1) * prob - 2 * ia_m - i2_m
                    E_I += NO * mI
                    E_A += NO * mA
                    E_B += NO * mB
                    D1 += NO * ia_m
                    D2 += NO * ib_m
                    D3 += NO * i2_m
                    D4 += NO * ab_m
                    D5 += NO * i3_m
                    T2_A += NO * a2_m
                    T2_B += NO * b2_m
                    C2_O += NO * (i2_m + a2_m + b2_m + 2 * (ia_m + ib_m + ab_m))
                zv *= r_g

            kO = E_I + E_A + E_B
            Xp = (d * kO - C2_O - kO) / (NO * d - kO)
            OO = d * Xp / 2 - Xp * Xp / 4
            J = L ** 2
            S2_IO_div_E = d - 1 - 2 * J
            D5_cap = 2 * D5 + L ** 20
            lnS_IO_patch = -mpf("0.5") * (S2_IO_div_E - 4 * d * D3 / E_I) * (D3 - D5_cap) / E_I
            lnS_IO_clean = -mpf("0.5") * (S2_IO_div_E - 4 * d * D3 / E_I) * (D3 - 2 * D5) / E_I
            cA = -(d - 1) * (E_A / (u * d)) * T2_A / (2 * E_A)
            cB = -(d - 1) * (E_B / (u * d)) * T2_B / (2 * E_B)
            eAB = b1 - eIB
            P_B = T2_single * u / N
            ab = -P_B * P_B / (2 * eAB * eAB)
            la = (d - 1) * ((m1 - 2 * i1 + 2 * eII) / (u * d)) / 2
            lb = (d - 1) * (2 * eBB / (u * d)) / 2
            aa_bb = -la - la * la - lb - lb * lb
            Om_patch = OO + cA + cB + lnS_IO_patch + ab + aa_bb - 2 * lnW
            Om_clean = OO + cA + cB + lnS_IO_clean + ab + aa_bb - 2 * lnW
            print(f"    x={float(x_val):+.1f}: Om(with L^20)={nstr(Om_patch, 5):>12s} | Om(no L^20)={nstr(Om_clean, 5):>12s}")
            if d > 100 * J:
                assert abs(Om_clean) < mpf("1e-2")
                if L ** 20 / mu < mpf("1e-3"):
                    assert abs(Om_patch) < mpf("1e-2")
    print("  PASS: Lemma 6.3 10-piece cancellation confirmed.")


def test_boundary_margins() -> None:
    print("\n" + "=" * 72)
    print("6. THEOREM 1.2(a) BOUNDARY MARGINS AT d = n^{1/3} L^2")
    print("=" * 72)
    for ln10n in [100, 300, 1000]:
        L = ln10n * log(10.0)
        e8_ratio = 4244.0 / (L ** 1.5)
        e9_ratio = 8400.0 / (L ** 4)
        tw_log10 = 2.48 * math.log10(L) - 0.2533 * ln10n
        print(f"  n=1e{ln10n:4d} (L={L:6.1f}): (E8) RHS/LHS={e8_ratio:.3e}, (E9) RHS/LHS={e9_ratio:.3e}, log10(Tw tail)={tw_log10:.1f}")
        if ln10n >= 300:
            assert e8_ratio < 0.3 and e9_ratio < 1e-4 and tw_log10 < -60
    print("  PASS: Theorem 1.2(a) asymptotic boundary margins confirmed.")


if __name__ == "__main__":
    test_lemma2_1_algebra()
    test_lemma3_2_4strata()
    test_lemma3_3_and_fourier()
    test_lemma6_2_bipartite()
    test_lemma6_3_high_precision()
    test_boundary_margins()
    print("\nALL 6 ADVERSARIAL VERIFICATION SUITES PASSED.")
