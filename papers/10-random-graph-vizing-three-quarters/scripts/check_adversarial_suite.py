"""Independent adversarial verification suite for Paper 10.

Stress-tests every finite inequality, asymptotic cancellation, boundary regime
(p = 1/2, p > 1/2, t = sigma vs. s, large k with theta* > 0), and explicit
numerical constant across Sections 2-6 of Paper 10.
"""
import math
import random
from mpmath import (
    mp, mpf, log, exp, sqrt, besseli, loggamma, expm1, log1p,
    findroot, floor, ceil,
)

FAILURES = []


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)
        print(f"  [FAIL] {msg}")


def suite1_lemma1():
    print("=== Suite 1: Lemma 1(a),(b),(c) ===")
    worst_ratio = 0.0
    worst_case = None
    cnt_1c = 0
    for n in range(2, 51):
        N = n * (n - 1) // 2
        for m in range(1, N):
            p = m / N
            q = 1.0 - p
            lbeta = (math.lgamma(N + 1) - math.lgamma(m + 1) - math.lgamma(N - m + 1)
                     + m * math.log(p) + (N - m) * math.log(q))
            inv_beta = math.exp(-lbeta)
            bound = 2.0 * n * math.sqrt(p)
            ratio = inv_beta / bound
            cnt_1c += 1
            if ratio > worst_ratio:
                worst_ratio = ratio
                worst_case = (n, m)
            check(inv_beta <= bound + 1e-12, f"Lemma 1(c) failed at n={n}, m={m}")
    print(f"  1(c) checked {cnt_1c} (n,m) pairs: max (1/beta)/(2n*sqrt(p)) = {worst_ratio:.6f} at {worst_case}")

    mp.dps = 40
    min_slack_1a = mpf('1e9')
    cnt_1a = 0
    for M in (1, 2, 3, 5, 10, 25, 100, 500):
        for p_str in ('0.001', '0.01', '0.05', '0.1', '0.25', '0.5', '0.75', '0.95', '0.999'):
            p = mpf(p_str)
            q = 1 - p
            x = M * p * q
            bound = exp(-x) * besseli(0, x)
            k0 = int(floor((M + 1) * p))
            for k in {max(0, k0 - 1), min(M, k0), min(M, k0 + 1)}:
                pmf = exp(loggamma(M + 1) - loggamma(k + 1) - loggamma(M - k + 1)
                          + (k * log(p) if k > 0 else 0) + ((M - k) * log(q) if M - k > 0 else 0))
                slack = bound - pmf
                cnt_1a += 1
                if slack < min_slack_1a:
                    min_slack_1a = slack
                check(slack >= -mpf('1e-30'), f"Bin max-pmf > e^-x I0(x) at M={M}, p={p_str}, k={k}")
    print(f"  1(a) Bin(M,p) <= e^-x I0(x) checked {cnt_1a} cases: min slack = {mp.nstr(min_slack_1a, 4)}")

    cnt_k = 0
    for p_val in (1e-9, 1e-4, 0.01, 0.1, 0.5, 0.9, 1 - 1e-6):
        q_val = 1.0 - p_val
        for th in (-2.0, -1.0, -0.5, -0.1, 0.0, 0.1, 0.5, 1.0, 2.0):
            ratio = math.exp(th) / ((q_val + p_val * math.exp(th)) ** 2)
            cnt_k += 1
            check(math.exp(-abs(th)) - 1e-12 <= ratio <= math.exp(abs(th)) + 1e-12,
                  f"K'' bound failed at p={p_val}, th={th}")
    print(f"  K''(th)/V in [e^-|th|, e^|th|] checked {cnt_k} cases: PASS")


def suite2_lemma2():
    print("=== Suite 2: Lemma 2(a),(b) & Negative Association ===")
    rng = random.Random(6301)
    na_cases = 0
    na_min_slack = 1e9
    for t in (2, 3, 4, 5, 6):
        for s_size in range(1, t):
            for p in (0.05, 0.25, 0.5, 0.85):
                for _ in range(5):
                    def rand_mono(d):
                        vals = {}
                        for mask in range(1 << d):
                            lo = 0.0
                            for b in range(d):
                                if mask & (1 << b):
                                    lo = max(lo, vals[mask ^ (1 << b)])
                            vals[mask] = lo + rng.uniform(0.0, 1.0)
                        shift = rng.uniform(-3.0, 3.0)
                        return {k: v + shift for k, v in vals.items()}

                    f = rand_mono(s_size)
                    g = rand_mono(t - s_size)
                    P0 = (1 - p) ** t
                    Ef = Eg = Efg = 0.0
                    for mask in range(1, 1 << t):
                        k_bits = bin(mask).count('1')
                        prob = (p ** k_bits) * ((1 - p) ** (t - k_bits)) / (1 - P0)
                        m1 = mask & ((1 << s_size) - 1)
                        m2 = mask >> s_size
                        Ef += prob * f[m1]
                        Eg += prob * g[m2]
                        Efg += prob * f[m1] * g[m2]
                    slack = Ef * Eg - Efg
                    na_cases += 1
                    na_min_slack = min(na_min_slack, slack)
                    check(slack >= -1e-12, f"NA failed at t={t}, s={s_size}, p={p}")
    print(f"  NA conditioned-nonzero checked {na_cases} random monotone pairs: min slack = {na_min_slack:.3e}")

    cnt_2a = cnt_2b = 0
    min_slack_2a = min_slack_2b = 1e9
    for t in (1, 2, 3, 4, 5):
        for r in range(0, t):
            u = t - r
            for n in (2 * t - r, 2 * t - r + 5, 2 * t - r + 20):
                for p in (0.01, 0.05, 0.2, 0.5, 0.8, 0.95, 0.99):
                    q = 1.0 - p
                    z = q ** t
                    p_in = 0.0
                    for x in range(u + 1):
                        for y in range(u + 1):
                            absent = (x + y) * t - x * y
                            p_in += ((-1) ** (x + y)) * math.comb(u, x) * math.comb(u, y) * (q ** absent)
                    p_out = (1.0 - 2 * z + z * (q ** u)) ** (n - 2 * t + r)
                    p_exact = p_out * p_in
                    if p_exact <= 0:
                        continue
                    lp_ex = math.log(p_exact)
                    b2 = (n - t) * math.log(1 - z) - (n - 2 * t) * z * (1 - q ** u)
                    cnt_2b += 1
                    min_slack_2b = min(min_slack_2b, b2 - lp_ex)
                    check(b2 - lp_ex >= -1e-11, f"Lemma 2(b) failed at n={n}, t={t}, r={r}, p={p}")
                    a_val = n * z * z / ((1 - z) ** 2)
                    b_val = t * t * z * z * p / (q * ((1 - z) ** 2))
                    b2a = 2 * (n - t) * math.log(1 - z) + a_val * (q ** (-r) - 1) + b_val
                    cnt_2a += 1
                    min_slack_2a = min(min_slack_2a, b2a - lp_ex)
                    check(b2a - lp_ex >= -1e-11, f"Lemma 2(a) failed at n={n}, t={t}, r={r}, p={p}")
    print(f"  Lemma 2(a) checked {cnt_2a} unconditional cases: min log-slack = {min_slack_2a:.3e}")
    print(f"  Lemma 2(b) checked {cnt_2b} unconditional cases: min log-slack = {min_slack_2b:.3e}")


def suite3_m2_and_m3():
    print("=== Suite 3: (M2) & (M3) across p = 0.5 to n^{-3/4}L^3 (both t = s and t = sigma) ===")
    lbinom = lambda n, t: loggamma(n + 1) - loggamma(t + 1) - loggamma(n - t + 1)

    configs = [
        (100, ('const', '0.5'), 'p=0.5'),
        (100, ('const', '0.1'), 'p=0.1'),
        (100, ('pow', '0.5', 0), 'p=n^-0.5'),
        (100, ('pow', '0.66', 0), 'p=n^-0.66'),
        (100, ('pow', '0.70', 0), 'p=n^-0.70'),
        (300, ('pow', '0.72', 0), 'p=n^-0.72'),
        (300, ('pow', '0.75', 3), 'p=n^-0.75*L^3'),
        (1000, ('pow', '0.75', 3), 'p=n^-0.75*L^3'),
    ]
    for e, pmode, lbl in configs:
        mp.dps = int(1.6 * e) + 60
        n = mpf(10) ** e
        L = log(n)
        om = log(L) / 8
        N = n * (n - 1) / 2
        p0 = mpf(pmode[1]) if pmode[0] == 'const' else (n ** (-mpf(pmode[1]))) * (L ** pmode[2])
        m = floor(p0 * N)
        p = m / N
        q = 1 - p
        V = N * p * q
        ell = -log1p(-p)

        pt = lambda th: (p * exp(th)) / (q + p * exp(th))
        K = lambda th: N * log1p(p * expm1(th)) - th * m
        Kp = lambda th: N * pt(th) - m
        g = lambda t, th: (n - t) * log1p(-exp(t * log1p(-pt(th))))
        gp = lambda t, th: (n - t) * t * pt(th) * exp(t * log1p(-pt(th))) / (1 - exp(t * log1p(-pt(th))))

        def saddle(t):
            x0 = -gp(t, mpf(0)) / V
            x1 = x0 * mpf('0.99') if x0 != 0 else mpf('1e-30')
            tol = mpf(10) ** (-max(20, mp.dps - 20))
            return findroot(lambda th: gp(t, th) + Kp(th), (x0, x1),
                            tol=tol, maxsteps=60, verify=False)

        phi = lambda t: lbinom(n, t) + g(t, saddle(t)) + K(saddle(t))

        lo, hi = mpf(1), ceil(L / ell) + 2
        t_cur = max(mpf(2), min(hi - 1, floor((L - log(max(mpf(2), L * L / ell))) / ell)))
        for _ in range(30):
            val = phi(t_cur) - om
            if val >= 0:
                hi = min(hi, t_cur)
            else:
                lo = max(lo, t_cur)
            if abs(val) < mpf('1e-2') or hi - lo <= 2:
                break
            dval = log(n / t_cur) + (n - t_cur) * exp(-t_cur * ell) * ell
            t_new = t_cur - val / dval if dval > 0 else (lo + hi) / 2
            if t_new <= lo or t_new >= hi:
                t_new = (lo + hi) / 2
            t_cur = t_new
        s = max(mpf(1), ceil(t_cur))
        while phi(s) < om:
            s += 1
        while s > 1 and phi(s - 1) >= om:
            s -= 1
        assert phi(s) >= om and (s == 1 or phi(s - 1) < om)

        for tag, t in (('s', s), ('sigma', s - 1)):
            th1 = saddle(t)
            P = pt(2 * th1)
            Q = 1 - P
            lh = -log1p(-P)
            zh = exp(-t * lh)
            E0 = 2 * g(t, 2 * th1) - 2 * g(t, th1) + K(2 * th1) - 2 * K(th1)
            a_val = n * zh * zh / ((1 - zh) ** 2)
            b_val = t * t * zh * zh * P / (Q * ((1 - zh) ** 2))
            mu = t * t / n
            R = 8 * mu + L
            base_sum = E0 + b_val + a_val * mu * lh
            U_rangeA = E0 + b_val + mu * expm1(a_val * lh) + a_val * lh * lh * R * R
            R2 = mu * ((n * zh * zh * p) ** 2) / (2 * q * q)
            check(E0 + b_val < mpf('1e-2'), f"E0+b large at 1e{e} {lbl} {tag}")
            check(U_rangeA < mpf('0.05'), f"Range A U large at 1e{e} {lbl} {tag}")

            rB_lo, rB_hi = max(mpf(2), ceil(1 / lh)), floor(t / 2)
            maxB_m3 = mpf('-1e9')
            grid_pts = 5 if e >= 1000 else 15
            if rB_lo <= rB_hi:
                for step in range(grid_pts):
                    r = max(rB_lo, min(rB_hi, floor(rB_lo + (rB_hi - rB_lo) * step / (grid_pts - 1))))
                    lhr = lbinom(t, r) + lbinom(n - t, t - r) - lbinom(n, t)
                    ex3 = lhr + E0 + b_val + a_val * expm1(lh * r) + lh * r
                    maxB_m3 = max(maxB_m3, ex3 / (r * L))
                check(maxB_m3 < mpf('-0.1'), f"Range B (M3) weak at 1e{e} {lbl} {tag}")

            rC_lo, rC_hi = floor(t / 2) + 1, floor(t - 1 / lh)
            maxC_m3 = mpf('-1e9')
            if rC_lo <= rC_hi:
                for step in range(grid_pts):
                    r = max(rC_lo, min(rC_hi, floor(rC_lo + (rC_hi - rC_lo) * step / (grid_pts - 1))))
                    lhr = lbinom(t, r) + lbinom(n - t, t - r) - lbinom(n, t)
                    ex3 = lhr + E0 + b_val + a_val * expm1(lh * r) + lh * r
                    maxC_m3 = max(maxC_m3, ex3 / (t * L))
                check(maxC_m3 < mpf('-0.02'), f"Range C (M3) weak at 1e{e} {lbl} {tag}")

            P1 = pt(th1)
            Q1 = 1 - P1
            z1 = exp(t * log(Q1))
            u_hi = max(mpf(1), floor(1 / lh))
            maxD = mpf('-1e9')
            for step in range(11):
                u = max(mpf(1), floor(1 + (u_hi - 1) * step / 10))
                exD = (2 * u * L - (n - 2 * t) * z1 * (1 - Q1 ** u)) / (u * L * L)
                maxD = max(maxD, exD)
            check(maxD < mpf('-0.01'), f"Range D weak at 1e{e} {lbl} {tag}")
            print(f"  1e{e:<4} {lbl:<14} {tag:<5} | E0+b+amu*l={mp.nstr(base_sum, 3):<10} U={mp.nstr(U_rangeA, 3):<10} "
                  f"R2={mp.nstr(R2, 3):<10} B3={mp.nstr(maxB_m3, 3):<7} C3={mp.nstr(maxC_m3, 3):<7} D={mp.nstr(maxD, 3)}")


def suite4_m1_large_k():
    print("=== Suite 4: (M1) with k up to L^4 (testing theta* > 0) ===")
    for e in (100, 300):
        mp.dps = int(1.6 * e) + 60
        n = mpf(10) ** e
        L = log(n)
        N = n * (n - 1) / 2
        for lbl, p0 in (('p=0.5', mpf('0.5')), ('p=n^-0.75*L^3', (n ** mpf('-0.75')) * (L ** 3))):
            m = floor(p0 * N)
            p = m / N
            q = 1 - p
            V = N * p * q
            ell = -log1p(-p)
            pt = lambda th: (p * exp(th)) / (q + p * exp(th))
            K = lambda th: N * log1p(p * expm1(th)) - th * m
            Kp = lambda th: N * pt(th) - m
            H = lambda t, k, th: k * t * log1p(-pt(th)) + (n - t - k) * log1p(-exp(t * log1p(-pt(th))))
            Hp = lambda t, k, th: -k * t * pt(th) + (n - t - k) * t * pt(th) * exp(t * log1p(-pt(th))) / (1 - exp(t * log1p(-pt(th))))

            def saddle(t, k):
                th = -Hp(t, k, mpf(0)) / V
                for _ in range(12):
                    res = (Hp(t, k, th) + Kp(th)) / V
                    th -= res
                    if abs(res) <= abs(th) * (mpf(10) ** (-mp.dps + 30)):
                        break
                return th

            t = floor((L - log(L)) / ell)
            Delta = Hp(t, 0, mpf(0))
            for k in (0, 1, int(floor(L ** 2)), int(floor(L ** 4))):
                th = saddle(t, k)
                exact_diff = (H(t, k, th) + K(th)) - (H(t, k, mpf(0)) - Delta * Delta / (2 * V))
                check(abs(exact_diff) < mpf('1e-3'), f"(M1) error too large at 1e{e} {lbl} k={k}")
                if k == int(floor(L ** 4)):
                    print(f"  1e{e} {lbl:<14} k=L^4={k:<12} sign(th*)={'+' if th > 0 else '-'} "
                          f"exp-err={mp.nstr(exact_diff, 3)}")


def suite5_dense_thm2():
    print("=== Suite 5: Theorem 2 dense case (p > 1/2, s = 1, 2, 3, >= 4) ===")
    max_ratio = 0.0
    for s in range(3, 200):
        for r in range(1, s):
            val = s * (0.51 ** (s - r)) / r
            max_ratio = max(max_ratio, val)
            check(val <= 0.8 + 1e-12, f"s*q^(s-r) <= 0.8*r failed at s={s}, r={r}")
    print(f"  s*0.51^(s-r)/r for 3<=s<200, 1<=r<s: max = {max_ratio:.6f} (<= 0.8)")

    for e in (10, 30, 100):
        mp.dps = e + 60
        n = mpf(10) ** e
        L = log(n)
        om = log(L) / 8
        for q_desc, q in (
            ('2/n (s=1)', 2 / n),
            ('0.5*L/n (s=1)', mpf('0.5') * L / n),
            ('1.5*L/n (s=2)', mpf('1.5') * L / n),
            ('n^-0.4 (s=3)', n ** mpf('-0.4')),
            ('0.49 (s~L)', mpf('0.49')),
        ):
            phi = lambda t, qv: loggamma(n + 1) - loggamma(t + 1) - loggamma(n - t + 1) + (n - t) * log1p(-(qv ** t))
            if phi(1, q) >= om:
                s = 1
            else:
                lo, hi = 1, int(ceil(L / (-log(q)))) + 2
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    if phi(mid, q) >= om:
                        hi = mid
                    else:
                        lo = mid
                s = hi
            qp = q + sqrt(q) * log(L) / n
            drop = phi(s, q) - phi(s, qp)
            z = qp ** s
            p_m = 1 - qp
            b_val = s * s * z * z * p_m / (qp * ((1 - z) ** 2))
            check(drop < mpf('0.05'), f"Dense phi drop too large at 1e{e} {q_desc}")
            check(b_val < mpf('0.05'), f"Dense b too large at 1e{e} {q_desc}")
            if e == 30:
                print(f"  1e{e} {q_desc:<15} s={s:<4} drop={mp.nstr(drop, 3):<9} b={mp.nstr(b_val, 3)}")


def suite6_constants():
    print("=== Suite 6: Explicit constants (Theorem E0, Lemma A, Theorems 1 & 3) ===")
    c2 = 2 * (0.025 + 0.01 + math.exp(-4))
    check(c2 < 0.11, f"E0 Case 2: {c2}")
    c3 = 2.4 * 39 / 40
    check(c3 >= 2.0, f"E0 Case 3: {c3}")
    c4_min = (1 - math.exp(-0.4)) / 0.2
    c4_save = 2 * (39 / 40) * (79 / 80) * c4_min
    check(c4_min >= 1.64 and c4_save > 3.0, f"E0 Case 4: {c4_min}, {c4_save}")
    c71 = 32 / math.sqrt(math.pi)
    check(c71 < 19.0, f"Lemma A: {c71}")
    c_e8 = 2 * 1.02 * 2100 * 1.01
    check(c_e8 < 4400 and c_e8 / 0.8 < 6000, f"(E8): {c_e8}")
    c_rc = 1 - 2.3 / math.e
    c_rd = 0.27 / 17.0
    check(c_rc > 0.15 and c_rd > 1 / 63.0, f"Range C/D: {c_rc}, {c_rd}")
    check(54 * 2.1 <= 114 and 114 * 0.9 < 110 and 1.1 * 19 < 25, "Theorem 3 constants")
    print(f"  E0: C2={c2:.5f}<0.11, C3={c3:.3f}>=2, C4_min={c4_min:.5f}>=1.64")
    print(f"  Lemma A: 32/sqrt(pi)={c71:.5f}<19 | (E8): {c_e8:.2f}<4400 | Range C: {c_rc:.5f}>0.15 | Range D: {c_rd:.6f}>{1/63:.6f}")


if __name__ == '__main__':
    suite1_lemma1()
    suite2_lemma2()
    suite3_m2_and_m3()
    suite4_m1_large_k()
    suite5_dense_thm2()
    suite6_constants()
    print("\n=========================================")
    if FAILURES:
        print(f"AUDIT FAILED: {len(FAILURES)} failures:")
        for msg in FAILURES:
            print("  -", msg)
        raise SystemExit(1)
    print("ALL 6 ADVERSARIAL AUDIT SUITES PASSED (0 FAILURES).")
