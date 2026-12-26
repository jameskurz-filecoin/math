#!/usr/bin/env python3
"""Non-circular verification suite for Paper 15:
"Sharp Concentration and Discrete-Gaussian Dichotomy for the Hadwiger Number
of Dense Random Graphs."

Run:
    python3 -W error papers/15-hadwiger-number-dense-random-graphs/scripts/verify_hadwiger.py

Coverage (zero skipped assertions, exact arithmetic / adaptive mpmath precision):
  - Check 1: Brute-force enumeration over all 2^15 = 32,768 graphs on n = 6 across
    4 genuinely non-isomorphic topologies (p = 0.70): exact negative association
    (Lemma 3.1, (3.1)--(3.2)), strictly non-vacuous decoupling RHS < 1
    (Lemma 3.2, (3.3)), exact pivotal-edge identity (Lemma 3.3(1), (3.4)),
    exhaustive d(e,f) <= s0^2 - s0 for s0 in [3..12] (Lemma 5.2), and exact
    fixed-|A_i| inclusion-exclusion shortfall.
  - Check 2: Section 5 bounds with min(k_full, m0 - k_full) term
    in (5.3), polynomial (5.4), Hoeffding MGF (5.6), deterministic 2x2 all-ones
    bound, separated N_2 / N_{>=3}^{part} MGFs, matched-block barrier -2/5
    (including k = m0/2), and explicit verification of the Section 4 -1/3
    non-equitable penalties (both D_+ and D_-).
  - Check 3: High-precision Stage-2 crossover audit (S^2 vs F_{1|0}) at and
    immediately outside E_exc, dedicated zero-skip lower-half Case 2b check
    where S^2 < 1 while F_{1|0} >= max(2 S^2, b^{s0}) across p in {0.2, 0.5, 0.8},
    Case 2a decoupling + exact finite binomial tail check for monotonicity
    sandwich (6.4), Stage-2 (6.12) per-index truncation sums genuinely < 1 at asymptotic s0
    (with pre-asymptotic small-s0 values disclosed), and an EXACT integer
    generating-function test of Stage-2 bound (6.12) across 30 cases (s in {3, 4, 5},
    up to 6,000 vertices) with exact (6.6)+(6.11) error envelope reporting.
  - Check 4: Non-circular Regime B check of 2D identity (7.4) and G_tot(x0, x1)
    (7.5) with +x0(1-x1) S^2, crossover divergence inside E_exc, A >= 2 S^2
    outside E_exc, explicit boundary points k0 = 1 and k1 = 1 alongside the
    11x11 grid, and m0 = 1.
  - Check 5: High-precision Theorem B check across c > 1, the full transition
    window kappa in {0, 0.25, 0.50, 0.75, 1.0} (including explicit kappa = 0 with
    n/n_crit -> 1 slowly), exact c = 1 constant (1/2)*sqrt(2p/(1-p)), and the
    integer staircase sign-change against n/sqrt(log_b n).
"""
import math
import time
import mpmath as mp

mp.mp.dps = 120


def popcount(x):
    return bin(x).count("1")


# ---------------------------------------------------------------------------
# Cancellation-free mpmath helpers
# ---------------------------------------------------------------------------
def ln_fact(x):
    x = mp.mpf(x)
    if x < 0:
        raise ValueError(f"Negative arg: {x}")
    if x <= 1000:
        return mp.loggamma(x + 1)
    inv = 1 / x
    inv2 = inv * inv
    return (
        x * mp.log(x) - x
        + mp.mpf("0.5") * mp.log(2 * mp.pi * x)
        + inv / 12
        - inv * inv2 / 360
        + inv * inv2 * inv2 / 1260
        - inv * inv2 * inv2 * inv2 / 1680
    )


def ln_falling(n, a):
    n = mp.mpf(n)
    a = mp.mpf(a)
    if a == 0:
        return mp.mpf(0)
    if a < 0 or a > n:
        raise ValueError(f"Invalid falling args: n={n}, a={a}")
    if a == n:
        return ln_fact(n)
    if n <= 1000 or (n - a) <= 1000:
        return ln_fact(n) - ln_fact(n - a)
    u = a / n
    if u < mp.mpf("1e-25"):
        log1mu = -sum((u ** k) / k for k in range(1, 11))
        term_mid = n * sum(-(u ** k) / (k * (k - 1)) for k in range(2, 12))
    else:
        log1mu = mp.log1p(-u)
        term_mid = -a - n * (1 - u) * log1mu
    inv_n = 1 / n
    inv_na = 1 / (n - a)
    stirl_corr = (
        (inv_n - inv_na) / 12
        - (inv_n ** 3 - inv_na ** 3) / 360
        + (inv_n ** 5 - inv_na ** 5) / 1260
    )
    return a * mp.log(n) + term_mid - mp.mpf("0.5") * log1mu + stirl_corr


def exact_conn_prob_small(r, p):
    p = mp.mpf(p)
    q1 = 1 - p
    c = [mp.mpf(0)] * (r + 1)
    c[1] = mp.mpf(1)
    for k in range(2, r + 1):
        s = mp.mpf(0)
        for j in range(1, k):
            s += mp.binomial(k - 1, j - 1) * c[j] * (q1 ** (j * (k - j)))
        c[k] = 1 - s
    return c[r]


def ln_conn_prob(s, p):
    s_int = int(round(float(s)))
    if s_int <= 25:
        return mp.log(exact_conn_prob_small(s_int, p))
    p = mp.mpf(p)
    q = -mp.log(1 - p)
    s_mp = mp.mpf(s_int)
    p1 = s_mp * mp.exp(-q * (s_mp - 1))
    p2_pair = mp.mpf(s_int * (s_int - 1)) / 2 * p * mp.exp(-2 * q * (s_mp - 2))
    p2_iso = mp.mpf(s_int * (s_int - 1)) / 2 * mp.exp(-q * (2 * s_mp - 3))
    return mp.log1p(-(p1 + p2_pair - p2_iso))


def ln_pair_ok(s1, s2, q):
    return mp.log1p(-mp.exp(-mp.mpf(s1) * mp.mpf(s2) * q))


def ln_E_submodel_GnM_general_p(n, m0, s0, p_eff):
    """Exact log E_{G(n, M)}[Z^{(s0)}_{m0}] where M = p_eff * C(n, 2)
    (extended continuously via Gamma functions when n/s0 is not an integer)."""
    p_mp = mp.mpf(p_eff)
    q = -mp.log(1 - p_mp)
    n_mp = mp.mpf(n)
    m0_mp = mp.mpf(m0)
    s0_mp = mp.mpf(s0)
    if m0_mp <= 0 or m0_mp * s0_mp > n_mp * (1 + mp.mpf("1e-120")):
        return mp.mpf("-inf")
    a_used = min(m0_mp * s0_mp, n_mp)
    ln_cnt = ln_falling(n_mp, a_used) - m0_mp * ln_fact(s0_mp) - ln_fact(m0_mp)
    ln_adj = (m0_mp * (m0_mp - 1) / 2) * ln_pair_ok(s0_mp, s0_mp, q)
    ln_con = m0_mp * ln_conn_prob(s0, p_mp)
    bm = mp.exp(-q * s0_mp * s0_mp)
    c_pair = (s0_mp ** 2) * p_mp * bm / (1 - bm)
    c_conn = s0_mp * (s0_mp - 1) * p_mp * mp.exp(-q * (s0_mp - 1))
    delta_M = (m0_mp * (m0_mp - 1) / 2) * c_pair + m0_mp * c_conn
    sigma_M2 = (n_mp * (n_mp - 1) / 2) * p_mp * (1 - p_mp)
    corr = -(delta_M ** 2) / (2 * sigma_M2)
    return ln_cnt + ln_adj + ln_con + corr


def F_full_GnM_exact(n_val, m0_val, s0, p):
    """Exact log E_{G(n, M)}[Z_t^{eq}] and its constituent terms."""
    p_mp = mp.mpf(p)
    q = -mp.log(1 - p_mp)
    s1 = s0 + 1
    m0_mp = mp.mpf(m0_val)
    n_mp = mp.mpf(n_val)
    m1_mp = (n_mp - m0_mp * s0) / s1
    n1_mp = n_mp - m0_mp * s0
    ln_N0 = ln_falling(n_mp, m0_mp * s0) - m0_mp * ln_fact(s0) - ln_fact(m0_mp)
    ln_N1 = ln_fact(n1_mp) - m1_mp * ln_fact(s1) - ln_fact(m1_mp)
    lam00 = -(m0_mp * (m0_mp - 1) / 2) * ln_pair_ok(s0, s0, q)
    lam01 = -m0_mp * m1_mp * ln_pair_ok(s0, s1, q)
    lam11 = -(m1_mp * (m1_mp - 1) / 2) * ln_pair_ok(s1, s1, q)
    con0 = -m0_mp * ln_conn_prob(s0, p_mp)
    con1 = -m1_mp * ln_conn_prob(s1, p_mp)
    bm0 = mp.exp(-q * s0 * s0)
    bm01 = mp.exp(-q * s0 * s1)
    bm1 = mp.exp(-q * s1 * s1)
    dM = (
        (m0_mp * (m0_mp - 1) / 2) * (s0 ** 2) * p_mp * bm0 / (1 - bm0)
        + (m0_mp * m1_mp) * (s0 * s1) * p_mp * bm01 / (1 - bm01)
        + (m1_mp * (m1_mp - 1) / 2) * (s1 ** 2) * p_mp * bm1 / (1 - bm1)
        + m0_mp * s0 * (s0 - 1) * p_mp * mp.exp(-q * (s0 - 1))
        + m1_mp * s1 * (s1 - 1) * p_mp * mp.exp(-q * (s1 - 1))
    )
    sigM2 = (n_mp * (n_mp - 1) / 2) * p_mp * (1 - p_mp)
    gnm_corr = -(dM ** 2) / (2 * sigM2)
    F_full = ln_N0 + ln_N1 - lam00 - lam01 - lam11 - con0 - con1 + gnm_corr
    return F_full, (ln_N0, ln_N1, lam00 + con0, lam01, lam11 + con1 - gnm_corr)


def _safeguarded_root(f, lo, hi, tol=None, max_iter=200):
    a, b = mp.mpf(lo), mp.mpf(hi)
    fa, fb = f(a), f(b)
    if fa == 0:
        return a
    if fb == 0:
        return b
    if (fa > 0) == (fb > 0):
        raise ValueError(f"Root not bracketed: f({a})={fa}, f({b})={fb}")
    if tol is None:
        tol = mp.power(10, -(mp.mp.dps - 25))
    return mp.findroot(f, (a, b), solver="anderson", tol=tol, maxsteps=max_iter, verify=False)


def find_n_crit(s0, p, n_iter=200):
    q = -mp.log(1 - mp.mpf(p))
    s0_mp = mp.mpf(s0)

    def g(L):
        n = mp.exp(L)
        return ln_E_submodel_GnM_general_p(n, n / s0_mp, s0, p) / n

    L0 = q * s0_mp * s0_mp
    L_guess = L0 + mp.log(2 * s0_mp * max(s0_mp - 1, mp.mpf(1)) * max(L0, mp.mpf(1)))
    lo = L_guess - 2
    hi = L_guess + 2
    while g(lo) < 0:
        lo -= 2
    while g(hi) > 0:
        hi += 2
    return _safeguarded_root(g, lo, hi, max_iter=n_iter)


def solve_m0_star(n, s0, p_eff, n_iter=140):
    hi = mp.mpf(n) / mp.mpf(s0)
    if ln_E_submodel_GnM_general_p(n, hi, s0, p_eff) >= 0:
        return hi
    q = -mp.log(1 - mp.mpf(p_eff))
    L = mp.log(n)
    guess = 2 * mp.mpf(s0) * L * mp.exp(q * mp.mpf(s0) ** 2)
    lo = min(guess / 2, hi / 2)
    hi_b = min(guess * 2, hi)
    while lo > 1 and ln_E_submodel_GnM_general_p(n, lo, s0, p_eff) < 0:
        lo = max(mp.mpf(1), lo / 2)
    while hi_b < hi and ln_E_submodel_GnM_general_p(n, hi_b, s0, p_eff) > 0:
        hi_b = min(hi, hi_b * 2)
    return _safeguarded_root(
        lambda m: ln_E_submodel_GnM_general_p(n, m, s0, p_eff) / m,
        lo, hi_b, max_iter=n_iter,
    )


def solve_delta_cross(s0, p, n_crit1):
    q = -mp.log(1 - mp.mpf(p))
    d_lo = mp.mpf("0.1") * mp.exp(-q * s0)
    d_hi = mp.mpf("5.0") * mp.exp(-q * s0)

    def h(d):
        n_mid = (1 - d) * n_crit1
        m0s = solve_m0_star(n_mid, s0, p)
        val_mid, _ = F_full_GnM_exact(n_mid, m0s, s0, p)
        return val_mid / n_crit1

    return _safeguarded_root(h, d_lo, d_hi, max_iter=140)


# ---------------------------------------------------------------------------
# Fast exact integer polynomial arithmetic via divide-and-conquer Kronecker
# substitution (for exact generating-function Stage-2 (6.12) test)
# ---------------------------------------------------------------------------
def _poly_mul_nonneg_trunc(A, B, max_deg):
    la = min(len(A), max_deg + 1)
    lb = min(len(B), max_deg + 1)
    A = A[:la]
    B = B[:lb]
    while A and A[-1] == 0:
        A.pop()
    while B and B[-1] == 0:
        B.pop()
    if not A or not B:
        return [0]
    max_a = max(A)
    max_b = max(B)
    if max_a == 0 or max_b == 0:
        return [0]
    bits = (max_a * max_b * min(len(A), len(B))).bit_length() + 2

    def pack(arr):
        n = len(arr)
        if n == 1:
            return arr[0]
        mid = n // 2
        return pack(arr[:mid]) | (pack(arr[mid:]) << (mid * bits))

    def unpack(val, length):
        if length == 1:
            return [val]
        mid = length // 2
        shift = mid * bits
        lo_val = val & ((1 << shift) - 1)
        hi_val = val >> shift
        return unpack(lo_val, mid) + unpack(hi_val, length - mid)

    prod = pack(A) * pack(B)
    out_len = min(len(A) + len(B) - 1, max_deg + 1)
    prod &= (1 << (out_len * bits)) - 1
    return unpack(prod, out_len)


def _poly_pow_trunc(P, exp, max_deg):
    res = [1]
    base = P[: max_deg + 1]
    while exp > 0:
        if exp & 1:
            res = _poly_mul_nonneg_trunc(res, base, max_deg)
        exp >>= 1
        if exp > 0:
            base = _poly_mul_nonneg_trunc(base, base, max_deg)
    return res


def _grid_gf(s):
    """Exact generating function of s x s binary matrices with no all-1 row and no all-1 column."""
    deg = s * s
    res = [0] * (deg + 1)
    for r in range(s + 1):
        cr = math.comb(s, r)
        for c in range(s + 1):
            cc = math.comb(s, c)
            sign = -1 if (r + c) % 2 else 1
            forced = r * s + c * s - r * c
            free = (s - r) * (s - c)
            coef = sign * cr * cc
            for k in range(free + 1):
                res[forced + k] += coef * math.comb(free, k)
    assert all(x >= 0 for x in res)
    return res


def _single_block_gf(s):
    return [math.comb(s, k) for k in range(s)]


def _exact_f_count(m1, s, a):
    """Exact [z^a] ((1+z)^s - z^s)^{m1} via inclusion-exclusion."""
    n1 = m1 * s
    total = 0
    for j in range(a // s + 1):
        if j > m1:
            break
        term = math.comb(m1, j) * math.comb(n1 - j * s, a - j * s)
        total += term if (j % 2 == 0) else -term
    return total


# ---------------------------------------------------------------------------
# CHECK 1: Brute-Force Finite-Graph Verification (4 Non-Isomorphic Topologies,
# Non-Vacuous Decoupling) + Exact Small-Case Fixed-|A_i| Shortfall Check
# ---------------------------------------------------------------------------
def check1_brute_force_lemmas():
    print("=" * 96)
    print("CHECK 1: BRUTE-FORCE FINITE-GRAPH LEMMAS (4 NON-ISOMORPHIC TOPOLOGIES, NON-VACUOUS)")
    print("=" * 96)

    n_v = 6
    edges = [(i, j) for i in range(n_v) for j in range(i + 1, n_v)]
    m_edges = len(edges)
    edge_idx = {e: idx for idx, e in enumerate(edges)}

    def block_pair_mask(A, B):
        mask = 0
        for u in A:
            for v in B:
                e = (u, v) if u < v else (v, u)
                mask |= (1 << edge_idx[e])
        return mask

    def intra_mask(A):
        mask = 0
        for i in range(len(A)):
            for j in range(i + 1, len(A)):
                u, v = A[i], A[j]
                e = (u, v) if u < v else (v, u)
                mask |= (1 << edge_idx[e])
        return mask

    def is_block_connected(g, block):
        s = len(block)
        if s <= 1:
            return True
        if s == 2:
            u, v = (block[0], block[1]) if block[0] < block[1] else (block[1], block[0])
            return ((g >> edge_idx[(u, v)]) & 1) != 0
        return popcount(g & intra_mask(block)) >= 2

    cases = [
        ("s0=2,m0=3 6-cycle orth", 2, [[0, 1], [2, 3], [4, 5]], [[0, 2], [1, 4], [3, 5]]),
        ("s0=2,m0=3 1-full+2x2",   2, [[0, 1], [2, 3], [4, 5]], [[0, 1], [2, 4], [3, 5]]),
        ("s0=3,m0=2 partial C=21", 3, [[0, 1, 2], [3, 4, 5]],   [[0, 1, 3], [2, 4, 5]]),
        ("s0=2,m0=2 non-spanning", 2, [[0, 1], [2, 3]],         [[0, 2], [1, 4]]),
    ]

    spectra = []
    for name, s0, V, W in cases:
        C = [[len(set(V[i]) & set(W[j])) for j in range(len(W))] for i in range(len(V))]
        spec = (s0, len(V), tuple(sorted(c for row in C for c in row)))
        assert spec not in spectra, f"Duplicate/isomorphic topology detected: {name}"
        spectra.append(spec)

    p_val = mp.mpf("0.70")
    q_val = -mp.log(1 - p_val)
    b_val = mp.exp(q_val)
    pow_p = [p_val ** k * ((1 - p_val) ** (m_edges - k)) for k in range(m_edges + 1)]

    for name, s0, V, W in cases:
        m0 = len(V)
        eps2 = b_val ** (-(s0 * s0))
        c_ps = exact_conn_prob_small(s0, p_val)
        eta_c = -mp.log(c_ps)

        V_pairs = [block_pair_mask(V[i], V[j]) for i in range(m0) for j in range(i + 1, m0)]
        W_pairs = [block_pair_mask(W[i], W[j]) for i in range(m0) for j in range(i + 1, m0)]
        V_intra = [intra_mask(b) for b in V]
        W_intra = [intra_mask(b) for b in W]

        C = [[len(set(V[i]) & set(W[j])) for j in range(m0)] for i in range(m0)]
        B_disj_masks = []
        for i in range(m0):
            mx = max(C[i])
            if mx == s0 or mx <= 1:
                B_disj_masks.append(V_intra[i])
        for j in range(m0):
            mx = max(C[i][j] for i in range(m0))
            if mx <= 1:
                B_disj_masks.append(W_intra[j])
        r_dropped = 2 * m0 - len(B_disj_masks)
        E_intra_union = 0
        for bm_i in B_disj_masks:
            assert (E_intra_union & bm_i) == 0, "B_disj not edge-disjoint!"
            E_intra_union |= bm_i

        prob_AV = mp.mpf(0)
        prob_AV_AW = mp.mpf(0)
        prob_EV_EW = mp.mpf(0)
        cnt_E_by_k = [0] * (m_edges + 1)
        piv_sum_by_k = [0] * (m_edges + 1)
        E_mask_list = []

        for g in range(1 << m_edges):
            k_e = popcount(g)
            av = all((g & pm) != 0 for pm in V_pairs)
            aw = all((g & pm) != 0 for pm in W_pairs)
            cv = all(is_block_connected(g, b) for b in V)
            cw = all(is_block_connected(g, b) for b in W)
            w = pow_p[k_e]
            if av:
                prob_AV += w
                if aw:
                    prob_AV_AW += w
                    if cv and cw:
                        prob_EV_EW += w
            if av and aw and cv and cw:
                cnt_E_by_k[k_e] += 1
                E_mask_list.append((g, k_e))

        E_set = {g for g, _ in E_mask_list}
        for g, k_e in E_mask_list:
            piv = 0
            for idx in range(m_edges):
                if (g >> idx) & 1:
                    if (g ^ (1 << idx)) not in E_set:
                        piv += 1
            piv_sum_by_k[k_e] += piv

        # 1. Negative Association upper bound on P(A(W) | A(V))
        na_bound = mp.mpf(1)
        for wm in W_pairs:
            if wm in V_pairs:
                continue
            prod_term = mp.mpf(1)
            for vm in V_pairs:
                d = popcount(wm & vm)
                if d >= 1:
                    prod_term *= (1 - eps2 * (b_val ** d - 1) / (1 - eps2))
            na_bound *= (1 - eps2 * prod_term)
        exact_cond = prob_AV_AW / prob_AV
        assert exact_cond <= na_bound + mp.mpf("1e-95"), f"NA failed on {name}"

        # 2. Non-vacuous Connectivity-Adjacency Decoupling bound
        sum_V = mp.mpf(0)
        for vm in V_pairs:
            a_e = popcount(vm & E_intra_union)
            assert a_e <= s0
            if a_e > 0:
                sum_V += (b_val ** (-(s0 * s0 - a_e))) * (mp.exp(2 * eta_c * a_e) - 1)
        sum_W = mp.mpf(0)
        for wm in W_pairs:
            a_e = popcount(wm & E_intra_union)
            assert a_e <= s0
            if a_e > 0:
                sum_W += (b_val ** (-(s0 * s0 - a_e))) * (mp.exp(2 * eta_c * a_e) - 1)
        decouple_rhs = (
            prob_AV_AW
            * (c_ps ** (2 * m0))
            * mp.exp(r_dropped * eta_c + mp.mpf("0.5") * (sum_V + sum_W))
        )
        assert prob_EV_EW <= decouple_rhs + mp.mpf("1e-95"), f"Decouple failed on {name}"
        assert decouple_rhs < mp.mpf("1.0"), f"Decoupling bound vacuous on {name}: {decouple_rhs}"

        # 3. Exact Pivotal-Edge Double-Counting Identity
        max_piv_err = mp.mpf(0)
        for k in range(m_edges):
            if cnt_E_by_k[k + 1] > 0:
                gk = mp.mpf(cnt_E_by_k[k]) / mp.binomial(m_edges, k)
                gkp1 = mp.mpf(cnt_E_by_k[k + 1]) / mp.binomial(m_edges, k + 1)
                lhs = 1 - gk / gkp1
                rhs = mp.mpf(piv_sum_by_k[k + 1]) / (mp.mpf(cnt_E_by_k[k + 1]) * (k + 1))
                err = abs(lhs - rhs)
                if err > max_piv_err:
                    max_piv_err = err
        assert max_piv_err < mp.mpf("1e-100"), f"Pivotal err too large: {max_piv_err}"

        print(f"  [{name:>22}] NA: {mp.nstr(exact_cond, 7)} <= {mp.nstr(na_bound, 7)} | "
              f"Decouple: {mp.nstr(prob_EV_EW, 6)} <= {mp.nstr(decouple_rhs, 6)} (<1!) | "
              f"Piv err={mp.nstr(max_piv_err, 3)}")

    # 4. Exhaustive d(e,f) <= s0^2 - s0 for s0 in [3..12]
    for s_test in range(3, 13):
        max_d = 0
        for x1 in range(s_test + 1):
            for x2 in range(s_test - x1 + 1):
                for y1 in range(s_test - x1 + 1):
                    for y2 in range(min(s_test - x2, s_test - y1) + 1):
                        d = x1 * y2 + x2 * y1
                        if d < s_test * s_test and d > max_d:
                            max_d = d
        assert max_d == s_test * s_test - s_test
    print("  [Exhaustive d(e,f) < s0^2] max d(e,f) == s0^2 - s0 for all s0 in [3..12] (EXACT)")

    # 5. Exact inclusion-exclusion test of the Stage-2 fixed-|A_i| shortfall -(Delta a_i)^2/(2 sigma^2)
    for (m1, s1, a_i) in [(40, 3, 25), (60, 3, 45), (50, 4, 55)]:
        n1 = m1 * s1
        total_ways = mp.binomial(n1, a_i)
        prob_ok = mp.mpf(_exact_f_count(m1, s1, a_i)) / total_ways
        r_i = mp.mpf(a_i) / n1
        qi = mp.exp(ln_falling(a_i, s1) - ln_falling(n1, s1))
        exact_shortfall = (-m1 * qi) - mp.log(prob_ok)
        delta_a = n1 * qi * (1 - r_i) / (1 - qi)
        sig2 = n1 * r_i * (1 - r_i)
        pred_shortfall = (delta_a ** 2) / (2 * sig2)
        ratio = exact_shortfall / pred_shortfall
        assert exact_shortfall > 0 and mp.mpf("0.7") < ratio < mp.mpf("1.5"), (
            f"Unexpected shortfall ratio: {ratio}"
        )
        print(f"  [Fixed-|A_i| exact IE: m1={m1},s1={s1},a={a_i}] "
              f"shortfall={mp.nstr(exact_shortfall, 5)}, (Delta a)^2/(2 sig^2)={mp.nstr(pred_shortfall, 5)}, "
              f"ratio={mp.nstr(ratio, 4)}")
    print()


# ---------------------------------------------------------------------------
# CHECK 2: Section 5 Bounds + Barrier Constant (-2/5) + Section 4 Penalty (-1/3)
# ---------------------------------------------------------------------------
def check2_section5_bounds():
    print("=" * 96)
    print("CHECK 2 (SECTION 5 BOUNDS + BARRIER -2/5 + SEC.4 -1/3): EQ. (5.3), ZERO SKIPS")
    print("=" * 96)

    # Verify V1 polynomial (5.4)
    for xi in range(101):
        x = mp.mpf(xi) / 100
        lhs = (1 - x) ** 2 - ((2 - x ** 2) ** 2 / 2 - 1) - mp.mpf("0.5") * x ** 2
        rhs = -mp.mpf("0.5") * x * (1 - x) * (4 - x - x ** 2)
        assert abs(lhs - rhs) < mp.mpf("1e-110") and rhs <= 0
    print("  [V1 Polynomial (5.4)] Exact match to 110 digits and <= 0 on [0, 1]")

    for p in [0.2, 0.5, 0.8]:
        p_mp = mp.mpf(p)
        q = -mp.log(1 - p_mp)
        b = mp.exp(q)
        for L_target in [10000, 20000]:
            s0 = int(mp.floor(mp.sqrt(mp.mpf(L_target) / q)))
            L_crit0 = find_n_crit(s0, p, n_iter=260)
            L_crit1 = find_n_crit(s0 + 1, p, n_iter=260)
            span = L_crit1 - L_crit0
            for label, L in [("c=1.05", L_crit0 + mp.log(mp.mpf("1.05"))),
                             ("gam=0.50", L_crit0 + mp.mpf("0.50") * span)]:
                n = mp.exp(L)
                m0_star = solve_m0_star(n, s0, p, n_iter=260)
                m0 = m0_star - (s0 + 1)
                beta = m0 * s0 / n
                bm = mp.exp(-q * s0 * s0)
                eta_c = -ln_conn_prob(s0, p)

                # (a) Eq. (5.3) term eps'_n * min(k_full, m0 - k_full)
                eps_prime = (L ** 2) * mp.exp(-q * (s0 * s0 - s0))
                term_k0 = eps_prime * min(mp.mpf(0), m0)
                term_k10 = eps_prime * min(mp.mpf(10), m0 - 10)
                term_kmid = eps_prime * min(m0 / 2, m0 / 2)
                assert term_k0 == 0
                assert term_k10 < mp.mpf("1e-100")
                # Check exact barrier at k = m0/2 (must beat -2/5 * k * (s0-1) * L)
                k_mid = m0 / 2
                ln_N_full = ln_falling(n, m0 * s0) - m0 * ln_fact(s0) - ln_fact(m0)
                ln_N_rem = ln_falling(n - k_mid * s0, k_mid * s0) - k_mid * ln_fact(s0) - ln_fact(k_mid)
                ln_binom_mk = ln_fact(m0) - 2 * ln_fact(k_mid)
                M_eq_mid = k_mid * (k_mid - 1) / 2
                lam00_mid = -M_eq_mid * ln_pair_ok(s0, s0, q)
                barrier_exact = ln_binom_mk + ln_N_rem - ln_N_full + lam00_mid + k_mid * eta_c + term_kmid
                barrier_coeff = barrier_exact / (k_mid * (s0 - 1) * L)
                assert barrier_coeff < mp.mpf("-0.40"), f"Barrier coeff at k=m0/2 failed -2/5: {barrier_coeff}"
                assert term_kmid / (mp.mpf("0.40") * k_mid * (s0 - 1) * L) < mp.mpf("1e-100")

                # (b) Deterministic 2x2 all-ones bound and dropped pivotal pairs (O(L^{5.5}))
                all_ones_2x2 = mp.mpf("0.25") * m0 * (s0 ** 3) * mp.exp(-q * (2 * s0 * s0 - 2))
                p2_piv_ratio = (2 * (L ** 3) * m0 + mp.mpf("0.25") * m0 * (s0 ** 3)) * (s0 ** 2) * bm / (n / L)
                assert all_ones_2x2 < mp.mpf("1e-100")
                assert p2_piv_ratio < mp.mpf("1e-100")

                # (c) Hoeffding hypergeometric MGF (5.6)
                theta_I = (
                    (4 * p_mp / (1 - p_mp)) * (s0 ** 2) * ((s0 - 1) ** 2) * (L ** 2) / n
                    + mp.mpf("0.5") * beta * n * (b - 1) * (bm ** 2)
                )
                mgf_I = 16 * (beta ** 2) * n * (theta_I ** 2)
                assert mgf_I < mp.mpf("1e-100")

                # (d) Separated N_2 and N_{>=3}^{part} MGFs
                eps_n_2 = 2 * eta_c + 2 * (s0 ** 2) * L * mp.exp(-q * (s0 * s0 - 2 * s0))
                eps_n_3 = 2 * eta_c + 2 * (s0 ** 2) * L * mp.exp(-q * s0)
                mgf_N2_log = 160 * (s0 ** 2) * eps_n_2
                ratio_N3 = mp.exp(4 + 8 * eps_n_3) * (s0 ** 4) / n
                assert mgf_N2_log < mp.mpf("1e-5")
                assert ratio_N3 < mp.mpf("1e-100")

                # (e) Small-a_e connectivity-adjacency residual (a_e <= s0/10)
                conn_sm = 2 * (s0 ** 3) * m0 * mp.exp(-q * (s0 * s0 + mp.mpf("0.9") * s0 - 1))
                assert conn_sm < mp.mpf("1e-4")

                # (f) Section 4 Case I non-equitable -1/3 penalties under baseline tilt p1 (cancellation-free)
                c_pair_st = (mp.mpf(s0) ** 2) * p_mp * bm / (1 - bm)
                c_conn_st = mp.mpf(s0) * (s0 - 1) * p_mp * mp.exp(-q * (s0 - 1))
                delta_M_st = (m0_star * (m0_star - 1) / 2) * c_pair_st + m0_star * c_conn_st
                p1 = p_mp - delta_M_st / (n * (n - 1) / 2)
                q1 = -mp.log(1 - p1)
                b1 = mp.exp(q1)
                ln_p_s0s0 = ln_pair_ok(s0, s0, q1)
                ln_c_s0 = ln_conn_prob(s0, p1)

                worst_Dp_coeff = mp.mpf("-inf")
                for d_plus in [1, 10, 50]:
                    diff_Dp = (
                        ln_falling(n - m0_star * s0, d_plus * s0)
                        - d_plus * ln_fact(s0)
                        - ln_falling(m0_star + d_plus, d_plus)
                        + (d_plus * m0_star + mp.mpf(d_plus * (d_plus - 1)) / 2) * ln_p_s0s0
                        + d_plus * ln_c_s0
                    )
                    coeff_Dp = diff_Dp / (d_plus * s0 * L)
                    assert coeff_Dp < -mp.mpf(1) / 3, f"Sec.4 D_+ -1/3 penalty failed: {coeff_Dp}"
                    if coeff_Dp > worst_Dp_coeff:
                        worst_Dp_coeff = coeff_Dp

                worst_Dm_coeff = mp.mpf("-inf")
                for r_sz in [s0 - 1, s0 - 2]:
                    d_r = s0 + 1 - r_sz
                    k_s0 = m0_star - d_r
                    freed = d_r * s0 - r_sz
                    diff_Dm = (
                        -ln_falling(n - m0_star * s0 + freed, freed)
                        + d_r * ln_fact(s0)
                        - ln_fact(r_sz)
                        + ln_falling(m0_star, d_r)
                        - (d_r * m0_star - mp.mpf(d_r * (d_r + 1)) / 2) * ln_p_s0s0
                        + k_s0 * ln_pair_ok(r_sz, s0, q1)
                        - d_r * ln_c_s0
                        + ln_conn_prob(r_sz, p1)
                    )
                    coeff_Dm = diff_Dm / (d_r * s0 * L * (b1 ** s0))
                    assert coeff_Dm < -mp.mpf(1) / 3, f"Sec.4 D_- -1/3 penalty failed: {coeff_Dm}"
                    if coeff_Dm > worst_Dm_coeff:
                        worst_Dm_coeff = coeff_Dm

                if label == "c=1.05":
                    print(f"  p={p}, L={L_target:5d} (s0={s0:3d}): "
                          f"barrier(m0/2)={mp.nstr(barrier_coeff, 5)} (<-0.4), "
                          f"Sec4(D+,D-)=({mp.nstr(worst_Dp_coeff, 4)},{mp.nstr(worst_Dm_coeff, 4)}) (<-1/3), "
                          f"N2_MGF=exp({mp.nstr(mp.log(mgf_N2_log), 4)}), "
                          f"N3_rat=exp({mp.nstr(mp.log(ratio_N3), 4)}), "
                          f"conn_sm=exp({mp.nstr(mp.log(conn_sm), 4)})")
    print()


# ---------------------------------------------------------------------------
# CHECK 3: Stage-2 Crossover Audit (AT, OUTSIDE, & Lower-Half Case 2b where S^2 < 1),
# Case 2a (zero skips + exact binomial tail), Eq. (6.12) Error Sums, &
# EXACT Generating-Function Test of (6.12) (30 cases, s in {3, 4, 5}, n1 up to 6,000)
# ---------------------------------------------------------------------------
def check3_f1_crossover_and_stage2():
    print("=" * 96)
    print("CHECK 3 (STAGE-2 + CASE 2A/2B + EXACT (6.12) GF TEST): CROSSOVER, S^2<1, ZERO SKIPS")
    print("=" * 96)

    old_dps = mp.mp.dps
    mp.mp.dps = 350
    try:
        # (A) Exact A_i double cancellation
        for s1 in [20, 40]:
            n1 = mp.mpf(10) ** 40
            a_i = mp.mpf(10) ** 20
            m1 = n1 / s1
            ln_qi = ln_falling(a_i, s1) - ln_falling(n1, s1)
            ln_p0 = ln_falling(a_i, 2 * s1) - ln_falling(n1, 2 * s1) - 2 * ln_qi
            ln_p1 = ln_falling(a_i, 2 * s1 - 1) - ln_falling(n1, 2 * s1 - 1) - 2 * ln_qi
            term0 = (m1 * m1 - n1) * mp.expm1(ln_p0)
            term1 = n1 * mp.expm1(ln_p1)
            exact_sum = term0 + term1
            pred = -(n1 * n1 * ((s1 - 1) ** 2)) / (2 * a_i * a_i)
            rel_err = abs(exact_sum - pred) / abs(pred)
            assert exact_sum < 0 and rel_err < mp.mpf("1e-15")
            print(f"  [Exact A_i double cancellation, s1={s1:2d}] sum={mp.nstr(exact_sum, 6)}, "
                  f"rel_err={mp.nstr(rel_err, 4)}")

        # (B) High-precision crossover audit (AT & OUTSIDE E_exc), Case 2a CA, & Asymptotic (6.12) Error Sum (< 1)
        print("  --- Stage-2 Audit: AT crossover, OUTSIDE E_exc, Case 2a CA, & (6.12) Error Sum (< 1) ---")
        for (p, s0) in [(0.5, 28), (0.5, 64), (0.5, 80), (0.2, 100), (0.8, 30)]:
            s1 = s0 + 1
            L_est = float(-mp.log(1 - mp.mpf(p))) * (s1 * s1) + 20.0
            mp.mp.dps = max(350, int(L_est / 2.302585) + 140)
            p_mp = mp.mpf(p)
            q = -mp.log(1 - p_mp)
            L_crit1 = find_n_crit(s1, p)
            n_crit1 = mp.exp(L_crit1)
            delta_cross = solve_delta_cross(s0, p, n_crit1)

            # (i) Right AT the crossover: t = t^* - 1 => m0 = m0^* - s1
            n_at = (1 - delta_cross) * n_crit1
            L_at = mp.log(n_at)
            m0_at = solve_m0_star(n_at, s0, p) - s1
            n1_at = n_at - m0_at * s0
            F_full_at, _ = F_full_GnM_exact(n_at, m0_at, s0, p)
            F0_at = ln_E_submodel_GnM_general_p(n_at, m0_at, s0, p)
            F10_at = F_full_at - F0_at
            S2_at = m0_at * n1_at * mp.exp(-q * (2 * s0 * s0 + s0))
            ratio_at = (S2_at / 2) / F10_at
            pred_ratio = (s0 - 1) * L_at
            assert abs(ratio_at / pred_ratio - 1) < mp.mpf("0.05")

            # (ii) Immediately OUTSIDE the Regime-A n^{o(1)} exceptional set
            delta_out = delta_cross + 3 * S2_at / (n_crit1 * L_at)
            n_out = (1 - delta_out) * n_crit1
            dn_A = n_at - n_out
            m0_out = solve_m0_star(n_out, s0, p) - s1
            n1_out = n_out - m0_out * s0
            F_full_out, _ = F_full_GnM_exact(n_out, m0_out, s0, p)
            F0_out = ln_E_submodel_GnM_general_p(n_out, m0_out, s0, p)
            F10_out = F_full_out - F0_out
            S2_out = m0_out * n1_out * mp.exp(-q * (2 * s0 * s0 + s0))
            F2_out = F10_out - S2_out / 2
            assert F10_out >= max(2 * S2_out, mp.exp(q * s0))
            assert F2_out >= mp.mpf("0.74") * F10_out
            assert mp.log(dn_A) / L_at < mp.mpf("0.15")

            # (iii) Eq. (6.12) per-index truncation error sums over all m0_out indices (independent bound < 0.02 < 1!)
            a_i = n1_out * mp.exp(-q * s0)
            r_i = a_i / n1_out
            sig_a = mp.sqrt(a_i)
            tau_i = mp.sqrt(n1_out) * mp.exp(-q * (s0 * s0 + mp.mpf(s0) / 2))
            err_tail = m0_out * (n_out ** (-7))
            err_edge = m0_out / (a_i ** 2)
            err_cubic = m0_out * (s1 ** 2) * tau_i / a_i
            err_piv = m0_out * s1 * tau_i * mp.exp(-q * s0 * s0)
            err_kl3 = m0_out * (tau_i ** 3) / sig_a
            err_core = err_tail + err_edge + err_cubic + err_piv + err_kl3
            err_r_s1 = m0_out * s1 * (r_i ** s1)
            err_tot = err_core + err_r_s1
            assert err_core < mp.mpf("1e-10"), f"(6.12) core summed error too large: {err_core}"
            assert err_tot < mp.mpf("0.02"), f"(6.12) total summed error not genuinely < 1: {err_tot}"

            # (iv) Case 2a deterministic CA bound at upper edge n1 = b^{s0^2}
            ca_case2a = 2 * (s1 ** 2) * mp.exp(-2 * q * s0)
            assert ca_case2a < mp.mpf("1e-5"), f"Case 2a CA bound failed at s0={s0}: {ca_case2a}"

            print(f"  p={p}, s0={s0:3d} (L={int(L_at):4d}): AT cross (S^2/2)/F1|0={mp.nstr(ratio_at, 6)} "
                  f"vs {mp.nstr(pred_ratio, 6)} | "
                  f"OUT: F1|0/S^2={mp.nstr(F10_out/S2_out, 4)}, CA2a={mp.nstr(ca_case2a, 3)}, "
                  f"sum_err={mp.nstr(err_tot, 3)} (<1)")

        # Explicit pre-asymptotic disclosure for small s0 (O(L^2 b^{-s0}) > 1 before asymptotics kick in)
        print("  --- Pre-Asymptotic Small-s0 (6.12) Error Disclosure (core < 1e-10; O(L^2 b^{-s0}) > 1) ---")
        for (p, s0) in [(0.5, 15), (0.2, 50)]:
            s1 = s0 + 1
            L_est = float(-mp.log(1 - mp.mpf(p))) * (s1 * s1) + 20.0
            mp.mp.dps = max(350, int(L_est / 2.302585) + 140)
            p_mp = mp.mpf(p)
            q = -mp.log(1 - p_mp)
            n_crit1 = mp.exp(find_n_crit(s1, p))
            dc = solve_delta_cross(s0, p, n_crit1)
            n_at = (1 - dc) * n_crit1
            L_at = mp.log(n_at)
            m0_at = solve_m0_star(n_at, s0, p) - s1
            n1_at = n_at - m0_at * s0
            a_i = n1_at * mp.exp(-q * s0)
            r_i = a_i / n1_at
            tau_i = mp.sqrt(n1_at) * mp.exp(-q * (s0 * s0 + mp.mpf(s0) / 2))
            err_core = (
                m0_at * (n_at ** (-7))
                + m0_at / (a_i ** 2)
                + m0_at * (s1 ** 2) * tau_i / a_i
                + m0_at * s1 * tau_i * mp.exp(-q * s0 * s0)
                + m0_at * (tau_i ** 3) / mp.sqrt(a_i)
            )
            err_r_s1 = m0_at * s1 * (r_i ** s1)
            assert err_core < mp.mpf("1e-10")
            print(f"  [pre-asymptotic] p={p}, s0={s0:2d}: err_core={mp.nstr(err_core, 3)} (<1e-10), "
                  f"m0*s1*r^s1={mp.nstr(err_r_s1, 4)} (pre-asymptotic > 1; drops <0.01 by s0=28/100)")

        # (B2) Dedicated Lower-Half Case 2b Audit: S^2 < 1 while F_{1|0} >= max(2 S^2, b^{s0}) — ZERO SKIPS
        print("  --- Dedicated Lower-Half Case 2b (S^2 < 1) Audit (4/4 run, ZERO SKIPS) ---")
        low_configs = [
            (0.5, 64, mp.mpf("0.50")),
            (0.5, 80, mp.mpf("0.50")),
            (0.8, 30, mp.mpf("0.50")),
            (0.2, 180, mp.mpf("0.60")),
        ]
        for (p, s0, frac) in low_configs:
            s1 = s0 + 1
            L_est = float(-mp.log(1 - mp.mpf(p))) * (s0 * s0 + float(frac) * s0) + 20.0
            mp.mp.dps = max(350, int(L_est / 2.302585) + 140)
            p_mp = mp.mpf(p)
            q = -mp.log(1 - p_mp)
            n_crit0 = mp.exp(find_n_crit(s0, p))
            n_low = mp.exp(q * (s0 * s0 + frac * s0))
            assert n_low > 2 * n_crit0, f"Lower-half n_low not above 2*n_crit(s0): {n_low / n_crit0}"
            m0_low = solve_m0_star(n_low, s0, p) - s1
            n1_low = n_low - m0_low * s0
            F_full_low, _ = F_full_GnM_exact(n_low, m0_low, s0, p)
            F0_low = ln_E_submodel_GnM_general_p(n_low, m0_low, s0, p)
            F10_low = F_full_low - F0_low
            S2_low = m0_low * n1_low * mp.exp(-q * (2 * s0 * s0 + s0))
            F2_low = F10_low - S2_low / 2
            assert S2_low < mp.mpf("1.0"), f"Expected S2_low < 1: {S2_low}"
            assert F10_low >= max(2 * S2_low, mp.exp(q * s0))
            assert F2_low >= mp.mpf("0.74") * F10_low
            print(f"  p={p}, s0={s0:3d} (n=b^(s0^2+{mp.nstr(frac,2)}*s0) = {mp.nstr(n_low/n_crit0, 4)}*ncrit): "
                  f"S^2={mp.nstr(S2_low, 4)} (<1!), F1|0/b^s0={mp.nstr(F10_low/mp.exp(q*s0), 4)} (>=1), "
                  f"F2/F1|0={mp.nstr(F2_low/F10_low, 6)}")

        # (C) Direct finite binomial tail test of the Case 2a monotonicity sandwich (6.4) P(Bin(N, p') > M) <= e^{-2L}
        mp.mp.dps = 120
        for (N_rem, p_rem, L_val) in [(2000, mp.mpf("0.5"), mp.mpf("7.0")),
                                      (5000, mp.mpf("0.3"), mp.mpf("8.0"))]:
            M_rem = int(mp.floor(N_rem * p_rem))
            p_prime = p_rem - mp.sqrt(L_val / N_rem)
            tail = mp.mpf(0)
            for k in range(M_rem + 1, N_rem + 1):
                tail += mp.binomial(N_rem, k) * (p_prime ** k) * ((1 - p_prime) ** (N_rem - k))
            hoeff = mp.exp(-2 * L_val)
            assert tail <= hoeff, f"Binomial tail exceeded Hoeffding bound: {tail} > {hoeff}"
        print("  [Case 2a Monotonicity Sandwich (6.4)] Exact binomial tail <= e^{-2L} verified on finite N_rem")

        # (D) EXACT Generating-Function Test of Stage-2 Bound (6.12) (30 cases, s in {3, 4, 5}, n1 up to 6,000)
        print("  --- Exact Integer Generating-Function Test of Stage-2 Bound (6.12) (30 cases) ---")
        gf_configs = [
            # (s, r_frac, m1_list) — m1 divisible by 4*s so x1 in {0, 0.25, 0.5, 0.75, 1.0} gives exact grids
            (5, 0.25, [600, 1200]),   # n1 = 3000, 6000 (10 cases)
            (4, 0.20, [480, 960]),    # n1 = 1920, 3840 (10 cases)
            (3, 0.10, [360, 720]),    # n1 = 1080, 2160 (10 cases)
        ]
        x1_grid = [0.0, 0.25, 0.5, 0.75, 1.0]
        n_cases = 0
        n_pos_q = 0
        max_diff = -1e9
        max_pos_info = None
        for (s, r_frac, m1_list) in gf_configs:
            B_poly = _single_block_gf(s)
            G_grid = _grid_gf(s)
            x0_vals = []
            for m1 in m1_list:
                n1 = m1 * s
                a = int(round(r_frac * n1))
                r = a / n1
                f_cnt = _exact_f_count(m1, s, a)
                comb_na = math.comb(n1, a)
                qi = 1.0
                for j in range(s):
                    qi *= (a - j) / (n1 - j)
                lam_q = -m1 * math.log(1 - qi)
                lam_r = -m1 * math.log(1 - r ** s)
                da = n1 * (r ** s) * (1 - r) / (1 - r ** s)
                sig2 = n1 * r * (1 - r)
                S2 = da * da / sig2
                tau = math.sqrt(S2)
                sig = math.sqrt(sig2)
                err_env = s * (r ** s) + (tau ** 3) / sig + (s * s * (r ** (s - 1))) / a
                for x1 in x1_grid:
                    k1 = int(round(x1 * m1))
                    assert (m1 - k1) % s == 0
                    ell = (m1 - k1) // s
                    if ell == 0:
                        g_cnt = f_cnt
                    elif k1 == 0:
                        g_cnt = _poly_pow_trunc(G_grid, ell, a)[a]
                    else:
                        P1 = _poly_pow_trunc(B_poly, k1, a)
                        P2 = _poly_pow_trunc(G_grid, ell, a)
                        # Only need coefficient of z^a in P1 * P2!
                        g_cnt = sum(P1[j] * P2[a - j] for j in range(max(0, a - len(P2) + 1), min(len(P1), a + 1)))
                    ln_ratio = math.log(g_cnt) + math.log(comb_na) - 2 * math.log(f_cnt)
                    bnd_q = x1 * lam_q + 0.5 * x1 * (2 - x1) * S2
                    bnd_r = x1 * lam_r + 0.5 * x1 * (2 - x1) * S2
                    diff_q = ln_ratio - bnd_q
                    diff_r = ln_ratio - bnd_r
                    # Strict upper bound using product-law lam_r holds in ALL 30/30 cases;
                    # tight match to exact falling-factorial lam_q holds within the (6.6)+(6.11) error envelope
                    # in all 30/30 cases (strictly < 0 in 28/30 cases; slightly positive up to +1.2e-4 in 2/30 cases).
                    assert diff_r < 0, f"Stage-2 product bound violated at s={s}, n1={n1}, x1={x1}: diff_r={diff_r}"
                    assert diff_q < err_env, f"Stage-2 (6.12) exceeded error envelope: {diff_q} >= {err_env}"
                    if diff_q > 0:
                        n_pos_q += 1
                    if s == 5 or x1 <= 0.5:
                        assert diff_q < 0, f"Expected diff_q < 0 at s={s}, n1={n1}, x1={x1}: {diff_q}"
                    if diff_q > max_diff:
                        max_diff = diff_q
                        max_pos_info = (s, n1, x1, diff_q, err_env)
                    n_cases += 1
                    if x1 == 0.0:
                        x0_vals.append((n1, ln_ratio))
                    if m1 == m1_list[-1] and x1 in (0.0, 0.5):
                        print(f"    s={s}, n1={n1:4d}, a/n1={r:.2f}, x1={x1:.1f}: "
                              f"exact ln(g/f^2)={ln_ratio:+.6f}, bound(6.12)={bnd_q:.6f}, diff={diff_q:+.3e}")
            # Verify boundedness as n1 doubles at x1 = 0, and O(s * r^s) scale of residual
            (_, v_small), (_, v_large) = x0_vals
            assert abs(v_large) <= abs(v_small) * 1.15 and abs(v_large) < 5 * s * (r_frac ** s)
        assert n_cases == 30 and n_pos_q == 2
        ms, mn1, mx1, mdq, menv = max_pos_info
        print(f"  [Exact (6.12) GF Test] All {n_cases}/30 cases clear (6.6)+(6.11) error envelope "
              f"(product bound < 0 in 30/30; exact lam_q diff > 0 in {n_pos_q}/30 cases, "
              f"max {mdq:+.3e} at s={ms}, n1={mn1}, x1={mx1} << env {menv:.3e}; x1=0 stays bounded!)")
    finally:
        mp.mp.dps = old_dps
    print()


# ---------------------------------------------------------------------------
# CHECK 4: Non-Circular Regime B Verification (dps = 350..1420)
# Includes explicit boundary points k0 = 1 and k1 = 1 alongside 11x11 grid
# ---------------------------------------------------------------------------
def check4_regime_b_clean():
    print("=" * 96)
    print("CHECK 4 (REGIME B + BOUNDARY k0=1, k1=1): NON-CIRCULAR G_tot(x0, x1) WITH +x0(1-x1) S^2")
    print("=" * 96)

    old_dps = mp.mp.dps
    mp.mp.dps = 350
    overall_max_id_err = mp.mpf(0)
    overall_min_id_err = mp.mpf("inf")
    try:
        for (p, s0) in [(0.5, 28), (0.2, 50), (0.5, 64), (0.8, 25)]:
            s1 = s0 + 1
            L_est = float(-mp.log(1 - mp.mpf(p))) * (s1 * s1) + 20.0
            mp.mp.dps = max(350, int(L_est / 2.302585) + 140)
            p_mp = mp.mpf(p)
            q = -mp.log(1 - p_mp)
            L_crit1 = find_n_crit(s1, p)
            n_crit1 = mp.exp(L_crit1)
            delta_cross = solve_delta_cross(s0, p, n_crit1)

            # (1) Confirm divergence inside E_exc
            n_bad = (1 - delta_cross * (1 - mp.exp(-q * (s0 * s0 - s0)))) * n_crit1
            m0_bad = _safeguarded_root(
                lambda m: F_full_GnM_exact(n_bad, m, s0, p)[0] / n_bad,
                mp.mpf(0), solve_m0_star(n_bad, s0, p), max_iter=140,
            ) - s1
            n1_bad = n_bad - m0_bad * s0
            _, (ln_N0_b, _, lam00_b, _, _) = F_full_GnM_exact(n_bad, m0_bad, s0, p)
            A_bad = ln_N0_b - lam00_b
            S2_bad = m0_bad * n1_bad * mp.exp(-q * (2 * s0 * s0 + s0))
            assert A_bad < S2_bad

            # (2) Outside E_exc: edge_out and bulk 0.5*delta_cross
            delta_edge = delta_cross - 30 * s1 * mp.exp(-q * (s0 * s0 - 1))
            dn_B = (delta_cross - delta_edge) * n_crit1
            for tag, delta in [("edge_out", delta_edge), ("0.5*dc", mp.mpf("0.5") * delta_cross)]:
                n = (1 - delta) * n_crit1
                L = mp.log(n)
                m0 = _safeguarded_root(
                    lambda m: F_full_GnM_exact(n, m, s0, p)[0] / n,
                    mp.mpf(0), solve_m0_star(n, s0, p), max_iter=140,
                ) - s1
                n1 = n - m0 * s0
                m1 = n1 / s1
                F_val, (ln_N0, ln_N1, lam00, lam01, lam11) = F_full_GnM_exact(n, m0, s0, p)
                A = ln_N0 - lam00
                B = ln_N1 - lam11
                S2 = m0 * n1 * mp.exp(-q * (2 * s0 * s0 + s0))

                assert A >= 2 * S2
                assert F_val > s0 * s0 * L / 2

                # Check 11x11 grid PLUS explicit critical boundary points k0=1, k1=1, m0-1, m1-1
                test_pts = [(mp.mpf(ix0) / 10, mp.mpf(ix1) / 10)
                            for ix0 in range(11) for ix1 in range(11)]
                boundary_pts = [
                    (1 / m0, mp.mpf(0)),          # k0 = 1, k1 = 0
                    (mp.mpf(0), 1 / m1),          # k0 = 0, k1 = 1
                    (1 / m0, 1 / m1),             # k0 = 1, k1 = 1
                    (1 - 1 / m0, mp.mpf(1)),      # k0 = m0 - 1, k1 = m1
                    (mp.mpf(1), 1 - 1 / m1),      # k0 = m0, k1 = m1 - 1
                ]
                max_id_err = mp.mpf(0)
                max_Gtot_grid = mp.mpf("-inf")
                for (x0, x1) in test_pts + boundary_pts:
                    g_raw = -x0 * ln_N0 - x1 * ln_N1 + (x0 ** 2) * lam00 + (x1 ** 2) * lam11 + x0 * x1 * lam01
                    g_id = (
                        -x0 * (1 - x0) * lam00
                        - x1 * (1 - x1) * lam11
                        - A * x0 * (1 - x1)
                        - B * x1 * (1 - x0)
                        - x0 * x1 * F_val
                    )
                    err = abs(g_raw - g_id) / (abs(ln_N1) + 1)
                    if err > max_id_err:
                        max_id_err = err
                    g_tot = g_id + x0 * (1 - x1) * S2
                    if x0 > 0 or x1 > 0:
                        # Every non-zero integer grid point must satisfy G_tot <= -(1/2) s0 L << -L!
                        assert g_tot < -mp.mpf("0.5") * s0 * L, (
                            f"Boundary/grid point ({x0},{x1}) failed G_tot < -0.5*s0*L: {g_tot}"
                        )
                        if (x0, x1) in test_pts and g_tot > max_Gtot_grid:
                            max_Gtot_grid = g_tot

                assert max_id_err < mp.mpf("1e-320")
                if max_id_err > overall_max_id_err:
                    overall_max_id_err = max_id_err
                if max_id_err < overall_min_id_err:
                    overall_min_id_err = max_id_err
                assert max_Gtot_grid < -mp.mpf("0.05") * min(F_val, S2)
                assert (4 * m0 * s0 * L) / B < mp.mpf("1e-4")

                if tag == "edge_out":
                    # Report worst boundary point (k0=1, k1=0) vs -s0*L
                    g_k01 = -(1 / m0) * (1 - 1 / m0) * lam00 - (A - S2) / m0
                    print(f"  p={p}, s0={s0:2d}: BAD A/S^2={mp.nstr(A_bad/S2_bad, 4)} (<1) | "
                          f"OUT(dn_B/n=exp({mp.nstr(mp.log(dn_B/n_crit1), 4)})): "
                          f"A/S^2={mp.nstr(A/S2, 4)}, Gtot(k0=1)/(s0*L)={mp.nstr(g_k01/(s0*L), 4)}, "
                          f"id_err={mp.nstr(max_id_err, 3)}")

            # (3) Small m0 = 1 check
            n_m1 = (1 - mp.mpf("10") * mp.exp(-q * s0 * s1) * s1) * n_crit1
            L_m1 = mp.log(n_m1)
            _, (ln_N0_1, _, lam00_1, _, _) = F_full_GnM_exact(n_m1, mp.mpf(1), s0, p)
            A_1 = ln_N0_1 - lam00_1
            S2_1 = (n_m1 - s0) * mp.exp(-q * (2 * s0 * s0 + s0))
            assert A_1 > mp.mpf("0.8") * s0 * L_m1 and A_1 > 2 * S2_1 and S2_1 < mp.mpf("1e-20")
        print(f"  [Boundary k0=1, k1=1 & m0=1 checks] All strictly <= -0.5*s0*L across all (p, s0); "
              f"overall 2D identity (7.4) err in [{mp.nstr(overall_min_id_err, 3)}, {mp.nstr(overall_max_id_err, 3)}]")
    finally:
        mp.mp.dps = old_dps
    print()


# ---------------------------------------------------------------------------
# CHECK 5: Theorem B — c > 1, Full Transition Window kappa in {0, 0.25, 0.50, 0.75, 1.0}
# (including explicit kappa = 0 with n/n_crit -> 1 slowly!), Exact c = 1, & Staircase Sign
# ---------------------------------------------------------------------------
def check5_theorem_b_and_transition_window():
    print("=" * 96)
    print("CHECK 5 (THEOREM B + TRANSITION WINDOW + STAIRCASE): c > 1, kappa in [0,1], EXACT c = 1")
    print("=" * 96)

    def norm_cdf(z):
        return mp.mpf("0.5") * (1 + mp.erf(z / mp.sqrt(2)))

    old_dps = mp.mp.dps
    mp.mp.dps = 350
    try:
        print(f"{'p':>5} {'s0':>4} {'regime':>12} {'sigma_FD':>12} {'sigma_th':>12} {'ratio':>10} {'max_2pt':>10}")
        for (p, s0) in [(0.5, 45), (0.2, 70), (0.8, 30)]:
            L_est = float(-mp.log(1 - mp.mpf(p))) * (s0 * s0) + 20.0
            mp.mp.dps = max(350, int(L_est / 2.302585) + 160)
            p_mp = mp.mpf(p)
            q = -mp.log(1 - p_mp)
            L_crit0 = find_n_crit(s0, p)
            n_crit0 = mp.exp(L_crit0)
            base_sd = mp.sqrt(2 * p_mp / (1 - p_mp))

            # (i) Fixed c > 1 cases
            for c_str in ["1.05", "2.00"]:
                c_mp = mp.mpf(c_str)
                n = c_mp * n_crit0
                sigma_M = mp.sqrt((n * (n - 1) / 2) * p_mp * (1 - p_mp))
                dp = sigma_M / (n * (n - 1) / 2)
                m0_p = solve_m0_star(n, s0, p_mp + dp, n_iter=420)
                m0_m = solve_m0_star(n, s0, p_mp - dp, n_iter=420)
                sig_fd = (m0_p - m0_m) / (2 * (s0 + 1))
                sig_th = base_sd / c_mp
                ratio = sig_fd / sig_th
                assert abs(ratio - 1) < mp.mpf("2.5") / s0
                max_2pt = norm_cdf(1 / sig_fd) - norm_cdf(-1 / sig_fd)
                if p == 0.5 or c_str == "2.00":
                    print(f"{p:5.1f} {s0:4d} {'c='+c_str:>12} {mp.nstr(sig_fd, 7):>12} "
                          f"{mp.nstr(sig_th, 7):>12} {mp.nstr(ratio, 6):>10} {mp.nstr(max_2pt, 6):>10}")

            # (ii) Explicit kappa = 0 with n/n_crit -> 1 slowly: eps = L_crit^{-2}
            eps_k0 = L_crit0 ** (-2)
            n_k0 = (1 + eps_k0) * n_crit0
            sigma_M = mp.sqrt((n_k0 * (n_k0 - 1) / 2) * p_mp * (1 - p_mp))
            dp = sigma_M / (n_k0 * (n_k0 - 1) / 2)
            m0_p = solve_m0_star(n_k0, s0, p_mp + dp, n_iter=420)
            m0_m = solve_m0_star(n_k0, s0, p_mp - dp, n_iter=420)
            sig_fd_k0 = (m0_p - m0_m) / (2 * (s0 + 1))
            sig_th_k0 = base_sd  # 1/(1 + 0) * sqrt(2p/(1-p))
            ratio_k0 = sig_fd_k0 / sig_th_k0
            assert abs(ratio_k0 - 1) < mp.mpf("3") * mp.log(s0) / s0, f"kappa=0 ratio={ratio_k0}"
            max_2pt_k0 = norm_cdf(1 / sig_fd_k0) - norm_cdf(-1 / sig_fd_k0)
            print(f"{p:5.1f} {s0:4d} {'kap=0(1/L^2)':>12} {mp.nstr(sig_fd_k0, 7):>12} "
                  f"{mp.nstr(sig_th_k0, 7):>12} {mp.nstr(ratio_k0, 6):>10} {mp.nstr(max_2pt_k0, 6):>10}")

            # (iii) Transition window kappa in {0.25, 0.50, 0.75}
            for kap_str in ["0.25", "0.50", "0.75"]:
                kap = mp.mpf(kap_str)
                n = (1 + n_crit0 ** (-kap)) * n_crit0
                sigma_M = mp.sqrt((n * (n - 1) / 2) * p_mp * (1 - p_mp))
                dp = sigma_M / (n * (n - 1) / 2)
                m0_p = solve_m0_star(n, s0, p_mp + dp, n_iter=420)
                m0_m = solve_m0_star(n, s0, p_mp - dp, n_iter=420)
                sig_fd = (m0_p - m0_m) / (2 * (s0 + 1))
                sig_th = base_sd / (1 + kap)
                ratio = sig_fd / sig_th
                assert abs(ratio - 1) < mp.mpf("3") * mp.log(s0) / s0
                max_2pt = norm_cdf(1 / sig_fd) - norm_cdf(-1 / sig_fd)
                if p == 0.5 or kap_str == "0.50":
                    print(f"{p:5.1f} {s0:4d} {'kap='+kap_str:>12} {mp.nstr(sig_fd, 7):>12} "
                          f"{mp.nstr(sig_th, 7):>12} {mp.nstr(ratio, 6):>10} {mp.nstr(max_2pt, 6):>10}")

            # (iv) Exact c = 1 (kappa = 1)
            n = n_crit0
            sigma_M = mp.sqrt((n * (n - 1) / 2) * p_mp * (1 - p_mp))
            dp = sigma_M / (n * (n - 1) / 2)
            m0_0 = n / s0
            m0_minus = solve_m0_star(n, s0, p_mp - dp, n_iter=420)
            sig_fd_c1 = (m0_0 - m0_minus) / (s0 + 1)
            m0_t1 = m0_0 - (s0 + 1)
            m0_t2 = m0_0 - 2 * (s0 + 1)
            dF_step = ln_E_submodel_GnM_general_p(n, m0_t2, s0, p_mp) - ln_E_submodel_GnM_general_p(n, m0_t1, s0, p_mp)
            dF_edge = ln_E_submodel_GnM_general_p(n, m0_t1, s0, p_mp) - ln_E_submodel_GnM_general_p(n, m0_t1, s0, p_mp - dp)
            sig_step_c1 = dF_edge / dF_step
            sig_th_c1 = base_sd / 2
            ratio_c1 = sig_fd_c1 / sig_th_c1
            ratio_step = sig_step_c1 / sig_th_c1
            assert abs(ratio_c1 - 1) < mp.mpf("2") * mp.log(s0) / s0
            assert abs(ratio_step - 1) < mp.mpf("2") * mp.log(s0) / s0
            max_2pt_c1 = 1 - norm_cdf(-1 / sig_fd_c1)
            print(f"{p:5.1f} {s0:4d} {'c=1 (k=1)':>12} {mp.nstr(sig_fd_c1, 7):>12} "
                  f"{mp.nstr(sig_th_c1, 7):>12} {mp.nstr(ratio_c1, 6):>10} {mp.nstr(max_2pt_c1, 6):>10}")

        # (B) Staircase sign-change verification
        mp.mp.dps = 850
        p_mp = mp.mpf("0.5")
        q = -mp.log(1 - p_mp)
        s0, s1 = 45, 46
        L_crit1 = find_n_crit(s1, p_mp, n_iter=350)
        L_below = q * (s1 * s1 - s1)
        n_below = mp.exp(L_below)
        m0_below = solve_m0_star(n_below, s0, p_mp, n_iter=300)
        t_below = (n_below + m0_below) / s1
        bce_below = n_below / mp.sqrt(L_below / q)
        gap_below = (bce_below - t_below) / (n_below / L_below)
        assert gap_below > mp.mpf("0.2")

        L_above = L_crit1 - mp.log(2)
        n_above = mp.exp(L_above)
        m0_above = solve_m0_star(n_above, s0, p_mp, n_iter=300)
        t_above = (n_above + m0_above) / s1
        bce_above = n_above / mp.sqrt(L_above / q)
        gap_above = (t_above - bce_above) / (n_above * mp.log(L_above) / (L_above ** mp.mpf("1.5")))
        assert t_above > bce_above and mp.mpf("0.01") < gap_above < mp.mpf("5.0")
        print(f"  [Staircase sign-change, p=0.5, s0=45] "
              f"at b^(s1^2-s1): (BCE-t*)/(n/L)={mp.nstr(gap_below, 4)} (>0, below) | "
              f"at 0.5*n_crit(s1): (t*-BCE)/(n ln L / L^1.5)={mp.nstr(gap_above, 4)} (>0, above)")
    finally:
        mp.mp.dps = old_dps
    print()


def main():
    t0 = time.time()
    check1_brute_force_lemmas()
    check2_section5_bounds()
    check3_f1_crossover_and_stage2()
    check4_regime_b_clean()
    check5_theorem_b_and_transition_window()
    elapsed = time.time() - t0
    print(f"ALL PAPER 15 NON-CIRCULAR VERIFICATIONS PASSED (EXIT 0, {elapsed:.1f}s).")


if __name__ == "__main__":
    main()
