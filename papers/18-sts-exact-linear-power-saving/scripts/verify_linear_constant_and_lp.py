"""STS Exact Linear Term & Power Saving — Verification Script 1:
Exact symbolic linear constant, high-precision Stirling ledger (H ~ n^0.4295),
Eulerian factor identity, exact rational LP optimum 6/7 (dual (1,2,4)/7),
concrete 43/50 wide-margin budget, auxiliary r^{-3/2}-sensitivity 10/11
LP budget (dual (1,2,8)/11), automated parser for Table 3 of paper.tex, and
finite structural checks (Gamma identity, K_k box K_w eigenspaces, Sinkhorn
endpoint identity, and STS(19) fixed-point-free bijections).

Run with: python3 -B -W error verify_linear_constant_and_lp.py
"""
from fractions import Fraction as F
from pathlib import Path
import math
import re
import mpmath as mp
import numpy as np
import sympy as sp


def verify_symbolic_linear_constant():
    t = sp.Symbol("t", positive=True)
    f = (t - sp.log(1 + t)) / 2 - t**2 / 12
    # 1. Derivative identity: 6 f'(t) = 3t/(1+t) - t
    deriv_diff = sp.simplify(6 * sp.diff(f, t) - (3 * t / (1 + t) - t))
    assert deriv_diff == 0, f"Derivative mismatch: {deriv_diff}"

    # 2. Endpoint value f(1) = 5/12 - (log 2)/2
    f1 = sp.simplify(f.subs(t, 1))
    assert sp.simplify(f1 - (sp.Rational(5, 12) - sp.log(2) / 2)) == 0

    # 3. Exact linear constant: log 2 - 1/3 + f(1) = 1/12 + (log 2)/2
    c_lhs = sp.simplify(sp.log(2) - sp.Rational(1, 3) + f1)
    c_exact = sp.Rational(1, 12) + sp.log(2) / 2
    assert sp.simplify(c_lhs - c_exact) == 0, f"Linear constant mismatch: {c_lhs} vs {c_exact}"

    # 4. Exact Eulerian orientation + bipartite matching identity for s = 1..30
    def g_exact(r):
        return sp.log(sp.factorial(r)) - sp.Rational(r, 2) * sp.log(r)

    for s in range(1, 31):
        lhs = sp.log(sp.factorial(2 * s) / (2**s * sp.factorial(s) ** 2)) + 2 * g_exact(s)
        rhs = g_exact(2 * s)
        assert sp.simplify(sp.expand_log(lhs - rhs, force=True)) == 0, f"Failed at s={s}"

    # 5. Numerical high-precision Stirling + host-shift ledger up to n = 10^120 + 3 at H ~ n^0.4295
    mp.mp.dps = 440
    c_mp = mp.mpf(1) / 12 + mp.log(2) / 2
    slopes = []
    for exp_k in (18, 36, 54, 120):
        n = 10**exp_k + 3
        H = int(mp.power(n, mp.mpf("0.4295"))) // 6 * 6 + 1
        N = n - H
        L = N - 1
        B = mp.mpf(N) * L / 6
        assert (N * (L - H)) % 6 == 0
        I = N * (L - H) // 6
        p = mp.mpf(H) / L
        t_val = 1 - p
        lg, ln = mp.loggamma, mp.log
        M_I = I * ln(B * (N - 2)) - lg(I + 1) + 3 * (lg(B + 1) - lg(B - I + 1) - I * ln(B))
        M_approx = (
            I * (ln(N - 2) - 2 - ln(t_val))
            - N * H * ln(p) / 2
            - ln(2 * mp.pi * I) / 2
            - 3 * ln(p) / 2
        )
        assert abs(M_I - M_approx) < mp.mpf(5) / (N * H)
        f_t = (t_val - ln(1 + t_val)) / 2 - t_val**2 / 12
        ledger = M_I + N * (f_t + ln(2) - ln(2 * mp.pi * H) / 2 + lg(H + 1) - H * ln(H) / 2)
        L_n = mp.mpf(n * (n - 1) // 6) * (ln(n) - 2)
        slope = (ledger - L_n) / n
        slopes.append((exp_k, mp.nstr(slope, 15)))
        if exp_k == 120:
            adj_slope = (ledger + mp.mpf(H * (H - 1) // 6) * (ln(n) - 2) - L_n) / n
            assert abs(slope - c_mp) < mp.mpf("1e-10")
            assert abs(adj_slope - c_mp) < mp.mpf("1e-14")

    print(f"[PASS] Symbolic linear constant c = 1/12 + (log 2)/2 = {float(c_exact):.15f}")
    print("[PASS] Eulerian/bipartite identity log((2s)!/(2^s s!^2)) + 2g(s) = g(2s) for s=1..30")
    print(f"[PASS] High-precision Stirling ledger slopes (H ~ n^0.4295): {slopes}")


def budget_rows_m2(alpha, sigma, delta, xi, beta):
    """Exact rational/symbolic exponents for all 13 error terms (6/7 + eps main budget)."""
    half = sp.Rational(1, 2) if isinstance(alpha, sp.Basic) else F(1, 2)
    three_halves = sp.Rational(3, 2) if isinstance(alpha, sp.Basic) else F(3, 2)
    return {
        "reserve_and_patterns": 2 * alpha,
        "dense_dyadic_sum": half + 2 * beta,
        "sparse_ratio_h": 1 - alpha / 2,
        "sparse_ratio_p": 1 - beta,
        "first_and_last_pins": 1 - xi,
        "middle_pins_1": 1 - alpha / 2,
        "middle_pins_2": half + alpha / 2,
        "middle_pins_3": three_halves * alpha,
        "two_color_groups": 1 + 2 * sigma - alpha,
        "middle_matchings_s": 1 - sigma,
        "middle_matchings_H": 1 - alpha,
        "peeling_lower_bound": 1 - delta,
        "oriented_factors_charge": 1 + delta - alpha,
    }


def budget_rows_m1(alpha, sigma, delta, xi, beta):
    """Exact rational/symbolic exponents for the conditional 10/11 + eps LP budget."""
    rows = budget_rows_m2(alpha, sigma, delta, xi, beta)
    rows["middle_matchings_s"] = 1 - sigma / 2
    rows["middle_matchings_H"] = 1 - alpha / 2
    rows["peeling_lower_bound"] = 1 - delta / 2
    return rows


CYCLE_KEYS = (
    "two_color_groups",
    "middle_matchings_s",
    "middle_matchings_H",
    "peeling_lower_bound",
    "oriented_factors_charge",
)


def verify_printed_budget(family_m2, concrete_43_50):
    """Parse Table 3 directly from paper.tex and verify all 13 rows x 2 numeric/affine columns (26 cells)."""

    def rounded(q):
        units = int(10000 * q + F(1, 2))
        return f"{units // 10000}.{units % 10000:04d}"

    def affine(q0, q1):
        slope = 100 * (q1 - q0)
        value = rf"\frac{{{q0.numerator}}}{{{q0.denominator}}}"
        if slope:
            numerator = "" if abs(slope.numerator) == 1 else str(abs(slope.numerator))
            value += "+" if slope > 0 else "-"
            value += rf"\frac{{{numerator}\varepsilon}}{{{slope.denominator}}}"
        return value

    source = (Path(__file__).resolve().parents[1] / "paper.tex").read_text(encoding="utf8")
    rows = [line for line in source.splitlines() if line.startswith(r"$\tau_")]
    assert len(rows) == 13, f"Expected 13 budget rows in paper.tex, found {len(rows)}"
    keys = list(concrete_43_50.keys())
    for i, (line, k) in enumerate(zip(rows, keys), 1):
        parts = re.split(r"(?<!\\)&", line)
        assert len(parts) == 4, f"Row {i} does not have 4 columns: {line}"
        title, _, col_m2, col_conc = parts
        label = str(i) if i < 10 else "{" + str(i) + "}"
        assert title.startswith(r"$\tau_" + label + ("^*" if k in CYCLE_KEYS else "") + "$"), (i, title)

        # Column 1: M2 6/7 + eps exact affine expression
        q0_m2, q1_m2 = family_m2[0][k], family_m2[1][k]
        exp_m2 = affine(q0_m2, q1_m2)
        got_m2 = col_m2.strip().strip("$").replace(" ", "")
        assert got_m2 == exp_m2, (k, "M2", got_m2, exp_m2)

        # Column 2: Concrete 43/50 rounded to 4 decimal places
        got_conc = re.fullmatch(r"\$(?:\\mathbf\{)?(\d\.\d{4})\}?\$", col_conc.rstrip(" \\\\").strip())
        assert got_conc and got_conc[1] == rounded(concrete_43_50[k]), (k, col_conc, concrete_43_50[k])

    print("[PASS] TeX Table 3 parser: all 13 rows x 2 columns (26 entries) match exact formulas.")


def verify_lp_and_budgets():
    # 1. Exact symbolic duality certificates computed DIRECTLY from budget_rows_m2 / budget_rows_m1
    a_sym, s_sym, d_sym, x_sym, b_sym = sp.symbols("alpha sigma delta xi beta")
    sym_m2 = budget_rows_m2(a_sym, s_sym, d_sym, x_sym, b_sym)
    dual_m2 = sp.simplify(
        sp.Rational(1, 7) * sym_m2["reserve_and_patterns"]
        + sp.Rational(2, 7) * sym_m2["two_color_groups"]
        + sp.Rational(4, 7) * sym_m2["middle_matchings_s"]
    )
    assert dual_m2 == sp.Rational(6, 7), f"M2 dual mismatch: {dual_m2}"

    sym_m1 = budget_rows_m1(a_sym, s_sym, d_sym, x_sym, b_sym)
    dual_m1 = sp.simplify(
        sp.Rational(1, 11) * sym_m1["reserve_and_patterns"]
        + sp.Rational(2, 11) * sym_m1["two_color_groups"]
        + sp.Rational(8, 11) * sym_m1["middle_matchings_s"]
    )
    assert dual_m1 == sp.Rational(10, 11), f"M1 dual mismatch: {dual_m1}"
    print("[PASS] Symbolic duals verified directly from row functions: M2 = 6/7, M1 = 10/11.")

    # 2. Numerical HiGHS cross-check of both closed LP relaxations
    from scipy.optimize import linprog

    def solve_closed_lp(row_fn, extra_bounds):
        vars_sym = [a_sym, s_sym, d_sym, x_sym, b_sym]
        rows_sym = row_fn(*vars_sym)
        A_ub, b_ub = [], []
        for k, expr in rows_sym.items():
            poly = sp.Poly(expr, *vars_sym)
            coeffs = [float(poly.coeff_monomial(v)) for v in vars_sym]
            const = float(expr.subs({v: 0 for v in vars_sym}))
            A_ub.append(coeffs + [-1.0])
            b_ub.append(-const)
            if k in CYCLE_KEYS:
                # Cycle constraint: row <= 2*alpha
                c2 = coeffs.copy()
                c2[0] -= 2.0
                A_ub.append(c2 + [0.0])
                b_ub.append(-const)
        # Side conditions: sigma <= alpha, xi <= alpha/2, alpha + beta <= 1, extra_bounds
        A_ub.extend([
            [-1.0, 1.0, 0.0, 0.0, 0.0, 0.0],
            [-0.5, 0.0, 0.0, 1.0, 0.0, 0.0],
            [1.0, 0.0, 0.0, 0.0, 1.0, 0.0],
        ])
        b_ub.extend([0.0, 0.0, 1.0])
        for row_c, rhs in extra_bounds:
            A_ub.append(row_c)
            b_ub.append(rhs)
        bounds = [(1 / 3, 0.48), (0.0, 0.48), (0.0, 0.48), (0.0, 0.25), (0.0, 0.5), (0.0, 1.0)]
        res = linprog([0, 0, 0, 0, 0, 1], A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        assert res.success, f"HiGHS failed: {res.message}"
        return res.fun

    opt_m2 = solve_closed_lp(budget_rows_m2, [([-2.0 / 3.0, 0.0, 1.0, 0.0, 0.0, 0.0], 0.0)])
    assert abs(opt_m2 - 6 / 7) < 1e-12, f"M2 LP opt {opt_m2} != 6/7"
    opt_m1 = solve_closed_lp(
        budget_rows_m1,
        [([-0.5, 0.0, 1.0, 0.0, 0.0, 0.0], 0.0), ([0.0, 0.0, -1.0, 0.0, 0.0, 0.0], -0.14)],
    )
    assert abs(opt_m1 - 10 / 11) < 1e-12, f"M1 LP opt {opt_m1} != 10/11"
    print(f"[PASS] HiGHS numerical closed relaxations: M2 = {opt_m2:.12f} (6/7), M1 = {opt_m1:.12f} (10/11).")

    # 3. Exact rational verification of the M2 6/7 + eps affine family on [0, 1/100]
    family_m2 = []
    for eps in (F(0), F(1, 100)):
        alpha = F(3, 7) + eps / 3
        sigma = F(1, 7) + eps / 10
        delta = F(3, 14)
        xi = F(3, 14) - F(1, 1000)
        beta = F(1, 6)
        rows = budget_rows_m2(alpha, sigma, delta, xi, beta)
        family_m2.append(rows)
        # All parameter & per-pin side conditions
        assert F(1, 3) < alpha <= F(12, 25)
        assert 0 < sigma < alpha
        assert 0 < delta < F(2, 3) * alpha
        assert 0 < xi < alpha / 2
        assert 0 < beta < F(1, 2) and alpha + beta < 1
        assert xi - alpha / 2 < 0 and (alpha + xi - 1) / 2 < 0 and F(3, 2) * alpha + xi - 1 < 0
        bound = F(6, 7) + 2 * eps / 3
        for k, v in rows.items():
            assert v <= bound, f"M2 eps={eps}: {k}={v} > {bound}"
        for k in CYCLE_KEYS:
            assert rows[k] <= 2 * alpha - F(23, 30) * eps, (
                f"M2 cycle margin failed for {k}: {rows[k]} vs {2 * alpha - F(23, 30) * eps}"
            )
    # Verify exact strict slack at positive eps = 1/100
    assert 2 * (F(3, 7) + F(1, 300)) - max(family_m2[1][k] for k in CYCLE_KEYS) == F(23, 3000)
    print("[PASS] M2 affine family 6/7 + 2*eps/3 verified in exact Q (strict cycle margin 23*eps/30).")

    # 4. Exact rational verification of the concrete 43/50 corollary (H ~ n^0.4295)
    p43 = (F("0.4295"), F("0.1425"), F("0.2140"), F("0.2100"), F("0.1667"))
    alpha, sigma, delta, xi, beta = p43
    assert F(1, 3) < alpha <= F(12, 25) and 0 < sigma < alpha and 0 < delta < F(2, 3) * alpha
    assert 0 < xi < alpha / 2 and 0 < beta < F(1, 2) and alpha + beta < 1
    assert xi - alpha / 2 < 0 and (alpha + xi - 1) / 2 < 0 and F(3, 2) * alpha + xi - 1 < 0
    rows43 = budget_rows_m2(*p43)
    max43 = max(rows43.values())
    max_cyc43 = max(rows43[k] for k in CYCLE_KEYS)
    margin43 = 2 * alpha - max_cyc43
    assert max43 == F(859, 1000) < F(43, 50)
    assert F(43, 50) - max43 == F(1, 1000)
    assert margin43 == F(3, 2000)
    print(
        f"[PASS] Concrete 43/50 budget (H ~ n^0.4295): max={float(max43):.4f} < 0.86 "
        f"(headroom 1/1000), cycle margin={float(margin43):.4f} (3/2000)."
    )

    # 5. Exact rational verification of the M1 10/11 + eps fallback affine family on [0, 1/100]
    family_m1 = []
    for eps in (F(0), F(1, 100)):
        alpha = F(5, 11) + eps / 3
        sigma = F(2, 11) + eps / 10
        delta = F(1, 5)
        xi = F(1, 5)
        beta = F(1, 6)
        rows = budget_rows_m1(alpha, sigma, delta, xi, beta)
        family_m1.append(rows)
        assert F(1, 3) < alpha <= F(12, 25)
        assert 0 < sigma < alpha
        assert F(7, 50) < delta and 2 * delta < alpha
        assert 0 < xi < alpha / 2
        assert 0 < beta < F(1, 2) and alpha + beta < 1
        assert xi - alpha / 2 < 0 and (alpha + xi - 1) / 2 < 0 and F(3, 2) * alpha + xi - 1 < 0
        bound = F(10, 11) + 2 * eps / 3
        for k, v in rows.items():
            assert v <= bound, f"M1 eps={eps}: {k}={v} > {bound}"
        for k in CYCLE_KEYS:
            assert rows[k] <= 2 * alpha - F(43, 60) * eps
    assert 2 * (F(5, 11) + F(1, 300)) - max(family_m1[1][k] for k in CYCLE_KEYS) == F(43, 6000)
    print("[PASS] M1 fallback 10/11 + 2*eps/3 verified in exact Q (strict cycle margin 43*eps/60).")

    # 6. Automated parser check against Table 3 in paper.tex
    verify_printed_budget(family_m2, rows43)


def verify_finite_structural_identities():
    """Finite algebraic and structural checks with strict quantitative assertions."""
    # A. Floating-point agreement (<1e-13) for the exact Gamma identity W_B(1) = E_X[R_B(1/X)] on a 6-vertex graph
    k = 6
    adj = np.array(
        [
            [0, 1, 1, 1, 0, 0],
            [1, 0, 1, 0, 1, 0],
            [1, 1, 0, 1, 1, 1],
            [1, 0, 1, 0, 1, 1],
            [0, 1, 1, 1, 0, 1],
            [0, 0, 1, 1, 1, 0],
        ],
        dtype=float,
    )
    r = 4.0
    p = r / (k - 1)
    B = (adj / p - (np.ones((k, k)) - np.eye(k))) / k

    def all_matchings_coeffs(M):
        n = M.shape[0]
        dp = [{} for _ in range(1 << n)]
        dp[0][0] = 1.0
        for mask in range(1, 1 << n):
            lsb = mask & -mask
            u = lsb.bit_length() - 1
            rest = mask ^ lsb
            for sz, val in dp[rest].items():
                dp[mask][sz] = dp[mask].get(sz, 0.0) + val
            sub = rest
            while sub:
                b = sub & -sub
                v = b.bit_length() - 1
                sub ^= b
                w = M[u, v]
                if w != 0.0:
                    for sz, val in dp[rest ^ b].items():
                        dp[mask][sz + 1] = dp[mask].get(sz + 1, 0.0) + val * w
        return [dp[(1 << n) - 1].get(i, 0.0) for i in range(n // 2 + 1)]

    def pm_count(M):
        n = M.shape[0]
        dp = [0.0] * (1 << n)
        dp[0] = 1.0
        for mask in range(1, 1 << n):
            if bin(mask).count("1") % 2 == 1:
                continue
            lsb = mask & -mask
            u = lsb.bit_length() - 1
            rest = mask ^ lsb
            sub = rest
            while sub:
                b = sub & -sub
                v = b.bit_length() - 1
                sub ^= b
                dp[mask] += M[u, v] * dp[rest ^ b]
        return dp[(1 << n) - 1]

    r_coeffs = all_matchings_coeffs(B)
    a_i = [1.0]
    for i in range(1, k // 2 + 1):
        a_i.append(a_i[-1] * k / (k - 2 * i + 1))
    w_from_gamma = sum(a_i[i] * r_coeffs[i] for i in range(k // 2 + 1))
    double_fact = math.prod(range(1, k, 2))
    w_direct = pm_count(adj) / (double_fact * (p ** (k // 2)))
    assert abs(w_from_gamma - w_direct) < 1e-13, (w_from_gamma, w_direct)

    # B. Cross-orbit eigenspace splitting on K_k box K_w: exact Dirichlet product == ||c||^2
    kk, ww = 5, 8
    D_k = kk * np.eye(kk) - np.ones((kk, kk))
    D_w = ww * np.eye(ww) - np.ones((ww, ww))
    D_cross = np.kron(D_k, np.eye(ww)) + np.kron(np.eye(kk), D_w)
    rng = np.random.default_rng(129)
    C = rng.standard_normal((kk, ww))
    C = C - C.mean()
    row_m = C.mean(axis=1, keepdims=True)
    col_m = C.mean(axis=0, keepdims=True)
    C10 = np.repeat(row_m, ww, axis=1)
    C01 = np.repeat(col_m, kk, axis=0)
    C11 = C - C10 - C01
    for mat, eig in ((C10, kk), (C01, ww), (C11, kk + ww)):
        vec = mat.ravel()
        dvec = np.einsum("ij,j->i", D_cross, vec)
        assert float(np.sqrt(np.sum((dvec - eig * vec) ** 2))) < 1e-12
        g = vec / eig
        dg = np.einsum("ij,j->i", D_cross, g)
        dir_prod = math.sqrt(float(np.sum(g * dg)) * float(np.sum(vec * dvec)))
        assert abs(dir_prod - float(np.sum(vec * vec))) < 1e-12

    # C. Exact Sinkhorn endpoint identity 1/f_a = d_a/H + ((A/H) u^0)_a on a random graph of target mean degree 20 (no regularity constraint)
    n_s = 80
    H_s = 20.0
    U_s = rng.random((n_s, n_s))
    U_s = np.triu(U_s, 1)
    A_s = ((U_s + U_s.T) < (H_s / (n_s - 1))).astype(float)
    np.fill_diagonal(A_s, 0.0)
    assert 15 <= A_s.sum(axis=1).mean() <= 25
    K_s = A_s / H_s
    f_s = np.ones(n_s)
    for _ in range(200):
        f_s = 0.5 * f_s + 0.5 / np.einsum("ij,j->i", K_s, f_s)
    assert np.max(np.abs(f_s * np.einsum("ij,j->i", K_s, f_s) - 1.0)) < 1e-13
    u_s = f_s - 1.0
    err_sink = np.max(np.abs(1.0 / f_s - (A_s.sum(axis=1) / H_s + np.einsum("ij,j->i", K_s, u_s))))
    assert err_sink < 1e-13, err_sink

    # D. Cyclic STS(19): verify psi_{v,c} = pi_c o pi_v is a fixed-point-free bijection on all 342 pairs
    n_sts = 19
    base_blocks = [(0, 1, 4), (0, 2, 9), (0, 5, 11)]
    triples = set()
    for a, b, c in base_blocks:
        for shift in range(n_sts):
            triples.add(tuple(sorted(((a + shift) % n_sts, (b + shift) % n_sts, (c + shift) % n_sts))))
    assert len(triples) == n_sts * (n_sts - 1) // 6
    third = {}
    for a, b, c in triples:
        third[(a, b)] = third[(b, a)] = c
        third[(a, c)] = third[(c, a)] = b
        third[(b, c)] = third[(c, b)] = a
    assert len(third) == n_sts * (n_sts - 1)
    for v in range(n_sts):
        for c in range(n_sts):
            if v == c:
                continue
            u_vc = third[(v, c)]
            dom = [x for x in range(n_sts) if x not in (v, c, u_vc)]
            imgs = []
            for x in dom:
                y = third[(c, third[(v, x)])]
                assert y != x, f"Fixed point at (v={v}, c={c}, x={x})"
                imgs.append(y)
            assert sorted(imgs) == dom

    print(
        "[PASS] Finite structural checks: floating-point agreement for exact Gamma W_B(1) identity (<1e-13), "
        "K_k box K_w 3-eigenspace Dirichlet equality (<1e-12), Sinkhorn 1/f_a identity on target-mean-degree-20 "
        "random graph (<1e-13), and 342/342 STS(19) bijections."
    )


if __name__ == "__main__":
    verify_symbolic_linear_constant()
    verify_lp_and_budgets()
    verify_finite_structural_identities()
    print("ALL SCRIPT 1 CHECKS PASSED.")
