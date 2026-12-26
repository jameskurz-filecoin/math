"""Paper 18 Verification Script 1:
Exact symbolic linear constant, high-precision Stirling ledger, Eulerian factor identity,
exact LP optimum 22/23, concrete 24/25 wide-margin budget, and 0.9995 fallback budget.
Run with: python3 -W error verify_linear_constant_and_lp.py
"""
from fractions import Fraction as F
import mpmath as mp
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

    # 5. Numerical high-precision Stirling + host-shift ledger up to n = 10^120 + 3
    mp.mp.dps = 440
    c_mp = mp.mpf(1) / 12 + mp.log(2) / 2
    slopes = []
    for exp_k in (18, 36, 54, 120):
        n = 10**exp_k + 3
        H = int(mp.power(n, mp.mpf("0.4794"))) // 6 * 6 + 1
        N = n - H
        L = N - 1
        B = mp.mpf(N) * L / 6
        assert (N * (L - H)) % 6 == 0
        I = N * (L - H) // 6
        p = mp.mpf(H) / L
        t_val = 1 - p
        lg, ln = mp.loggamma, mp.log
        M_I = I * ln(B * (N - 2)) - lg(I + 1) + 3 * (lg(B + 1) - lg(B - I + 1) - I * ln(B))
        # Stirling check on M_I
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
            assert abs(slope - c_mp) < mp.mpf("1e-3")
            assert abs(adj_slope - c_mp) < mp.mpf("1e-4")

    print(f"[PASS] Symbolic linear constant c = 1/12 + (log 2)/2 = {float(c_exact):.15f}")
    print(f"[PASS] Eulerian/bipartite identity log((2s)!/(2^s s!^2)) + 2g(s) = g(2s) for s=1..30")
    print(f"[PASS] High-precision Stirling ledger slopes: {slopes}")


def budget_rows(alpha, sigma, delta, xi, beta, gamma):
    """Exact rational exponents for all 13 error terms in Paper 18."""
    return {
        "reserve_and_patterns": 2 * alpha,
        "dense_dyadic_sum": F(1, 2) + 5 * beta,
        "sparse_ratio_h": 1 - alpha / 10,
        "sparse_ratio_p": 1 - beta / 2,
        "first_and_last_pins": 1 - xi,
        "middle_pins_1": F(3, 2) + 3 * xi - F(3, 2) * alpha,
        "middle_pins_2": 1 + F(11, 4) * xi - alpha / 2,
        "middle_pins_3": F(13, 4) * xi + F(3, 2) * alpha,
        "two_color_groups": 1 + 2 * sigma - alpha,
        "middle_matchings_s": 1 - sigma / 5,
        "middle_matchings_H": F(9, 5) * alpha,
        "cut_lower_bound": 1 - delta / 2,
        "oriented_factors_charge": 1 + delta + gamma - alpha,
    }


CYCLE_KEYS = (
    "two_color_groups",
    "middle_matchings_s",
    "middle_matchings_H",
    "cut_lower_bound",
    "oriented_factors_charge",
)


def verify_printed_budget(family, concrete, fallback):
    """Read the three evaluated columns of Table 3. Use exact half-up rounding."""
    from pathlib import Path
    import re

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
    assert len(rows) == 13
    for i, (line, k) in enumerate(zip(rows, concrete), 1):
        title, _, expr, left, right = re.split(r"(?<!\\)&", line)
        label = str(i) if i < 10 else "{" + str(i) + "}"
        assert title.startswith(r"$\tau_" + label + ("^*" if k in CYCLE_KEYS else "") + "$")
        q0, q1 = (end[k] for end in family)
        expected = affine(q0, q1)
        if i == 2:
            expected += r"\approx" + rounded(q0)
        if i == 12:
            assert q0 == q1 == F("0.9250")
            expected = rounded(q0)
        assert expr.strip().strip("$").replace(" ", "") == expected, (k, expr, expected)
        for field, values in [(left, concrete), (right, fallback)]:
            printed = re.fullmatch(r"\$(?:\\mathbf\{)?(\d\.\d{4})\}?\$", field.rstrip(" \\\\").strip())
            assert printed and printed[1] == rounded(values[k]), (k, field, values[k])
    print("[PASS] TeX Table 3: 13 affine-family entries and 26 rounded budget entries.")


def verify_lp_and_budgets():
    # 1. Exact LP duality certificate for 22/23:
    #    (1/23)*(2*alpha) + (2/23)*(1 + 2*sigma - alpha) + (20/23)*(1 - sigma/5) == 22/23
    a_sym, s_sym = sp.symbols("alpha sigma")
    dual_comb = sp.simplify(
        sp.Rational(1, 23) * (2 * a_sym)
        + sp.Rational(2, 23) * (1 + 2 * s_sym - a_sym)
        + sp.Rational(20, 23) * (1 - s_sym / 5)
    )
    assert dual_comb == sp.Rational(22, 23), f"Dual combination mismatch: {dual_comb}"

    # Check the closed relaxation numerically. The symbolic certificate is separate.
    from scipy.optimize import linprog

    # Variables: [alpha, sigma, delta, xi, beta, t] (gamma = 1/4 fixed)
    # Minimize t subject to all 13 error exponents <= t and side conditions
    c_obj = [0, 0, 0, 0, 0, 1]
    A_ub = [
        [2, 0, 0, 0, 0, -1],          # 2*alpha <= t
        [0, 0, 0, 0, 5, -1],          # 5*beta - t <= -1/2
        [-0.1, 0, 0, 0, 0, -1],       # -alpha/10 - t <= -1
        [0, 0, 0, 0, -0.5, -1],       # -beta/2 - t <= -1
        [0, 0, 0, -1, 0, -1],         # -xi - t <= -1
        [-1.5, 0, 0, 3, 0, -1],       # 3*xi - 1.5*alpha - t <= -1.5
        [-0.5, 0, 0, 2.75, 0, -1],    # 2.75*xi - 0.5*alpha - t <= -1
        [1.5, 0, 0, 3.25, 0, -1],     # 3.25*xi + 1.5*alpha - t <= 0
        [-1, 2, 0, 0, 0, -1],         # 2*sigma - alpha - t <= -1
        [0, -0.2, 0, 0, 0, -1],       # -sigma/5 - t <= -1
        [1.8, 0, 0, 0, 0, -1],        # 1.8*alpha - t <= 0
        [0, 0, -0.5, 0, 0, -1],       # -delta/2 - t <= -1
        [-1, 0, 1, 0, 0, -1],         # delta - alpha - t <= -1.25
        [-1, 1, 0, 0, 0, 0],
        [-1, 0, 1, 0, 0, 0],
        [-0.5, 0, 0, 1, 0, 0],
        [1, 0, 0, 0, 1, 0],
    ]
    b_ub = [0, -0.5, -1, -1, -1, -1.5, -1, 0, -1, -1, 0, -1, -1.25, 0, 0, 0, 1]
    for idx in range(8, 13):
        a, s, d, x, b, _ = A_ub[idx]
        A_ub.append([a - 2, s, d, x, b, 0])
        b_ub.append(b_ub[idx])
    bounds = [(1/3, 0.5), (0, 0.5), (0.14, 0.5), (0, 0.25), (0, 0.1), (0, 1)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    assert res.success, f"LP failed: {res.message}"
    assert abs(res.fun - 22 / 23) < 1e-12, f"LP optimum {res.fun} != 22/23"
    print(f"[PASS] HiGHS closed LP optimum (numerical): {res.fun:.12f} == 22/23 = {22/23:.12f}")

    # 2. Every slack is affine, so checking both endpoints proves the closed interval.
    family = []
    for eps in (F(0), F(1, 100)):
        alpha = F(11, 23) + eps / 3
        sigma = F(5, 23) + eps / 10
        delta = F(3, 20)
        xi = F(1, 23)
        beta = F(2, 23)
        gamma = F(1, 4)
        rows = budget_rows(alpha, sigma, delta, xi, beta, gamma)
        family.append(rows)
        assert F(1, 3) < alpha < F(1, 2) and 0 < sigma < alpha
        assert F(7, 50) <= delta < alpha and 0 < xi < alpha/2
        assert 0 < beta < F(1, 10) and alpha < 1 - beta
        assert rows["oriented_factors_charge"] == F(106, 115) - eps / 3
        bound = F(22, 23) + 2 * eps / 3
        for k, v in rows.items():
            assert v <= bound, f"LP family eps={eps}: {k}={v} > {bound}"
        for k in CYCLE_KEYS:
            assert rows[k] <= 2 * alpha - eps / 50, (
                f"LP family cycle margin failed for {k}: {rows[k]} vs {2*alpha}"
            )
    print("[PASS] LP family 22/23 + eps verified across all 13 rows and cycle margins.")

    # 3. Check concrete wide-margin 24/25 corollary (H ~ n^0.4794)
    p24 = (F("0.4794"), F("0.212"), F("0.150"), F("0.041"), F("0.084"), F("0.25"))
    rows24 = budget_rows(*p24)
    max24 = max(rows24.values())
    max_cyc24 = max(rows24[k] for k in CYCLE_KEYS)
    margin24 = 2 * p24[0] - max_cyc24
    assert max24 == F("0.959") < F(24, 25)
    assert margin24 == F("0.0012")
    print(
        f"[PASS] Concrete 24/25 budget (H ~ n^0.4794): max={float(max24):.4f} < 0.96, "
        f"cycle margin={float(margin24):.4f} (3x wider than 0.0004)"
    )

    # 4. Check conservative 0.9995 fallback (H ~ n^0.4995)
    pf = (F("0.4995"), F("0.212"), F("0.150"), F("0.041"), F("0.084"), F("0.25"))
    rowsf = budget_rows(*pf)
    # Replace the four selected rows with the unrefined bounds
    rowsf["sparse_ratio_p"] = 1 - pf[4] / 4
    rowsf["middle_matchings_s"] = 1 - pf[1] / 9
    rowsf["middle_matchings_H"] = F(17, 9) * pf[0]
    rowsf["cut_lower_bound"] = 1 - pf[2] / 100
    verify_printed_budget(family, rows24, rowsf)
    maxf = max(rowsf.values())
    max_cycf = max(rowsf[k] for k in CYCLE_KEYS)
    assert maxf == F("0.999") < F("0.9995")
    assert max_cycf == F("0.9985") < 2 * pf[0]
    print(
        f"[PASS] Conservative fallback budget (H ~ n^0.4995): max={float(maxf):.4f} < 0.9995, "
        f"cycle max={float(max_cycf):.4f} < 2*alpha={float(2*pf[0]):.4f}"
    )


if __name__ == "__main__":
    verify_symbolic_linear_constant()
    verify_lp_and_budgets()
    print("ALL SCRIPT 1 CHECKS PASSED.")
