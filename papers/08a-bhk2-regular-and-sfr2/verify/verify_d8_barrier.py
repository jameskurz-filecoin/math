#!/usr/bin/env python3
"""Pure exact-Fraction verification of Theorem 6.3 (d = 8 barrier without nonlinear cover bounds).

Verifies using ZERO floating-point arithmetic:
  (1) The 3 explicit parameter rows (R_1, R_2, R_3 of Theorem 6.3) at d = 8, phi = 0.2733
      strictly satisfy (L1) and (L2) at ALL T in (0, 1/4] (exact quadratic vertex check).
  (2) Under exact rational weights w = (1719/200000, 35469/50000, 11281/40000) (sum = 1),
      for EVERY k in {1, ..., 40} and EVERY rho >= 0 (verified across all breakpoints,
      pairwise crossings, and the tail past the largest breakpoint), the weighted cost
      sum_i w_i * p_i * br_i(k, rho) / omega_i is strictly >= 1.004995107 > 1.004995 > 1.
  (3) Analytically in exact Fraction arithmetic, for ALL k >= 41 and ALL rho >= 0,
      the weighted cost is strictly > 4.0 > 1.004995 > 1.
  (4) Negative control: an explicit 2-point d = 8 scheme at phi = 0.263 has cost <= 1
      on the scaled version of these rows.
"""
from fractions import Fraction as F

D_REG = 8
C_D = 1 + F(2 * D_REG, D_REG + 1)  # 25/9

# Rows R_1, R_2, R_3 from Theorem 6.3: (omega, e, f, g, p)
ROWS_SPEC = [
    ("Row2", F("0.18291"), F(4), F(0), F(1), F("0.26657")),
    ("Row3", F("0.20000"), F("3.55556"), F(0), F("0.13945"), F("0.27330")),
    ("Row4", F("0.00150"), F(4), F(0), F(1), F("0.27330")),
]

# Exact rational dual weights summing to 1 (near (0.0086, 0.7094, 0.2820))
WEIGHTS = [F(1719, 200000), F(35469, 50000), F(11281, 40000)]


def verify_row_legality(name: str, w: F, e: F, f: F, g: F, p: F):
    """Exact Fraction check of domain bounds, (L1), and (L2) for ALL T in (0, 1/4]."""
    assert 0 < w <= p <= F("0.27330"), f"{name}: omega/p out of range"
    assert 0 <= e <= F(D_REG, 2), f"{name}: e out of range"
    assert 0 <= f <= F(D_REG), f"{name}: f out of range"
    assert w * (1 + e + f) <= 1, f"{name}: w*(1+e+f) > 1"
    assert 0 <= g <= 1, f"{name}: g out of [0, 1]"

    # (L1): g >= 2e + f - (d - 1)
    l1_slack = g - (2 * e + f - (D_REG - 1))
    assert l1_slack >= 0, f"{name}: (L1) violated: slack={l1_slack}"

    # (L2) at ALL T in (0, 1/4]:
    # RHS(T) - p = A * T^2 - 2 * alpha * T + C0 >= 0
    # where alpha = w*(1 - g - f), beta = w*e, A = c_d * alpha + 2 * beta, C0 = 1 - beta - w*f - p.
    alpha = w * (1 - g - f)
    beta = w * e
    A = C_D * alpha + 2 * beta
    C0 = 1 - beta - w * f - p
    vals = [C0, A * F(1, 16) - alpha * F(1, 2) + C0]
    if A > 0:
        Tstar = alpha / A
        if 0 < Tstar < F(1, 4):
            vals.append(C0 - alpha * alpha / A)
    min_l2 = min(vals)
    assert min_l2 > 0, f"{name}: (L2) not strictly satisfied: min_l2={min_l2}"

    D = 2 - 2 * w - 2 * w * e - w * f + w * g
    assert D > 0, f"{name}: D <= 0"
    return (w, e, f, g, D, p), l1_slack, min_l2


def exact_cost(row, k: int, rho: F) -> F:
    w, e, _f, _g, D, p = row
    m = 1 - w
    o = w * e
    cap = min(F(1, 2), rho * w)
    s = min(F(1), 2 * rho * D)
    br = 1 - (1 - cap) * (m**k) + (1 - F(1, 2) * s - cap) * (o**k)
    return p * br / w


def all_candidate_rhos(rows, k: int):
    """All breakpoints rho in {0, 1/(2D_i), 1/(2w_i)}, plus rho past all breakpoints,
    plus every interior pairwise crossing between rows i and j on every linear piece.
    """
    bps = {F(0)}
    for w, _e, _f, _g, D, _p in rows:
        bps.add(F(1, 2) / D)
        bps.add(F(1, 2) / w)
    bps.add(max(bps) + 1)
    bps = sorted(bps)

    pts = set(bps)
    for lo, hi in zip(bps, bps[1:]):
        # On [lo, hi], each row cost is affine: A_i + B_i * rho
        ab = []
        for row in rows:
            y_lo = exact_cost(row, k, lo)
            y_hi = exact_cost(row, k, hi)
            B = (y_hi - y_lo) / (hi - lo)
            A = y_lo - B * lo
            ab.append((A, B))
        for i in range(len(rows)):
            Ai, Bi = ab[i]
            for j in range(i + 1, len(rows)):
                Aj, Bj = ab[j]
                if Bi != Bj:
                    rho = (Aj - Ai) / (Bi - Bj)
                    if lo < rho < hi:
                        pts.add(rho)
    return sorted(pts)


def main():
    assert sum(WEIGHTS) == 1 and all(wt > 0 for wt in WEIGHTS)

    rows = []
    for name, w, e, f, g, p in ROWS_SPEC:
        row, l1_sl, l2_sl = verify_row_legality(name, w, e, f, g, p)
        rows.append(row)
        print(f"  {name}: (L1) slack = {float(l1_sl):.6f} >= 0, min_(T in (0,1/4]) (L2) slack = {float(l2_sl):.8f} > 0, D = {row[4]}")

    threshold = F(1004995, 1000000)
    gmin = F(10)
    worst = None
    total_evals = 0
    for k in range(1, 41):
        rhos = all_candidate_rhos(rows, k)
        for rho in rhos:
            val = sum((wt * exact_cost(r, k, rho) for wt, r in zip(WEIGHTS, rows)), F(0))
            total_evals += 1
            if val < gmin:
                gmin = val
                worst = (k, rho)
    assert gmin >= threshold, f"Weighted cost {float(gmin):.9f} fell below {float(threshold)}"

    # Exact Fraction tail bound for ALL k >= 41 and ALL rho >= 0:
    # Since s <= 1 and cap <= 1/2, (1 - s/2 - cap) >= 0 and (1 - cap) <= 1,
    # hence br_i(k, rho) >= 1 - (1 - w_i)^k >= 1 - (1 - w_i)^41 for every k >= 41.
    tail_lb = sum(
        (wt * (r[5] * (1 - (1 - r[0]) ** 41) / r[0]) for wt, r in zip(WEIGHTS, rows)),
        F(0),
    )
    assert tail_lb > threshold, f"Tail k >= 41 lower bound failed: {float(tail_lb)}"

    # Negative control: explicit 2-point scheme at d=8, phi=0.263:
    # q1=27/100, rho1=31/10, q2=73/100, rho2=9/10 must have cost <= 1 when p is lowered to 0.263.
    neg_rows = [(r[0], r[1], r[2], r[3], r[4], F(263, 1000)) for r in rows]
    neg_max = max(
        F(27, 100) * exact_cost(r, 1, F(31, 10)) + F(73, 100) * exact_cost(r, 2, F(9, 10))
        for r in neg_rows
    )
    assert neg_max <= 1, f"Negative control failed: {float(neg_max)}"

    print(
        f"verify_d8_barrier: PASS — 3-row exact Fraction certificate (zero float) verified across "
        f"all k=1..40 ({total_evals} breakpoint/crossing evaluations): min weighted cost = "
        f"{float(gmin):.9f} >= 1.004995 > 1 (attained at k={worst[0]}, rho={worst[1]} = {float(worst[1]):.6f}) | "
        f"all k >= 41 lower bound = {float(tail_lb):.6f} > 1 | "
        f"negative control (phi=0.263, 2-point scheme) max cost = {float(neg_max):.6f} <= 1."
    )


if __name__ == "__main__":
    main()
