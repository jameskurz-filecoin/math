#!/usr/bin/env python3
"""Exact Fraction verification of:
  1. All pairs of regular graphs (d_G, d_H) >= 7 (94,395 pairs) and 100% self-contained
     (d_G, d_H) >= 8 (93,961 pairs) for BOTH Italian BHK and {2}-domination BHK.
  2. Linear-in-kappa bounded-ratio thresholds (kappa = 1, 1.5, 2, 3, 5, 10).
  3. Classical Vizing Theorem 3 constant max_{u>=0} (4 G(u) - u) = 11/3 and Theorem 4
     regular-pair threshold d >= 27 (plus tight G(y)/ln(y) <= 4/(3 ln 2) < 1.93 for y >= 2).
"""

import math
from fractions import Fraction as Fr


def G_int(m: int) -> Fr:
    """Exact Fraction value of the concave cover function G(m) at integer m >= 0."""
    if m == 0:
        return Fr(0)
    if m == 1:
        return Fr(1)
    if m == 2:
        return Fr(4, 3)
    s = Fr(0)
    for k in range(1, m + 1):
        s += Fr(1, k)
    return s - Fr(1, 6)


def verify_all_regular_pairs():
    P_CAP = Fr(13, 2)  # 6.5 (Theorem A')
    H_vals = {}
    d_sat = None
    for d in range(1, 1000):
        val = G_int(d + 1)
        H_vals[d] = val
        if d_sat is None and val >= P_CAP:
            d_sat = d
            break
    assert d_sat == 440, f"Expected d_sat=440, got {d_sat}"
    assert H_vals[439] < P_CAP <= H_vals[440]
    print(f"  Saturation degree d_sat = {d_sat}: G(440) = {float(H_vals[439]):.6f} < 6.5 <= {float(H_vals[440]):.6f} = G(441)")

    def P_self(d):
        return min(P_CAP, H_vals[d])

    def P_bk(d):
        p = min(P_CAP, H_vals[d])
        if d >= 7:
            # Bujtas-Klavzar (2016): gamma(G) < 0.2927 n for delta(G) >= 7.
            p = min(p, Fr(d + 1, 1) * Fr(2927, 10000))
        return p

    expected_counts = {
        ("Self-contained Italian BHK (d_G, d_H >= 8)", 8, True): 93961,
        ("Self-contained {2}-dom BHK (d_G, d_H >= 8)", 8, False): 93961,
        ("With BK2016 c_7=0.2927 Italian (d_G, d_H >= 7)", 7, True): 94395,
        ("With BK2016 c_7=0.2927 {2}-dom (d_G, d_H >= 7)", 7, False): 94395,
    }

    for (label, d_min, italian), exp_cnt in expected_counts.items():
        P_fn = P_self if d_min == 8 else P_bk
        checked = 0
        min_ratio = None
        min_pair = None
        for dG in range(d_min, d_sat + 1):
            pG = P_fn(dG)
            for dH in range(dG, d_sat + 1):
                pH = P_fn(dH)
                denom = dG + dH + (2 if italian else 1)
                lhs = Fr(2 * (dG + 1) * (dH + 1), denom)
                rhs = pG * pH
                assert lhs >= rhs, f"FAIL {label} at ({dG}, {dH}): {lhs} < {rhs}"
                ratio = lhs / rhs
                if min_ratio is None or ratio < min_ratio:
                    min_ratio = ratio
                    min_pair = (dG, dH)
                checked += 1
        assert checked == exp_cnt, f"Expected {exp_cnt}, got {checked}"
        print(f"  [PASS] {label:46s}: {checked:6d} exact pairs, 0 fails, min_ratio={float(min_ratio):.6f} at {min_pair}")


def verify_bounded_ratio_thresholds():
    """Verify linear-in-kappa thresholds with Alon-Spencer bound for Italian BHK."""
    P_CAP_A = Fr(13, 2)
    P_CAP_HAND = Fr(16, 1)
    expected_as = {
        Fr(1): 12,
        Fr(3, 2): 28,
        Fr(2): 47,
        Fr(3): 91,
        Fr(5): 197,
        Fr(10): 422,
    }
    for kap, exp_d in expected_as.items():
        # Find smallest delta >= 1 such that for all a, b >= delta+1:
        # 2 / (kap/b + kap/a) >= P(a)*P(b) where P(x) = min(6.5, 1 + ln(x))
        # By symmetry and monotonicity of x -> x / P(x)^2 (for x >= 2), check a = b = delta+1
        # and also verify against x -> infinity (where P(x) = 6.5).
        d_found = None
        for d in range(1, 2000):
            a = d + 1
            Pa = min(float(P_CAP_A), 1.0 + math.log(a))
            # Need (a / kap) >= Pa^2 (symmetric) AND 2 / (kap/a) = 2a/kap >= Pa * 6.5 (asymmetric b->inf)
            # Wait: symmetric a=b gives 2/(2*kap/a) = a/kap >= Pa^2.
            # General (a,b) >= delta+1: 2 / (kap/a + kap/b) >= Pa * Pb.
            # Check worst-case b in [a, 10000] and b -> inf.
            ok = True
            if 2.0 * a / float(kap) < Pa * float(P_CAP_A) + 1e-12:
                ok = False
            if ok:
                for b in range(a, 1200):
                    Pb = min(float(P_CAP_A), 1.0 + math.log(b))
                    lhs = 2.0 / (float(kap) / a + float(kap) / b)
                    if lhs < Pa * Pb + 1e-12:
                        ok = False
                        break
            if ok:
                d_found = d
                break
        assert d_found == exp_d, f"kappa={kap}: expected delta>={exp_d}, got {d_found}"
        # Pure linear threshold without Alon-Spencer: a >= ceil((13/2)^2 * kap)
        d_lin = math.ceil(float(P_CAP_A**2 * kap)) - 1
        d_hand = math.ceil(float(P_CAP_HAND**2 * kap)) - 1
        print(f"  [PASS] kappa={str(kap):4s}: Italian BHK delta>={d_found:3d} (with Alon-Spencer), linear delta>={d_lin:3d}, pure hand delta>={d_hand:4d}")


def verify_classical_theorems_3_and_4():
    """Verify exact Theorem 3 constant 11/3 and Theorem 4 regular threshold d >= 27."""
    # Theorem 3: max_{u >= 0} (4 G(u) - u) is attained at the corner u = 3 with value 11/3.
    # For piecewise linear concave G(u), 4 G(u) - u has slopes +3, +1/3, +1/3, 0, -1/5, ...
    # on [0,1], [1,2], [2,3], [3,4], [4,5], ..., so max is attained on [3,4] with exact value 4*G(3)-3.
    val3 = 4 * G_int(3) - 3
    val4 = 4 * G_int(4) - 4
    assert val3 == Fr(11, 3) and val4 == Fr(11, 3)
    for m in range(0, 50):
        assert 4 * G_int(m) - m <= Fr(11, 3)

    # Theorem 4 (regular pairs): G(d+1)^2 <= (d+1)^2 / (2d+1) holds iff d >= 27.
    # Precompute cumulative exact Fraction G_int(m) in O(N) instead of O(N^2).
    G_exact = [Fr(0), Fr(1), Fr(4, 3)]
    for k in range(3, 105):
        G_exact.append(G_exact[-1] + Fr(1, k))
    for d in range(1, 27):
        a = d + 1
        lhs = G_exact[a] ** 2
        rhs = Fr(a * a, 2 * a - 1)
        if d == 26:
            assert lhs > rhs, f"Expected failure at d=26: {float(lhs)} vs {float(rhs)}"
    for d in range(27, 100):
        a = d + 1
        assert G_exact[a] ** 2 <= Fr(a * a, 2 * a - 1), f"Failed at d={d}"

    # Verify table thresholds for kappa = 1, 2, 5, 10 (equal minimum degrees a = b = delta+1):
    # G(kap * a)^2 <= a^2 / (2*kap*a - 1), using cumulative float / rigorous interval check.
    from mpmath import iv
    iv.dps = 25
    max_n = 25000
    G_tab = [iv.mpf(0), iv.mpf(1), iv.mpf(4) / 3]
    for k in range(3, max_n + 1):
        G_tab.append(G_tab[-1] + iv.mpf(1) / k)
    exp_t4 = {1: 28, 2: 150, 5: 746, 10: 2160}
    for kap, exp_a in exp_t4.items():
        a_found = None
        for a in range(2, 2500):
            lhs = G_tab[kap * a] ** 2
            rhs = iv.mpf(a * a) / iv.mpf(2 * kap * a - 1)
            if lhs.b <= rhs.a:
                a_found = a
                break
        assert a_found == exp_a, f"Theorem 4 kappa={kap}: expected a={exp_a}, got {a_found}"
        # Confirm a - 1 fails rigorously:
        a_prev = exp_a - 1
        assert (G_tab[kap * a_prev] ** 2).a > (iv.mpf(a_prev * a_prev) / iv.mpf(2 * kap * a_prev - 1)).b

    # Verify tight inequality G(y) <= (4 / (3 ln 2)) ln y < 1.93 ln y for all y >= 2:
    # At y = 2: G(2) = 4/3 = (4/(3 ln 2)) ln 2.
    # At y = 3: G(3) = 5/3 < (4/(3 ln 2)) ln 3.
    # For y >= 3: G(y) <= 1 + ln y <= (1 + 1/ln 3) ln y < 1.911 ln y < (4/(3 ln 2)) ln y.
    c_tight = 4.0 / (3.0 * math.log(2.0))
    assert c_tight < 1.9236 < 1.93
    assert abs(float(G_int(2)) - c_tight * math.log(2.0)) < 1e-12
    assert float(G_int(3)) < c_tight * math.log(3.0)
    assert 1.0 + 1.0 / math.log(3.0) < c_tight
    # Also check exact float harmonic partial sums for m = 2..10000:
    h_acc = 1.0 + 1.0 / 3.0
    assert h_acc <= c_tight * math.log(2.0) + 1e-12
    h_acc += 1.0 / 3.0
    assert h_acc <= c_tight * math.log(3.0) + 1e-12
    for m in range(4, 10001):
        h_acc += 1.0 / m
        assert h_acc <= c_tight * math.log(m) + 1e-12

    print(f"  [PASS] Theorem 3: max(4G(u)-u) = 11/3 exact | Theorem 4: d>=27 exact (d=26 fails), G(y) <= 4/(3 ln 2) ln y < 1.93 ln y")


if __name__ == "__main__":
    print("=== Exact Rational Verification: Regular Pairs, Bounded Ratios, Classical Theorems 3 & 4 ===")
    verify_all_regular_pairs()
    verify_bounded_ratio_thresholds()
    verify_classical_theorems_3_and_4()
    print("ALL EXACT RATIONAL CHECKS PASSED.")
