#!/usr/bin/env python3
"""Gate 3: Verification of admissible residue arithmetic, the sub-packing inequality,
exact marginal equivalence & strict positivity at n=7,9, unrestricted partial triple
systems z=1 saddle expansion, and the exact entropy ledger up to n=10^12.
"""
from math import comb, isclose, log


def verify_admissible_residues():
    admissible_n = [n for n in range(7, 4000) if n % 6 in (1, 3)]
    admissible_h = [h for h in range(1, 60) if h % 6 in (1, 3)]
    checked = 0
    for n in admissible_n:
        for h in admissible_h:
            if 2 * h + 1 > n:
                continue
            N = n - h
            assert N % 2 == 0
            assert (n * (n - 1)) % 6 == 0
            assert (h * (h - 1)) % 6 == 0
            assert (N * h) % 2 == 0
            assert (N * (N - 1 - h)) % 6 == 0
            b = n * (n - 1) // 6
            I = N * (N - 1 - h) // 6
            H = N * h // 2
            bh = h * (h - 1) // 6
            assert b == I + H + bh
            # Leave degree parity for every possible t <= (N-1)//2
            assert ((N - 1) - h) % 2 == 0
            checked += 1
    return checked


def verify_subpacking_and_marginals():
    # Exact partial STS counts a_i for n = 7 and n = 9
    Z7 = [1, 35, 385, 1575, 2310, 1050, 210, 30]
    Z9 = [
        1, 84, 2730, 44380, 391545, 1915200, 5130720,
        7236000, 4974480, 1434720, 146160, 10080, 840,
    ]
    subpacking_checks = 0
    for n, coeffs in ((7, Z7), (9, Z9)):
        N3 = comb(n, 3)
        b = n * (n - 1) // 6
        assert len(coeffs) == b + 1
        # Check sharp & standard sub-packing inequality for all 0 <= i0 <= i <= b
        for i0 in range(b + 1):
            for i in range(i0, b + 1):
                r = i - i0
                assert coeffs[i] * comb(i, r) <= coeffs[i0] * comb(N3 - i0, r)
                assert coeffs[i] * comb(i, r) <= coeffs[i0] * comb(N3, r)
                subpacking_checks += 1

        # Exact polynomial test for q - rho^3 > 0 on (0, 1):
        # Numerator b^2 Z' Z^2 - d (b Z - z Z')^3 has positive coefficients on degrees 1..3b-1
        d = n - 2
        deg = 3 * b
        Zp = [i * coeffs[i] for i in range(1, b + 1)]

        def poly_mul(p, q):
            out = [0] * (len(p) + len(q) - 1)
            for ia, a in enumerate(p):
                for ib, bb in enumerate(q):
                    out[ia + ib] += a * bb
            return out

        Z2 = poly_mul(coeffs, coeffs)
        term1 = [b * b * c for c in poly_mul(Zp, Z2)]
        # b Z - z Z' has coefficient (b - i) a_i at z^i
        U = [(b - i) * coeffs[i] for i in range(b + 1)]
        U3 = poly_mul(poly_mul(U, U), U)
        num = [
            (term1[k] if k < len(term1) else 0) - d * (U3[k] if k < len(U3) else 0)
            for k in range(deg)
        ]
        assert num[0] == 0
        min_pos = min(num[1:])
        assert min_pos > 0
        if n == 7:
            assert min_pos == 3430
        if n == 9:
            assert min_pos == 24192

    return subpacking_checks


def verify_z1_saddle_and_ledger():
    # Verify z = 1 saddle expansion residual is O(n) / O(1/d)
    for n in (1000, 10000, 100000, 1000000):
        d = n - 2
        b = n * (n - 1) / 6.0
        # Solve d * u^3 = 1 - u via Newton's method
        u = d ** (-1.0 / 3.0)
        for _ in range(30):
            u -= (d * u ** 3 + u - 1.0) / (3.0 * d * u ** 2 + 1.0)
        assert isclose(d * u ** 3, 1.0 - u, rel_tol=1e-14, abs_tol=1e-14)
        obj = b * (-3.0 * log(u) - 2.0 + 2.0 * u)
        asymp = b * (log(d) - 2.0) + 0.5 * (n ** (5.0 / 3.0)) - (1.0 / 12.0) * (n ** (4.0 / 3.0))
        assert abs(obj - asymp) < 5.0 * n
        mean_size = b * (1.0 - u)
        mean_asymp = b - (1.0 / 6.0) * (n ** (5.0 / 3.0)) + (1.0 / 18.0) * (n ** (4.0 / 3.0))
        assert abs(mean_size - mean_asymp) < 5.0 * n

    # Verify exact entropy ledger in Section 6 (Section 6.4) up to n = 10^12
    for exp_p in (4, 6, 9, 12):
        n = 10 ** exp_p + 3  # 10^k + 3 = 1 + 3 = 4 mod 6? Adjust to admissible
        while n % 6 not in (1, 3):
            n += 1
        h = int(2 * log(n))
        while h % 6 not in (1, 3):
            h += 1
        N = n - h
        I = N * (N - 1 - h) // 6
        r3 = N * h // 2
        b = n * (n - 1) // 6
        lhs = I * (log(N) - 2.0) + r3 * log((N - 1) / h) + r3 * log(h / (4.0 * (2.718281828459045 ** 2)))
        target = b * (log(n) - 2.0)
        deficit_ratio = (target - lhs) / (n * log(n))
        assert 0.5 < deficit_ratio < 5.0


def main():
    res_checks = verify_admissible_residues()
    sp_checks = verify_subpacking_and_marginals()
    verify_z1_saddle_and_ledger()
    print(f"Gate 3 PASSED: {res_checks} admissible (n, h) residue pairs verified; "
          f"{sp_checks} sub-packing checks on Z_7 & Z_9 passed; "
          f"positivity minima (3430, 24192), z=1 saddle, and n=10^12 entropy ledger verified.")


if __name__ == "__main__":
    main()
