#!/usr/bin/env python3
"""Exact Fraction verification of Bujtas-Klavzar (2016) Theorem 1 for 5 <= d <= 81,
and verification that (d+1) * phi_d^BK < G(d+1) for 5 <= d <= 73 while G(d+1) <= (d+1) * phi_d^BK for d >= 74.
"""
from fractions import Fraction as F


def G_exact(N: int) -> F:
    """Exact covering bound G(N) = H_N - 1/6 for N >= 2."""
    return sum((F(1, j) for j in range(1, N + 1)), F(0)) - F(1, 6)


def bk(d: int, frac=F):
    """Solve the Bujtas-Klavzar (2016) Theorem 1 recurrence in exact arithmetic
    and check all conditions (i)-(vi). Returns (a_d, ok).
    """
    p = {1: frac(-1) / d}
    q = {1: frac(1) / d}
    p[2] = p[1] - frac(1) / (d - 1)
    q[2] = q[1] + frac(1) / (2 * (d - 1))
    for k in range(2, d):
        c = (k + 1) * (d - k)
        p[k + 1] = p[k] + (k * p[k - 1] - (k + 1)) / frac(c)
        q[k + 1] = q[k] + (1 + k * q[k - 1]) / frac(c)
    a = (1 + d * q[d - 1]) / (d + 1 - d * p[d - 1])
    b = {k: p[k] * a + q[k] for k in p}
    df = [b[1]] + [b[k] - b[k - 1] for k in range(2, d + 1)]
    ok = all(df[j] >= df[j + 1] >= 0 for j in range(d - 1)) and b[d] <= a and min(b.values()) > 0
    ok &= (d + 2) * a - (d + 1) * b[d] >= 1
    ok &= (d + 1) * a - d * b[d - 1] >= 1
    ok &= 2 * a + 2 * (d - 1) * (b[2] - b[1]) >= 1
    ok &= a + d * b[1] >= 1
    ok &= all(
        (d - i + 2) * a + (d - i + 2) * (i - 1) * (b[d - i + 2] - b[d - i + 1]) - (d - i + 1) * b[d - i] >= 1
        for i in range(2, d)
    )
    return a, ok


def main():
    beats_g = []
    for d in range(5, 82):
        a, ok = bk(d, F)
        assert ok, f"Bujtas-Klavzar Theorem 1 conditions failed at d={d}"
        N = d + 1
        g = G_exact(N)
        if a * N < g:
            beats_g.append(d)
    assert beats_g == list(range(5, 74)), f"Unexpected BK < G range: {beats_g}"
    a8, _ = bk(8, F)
    assert a8 == F(251131, 919175), f"Unexpected a_8: {a8}"
    print(
        f"verify_bk: PASS — Bujtas-Klavzar Theorem 1 verified in exact Fraction arithmetic "
        f"for all 5 <= d <= 81 (77 degrees); (d+1)*phi_d^BK < G(d+1) holds exactly for "
        f"5 <= d <= 73 (69 degrees); a_8 = {a8} ({float(a8):.6f})."
    )


if __name__ == "__main__":
    main()
