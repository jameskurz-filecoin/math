#!/usr/bin/env python3
"""Pure exact-Fraction verification for Theorem 6.1 (Isolated-Row Ceiling under (L1)-(L2)):
  1. Verifies 4/(d+4) < (1 + ln(d+1))/(d+1) for all 4 <= d <= 19 using exact rational lower
     bounds on ln(d+1) = 2 * sum_{m>=0} ((d/(d+2))^(2m+1) / (2m+1)) (all terms positive!).
     (For d >= 20, e^3 < 21 <= d+1 implies 1 + ln(d+1) > 4, so 4/(d+4) < 4/(d+1) < (1+ln(d+1))/(d+1).)
  2. Verifies for all 4 <= d <= 100 that the exact isolated-row fixed-point equation
       F_d(p) := p * (w + w*(p - w)/(2*(2p - w)) + (1 - p)/2) - w,  w = 2*(1 - p)/d,
     has F_d(p_AP) > 0 at the Arnautov-Payan lower bound p_AP = (1 + ln_lb(d+1))/(d+1)
     and F_d(2/(d+1)) < 0, proving p_iso(d) < (1 + ln(d+1))/(d+1) strictly in pure Fraction arithmetic.
"""
from fractions import Fraction as F


def ln_nat_lb(m: int, terms: int = 20) -> F:
    """Strict rational lower bound on ln(m) for integer m >= 2 via positive-term series
    ln(m) = 2 * sum_{k=0}^{infty} ((m-1)/(m+1))^(2k+1) / (2k+1).
    """
    assert m >= 2
    x = F(m - 1, m + 1)
    x2 = x * x
    xp = x
    s = F(0)
    for k in range(terms):
        s += xp / (2 * k + 1)
        xp *= x2
    return 2 * s


def iso_residual(d: int, p: F) -> F:
    """F_d(p) = p * (w + w*(p - w)/(2*(2p - w)) + (1 - p)/2) - w where w = 2*(1-p)/d.
    F_d(p) > 0 iff the k=1, rho=1/(2D) isolated-row cost exceeds 1 (i.e., p > p_iso(d)).
    """
    w = F(2, d) * (1 - p)
    D = 2 * p - w
    assert D > 0 and w > 0
    br1 = w + w * (p - w) / (2 * D) + (1 - p) / 2
    return p * br1 - w


def main():
    # Part 1: exact Fraction proof that 4/(d+4) < (1 + ln(d+1))/(d+1) for 4 <= d <= 19
    for d in range(4, 20):
        ln_lb = ln_nat_lb(d + 1, terms=25)
        ap_lb = (1 + ln_lb) / (d + 1)
        lhs = F(4, d + 4)
        assert lhs < ap_lb, f"Failed 4/(d+4) < AP at d={d}: {float(lhs)} vs {float(ap_lb)}"

    # Confirm e^3 < 21 via exact rational upper bound e < 2718281829/10^9 => e^3 < 21
    # (Using 1 + 1 + 1/2! + ... + 1/12! + 1/(12!*12) > e)
    e_ub = F(0)
    fact = 1
    for k in range(13):
        if k > 0:
            fact *= k
        e_ub += F(1, fact)
    e_ub += F(1, fact * 12)
    assert e_ub**3 < 21, "Failed e^3 < 21"

    # Part 2: exact Fraction proof that p_iso(d) < (1 + ln(d+1))/(d+1) for all 4 <= d <= 100
    for d in range(4, 101):
        p_lo = F(2, d + 1)
        assert iso_residual(d, p_lo) < 0, f"Expected F_d(2/(d+1)) < 0 at d={d}"
        # Use rational lower bound for (1 + ln(d+1))/(d+1)
        p_ap_lb = (1 + ln_nat_lb(d + 1, terms=35 if d > 30 else 25)) / (d + 1)
        assert iso_residual(d, p_ap_lb) > 0, f"Expected F_d(p_AP) > 0 at d={d}"

    print(
        "verify_iso_ceiling: PASS — pure Fraction verification confirmed "
        "4/(d+4) < (1 + ln(d+1))/(d+1) for all 4 <= d <= 19 (and e^3 < 21 closes all d >= 20), "
        "and p_iso(d) < (1 + ln(d+1))/(d+1) for all 4 <= d <= 100."
    )


if __name__ == "__main__":
    main()
