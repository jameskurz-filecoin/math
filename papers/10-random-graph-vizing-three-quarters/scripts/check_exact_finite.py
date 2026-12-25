"""Exact finite integer/rational check of Lemma 1(a) and Lemma 2(a),(b).

For small (n, t, m) and every overlap r, computes exact G(n, m) probabilities
via integer polynomial enumeration and verifies:
  (I1) Lemma 1(a) transfer: P_m[B] <= P_th[B] * exp(K(th)) * e^{-x} I_0(x) / beta
  (I2) Lemma 2(a) sharp pair bound
  (I3) Lemma 2(b) near-diagonal bound
for single dominating sets, pairs of dominating sets, and pairs missing the same vertex w.
"""
import sys
from math import comb, log, exp
from fractions import Fraction as Fr


def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def ppow(a, k):
    out = [1]
    while k:
        if k & 1:
            out = pmul(out, a)
        a = pmul(a, a) if k > 1 else a
        k >>= 1
    return out


def sub(a, b):
    n = max(len(a), len(b))
    a = a + [0] * (n - len(a))
    b = b + [0] * (n - len(b))
    return [x - y for x, y in zip(a, b)]


def binom_poly(k):
    return [comb(k, j) for j in range(k + 1)]


def inside_poly(r, u):
    """Edge-size enumerator for inside edges hitting every a in A and every b in B."""
    tot = 2 * u * r + u * u
    out = [0] * (tot + 1)
    for x in range(u + 1):
        for y in range(u + 1):
            k = tot - ((x + y) * (r + u) - x * y)
            c = comb(u, x) * comb(u, y) * ((-1) ** (x + y))
            for j in range(k + 1):
                out[j] += c * comb(k, j)
    return out


def pair_poly(n, t, r):
    """Edge-size enumerator of 'T, T' both dominate' on the f relevant edges."""
    u = t - r
    k = 2 * t - r
    out = sub(sub(binom_poly(k), binom_poly(u)), binom_poly(u))
    out[0] += 1
    nout = n - 2 * t + r
    return pmul(ppow(out, nout), inside_poly(r, u)), nout * k + 2 * u * r + u * u


def single_poly(n, t):
    o = binom_poly(t)
    o[0] -= 1
    return ppow(o, n - t), (n - t) * t


def log_i0_exp(x):
    from mpmath import besseli, log as mplog
    return float(mplog(besseli(0, x)) - x)


def run_case(n, t, m, tilts, stat):
    N = n * (n - 1) // 2
    p0 = m / N
    lbeta = float(log(comb(N, m))) + m * log(p0) + (N - m) * log(1 - p0)

    def K(th):
        return N * log(1 - p0 + p0 * exp(th)) - th * m

    def eval_poly(poly, f, th):
        P = p0 * exp(th) / (1 - p0 + p0 * exp(th))
        Q = 1 - P
        s = sum(float(c) * (P ** j) * (Q ** (f - j)) for j, c in enumerate(poly) if c)
        return s, P, Q

    def exact_prob(poly, f):
        cnt = sum(c * comb(N - f, m - j) for j, c in enumerate(poly) if c and 0 <= m - j <= N - f)
        return Fr(cnt, comb(N, m))

    def check_i1(poly, f):
        ex = exact_prob(poly, f)
        if ex == 0:
            return
        lex = log(ex.numerator) - log(ex.denominator)
        for th in tilts:
            s, P, Q = eval_poly(poly, f, th)
            bound = log(s) + K(th) + log_i0_exp((N - f) * P * Q) - lbeta
            stat['I1'].append(bound - lex)

    sp, sf = single_poly(n, t)
    check_i1(sp, sf)
    for r in range(max(0, 2 * t - n), t):
        u = t - r
        poly, f = pair_poly(n, t, r)
        check_i1(poly, f)
        if n - 1 - 2 * t + r >= 0:
            pw, fw = pair_poly(n - 1, t, r)
            check_i1(pw, fw + 2 * t - r)
        for th in tilts:
            s, P, Q = eval_poly(poly, f, th)
            z = Q ** t
            i2 = (2 * (n - t) * log(1 - z)
                  + n * z * z * (Q ** (-r) - 1) / ((1 - z) ** 2)
                  + u * u * z * z * P / (Q * ((1 - z) ** 2))
                  - log(s))
            i3 = (n - t) * log(1 - z) - (n - 2 * t) * z * (1 - Q ** u) - log(s)
            stat['I2'].append(i2)
            stat['I3'].append(i3)


def main():
    stat = {'I1': [], 'I2': [], 'I3': []}
    cases = [(n, t) for n in (12, 18, 24, 30, 40) for t in (1, 2, 3, 4, 5) if 2 * t < n]
    for n, t in cases:
        N = n * (n - 1) // 2
        for d in (0.08, 0.15, 0.25, 0.4, 0.5):
            run_case(n, t, round(d * N), (-0.8, -0.3, -0.1, 0, 0.1, 0.4), stat)
    failures = 0
    for key in ('I1', 'I2', 'I3'):
        vals = stat[key]
        bad = sum(x < -1e-9 for x in vals)
        failures += bad
        print(f"  {key}: {len(vals)} cases, {bad} violations, min log-slack = {min(vals):.3e}")
    if failures:
        print(f"FAIL: {failures} violations detected.")
        sys.exit(1)
    print("PASS: All exact finite enumeration checks succeeded (0 violations).")


if __name__ == '__main__':
    main()
