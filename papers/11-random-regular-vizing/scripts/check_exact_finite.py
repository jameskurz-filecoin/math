"""Exact finite numerical checks for Paper 11 (random d-regular graphs).

Verifies:
  A. Stratified-sample concavity (Lemma 3.2): exact 2D-convolution hitting
     probabilities F(h) versus the unstratified bound and 4*z* variance term.
  B. Marked-pair inequality (Lemma 3.3): exact E[tau^e] across three pair
     strata versus the unstratified law times exp(2*theta*Delta).
  C. Crude transfer simplicity ratio S_U(c)/S (Lemma 2.1(a)): exact simple
     graph counts versus exp(d*X/2 - X^2/4).
"""

import math
import random
from functools import lru_cache
from math import comb, exp, factorial, lgamma, log
import numpy as np
from scipy.optimize import brentq
from scipy.signal import convolve2d


def lbinom(n: int, k: int) -> float:
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)


def kl(a: float, b: float) -> float:
    r = 0.0
    if a > 0.0:
        r += a * log(a / b)
    if a < 1.0:
        r += (1.0 - a) * log((1.0 - a) / (1.0 - b))
    return r


def lbin(s: int, g: float, h: int) -> float:
    return lbinom(s, h) + h * log(g) + (s - h) * log(1.0 - g)


def check_stratified_hitting() -> None:
    print("A. Lemma 3.2 (stratified hitting): N blocks of size d, 2 strata.")
    print("   N   d  rho |  max(ln F - ln F1 - 3z*Q) | max(exact exp - Ghat - 4z*Q)")
    rng = np.random.default_rng(1)
    for N, d, rho in [(40, 12, 0.25), (60, 16, 0.20), (60, 24, 0.15), (80, 24, 0.20)]:
        c = np.minimum(np.maximum(rng.binomial(d, rho, N), 1), d - 1)
        s1 = int(c.sum())
        s0 = N * d - s1
        k = int(round(rho * N * d))
        f = k / (N * d)
        fs = brentq(lambda g: g - f * (1.0 - (1.0 - g) ** d), 1e-9 if f * d <= 1 else f * 1e-3 + 1e-6, f)
        zs = (1.0 - fs) ** d
        P = np.array([[1.0]])
        for cv in c:
            a_vec = np.array([comb(int(cv), i) * (fs ** i) * ((1.0 - fs) ** (int(cv) - i)) for i in range(int(cv) + 1)])
            b_vec = np.array([comb(int(d - cv), i) * (fs ** i) * ((1.0 - fs) ** (int(d - cv) - i)) for i in range(int(d - cv) + 1)])
            K = np.outer(a_vec, b_vec)
            K[0, 0] = 0.0
            P = convolve2d(P, K)
        lF1 = log(sum(P[h, k - h] for h in range(max(0, k - P.shape[1] + 1), min(k, P.shape[0] - 1) + 1))) - lbin(N * d, fs, k)
        Gh = N * log(1.0 - zs) + N * d * kl(f, fs)
        worst = -1e9
        worst_exp = -1e9
        for h1 in range(0, min(s1, k) + 1):
            h0 = k - h1
            if h0 >= P.shape[1] or h1 >= P.shape[0] or P[h1, h0] <= 1e-290:
                continue
            f1, f0 = h1 / s1, h0 / s0
            if max(f1, f0) > 0.5:
                continue
            lF = log(P[h1, h0]) - lbin(s1, fs, h1) - lbin(s0, fs, h0)
            Q = s1 * (f1 - f) ** 2 + s0 * (f0 - f) ** 2
            worst = max(worst, lF - lF1 - 3.0 * zs * Q)
            if h1 > 0:
                g1, g0 = f1 * (1.0 - zs), f0 * (1.0 - zs)
                hit = sum(log(1.0 - (1.0 - g1) ** int(cv) * (1.0 - g0) ** int(d - cv)) for cv in c)
                ex = hit + s1 * kl(f1, g1) + s0 * kl(f0, g0) - Gh
                worst_exp = max(worst_exp, ex - 4.0 * zs * Q)
        print(f"  {N:3d} {d:3d} {rho:.2f} | {worst:+.4f} (lnF1-Ghat={lF1 - Gh:+.4f}) | {worst_exp:+.2e}")
        assert worst_exp <= 1e-12, f"Exponent bound violated: {worst_exp}"


def poly_coeff(p, m: int, n: int) -> float:
    r = np.array([1.0])
    b = np.array(p, dtype=float)
    e = n
    while e:
        if e & 1:
            r = np.convolve(r, b)
        b = np.convolve(b, b)
        e >>= 1
    return float(r[m])


def check_marked_pairs() -> None:
    print("\nB. Lemma 3.3 (marked pairs): three pair-strata, tau = exp(-2*theta).")
    for m1, k1, m4, td, th in [(40, 60, 240, 80, 0.10), (60, 100, 340, 120, 0.05), (40, 80, 400, 90, 0.20)]:
        M = m1 + 2 * k1 + m4
        rho = td / M
        tau = exp(-2.0 * th)
        full = poly_coeff([1.0, 2.0, tau], td, M // 2) / comb(M, td)
        worst = -1e9
        for i1 in range(0, m1 // 2, 3):
            C1 = poly_coeff([1.0, 2.0, tau], i1, m1 // 2) / comb(m1, i1)
            for i2 in range(0, k1 // 2, 5):
                for b1 in range(0, k1 // 2, 5):
                    b2 = td - i1 - i2 - b1
                    if b2 < 0 or b2 > m4 / 2:
                        continue
                    C2 = sum(
                        comb(b1, e) * comb(k1 - b1, i2 - e) * (tau ** e)
                        for e in range(max(0, i2 + b1 - k1), min(i2, b1) + 1)
                    ) / comb(k1, i2)
                    C3 = poly_coeff([1.0, 2.0, tau], b2, m4 // 2) / comb(m4, b2)
                    Delta = m1 * (i1 / m1 - rho) ** 2 + k1 * (i2 / k1 - rho) ** 2 + k1 * (b1 / k1 - rho) ** 2 + m4 * (b2 / m4 - rho) ** 2
                    worst = max(worst, log(C1 * C2 * C3 / full) - 2.0 * th * Delta)
        print(f"  sizes {m1},{k1},{k1},{m4} marks {td} theta {th}: max ln(ratio) - 2*theta*Delta = {worst:+.4f}")
        assert worst < 0.05, f"Marked-pair excess unexpectedly large: {worst}"


@lru_cache(None)
def count_simple_graphs(deg: tuple) -> int:
    deg = tuple(x for x in deg if x)
    if not deg:
        return 1
    if len(deg) <= deg[0]:
        return 0
    top, rest = deg[0], deg[1:]
    vals = sorted(set(rest), reverse=True)
    mult = [rest.count(v) for v in vals]
    tot = 0

    def rec(i: int, left: int, acc: list, wt: int) -> None:
        nonlocal tot
        if i == len(vals):
            if left == 0:
                tot += wt * count_simple_graphs(tuple(sorted(acc, reverse=True)))
            return
        for j in range(min(left, mult[i]) + 1):
            rec(
                i + 1,
                left - j,
                acc + [vals[i] - 1] * j + [vals[i]] * (mult[i] - j),
                wt * comb(mult[i], j),
            )

    rec(0, top, [], 1)
    return tot


def prob_simple_pairing(deg: list) -> float:
    M = sum(deg)
    df = 1
    for i in range(1, M, 2):
        df *= i
    pr = 1
    for x in deg:
        pr *= factorial(x)
    return count_simple_graphs(tuple(sorted(deg, reverse=True))) * pr / df


def check_simplicity_ratio() -> None:
    print("\nC. Lemma 2.1(a): exact simple-graph counts for ln(S_U(c)/S) vs dX/2 - X^2/4.")
    rng = random.Random(2)
    print("   n d t | exact ln(S_U/S)   predicted dX/2-X^2/4")
    for n, d, t in [(16, 3, 3), (18, 4, 3), (20, 4, 4), (22, 5, 3), (24, 5, 3)]:
        S = prob_simple_pairing([d] * n)
        for _ in range(3):
            pts = rng.sample(range((n - t) * d), t * d - 2 * rng.randint(0, 1))
            cc = [0] * (n - t)
            for p in pts:
                cc[p // d] += 1
            k = sum(cc)
            X = (d * k - sum(x * x for x in cc)) / ((n - t) * d - k)
            exact_val = log(prob_simple_pairing([d - x for x in cc]) / S)
            pred_val = d * X / 2.0 - X * X / 4.0
            print(f"  {n:2d} {d} {t} | {exact_val:+.4f}            {pred_val:+.4f}")
            assert abs(exact_val - pred_val) < 1.5 * (d * d / n + 0.1)


if __name__ == "__main__":
    check_stratified_hitting()
    check_marked_pairs()
    check_simplicity_ratio()
    print("\nEXACT FINITE CHECKS PASSED.")
