"""Exact 2-D convolution verification of Lemma 7-H (stratified sampling with unequal blocks).

N blocks of sizes d_v, with c_v half-edges in stratum 1 and d_v - c_v in stratum 0.
Computes exact hitting probabilities F(h) and F_1(k) via direct 2-D convolution over all
valid splits (h_1, h_0) with f_j <= 1/2, checking both the deterministic exponent bound
and the full stratified inequality against correlated unequal-block configurations.
"""
import numpy as np
from math import comb, lgamma, log
from scipy.signal import convolve2d
from scipy.optimize import brentq


def lb(n, k):
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)


def KL(a, b):
    r = 0.0
    if a > 0:
        r += a * log(a / b)
    if a < 1:
        r += (1 - a) * log((1 - a) / (1 - b))
    return r


def lbin(s, g, h):
    return lb(s, h) + h * log(g) + (s - h) * log(1 - g)


def main():
    rng = np.random.default_rng(7)
    print("  N  dmin-dmax  rho  corr |   A (must be <=0)     B (<= ln Theta)   | crude-penalty / actual excess at max |f1-f|")
    configs = [
        (40, 8, 20, 0.22, 1),
        (50, 10, 24, 0.18, 1),
        (60, 6, 30, 0.20, 1),
        (60, 6, 30, 0.20, -1),
        (80, 12, 20, 0.15, 1),
        (50, 4, 28, 0.25, 0),
    ]
    for N, dlo, dhi, rho, cor in configs:
        d = rng.integers(dlo, dhi + 1, N)
        if cor == 1:
            c = np.clip(np.round(rho * d * 1.6 * d / d.mean() * rng.uniform(0.6, 1.4, N)).astype(int), 1, d - 1)
        elif cor == -1:
            c = np.clip(np.round(rho * d * 1.6 * d.mean() / d * rng.uniform(0.6, 1.4, N)).astype(int), 1, d - 1)
        else:
            c = np.clip(rng.binomial(d, 1.6 * rho), 1, d - 1)
        s1 = int(c.sum())
        s0 = int(d.sum()) - s1
        MU = int(d.sum())
        k = int(round(rho * MU))
        f = k / MU
        fs = brentq(lambda g: np.sum(d * g / (1 - (1 - g) ** d)) - k, 1e-12, f)
        z = (1 - fs) ** d
        w = z / (1 - z)
        wbar = np.sum(d * w) / MU
        wmax = w.max()
        wt1 = np.sum(c * w) / s1
        wt0 = np.sum((d - c) * w) / s0
        Gh = np.sum(np.log(1 - z)) + MU * KL(f, fs)

        P = np.array([[1.0]])
        for cv, dv in zip(c, d):
            a = np.array([comb(int(cv), i) * fs ** i * (1 - fs) ** (int(cv) - i) for i in range(int(cv) + 1)])
            b = np.array([comb(int(dv - cv), i) * fs ** i * (1 - fs) ** (int(dv - cv) - i) for i in range(int(dv - cv) + 1)])
            K = np.outer(a, b)
            K[0, 0] = 0.0
            P = convolve2d(P, K)

        tot = sum(P[h, k - h] for h in range(max(0, k - P.shape[1] + 1), min(k, P.shape[0] - 1) + 1))
        lF1 = log(tot) - lbin(MU, fs, k)
        A = -9.0
        B = -9.0
        best = None
        for h1 in range(1, min(s1, k) + 1):
            h0 = k - h1
            if h0 >= P.shape[1] or h1 >= P.shape[0] or P[h1, h0] <= 1e-280:
                continue
            f1, f0 = h1 / s1, h0 / s0
            if max(f1, f0) > 0.5:
                continue
            g1, g0 = f1 / (1 + wt1), f0 / (1 + wt0)
            ex = np.sum(np.log(1 - (1 - g1) ** c * (1 - g0) ** (d - c))) + s1 * KL(f1, g1) + s0 * KL(f0, g0) - Gh
            R = 2 * wmax * (s1 * (f1 - f) ** 2 + s0 * (f0 - f) ** 2) + 2 * (
                s1 * abs(f1 - f) * abs(wt1 - wbar) + s0 * abs(f0 - f) * abs(wt0 - wbar)
            )
            A = max(A, ex - R)
            lF = log(P[h1, h0]) - lbin(s1, fs, h1) - lbin(s0, fs, h0)
            B = max(B, lF - lF1 - R)
            if best is None or abs(f1 - f) > best[0]:
                best = (abs(f1 - f), R, lF - lF1, 2 * wmax * s1 * (f1 - f) ** 2)
        assert A <= 1e-12, f"Exponent bound violated: A={A}"
        assert B <= 0.05, f"Full inequality violated: B={B}"
        print(
            f"  {N:3d} {dlo:3d}-{dhi:<3d}  {rho:.2f}  {cor:+d}  |  {A:+.3e}        {B:+.4f}        | "
            f"crude {best[3]:.3e}  actual {best[2]:+.3e}  (|f1-f|={best[0]:.3f}, wt1-wbar={wt1 - wbar:+.2e})"
        )
    print("Exact 2-D convolution check of Lemma 7-H PASSED (0 violations).")


if __name__ == "__main__":
    main()
