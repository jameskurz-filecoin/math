#!/usr/bin/env python3
"""Numerical and exact checks for the Section 4 repairs in Paper 25.

Parts (independent; run all, or one with --part NAME):
  scales  exact monomial algebra for the displayed orders in n, dbar, L = ln n
  b1-1e3, b1-1e4
          Lemma 4.7(1): error of a-bar, b-bar on a Poisson-degree model, dbar = 10^3, 10^4
  odds    Lemma 4.7(1): rescaled odds (exact enumeration, local CLT, exact 2D recursion)
  b2      Theorem 4.10, F_1..F_4 per-j_1 costs, and Step I.2 constants

These are checks of orders, identities and constants. They are not a proof.
"""
from __future__ import annotations

import argparse
import itertools
import math
from fractions import Fraction as Fr

import numpy as np


# --------------------------------------------------------------------------- scales
class Mono:
    """n^a dbar^b L^c, with exact rational exponents."""

    def __init__(self, n=0, d=0, L=0):
        self.e = (Fr(n), Fr(d), Fr(L))

    def __mul__(self, o):
        return Mono(*(x + y for x, y in zip(self.e, o.e)))

    def __truediv__(self, o):
        return Mono(*(x - y for x, y in zip(self.e, o.e)))

    def __pow__(self, k):
        return Mono(*(x * Fr(k) for x in self.e))

    def __eq__(self, o):
        return self.e == o.e

    def at(self, beta):
        """Power of n at dbar = n^beta (logs ignored)."""
        return self.e[0] + self.e[1] * Fr(beta)

    def __repr__(self):
        return "n^%s d^%s L^%s" % self.e


def part_scales() -> None:
    n, d, L, H = Mono(1), Mono(0, 1), Mono(0, 0, 1), Fr(1, 2)
    rho, a = L / d, L
    az = L ** 3 / d ** 2
    kap = az
    t = n * rho
    r0 = n * az
    mu, xbar, m1 = t * t / n, t * t / n * d, n * a
    j1bar = r0 * rho
    win = t / L                       # k / L, the window for beta
    sx, sb = mu ** H * d, (t * a) ** H  # Std(x2), Std(beta~)
    eps_det = L ** 3 / d ** Fr(3, 2)
    eta1 = L ** 5 / d ** 2
    M = Mono

    eq = {  # displayed orders: (computed, printed)
        "B1 (gT) linear part of eps_a": (rho * L * (n * d * a) ** H / (n * a), M(-H, -H, Fr(3, 2))),
        "B1 cubic remainder": (rho ** 3 * (n * d ** 3) ** H * (n * a ** 2) ** H / (n * a), eps_det),
        "B1 removed set B": (rho * (t * L ** 3) ** H * (t * d) ** H / (n * a), M(0, -Fr(3, 2), Fr(5, 2))),
        "B1 r0 rho az": (r0 * rho * az, M(1, -5, 7)),
        "B1 r0 rho (gT)": (r0 * rho * M(-H, -H, Fr(3, 2)), M(H, -Fr(7, 2), Fr(11, 2))),
        "B1 centred error": (eps_det * r0 * rho ** 2, M(1, -Fr(11, 2), 8)),
        "B1 s_tot^2 r0 rho": (eps_det ** 2 * r0 * rho, M(1, -6, 10)),
        "B2 F3 bias per j1": ((L / d) ** H / n * rho ** 4 * n * d ** 2, M(0, -Fr(5, 2), Fr(9, 2))),
        "B2 F3 a r1 per j1": ((L / d) ** H / n * a * r0, M(0, -Fr(5, 2), Fr(9, 2))),
        "F1 variance per j1": (a ** 2 * r0 / n, eta1),
        "F1 mean shift per j1": (a * r0 / n, M(0, -2, 4)),
        "F4 linear j1-shift": ((r0 / (n * d)) * a, M(0, -3, 4)),
        "F4 beta-quadratic j1-shift": (r0 * rho * a ** 2 * r0 / t ** 2, M(0, -3, 7)),
        "recentring step per j1": (rho * (d * L) ** H, M(0, -H, Fr(3, 2))),
        "recentring, F4 quadratic": (r0 * rho / t ** 2 * win * rho * (d * L) ** H, M(0, -Fr(5, 2), Fr(7, 2))),
        "E_M2: r0 dx^2/(n t d) = (r0 a/n) dx^2/(mu d^2)": (r0 / (n * t * d), r0 * a / n / (mu * d ** 2)),
        "E_M2: m_U th0^2 a^2 = (r0 a^2/n) dx^2/(mu d^2)": (r0 * a ** 2 / (t * d) ** 2, r0 * a ** 2 / n / (mu * d ** 2)),
        "I.3 h(x2) on (A3)": (L ** -5 * t / L ** 3, M(1, -1, -7)),
        "I.3 tangent terms r0 a": (r0 * a, M(1, -2, 4)),
        "I.2(d) Q_cov = kap d i^2/t, per i": (kap * d / L ** 3, M(0, -1, 0)),
        "D_T2 fluctuation / Std(beta~)": (rho * L * (t * d) ** H / sb, M(0, -H, Fr(3, 2))),
    }
    for name, (got, printed) in eq.items():
        assert got == printed, (name, got, printed)
    print(f"  {len(eq)} displayed orders agree exactly")

    grid = [Fr(1, 5) + Fr(k, 3000) for k in range(1, 400)]   # 1/5 < beta < 1/3
    vanish = {
        "r0 rho (rho^2 + az)": r0 * rho * az, "r0 rho (gT)": M(H, -Fr(7, 2), Fr(11, 2)),
        "|eps_a| r0 rho^2": eps_det * r0 * rho ** 2, "|eps_a|^2 r0 rho": eps_det ** 2 * r0 * rho,
        "eta1' at the mean j1": eta1 * j1bar, "F3 at the mean j1": M(0, -Fr(5, 2), Fr(9, 2)) * j1bar,
        "F4 shift at the mean j1": M(0, -3, 7) * j1bar, "r0 a^2 / n": r0 * a ** 2 / n,
        "F3 Std term": (L / d) ** H / n * r0 * sx, "I.3 h vs n/(d L^2)": M(0, 0, -1),
    }
    for name, m in vanish.items():
        ok = all(m.at(b) < 0 for b in grid) or (m.e[0] == m.e[1] == 0 and m.e[2] < 0)
        assert ok, name
    print(f"  {len(vanish)} error scales are o(1) for every 1/5 < beta < 1/3")

    needs_care = {  # these are why the repairs were necessary
        "old b-bar cost r0 (rho^2 + az)": (r0 * az, Fr(1, 4)),
        "factor rho alone, worst case r0 rho |eps_a|": (r0 * rho * eps_det, Fr(2, 9)),
        "F3 cost at j1 = r1": (M(0, -Fr(5, 2), Fr(9, 2)) * r0, Fr(2, 9)),
        "F4 recentring at j1 = r1": (M(0, -Fr(5, 2), Fr(7, 2)) * r0, Fr(2, 9)),
    }
    for name, (m, thr) in needs_care.items():
        assert m.at(thr) == 0 and m.at(Fr(21, 100)) > 0
        print(f"  diverges for beta < {thr}: {name}  ~ {m}")
    for m in (M(0, -Fr(5, 2), Fr(9, 2)), M(0, -3, 7), M(0, -3, 6), M(0, -Fr(5, 2), Fr(7, 2)), M(0, -Fr(7, 2), Fr(13, 2))):
        assert (m / eta1).e[1] < 0          # per-j1 costs are below eta1' = L^5/d^2
    print("  all per-j1 costs of F2, F3, F4 and the recentring are o(eta1')")


# --------------------------------------------------------------------------- b1
def part_b1(ds=(1.0e3, 1.0e4)) -> None:
    """Counts of vertices per (d_w, c_w) cell are independent Poissons (a Poissonised vertex set,
    with B removed by exact thinning), so n = dbar^(1/beta) is reachable without listing vertices."""
    beta = 0.22
    for d in ds:
        n = int(d ** (1 / beta))
        L = math.log(n)
        a = 2 * math.log(d)
        rho = a / d
        lg = np.vectorize(math.lgamma)
        w = 9 * math.sqrt(d)
        D = np.arange(int(d - w), int(d + w) + 1).astype(float)
        c = np.arange(2, int(a + 14 * math.sqrt(a)) + 1).astype(float)
        dl = D - d
        pD = np.exp(-d + D * math.log(d) - lg(D + 1)) * (1 - rho * np.exp(-rho * dl))
        pD /= pD.sum()
        f = rho
        logb = (lg(D + 1)[:, None] - lg(c + 1)[None, :] - lg(D[:, None] - c[None, :] + 1)
                + c[None, :] * math.log(f) + (D[:, None] - c[None, :]) * math.log1p(-f))
        P2 = -np.expm1(D * math.log1p(-f) + np.log1p(D * f / (1 - f)))
        cell = np.exp(logb) / P2[:, None]
        cell *= (pD / cell.sum(1))[:, None]
        cell /= cell.sum()
        P2s = -math.expm1(d * math.log1p(-f) + math.log1p(d * f / (1 - f)))
        h = np.expm1(-rho * dl - np.log(P2 / P2s))[:, None]      # g_u/g_* - 1
        DD, CC = D[:, None], c[None, :]
        inB = np.clip(rho * np.exp(-rho * dl), 0, 1)[:, None]

        az = a * (1 - rho) ** d
        r0 = n * az / 2
        r2 = r0
        gT = rho * math.sqrt(d / (n * a))                       # one standard deviation, no L
        rows = []
        for seed in range(40):
            rng = np.random.default_rng([134, int(d), seed])
            S = rng.poisson(n * cell * (1 - inB)).astype(float)  # vertices of U_1 outside B
            fp = (S * CC).sum() / (S * DD).sum()
            eps = (S * (CC - fp * DD) * h).sum() / (fp * (S * DD * (1 + h)).sum())
            abar = (S * CC * (1 + h)).sum() / (S * DD * (1 + h)).sum()
            # exact identities behind (4.2): a = f'(1 + eps), 1 - a = (1 - f')(1 - f' eps/(1 - f'))
            assert abs(abar / fp - 1 - eps) < 1e-12
            assert abs((1 - abar) / (1 - fp) - 1 + fp * eps / (1 - fp)) < 1e-13
            q = fp / (1 - fp)
            mean_j2 = 2 * r2 * fp / (1 + fp)
            worst = 0.0
            for s in (-3, -1, 0, 1, 3):                         # j2 at s standard deviations
                j2 = mean_j2 + s * math.sqrt(mean_j2)
                mUU = 2 * r2 - 2 * j2
                lhs = j2 * math.log1p(eps) + mUU * math.log1p(-q * eps)
                rhs = eps / (1 - fp) * (j2 - fp * (mUU + j2))
                assert lhs <= rhs + 1e-9 * (1 + abs(j2 * eps))  # inequality (4.3)
                worst = max(worst, lhs)
            rows.append((eps, 2 * r2 * q * abs(eps), worst))
        R = np.array(rows)
        rms = math.sqrt((R[:, 0] ** 2).mean())
        det = L ** 3 / d ** 1.5
        old = 2 * r0 * (rho ** 2 + az)
        print(f"  dbar={d:.0e} n={n:.2e} (dbar = n^{beta})  r0={r0:.2e}")
        print(f"    rms eps_a = {rms:.2e};  az = {az:.2e}, rho^2 = {rho**2:.2e}, (gT) sd = {gT:.2e}, worst-case bound = {det:.2e}")
        print(f"    old bound on ln b^mUU error 2 r0 (rho^2+az)  = {old:.2e}")
        print(f"    measured |ln b^mUU error|                    = {R[:,1].max():.2e} (max of 40)")
        print(f"    measured a^j2 b^mUU error, |j2-mean| <= 3 sd = {R[:,2].max():.2e} (max of 40)")
        assert np.abs(R[:, 0]).max() <= rho ** 2 + az + L * gT        # mean part + (gT) part
        assert np.abs(R[:, 0]).max() <= det                            # stated deterministic bound
        assert R[:, 1].max() <= 2 * r0 * rho * 1.2 * (rho ** 2 + az + L * gT)   # factor-rho bound
        assert R[:, 1].max() < 1e-1 * old
        assert R[:, 2].max() <= R[:, 1].max() + 1e-9


# --------------------------------------------------------------------------- odds
def part_odds() -> None:
    rng = np.random.default_rng(7)
    # (i) exact enumeration: rescaling odds keeps the conditioned law; generating identity (all cases)
    for _ in range(20):
        N, mU, j2 = 7, 4, int(rng.integers(0, 4))
        o, A, B = rng.uniform(.05, .6, N), rng.uniform(.1, .9, N), rng.uniform(.1, .9, N)

        def cond(od):
            num = den = 0.0
            for S in itertools.combinations(range(N), mU):
                wt = math.prod(od[list(S)])
                inner = sum(math.prod(A[list(Y)]) * math.prod(B[[u for u in S if u not in Y]])
                            for Y in itertools.combinations(S, j2)) / math.comb(mU, j2)
                num += wt * inner
                den += wt
            return num / den
        assert abs(cond(o) / cond(3.7 * o) - 1) < 1e-12
    print("  rescaled odds leave the law given |S_2| = m_U unchanged (20 exact enumerations)")

    # (ii) local CLT at every j3: rescaled odds vs unscaled odds
    n0, r2 = 4000, 100
    d = 1000
    a = 2 * math.log(d)
    D = rng.poisson(d, n0).astype(float)
    base = D * np.exp(-a / d * (D - d))
    base /= base.sum()

    def pmf(od, top):
        p = od / (1 + od)
        v = np.zeros(top + 1)
        v[0] = 1
        for x in p:
            v[1:] = v[1:] * (1 - x) + v[:-1] * x
            v[0] *= 1 - x
        return v
    for j3 in (0, r2 // 4, r2, 2 * r2 - 5):
        mU = 2 * r2 - j3
        new, oldp = pmf(mU * base, 2 * r2)[mU], pmf(2 * r2 * base, 2 * r2)[mU]
        print(f"  j3={j3:3d} m_U={mU:3d}: sqrt(m_U+1) P(|S_2|=m_U) = {new*math.sqrt(mU+1):.3f} rescaled, {oldp*math.sqrt(mU+1):.1e} unscaled")
        assert new * math.sqrt(mU + 1) > 0.2
    assert oldp < 1e-30

    # (iii) exact 2D recursion against a-bar^j2 b-bar^mUU
    f = a / d
    c = rng.binomial(D.astype(int), f)
    c = np.where(c < 2, 2, c).astype(float)
    A, B = c / D, 1 - c / D
    J2 = 6
    for j3 in (0, 25, 100):
        for j2 in (0, 2, 6):
            mU = 2 * r2 - j3 - j2
            mUU = mU - j2
            od = mU * base
            F = np.zeros((J2 + 1, mUU + 1))
            F[0, 0] = 1
            G = np.zeros(mU + 1)
            G[0] = 1
            for x, y, z in zip(od * A, od * B, od):
                T = F.copy()
                T[1:, :] += x * F[:-1, :]
                T[:, 1:] += y * F[:, :-1]
                F = T
                G[1:] = G[1:] + z * G[:-1]
            exact = F[j2, mUU] / G[mU] / math.comb(mU, j2)
            ab, bb = (od * A).sum() / od.sum(), (od * B).sum() / od.sum()
            ratio = exact / (ab ** j2 * bb ** mUU)
            print(f"  j3={j3:3d} j2={j2}: exact / (a^j2 b^mUU) = {ratio:.4f}")
            assert 0.8 < ratio < 1.25


# --------------------------------------------------------------------------- b2
def part_b2() -> None:
    phi = lambda u: u * math.log(u) - u + 1
    r19 = phi(1.9) / 1.9
    us = np.linspace(1.9, 500, 200001)
    assert (((us * np.log(us) - us + 1) / us) >= r19 - 1e-15).all() and 0.168 < r19 < 0.2
    print(f"  phi(1.9)/1.9 = {r19:.5f}: e^(-0.15 i) holds for i >= 1.9 mu, e^(-0.2 i) does not")

    print("  Per-j1 costs with leading constants a = 2 ln d, z = rho^2/e^2, r0 = n a z/2 (dbar = n^0.21):")
    for d in (1e3, 1e4, 1e40, 1e120):
        ln_d = math.log(d)
        L = ln_d / 0.21
        a = 2 * ln_d
        rho = a / d
        az = a * rho ** 2 / math.e ** 2
        r_n = az / 2                                    # r0 / n
        lam = math.sqrt(L / d)                          # n * lambda_3 / j1
        f3 = lam * (rho ** 4 * d ** 2 + a * r_n)        # bias + a r1, per j1
        f1 = a ** 2 * r_n
        eta = L ** 5 / d ** 2
        ln_n = L
        lg = lambda x: x / math.log(10)
        lg_mean = lg(ln_n + math.log(r_n) + math.log(rho) + math.log(eta + f3))
        lg_unif = lg(ln_n + math.log(r_n) + math.log(f3))
        print(f"    dbar={d:.0e}: F3 {f3:.2e}, F1 {f1:.2e}, eta1'=L^5/d^2 {eta:.2e}, F3/eta1' {f3/eta:.2e}; "
              f"log10 of total cost: eta1' at mean j1 {lg_mean:.1f}, F3 at j1=r1 {lg_unif:.1f}")
        assert f3 < eta and f1 < eta
    # at truly large n the mean cost vanishes while the uniform cost does not
    lg_n = 1200.0
    lg_d = 0.21 * lg_n
    lgL = math.log10(lg_n * math.log(10))
    assert lg_n + 9 * lgL - 5 * lg_d < 0 < lg_n + 7.5 * lgL - 4.5 * lg_d
    print(f"  n=10^1200, dbar=n^0.21: n L^9/d^5 = 10^{lg_n+9*lgL-5*lg_d:.0f}, but uniform F3 cost n L^7.5/d^4.5 = 10^{lg_n+7.5*lgL-4.5*lg_d:.0f}")

    std = lg_n / 2 + 4.5 * lgL - 2.5 * lg_d
    assert std < 0
    print(f"  same n: F3 standard-deviation term sqrt(n) L^4.5/d^2.5 = 10^{std:.0f} for every j1 <= r1")
    print("  note: at dbar = 10^3, 10^4 the powers of L still dominate, so only the ratio F3/eta1' is informative there")


PARTS = {"scales": part_scales, "b1-1e3": lambda: part_b1((1.0e3,)), "b1-1e4": lambda: part_b1((1.0e4,)),
         "odds": part_odds, "b2": part_b2}

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", choices=sorted(PARTS))
    args = ap.parse_args()
    for name in ([args.part] if args.part else PARTS):
        print(f"[{name}]")
        PARTS[name]()
        print(f"[{name}] PASS")
