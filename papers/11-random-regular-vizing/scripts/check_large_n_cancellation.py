"""High-precision large-n verification of simplicity-weight cancellation and pair bounds.

Computes, using mpmath arbitrary-precision arithmetic:
  - ln(S_U/S), ln W (the non-trivial single-set simplicity weight), and daz/2;
  - Omega = ln(W_pair / W^2) at overlap r = mu;
  - pairing-model exponent excess at r = mu + sqrt(mu) versus 4*z*Delta.
"""

import sys
from mpmath import mp, mpf, log, exp, sqrt, floor, loggamma, nstr


def kl(a, b):
    return a * log(a / b) + (1 - a) * log((1 - a) / (1 - b))


def lbinom(n, k):
    return loggamma(n + 1) - loggamma(k + 1) - loggamma(n - k + 1)


def solve_fs(f, d):
    g = f
    for _ in range(100000):
        g2 = f * (1 - exp(d * mp.log1p(-g)))
        if abs(g2 - g) < f * mpf(10) ** (-mp.dps + 15):
            return g2
        g = g2
    raise RuntimeError("solve_fs failed to converge")


def ghat(k, N, d):
    f = k / (N * d)
    g = solve_fs(f, d)
    z = exp(d * mp.log1p(-g))
    th = log((1 - g) / ((1 - z) * (1 - f)))
    return N * mp.log1p(-z) + N * d * kl(f, g), th, g, z, f


def qmode(p, q, tau):
    A = 1 - tau
    B = (1 - p - q) + tau * (p + q)
    C = -tau * p * q
    return 2 * (-C) / (B + sqrt(B * B - 4 * A * C))


def threshold(n, d, ln10n: int):
    old_dps = mp.dps
    mp.dps = ln10n + 25

    def phi(t):
        return lbinom(n, t) - (n - t) * exp(d * mp.log1p(-t / n))

    lo, hi = n / d, n * log(d) / d
    for _ in range(int(ln10n * 3.4) + 30):
        m = (lo + hi) / 2
        if phi(m) < 0:
            lo = m
        else:
            hi = m
    res = floor(hi)
    mp.dps = old_dps
    return mpf(res)


def binom_law(d, f, z, jmax, cond):
    out = []
    lp = d * mp.log1p(-f)
    p = exp(lp)
    mean = d * f
    tol = mpf(10) ** (-mp.dps - 5)
    for j in range(jmax + 1):
        out.append(p if (j > 0 or not cond) else mpf(0))
        if j > mean + 20 and p < tol:
            break
        p = p * (d - j) / (j + 1) * f / (1 - f)
    return [x / (1 - z) for x in out] if cond else out


def run_case(ln10n: int, alpha: float) -> None:
    mp.dps = int(ln10n * 2.2) + 60
    n = mpf(10) ** ln10n
    d = floor(n ** mpf(alpha))
    t = threshold(n, d, ln10n)
    rho = t / n
    a = rho * d
    M = n * d
    N = n - t

    e0 = rho * rho * M / 2
    for _ in range(60):
        G, th, fs, zs, f = ghat(t * d - 2 * e0, N, d)
        tau = exp(-2 * th)
        e1 = qmode(rho, rho, tau) * M / 2
        if abs(e1 - e0) < mpf(10) ** (-20):
            break
        e0 = e1
    k0 = t * d - 2 * e0
    G, th, fs, zs, f = ghat(k0, N, d)
    tau = exp(-2 * th)
    jmax = min(int(mp.dps * 6), int(d))
    pc = binom_law(d, fs, zs, jmax, True)
    p1 = 2 * e0 / (t * d)
    py = binom_law(d, p1, mpf(0), jmax, False)

    Ec2 = sum(p * j * (j - 1) for j, p in enumerate(pc))
    T2 = N * Ec2
    X = (d * k0 - T2 - k0) / (N * d - k0)
    SU = d * X / 2 - X * X / 4
    Ey2 = d * (d - 1) * p1 * p1
    S2 = t * (d * (d - 1) * (1 - p1) ** 2)
    cut = -S2 * T2 / (2 * k0 * k0)
    lam = t * Ey2 / (4 * e0)
    ins = -lam - lam * lam
    lnW = SU + cut + ins

    g = rho
    for _ in range(2000):
        g2 = rho * (1 - (1 - tau) * g * g) / (1 - (1 - tau) * g)
        if abs(g2 - g) < rho * mpf(10) ** (-mp.dps + 15):
            break
        g = g2
    gst = g2
    kap = gst / rho
    single = M / 2 * mp.log1p(-(1 - tau) * gst ** 2) + M * kl(rho, gst) + G
    mu = t * t / n

    results = {}
    for lab, r in [("mu", mu), ("mu+sqrt(mu)", mu + sqrt(mu)), ("2mu", 2 * mu)]:
        u = t - r
        NO = n - 2 * t + r
        m1 = 2 * e0
        k1 = k0
        m4 = N * d - k1
        i1 = m1 * r / t
        i2 = r * d - i1
        b1 = k1 * u / N
        b2 = u * d - b1
        R = [i1 / m1, i2 / k1, b1 / k1, b2 / m4]
        sz = [m1, k1, k1, m4]
        gs = [kap * x for x in R]
        st1 = (
            m1 / 2 * mp.log1p(-(1 - tau) * gs[0] ** 2)
            + k1 * mp.log1p(-(1 - tau) * gs[1] * gs[2])
            + m4 / 2 * mp.log1p(-(1 - tau) * gs[3] ** 2)
            + sum(s * kl(x, y) for s, x, y in zip(sz, R, gs))
        )
        eII = m1 / 2 * qmode(R[0], R[0], tau)
        eIB = k1 * qmode(R[1], R[2], tau)
        eBB = m4 / 2 * qmode(R[3], R[3], tau)
        s_vec = [m1 - i1, k1 - i2, k1 - b1, m4 - b2]
        h_vec = [i1 - 2 * eII, b1 - eIB, i2 - eIB, b2 - 2 * eBB]
        ff = [x / y for x, y in zip(h_vec, s_vec)]
        k2 = sum(h_vec)
        G2, _, fs2, z2, f2 = ghat(k2, N, d)
        gg = [x * (1 - z2) for x in ff]
        q0, q1, q2, q3 = (1 - x for x in gg)
        rA, zA = q0 / q1, exp(d * mp.log1p(-gg[1]))
        hitA = mpf(0)
        for p in py:
            if p != 0:
                hitA += p * mp.log1p(-zA)
            zA *= rA
        hitA *= u
        rO, zO = q2 / q3, exp(d * mp.log1p(-gg[3]))
        hitO = mpf(0)
        for p in pc:
            if p != 0:
                hitO += p * mp.log1p(-zO)
            zO *= rO
        hitO *= NO
        st2 = hitA + hitO + sum(x * kl(y, w) for x, y, w in zip(s_vec, ff, gg))
        diff = st1 + (st2 - G2) + G - single
        Delta = sum(x * (y - rho) ** 2 for x, y in zip(sz, R))

        g3, g4 = h_vec[2] / s_vec[2] * (1 - z2), h_vec[3] / s_vec[3] * (1 - z2)
        E = {key: mpf(0) for key in ("I", "A", "B", "I2", "A2", "B2", "C2")}
        r_g = (1 - g3) / (1 - g4)
        zv = exp(d * mp.log1p(-g4))
        for c_val, prob in enumerate(pc):
            if prob != 0:
                w = prob / (1 - zv)
                mI = c_val * g3 * w
                mB = (d - c_val) * g4 * w
                mA = c_val * prob - mI
                I2 = c_val * (c_val - 1) * g3 * g3 * w
                B2 = (d - c_val) * (d - c_val - 1) * g4 * g4 * w
                IA = c_val * (c_val - 1) * g3 * (1 - g3) * w
                A2 = c_val * (c_val - 1) * prob - 2 * IA - I2
                IB = c_val * g3 * (d - c_val) * g4 * w
                AB = c_val * (d - c_val) * g4 * w - IB
                for key, val in zip(("I", "A", "B", "I2", "A2", "B2", "C2"), (mI, mA, mB, I2, A2, B2, I2 + A2 + B2 + 2 * (IA + IB + AB))):
                    E[key] += NO * val
            zv *= r_g
        kO = E["I"] + E["A"] + E["B"]
        Xp = (d * kO - E["C2"] - kO) / (NO * d - kO)
        OO = d * Xp / 2 - Xp * Xp / 4
        cI = -(d - 1) * (E["I"] / (r * d)) * E["I2"] / (2 * E["I"])
        cA = -(d - 1) * (E["A"] / (u * d)) * E["A2"] / (2 * E["A"])
        cB = -(d - 1) * (E["B"] / (u * d)) * E["B2"] / (2 * E["B"])
        eAB = b1 - eIB
        q_ab = eAB / (u * d)
        ab = -((d - 1) * q_ab) ** 2 / 2
        la = (d - 1) * ((m1 - 2 * i1 + 2 * eII) / (u * d)) / 2
        lb = (d - 1) * (2 * eBB / (u * d)) / 2
        aa = -la - la ** 2 - lb - lb ** 2
        Om = OO + cI + cA + cB + ab + aa - 2 * lnW
        results[lab] = (diff, 4 * zs * Delta, Om)

    daz2 = d * a * zs / 2
    diff_mu, _, om_mu = results["mu"]
    diff_sq, bnd_sq, _ = results["mu+sqrt(mu)"]
    diff_2m, bnd_2m, _ = results["2mu"]
    print(
        f"  n=1e{ln10n:<3d} d=n^{alpha:<4.2f} | ln(S_U/S)={nstr(SU, 3):>8s} | "
        f"lnW={nstr(lnW, 7):>10s} (daz/2={nstr(daz2, 7):>10s}) | "
        f"Om(mu)={nstr(om_mu, 3):>10s} | exc(mu+sqrt)={nstr(diff_sq, 3):>9s}"
    )
    assert abs(lnW / daz2 - 1) < mpf("1e-2"), f"lnW vs daz/2 mismatch: {lnW} vs {daz2}"
    assert abs(om_mu) < mpf("1e-1"), f"Omega cancellation failed: {om_mu}"
    assert diff_mu < mpf("1e-100"), f"Excess at mu unexpectedly large: {diff_mu}"
    assert diff_sq <= bnd_sq, f"Excess at mu+sqrt(mu) exceeded 4*z*Delta: {diff_sq} > {bnd_sq}"
    assert diff_2m <= bnd_2m, f"Excess at 2*mu exceeded 4*z*Delta: {diff_2m} > {bnd_2m}"
    sys.stdout.flush()


if __name__ == "__main__":
    cases = [
        (100, 0.05),
        (100, 0.10),
        (100, 0.20),
        (100, 0.30),
        (100, 0.40),
        (100, 0.45),
        (300, 0.05),
        (300, 0.25),
        (300, 0.40),
    ]
    print("High-precision large-n simplicity-weight cancellation and pair-bound verification:")
    for ln10n, alpha in cases:
        run_case(ln10n, alpha)
    print("\nLARGE-N CANCELLATION CHECKS PASSED.")
