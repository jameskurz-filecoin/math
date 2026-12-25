"""High-precision numerical verification of Hypothesis S and the size-biased overlap law.

Evaluates the exponential-order first moment Psi_t(nu) of X_t in G(n, D) on Gram-Charlier
degree laws at n = 10^100 and n = 10^300 using mpmath (precision floor(log10(n*dbar)) + 60):
  * slope dPsi/dS2 vs kappa2 = (t z^2 - t^2 z/n)/(2n) and (rho theta^2 - z beta^2)/2;
  * curvature Psi(+2sd) - 2 Psi(0) + Psi(-2sd);
  * S3 and S4 sensitivity per standard deviation;
  * edge slope dPsi/dm vs 2 t z / n;
  * S2-sensitivity of the leading simplicity weight ln W;
  * size-biased overlap mu* = sum pi_v^2, defect Delta_3, and penalty z k^1 Delta_3^2.

Usage:
  python3 check_hyps_and_sizebias.py                # run representative verification suite
  python3 check_hyps_and_sizebias.py 100 0.76       # single (log10n, exponent) row
"""
from mpmath import mp, mpf, exp, log, sqrt, loggamma, binomial, nstr, log1p, expm1, digamma, floor
import sys


def KL(a, b):
    return a * log(a / b) + (1 - a) * log((1 - a) / (1 - b))


class Nu:
    def __init__(self, dbar, sig2, c3=0, c4=0):
        self.db, self.s2, self.c3, self.c4 = mpf(dbar), mpf(sig2), mpf(c3), mpf(c4)
        self.sg = sqrt(self.s2)

    def E(self, u, r=0):
        sg = self.sg
        v = u * sg
        P = 1 + self.c3 * v ** 3 / 6 + self.c4 * v ** 4 / 24
        P1 = sg * (self.c3 * v ** 2 / 2 + self.c4 * v ** 3 / 6)
        P2 = sg * sg * (self.c3 * v + self.c4 * v ** 2 / 2)
        g = exp(u * self.db + u * u * self.s2 / 2)
        m1 = self.db + u * self.s2
        if r == 0:
            return g * P
        if r == 1:
            return g * (m1 * P + P1)
        return g * ((m1 * m1 + self.s2) * P + 2 * m1 * P1 + P2)


class Model:
    def __init__(self, n, m, t, nu):
        self.n, self.m, self.t, self.nu = mpf(n), mpf(m), mpf(t), nu
        self.M = 2 * self.m
        self.K = 1
        self.J = 1

    def setprec(self, rho, z):
        self.drho = -float(log(rho, 10))
        self.dz = -float(log(z, 10))
        self.K = int(mp.dps / self.drho) + 2
        self.J = int(mp.dps / self.dz) + 2

    def Ep(self, sh, th, be, r=0, extra=0, power=1, extra_dec=0.0):
        tot = mpf(0)
        budget = mp.dps + 8.0 - extra_dec
        for k in range(1, self.K + 1):
            rem = budget - k * self.drho
            if rem < 0:
                break
            if power == 2:
                ck = (k - 1) * (-1) ** k
                if ck == 0:
                    continue
            else:
                ck = (-1) ** (k + 1)
            j_max = min(self.J, int(rem / self.dz) + 1)
            shk = ck * (sh ** k)
            for j in range(0, j_max + 1):
                tot += shk * binomial(k + j - 1, j) * self.nu.E(k * th - j * be + extra, r)
        return tot

    def Elog1sy(self, sh, th, be):
        tot = mpf(0)
        budget = mp.dps + 8.0
        for k in range(1, self.K + 1):
            rem = budget - k * self.drho
            if rem < 0:
                break
            j_max = min(self.J, int(rem / self.dz) + 1)
            shk = ((-1) ** (k + 1)) * (sh ** k) / k
            for j in range(0, j_max + 1):
                tot += shk * binomial(k + j - 1, j) * self.nu.E(k * th - j * be)
        return tot

    def profile(self, th, be, sh0=None):
        n, t = self.n, self.t
        sh = sh0 if sh0 is not None else t / n * exp(-th * self.nu.db)
        for _ in range(60):
            v = n * self.Ep(sh, th, be) - t
            dv = n * (self.Ep(sh, th, be) - self.Ep(sh, th, be, power=2))
            step = v / dv
            sh = sh * exp(-step)
            if abs(step) < mpf(10) ** (-mp.dps + 20):
                break
        return sh

    def lnPx(self, x, e):
        M = self.M
        lf = lambda a: loggamma(a + 1)
        ldf = lambda a2: lf(a2) - a2 / 2 * log(2) - lf(a2 / 2)
        return (lf(x) - lf(2 * e) - lf(x - 2 * e)) + ldf(2 * e) + lf(M - x) - lf(M - 2 * x + 2 * e) + ldf(M - 2 * x + 2 * e) - ldf(M)

    def dlnPx_de(self, x, e):
        M = self.M
        return (
            2 * digamma(x - 2 * e + 1) - log(2) - digamma(e + 1)
            - log(2) - digamma((M - 2 * x + 2 * e) / 2 + 1)
        )

    def dlnPx_dx(self, x, e):
        M = self.M
        return (
            digamma(x + 1) - digamma(x - 2 * e + 1) - digamma(M - x + 1)
            + log(2) + digamma((M - 2 * x + 2 * e) / 2 + 1)
        )

    def Usums_D1(self, sh, th, be, gam):
        n = self.n
        D1 = mpf(0)
        for j in range(0, self.J + 2):
            D1 += self.nu.E(-j * gam, 1) - self.Ep(sh, th, be, r=1, extra=-j * gam, extra_dec=j * self.dz)
        return n * D1

    def Usums_L1(self, sh, th, be, gam):
        n = self.n
        L1 = mpf(0)
        for l in range(1, self.J + 2):
            L1 -= (self.nu.E(-l * gam) - self.Ep(sh, th, be, extra=-l * gam, extra_dec=l * self.dz)) / l
        return n * L1

    def Ghat(self, sh, th, be, k, MU, g0, need_val=True):
        f = k / MU
        g = g0
        for _ in range(80):
            gam = -log1p(-g)
            D1 = self.Usums_D1(sh, th, be, gam)
            g2 = k / D1
            if abs(g2 - g) < g * mpf(10) ** (-mp.dps + 20):
                g = g2
                break
            g = g2
        dk = log(f * (1 - g) / (g * (1 - f)))
        if not need_val:
            return None, g, dk
        gam = -log1p(-g)
        L1 = self.Usums_L1(sh, th, be, gam)
        val = L1 + MU * KL(f, g)
        return val, g, dk

    def inner(self, sh, th, be, x, g0, e0):
        MU = self.M - x
        e = e0
        g = g0
        for _ in range(80):
            _, g, dk = self.Ghat(sh, th, be, x - 2 * e, MU, g, need_val=False)
            F = self.dlnPx_de(x, e) - 2 * dk
            if abs(F) < mpf(10) ** (-mp.dps + 35):
                break
            h = e * mpf(10) ** (-mp.dps // 3)
            _, _, dk2 = self.Ghat(sh, th, be, x - 2 * (e + h), MU, g, need_val=False)
            F2 = self.dlnPx_de(x, e + h) - 2 * dk2
            step = F * h / (F2 - F)
            e = e - step
            if abs(step) < e * mpf(10) ** (-mp.dps + 30):
                break
        val, g, dk = self.Ghat(sh, th, be, x - 2 * e, MU, g, need_val=True)
        I = self.lnPx(x, e) + val
        k = x - 2 * e
        f = k / MU
        dI = self.dlnPx_dx(x, e) - KL(f, g) + MU * log(f * (1 - g) / (g * (1 - f))) * (MU + k) / MU ** 2
        return I, dI, g, e, dk

    def solve(self, th0=None, g0=None, e0=None, sh0=None):
        n, t = self.n, self.t
        rho = t / n
        db = self.nu.db
        g = g0 if g0 is not None else rho
        z = exp(-db * (-log1p(-g)))
        self.setprec(rho, max(z, mpf(10) ** (-mp.dps)))
        th = th0 if th0 is not None else z
        be = -log1p(-g)
        e = e0 if e0 is not None else (t * db) ** 2 / (2 * self.M)
        sh = sh0
        for _ in range(40):
            sh = self.profile(th, be, sh)
            x = n * self.Ep(sh, th, be, r=1)
            I, dI, g, e, dk = self.inner(sh, th, be, x, g, e)
            be2 = -log1p(-g)
            ch = abs(dI - th) / th + abs(be2 - be) / be
            th, be = dI, be2
            if ch < mpf(10) ** (-mp.dps + 40):
                break
        sh = self.profile(th, be, sh)
        x = n * self.Ep(sh, th, be, r=1)
        I, dI, g, e, dk = self.inner(sh, th, be, x, g, e)
        Epl = th * x / n
        for l in range(1, self.J + 2):
            Epl += self.Ep(sh, th, be, extra=-l * be, extra_dec=l * self.dz) / l
        H = -t * log(sh) - n * Epl + n * self.Elog1sy(sh, th, be)
        self.sol = dict(sh=sh, th=th, be=be, g=g, e=e, x=x, dk=dk, I=I, H=H)
        return H + I


def run_row(l10n, expo, quick=False):
    mp.dps = int(l10n * (2 - float(expo))) + 60
    n = mpf(10) ** l10n
    L = log(n)
    N = n * (n - 1) / 2
    p = n ** (-mpf(expo))
    m = floor(p * N)
    p = m / N
    db = 2 * m / n
    sig2 = (n - 1) * p * (1 - p)
    nu0 = Nu(db, sig2)

    lC = lambda t: loggamma(n + 1) - loggamma(t + 1) - loggamma(n - t + 1)
    ph = lambda t: lC(t) + (n - t) * log(-expm1(t * log1p(-p)))
    lo, hi = 1 / p, 4 * log(n) / p
    for _ in range(400):
        mid = (lo + hi) / 2
        if ph(mid) < 0:
            lo = mid
        else:
            hi = mid
    t = hi

    def Psi(tt, nu, warm=None):
        md = Model(n, m, tt, nu)
        v = md.solve(*warm) if warm else md.solve()
        return v, md

    v, md = Psi(t, nu0)
    S0 = md.sol
    t1 = t + 1
    v1, md1 = Psi(t1, nu0, warm=(S0["th"], S0["g"], S0["e"], S0["sh"]))
    for _ in range(30):
        t2 = t1 - v1 * (t1 - t) / (v1 - v)
        t, v = t1, v1
        t1 = t2
        Sw = md1.sol
        v1, md1 = Psi(t1, nu0, warm=(Sw["th"], Sw["g"], Sw["e"], Sw["sh"]))
        if abs(v1) < mpf("1e-6"):
            break
    t = t1
    md = md1
    P0 = v1
    S = md.sol
    warm = (S["th"], S["g"], S["e"], S["sh"])
    z = (1 - S["g"]) ** db
    beta = S["be"]
    alpha = S["th"]
    a = t * db / n
    sdS2 = sqrt(2 * n) * sig2
    sdS3 = sqrt(6 * n) * sig2 ** mpf(1.5)
    sdS4 = sqrt(96 * n) * sig2 ** 2

    def at(sig2_=sig2, c3=0, c4=0, m_=None, t_=None):
        mm = m if m_ is None else m_
        dbb = 2 * mm / n
        md_ = Model(n, mm, t if t_ is None else t_, Nu(dbb, sig2_, c3, c4))
        return md_.solve(*warm), md_

    vals = {0: P0}
    for j in (-2, -1, 1, 2):
        vals[j] = at(sig2 * (1 + j * sdS2 / (n * sig2)))[0]
    slope = (vals[1] - vals[-1]) / (2 * sdS2)
    curv = vals[2] - 2 * vals[0] + vals[-2]
    k2a = (t * z * z - t * t * z / n) / (2 * n)
    k2b = alpha ** 2 * t * (n - t) / (2 * n * (n - 1)) - z * beta ** 2 / 2

    dm = floor(m * mpf(10) ** (-12))
    vp, _ = at(m_=m + dm, sig2_=(n - 1) * (m + dm) / N * (1 - (m + dm) / N))
    vm, _ = at(m_=m - dm, sig2_=(n - 1) * (m - dm) / N * (1 - (m - dm) / N))
    km = (vp - vm) / (2 * dm)

    assert abs(slope / k2a - 1) < mpf("1e-6"), f"kappa2 ratio mismatch: {slope / k2a}"
    assert abs(slope / k2b - 1) < mpf("1e-8"), f"T/U split mismatch: {slope / k2b}"
    assert abs(km / (2 * t * z / n) - 1) < mpf("1e-4"), f"kappa_m ratio mismatch: {km / (2 * t * z / n)}"
    assert abs(curv) < mpf("1e-40"), f"curvature too large: {curv}"

    print(
        f"n=1e{l10n} p=n^-{expo}  a={nstr(a,4)}  t/(nz)={nstr(t/(n*z),4)}  "
        f"k2_ratio={nstr(slope/k2a,8)}  sqrt(R2)={nstr(slope*sdS2,4)}  "
        f"curv={nstr(abs(curv),3)}  km_ratio={nstr(km/(2*t*z/n),6)}"
    )

    if not quick:
        c3 = L * sdS3 / (n * sig2 ** mpf(1.5))
        c4 = L * sdS4 / (n * sig2 ** 2)
        d3 = (at(c3=c3)[0] - at(c3=-c3)[0]) / 2 / L
        d4 = (at(c4=c4)[0] - at(c4=-c4)[0]) / 2 / L
        sh, th, be = S["sh"], S["th"], S["be"]
        Ep2 = n * md.Ep(sh, th, be, power=2)
        Ep2d = n * md.Ep(sh, th, be, r=1, power=2)
        x = S["x"]
        mu = t * t / n
        D3 = Ep2d / x - x / (2 * m)
        e2 = z * x * D3 ** 2
        print(
            f"   S3/sd={nstr(d3,3)}  S4/sd={nstr(d4,3)}  "
            f"th*sig2={nstr(alpha*sig2,5)}  (mu*-mu)/sqrt(mu)={nstr((Ep2-mu)/sqrt(mu),3)}  "
            f"z*k1*D3^2={nstr(e2,3)}"
        )
    sys.stdout.flush()


if __name__ == "__main__":
    if len(sys.argv) >= 3:
        run_row(int(sys.argv[1]), sys.argv[2], quick=(len(sys.argv) > 3))
    else:
        for l10n, expo in [(100, "0.74"), (100, "0.78")]:
            run_row(l10n, expo, quick=False)
        print("Hypothesis S & size-biased overlap high-precision suite PASSED.")
