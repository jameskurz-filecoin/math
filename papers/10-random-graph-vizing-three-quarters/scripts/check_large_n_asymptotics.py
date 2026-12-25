"""High-precision asymptotic checks (mpmath) for (M1), (M2), and Lemma 4 periods.

Parts:
  A: (M1) exact saddle value vs. quadratic approximation F(0) - D^2/(2V) at t = s, s-1, s/2.
  B: (M2) Range A upper bound U = E0 + b + mu*(e^{a*l} - 1) + a*l^2*R^2 compared with R2.
  C: Lemma 4 periods (period length * kappa / L^2 and pin-window fraction).
"""
import sys
from mpmath import (
    mp, mpf, log, exp, sqrt, floor, ceil, pi, quad,
    findroot, loggamma, expm1, log1p, mpc, re,
)


def setup(n, a, extra=0):
    p = n ** (-a) if extra == 0 else (n ** (-a)) * (log(n) ** extra)
    N = n * (n - 1) / 2
    m = floor(p * N)
    return N, m, m / N


def lbinom(n, t):
    return loggamma(n + 1) - loggamma(t + 1) - loggamma(n - t + 1)


class TiltedGraph:
    def __init__(self, n, N, m):
        self.n, self.N, self.m = n, N, m
        self.p = m / N
        self.q = 1 - self.p
        self.V = N * self.p * self.q

    def pt(self, th):
        e = self.p * exp(th)
        return e / (self.q + e)

    def K(self, th):
        return self.N * log1p(self.p * expm1(th)) - th * self.m

    def Kp(self, th):
        return self.N * self.pt(th) - self.m

    def g(self, t, th):
        P = self.pt(th)
        z = exp(t * log1p(-P))
        return (self.n - t) * log1p(-z)

    def H(self, t, k, th):
        P = self.pt(th)
        lq = log1p(-P)
        z = exp(t * lq)
        return k * t * lq + (self.n - t - k) * log1p(-z)

    def Hp(self, t, k, th):
        P = self.pt(th)
        z = exp(t * log1p(-P))
        return -k * t * P + (self.n - t - k) * t * P * z / (1 - z)

    def saddle(self, t, k=0):
        f = lambda th: self.Hp(t, k, th) + self.Kp(th)
        x = -self.Hp(t, k, 0) / self.V
        x1 = x * mpf('0.99') if x != 0 else mpf('1e-30')
        tol = mpf(10) ** (-max(20, mp.dps - 20))
        return findroot(f, (x, x1), tol=tol, maxsteps=60, verify=False)

    def phi(self, t, k=0):
        th = self.saddle(t, k)
        return lbinom(self.n, t) + self.H(t, k, th) + self.K(th)


def threshold(gr, om):
    ell = -log(gr.q)
    L = log(gr.n)
    # Safeguarded Newton iteration on phi(t) = om, followed by exact integer verification
    lo = mpf(1)
    hi = ceil(L / ell) + 2
    t = max(mpf(2), min(hi - 1, floor((L - log(max(mpf(2), L * L / ell))) / ell)))
    for _ in range(30):
        val = gr.phi(t) - om
        if val >= 0:
            hi = min(hi, t)
        else:
            lo = max(lo, t)
        if abs(val) < mpf('1e-2') or hi - lo <= 2:
            break
        # Approximate derivative of phi(t)
        dval = log(gr.n / t) + (gr.n - t) * exp(-t * ell) * ell
        if dval <= 0:
            t = floor((lo + hi) / 2)
        else:
            t_new = t - val / dval
            if t_new <= lo or t_new >= hi:
                t_new = (lo + hi) / 2
            t = t_new
    s = max(mpf(1), ceil(t))
    while gr.phi(s) < om:
        s += 1
    while s > 1 and gr.phi(s - 1) >= om:
        s -= 1
    assert gr.phi(s) >= om and (s == 1 or gr.phi(s - 1) < om)
    return s


def exact_ratio(gr, t, k):
    """Log of P_m[R(T) = K] / exp(min F) via 1D contour integral through the real saddle."""
    th = gr.saddle(t, k)
    n, N = gr.n, gr.N
    base = gr.H(t, k, th) + gr.K(th)

    def integrand(ph):
        w = mpc(th, ph)
        D = gr.q + gr.p * exp(w)
        lz = t * (log(gr.q) - log(D))
        return exp(k * lz + (n - t - k) * log1p(-exp(lz)) + N * log(D) - w * gr.m - base)

    S = 1 / sqrt(gr.V)
    integral = quad(lambda y: re(integrand(y * S)), [-14, -7, -3, 0, 3, 7, 14]) * S / (2 * pi)
    lb = (loggamma(N + 1) - loggamma(gr.m + 1) - loggamma(N - gr.m + 1)
          + gr.m * log(gr.p) + (N - gr.m) * log(gr.q))
    return log(integral) - lb


def part_a():
    print("Part A: (M1) saddle vs. quadratic approximation")
    for e, a in ((16, '0.70'), (40, '0.70'), (80, '0.74'), (160, '0.74')):
        mp.dps = 60 + 3 * e
        n = mpf(10) ** e
        N, m, _ = setup(n, mpf(a))
        gr = TiltedGraph(n, N, m)
        om = log(log(n)) / 8
        s = threshold(gr, om)
        for label, t, k in (('t=s', s, 0), ('t=s-1', s - 1, 0), ('t=s/2', floor(s / 2), 0)):
            D = gr.Hp(t, k, 0)
            th = gr.saddle(t, k)
            err = gr.H(t, k, th) + gr.K(th) - gr.H(t, k, mpf(0)) + D * D / (2 * gr.V)
            er = exact_ratio(gr, t, k) if e <= 16 and label == 't=s' else mpf('nan')
            print(f"  1e{e:<3} a={a} {label:<5} | err={mp.nstr(err, 4):<11} contour_ratio={mp.nstr(er, 3)}")


def part_b():
    print("Part B: (M2) Range A cancellation bound U vs. degree-variance residual R2")
    rows = [
        (100, '0.70', 0),
        (300, '0.72', 0),
        (300, '0.75', 3),
        (1000, '0.74', 0),
        (1000, '0.75', 3),
        (300, '0.74', 0),  # below L^10 barrier: verifies R2 & U both diverge together
    ]
    for e, a, extra in rows:
        mp.dps = int(1.6 * e) + 60
        n = mpf(10) ** e
        L = log(n)
        N, m, p = setup(n, mpf(a), extra)
        gr = TiltedGraph(n, N, m)
        om = log(L) / 8
        t = threshold(gr, om)
        th = gr.saddle(t)
        P = gr.pt(2 * th)
        Q = 1 - P
        ell = -log1p(-P)
        z = exp(-t * ell)
        E0 = 2 * gr.g(t, 2 * th) - 2 * gr.g(t, th) + gr.K(2 * th) - 2 * gr.K(th)
        A_val = n * z * z / ((1 - z) ** 2)
        b_val = t * t * z * z * P / (Q * ((1 - z) ** 2))
        mu = t * t / n
        R = 8 * mu + L
        U = E0 + b_val + mu * expm1(A_val * ell) + A_val * ell * ell * R * R
        R2 = (t * t / n) * ((n * z * z * p) ** 2) / (2 * (1 - p) ** 2)
        assert U > 0 and U / R2 < mpf('1.05'), f"Unexpected U/R2 at 1e{e}: {U/R2}"
        tag = f"{a}+L^3" if extra else a
        print(f"  1e{e:<4} p=n^-{tag:<7} | 2t^2z^2p={mp.nstr(2*t*t*z*z*p, 3):<9} "
              f"R2={mp.nstr(R2, 4):<11} U={mp.nstr(U, 4):<11} U/R2={mp.nstr(U/R2, 4)}")


def part_c():
    print("Part C: Lemma 4 periods and pin-window fractions")
    for e in (30, 100, 300):
        mp.dps = 60 + 3 * e
        n = mpf(10) ** e
        L = log(n)
        om = log(L) / 8
        for a in ('0.68', '0.72', '0.745'):
            N, m, p = setup(n, mpf(a))
            gr = TiltedGraph(n, N, m)
            s = threshold(gr, om)
            t = s - 1
            kap = 2 * t * lbinom(n, t) / (n ** 2)

            def solve(tt, val):
                x = m
                for _ in range(60):
                    d = (val - TiltedGraph(n, N, x).phi(tt)) / kap
                    x += d
                    if abs(d) < mpf(10) ** -6:
                        break
                return x

            end = solve(t, om)
            start = solve(t + 1, om)
            win = end - solve(t, -L)
            per_norm = (end - start) * kap / (L ** 2)
            assert mpf('1') / 27 <= per_norm <= mpf('1.1'), f"Period out of Lemma 4 bounds: {per_norm}"
            print(f"  1e{e:<3} a={a:<5} | period*kappa/L^2={mp.nstr(per_norm, 4):<7} "
                  f"window_share={mp.nstr(win / (end - start), 4)}")


if __name__ == '__main__':
    modes = sys.argv[1] if len(sys.argv) > 1 else "ABC"
    dispatch = {'A': part_a, 'B': part_b, 'C': part_c}
    for ch in modes:
        dispatch[ch]()
    print("PASS: All large-n asymptotic checks succeeded.")
