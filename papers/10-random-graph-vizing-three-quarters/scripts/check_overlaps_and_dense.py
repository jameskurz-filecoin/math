"""Check Ranges B, C, D of the G(n, m) second moment and the dense p >= 1/2 overlap sums."""
import os
import sys
from mpmath import mp, mpf, log, exp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_large_n_asymptotics import setup, TiltedGraph, threshold, lbinom


def main():
    print("Sparse ranges B, C, D (worst log-term normalized by rL, tL, uL^2):")
    for e in (40, 100, 300):
        mp.dps = int(1.6 * e) + 60
        n = mpf(10) ** e
        L = log(n)
        for a, extra in (('0.60', 0), ('0.68', 0), ('0.72', 0), ('0.75', 3)):
            N, m, _ = setup(n, mpf(a), extra)
            gr = TiltedGraph(n, N, m)
            t = threshold(gr, log(L) / 8)
            th = gr.saddle(t)
            P = gr.pt(2 * th)
            Q = 1 - P
            ell = -log(1 - P)
            z = exp(-t * ell)
            E0 = 2 * gr.g(t, 2 * th) - 2 * gr.g(t, th) + gr.K(2 * th) - 2 * gr.K(th)
            A_val = n * z * z / ((1 - z) ** 2)
            lh = lambda r: lbinom(t, r) + lbinom(n - t, t - r) - lbinom(n, t)
            f = lambda r: lh(r) + E0 + ((t - r) ** 2) * z * z * P / (Q * ((1 - z) ** 2)) + A_val * (exp(ell * r) - 1)
            lo, mid, hi = 1 / ell, t / 2, t - 1 / ell
            B = max(f(lo + (mid - lo) * i / 50) / ((lo + (mid - lo) * i / 50) * L) for i in range(51))
            C = max(f(mid + (hi - mid) * i / 50) / (t * L) for i in range(51))
            P1 = gr.pt(th)
            z1 = exp(t * log(1 - P1))
            D = max((2 * u * L - (n - 2 * t) * z1 * (1 - (1 - P1) ** u)) / (u * L * L)
                    for u in [1 + (1 / ell - 1) * i / 25 for i in range(26)])
            assert B < mpf('-0.15') and C < mpf('-0.10') and D < mpf('-0.01'), (B, C, D)
            tag = f"{a}+L^3" if extra else a
            print(f"  1e{e:<3} p=n^-{tag:<7} | B={mp.nstr(B, 4):<8} C={mp.nstr(C, 4):<8} D={mp.nstr(D, 4)}")

    print("Dense case p >= 1/2 (sum_{1 <= r < s} h_r e^{e_r + b_r} at threshold s):")
    for e in (6, 10, 20, 40):
        mp.dps = 60 + 2 * e
        n = mpf(10) ** e
        L = log(n)
        for q in (mpf('0.5'), mpf('0.3'), n ** mpf('-0.2'), n ** mpf('-0.4'), n ** mpf('-0.6')):
            s = 1
            while lbinom(n, s) + (n - s) * log(1 - q ** s) < log(L) / 8:
                s += 1
            z = q ** s
            S = sum(
                exp(lbinom(s, r) + lbinom(n - s, s - r) - lbinom(n, s)
                    + n * z * (q ** (s - r)) * (1 - q ** r) / ((1 - z) ** 2)
                    + ((s - r) ** 2) * z * z * (1 - q) / (q * ((1 - z) ** 2)))
                for r in range(1, s)
            )
            assert S < mpf('1e-3'), f"Dense overlap sum too large: {S}"
            if e in (6, 10):
                print(f"  1e{e:<2} q={mp.nstr(q, 3):<8} s={s:<3} | sum={mp.nstr(mpf(S), 3)}")
    print("PASS: All overlap and dense second-moment checks succeeded.")


if __name__ == '__main__':
    main()
