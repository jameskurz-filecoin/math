"""Empirical verification of Lemma C (bivariate conditional CLT for (S2, S3) in G(n, m)).

Compares Model B (i.i.d. Bin(n-1, p) conditioned on sum = 2m, sampled exactly via
multivariate hypergeometric) and Model G (degree sequence of G(n, m)), checking standardized
means, standard deviations, predicted correlation c23/sqrt(v2*v3), KS distance to N(0,1),
and two-sample KS agreement between Model B and Model G (Liebenau-Wormald Prop. 1.1(i)).
"""
import numpy as np
import sys
from scipy import stats


def moments(N0, p):
    q = 1 - p
    k2 = N0 * p * q
    k3 = k2 * (q - p)
    k4 = k2 * (1 - 6 * p * q)
    k5 = k3 * (1 - 12 * p * q)
    k6 = k2 * (1 - 30 * p * q * (1 - 4 * p * q))
    m4 = k4 + 3 * k2 ** 2
    m5 = k5 + 10 * k3 * k2
    m6 = k6 + 15 * k4 * k2 + 10 * k3 ** 2 + 15 * k2 ** 3
    v2 = m4 - k2 ** 2 - k3 ** 2 / k2
    v3 = m6 - k3 ** 2 - m4 ** 2 / k2
    c23 = m5 - k3 * k2 - (m4 / k2) * k3
    return k2, k3, v2, v3, c23


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rng = np.random.default_rng(seed)
    print(" n     dbar  samples | model | mean2   sd2    mean3   sd3    corr  | KS2    KS3  (vs N(0,1)) | 2-sample KS B vs G (S2, S3)")
    for n, dbar, R in [(1000, 10, 3000), (2000, 20, 3000), (4000, 40, 2000), (4000, 12, 2000)]:
        N = n * (n - 1) // 2
        m = n * dbar // 2
        p = m / N
        k2, k3, v2, v3, c23 = moments(n - 1, p)
        pred_corr = c23 / np.sqrt(v2 * v3)
        out = {}
        for model in ("B", "G"):
            Y = np.zeros((R, 2))
            for r in range(R):
                if model == "B":
                    d = rng.multivariate_hypergeometric(np.full(n, n - 1), 2 * m)
                else:
                    idx = rng.choice(N, m, replace=False)
                    i = (n - 2 - np.floor(np.sqrt(-8 * idx + 4 * n * (n - 1) - 7) / 2 - 0.5)).astype(np.int64)
                    j = (idx + i + 1 - n * (n - 1) // 2 + (n - i) * ((n - i) - 1) // 2).astype(np.int64)
                    d = np.bincount(i, minlength=n) + np.bincount(j, minlength=n)
                Z = d - 2 * m / n
                Y[r] = [((Z ** 2).sum() - n * k2) / np.sqrt(n * v2), ((Z ** 3).sum() - n * k3) / np.sqrt(n * v3)]
            out[model] = Y
            cr = np.corrcoef(Y.T)[0, 1]
            ks2 = stats.kstest(Y[:, 0], "norm").statistic
            ks3 = stats.kstest(Y[:, 1], "norm").statistic
            assert abs(Y[:, 0].mean()) < 0.12 and abs(Y[:, 1].mean()) < 0.12
            assert abs(Y[:, 0].std() - 1.0) < 0.08 and abs(Y[:, 1].std() - 1.0) < 0.08
            assert abs(cr - pred_corr) < 0.08
            assert ks2 < 0.08 and ks3 < 0.08
            extra = ""
            if model == "G":
                p2 = stats.ks_2samp(out["B"][:, 0], Y[:, 0]).pvalue
                p3 = stats.ks_2samp(out["B"][:, 1], Y[:, 1]).pvalue
                extra = f" {p2:.2f}, {p3:.2f} (p-values)"
            print(
                f" {n:5d} {dbar:4d} {R:6d}  |   {model}   | {Y[:,0].mean():+.3f} {Y[:,0].std():.3f}  "
                f"{Y[:,1].mean():+.3f} {Y[:,1].std():.3f}  {cr:+.3f} | {ks2:.3f}  {ks3:.3f}       |{extra}"
            )
        print(
            f"        predicted corr c23/sqrt(v2 v3) = {pred_corr:+.4f};  "
            f"v2/(2 sigma^4) = {v2 / (2 * k2 ** 2):.4f}, v3/(6 sigma^6) = {v3 / (6 * k2 ** 3):.4f}"
        )
    print("Bivariate conditional CLT (Lemma C) empirical verification PASSED.")


if __name__ == "__main__":
    main()
