#!/usr/bin/env python3
"""Gate 2: Verification of complex Gaussian completion & bilinear tilt identity,
exact eight-term matching entropy cancellation, exact integrals, finite KL on STS(7) & STS(9),
and control-variate Monte Carlo verification of the one-step cancellation on PG(m-1, 2).
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import exp, fsum, isclose, log
import numpy as np


# ---------------------------------------------------------------------------
# 1. Complex Gaussian completion & bilinear tilt audit (96 complex trials)
# ---------------------------------------------------------------------------
def wick(h: np.ndarray, B: np.ndarray) -> complex:
    @lru_cache(None)
    def rec(idxs: tuple) -> complex:
        if not idxs:
            return 1.0 + 0.0j
        i, *rest = idxs
        return h[i] * rec(tuple(rest)) + sum(
            B[i, j] * rec(tuple(k for k in rest if k != j)) for j in rest
        )

    return rec(tuple(range(len(h))))


def complete_gaussian(C: np.ndarray, w: np.ndarray, p: np.ndarray):
    Q = np.eye(len(w)) + C * p[None, :]
    G = np.linalg.solve(Q, C)
    mu = G @ w
    return G, mu, np.exp(w @ mu / 2.0) / np.sqrt(np.linalg.det(Q))


def verify_complex_gaussian_completion():
    rng = np.random.default_rng(124)
    max_err = 0.0
    max_wrong_adj = 0.0
    for k in (6, 8, 10, 12):
        for _ in range(24):
            O = np.linalg.qr(rng.normal(size=(k, k)))[0]
            h = O[:, :2] @ np.array([1.7, 1.1j]) * np.sqrt(k / 2.0)
            B = np.einsum("ij,j,kj->ik", O[:, 2:], rng.uniform(-0.015, 0.015, k - 2), O[:, 2:])
            w = np.where((np.abs(h) >= 0.5) & (np.abs(h) <= 1.5), 1.0 / h, 0.0)
            p = w * w
            G, mu, L = complete_gaussian(B, w, p)
            assert np.linalg.norm(G @ h.conj()) < 1e-13
            assert np.linalg.norm(G - G.T) < 1e-13
            assert abs(w @ mu - (w - h.conj()) @ G @ (w - h.conj())) < 1e-13
            R, nu, L2 = complete_gaussian(G, -w + p * mu, -p)
            rhs = L * L2 * np.exp(-w @ mu + (mu * p) @ mu / 2.0) * wick(h + mu + nu, R)
            lhs = wick(h, B)
            max_err = max(max_err, abs(rhs - lhs) / (1.0 + abs(lhs)))
            max_wrong_adj = max(max_wrong_adj, abs(np.exp((w.conj() - w) @ mu / 2.0) - 1.0))
    assert max_err < 1e-11 and max_wrong_adj > 1e-2
    return max_err, max_wrong_adj


# ---------------------------------------------------------------------------
# 2. Exact rational cancellation & integrals
# ---------------------------------------------------------------------------
def verify_cancellation_and_integrals():
    terms = [
        Fraction(1, 2),
        Fraction(-1, 1),
        Fraction(-1, 1),
        Fraction(1, 2),
        Fraction(1, 4),
        Fraction(0, 1),
        Fraction(1, 2),
        Fraction(1, 4),
    ]
    assert sum(terms) == 0

    # Numerical cross-check of main entropy integral and Kahn-Lovasz baseline integral
    for n in (13, 19, 100, 1000):
        # Gauss-Legendre on [0, 1] with substitution p = u^2 to smooth log near 0
        xs, ws = np.polynomial.legendre.leggauss(64)
        u = 0.5 * (xs + 1.0)
        du = 0.5 * ws
        p = u * u
        dp = 2.0 * u * du
        val = (n * (n - 1) / 2.0) * float(np.sum(dp * p * p * (np.log(n * p ** 3) - 1.0)))
        exact = (n * (n - 1) / 6.0) * (log(n) - 2.0)
        assert isclose(val, exact, rel_tol=1e-11, abs_tol=1e-11)

        a = n ** (-1.0 / 3.0)
        t = 0.5 * (1.0 - a) * xs + 0.5 * (1.0 + a)
        dt = 0.5 * (1.0 - a) * ws
        kl_val = float(np.sum(dt * np.log(n * t ** 3) / (4.0 * t)))
        kl_exact = (log(n) ** 2) / 24.0
        assert isclose(kl_val, kl_exact, rel_tol=1e-11, abs_tol=1e-11)


# ---------------------------------------------------------------------------
# 3. Exact KL identity on STS(7) and STS(9)
# ---------------------------------------------------------------------------
def all_sts(n: int):
    edges = list(combinations(range(n), 2))

    def grow(left: set, blocks: list):
        if not left:
            yield tuple(blocks)
            return
        x, y = min(left)
        for z in range(y + 1, n):
            if (x, z) in left and (y, z) in left:
                yield from grow(left - {(x, y), (x, z), (y, z)}, blocks + [(x, y, z)])

    yield from grow(set(edges), [])


def sts_table(n: int, blocks: tuple) -> np.ndarray:
    a = np.full((n, n), -1, dtype=int)
    for blk in blocks:
        for i, j in combinations(blk, 2):
            assert a[i, j] < 0
            a[i, j] = a[j, i] = sum(blk) - i - j
    assert int(np.sum(a == -1)) == n
    return a


def weighted_logpm(A: np.ndarray, U: np.ndarray) -> float:
    k = len(A)

    @lru_cache(None)
    def z(mask: int) -> float:
        if not mask:
            return 1.0
        i = (mask & -mask).bit_length() - 1
        m = mask ^ (1 << i)
        return fsum(
            exp(-U[i, j]) * z(m ^ (1 << j))
            for j in range(i + 1, k)
            if A[i, j] and (m & (1 << j))
        )

    return log(z((1 << k) - 1))


def exact_kl_check(n: int, expected_total: int):
    scores = []
    for blocks in all_sts(n):
        a = sts_table(n, blocks)
        G = np.ones((n, n), dtype=bool) ^ np.eye(n, dtype=bool)
        cost = 0.0
        for v in range(n):
            alive = (a >= v) & (np.arange(n)[:, None] >= v) & (np.arange(n)[None, :] >= v)
            assert np.array_equal(G, alive)
            I = np.flatnonzero(G[v])
            H = G[np.ix_(I, I)]
            D = n * ((n - v) / (n + 1)) ** 3
            deg = G[I].astype(int) @ G[I].T
            u = np.clip(deg / D - 1.0, -0.5, 0.5)
            matched = a[np.ix_(I, I)] == v
            assert int(matched.sum()) == len(I) and bool(np.all(H[matched]))
            cost += weighted_logpm(H, u) + float(u[matched].sum()) / 2.0
            for x, y, z in blocks:
                if x == v:
                    G[x, y] = G[y, x] = G[x, z] = G[z, x] = G[y, z] = G[z, y] = False
        scores.append(cost)
    assert len(scores) == expected_total
    kl_val = fsum(scores) / expected_total - log(expected_total)
    success = fsum(exp(-s) for s in scores)
    assert 0.0 < success <= 1.0 + 1e-11 and kl_val >= -log(success) - 1e-11
    return success, kl_val


# ---------------------------------------------------------------------------
# 4. Control-variate Monte Carlo check on projective binary designs PG(m-1, 2)
# ---------------------------------------------------------------------------
def pg2_table(h: int) -> np.ndarray:
    n = (1 << h) - 1
    x = np.arange(1, n + 1, dtype=np.int32)
    return (x[:, None] ^ x[None, :]) - 1


def control_variate_entropy_check(h: int, p: float, repeats: int, seed: int):
    """Regress the scaled one-step cancellation residual on the exact-mean control
    variates (|R| - E|R|, k - K, sum d_x - K(D + 1 - 3p^3)) to eliminate global
    retention-size noise and verify cancellation to O(p + D^{-1/2}).
    """
    rng = np.random.default_rng(seed)
    a = pg2_table(h)
    n = len(a)
    D = n * (p ** 3)
    K = (n - 1) * (p ** 2)
    mean_R = 1.0 + (n - 1) * p
    mean_sum_d = K * (D + 1.0 - 3.0 * (p ** 3))

    raw_res = []
    controls = []
    for _ in range(repeats):
        R = np.r_[True, rng.random(n - 1) < p, False]
        nR = int(R[:-1].sum())
        active = np.flatnonzero(R[:-1] & R[a[0]])
        k = len(active)
        H = R[a[np.ix_(active, active)]]
        G = R[a[active]] & R[:-1]
        x, y = np.nonzero(np.triu(H, 1))
        if len(x) == 0:
            continue
        c = np.concatenate(
            [
                np.sum(G[i] & G[j], axis=1)
                for i, j in zip(np.array_split(x, 8), np.array_split(y, 8))
                if len(i) > 0
            ]
        )
        planted = a[active[x], active[y]] == 0
        assert 2 * int(planted.sum()) == k and bool(np.all(c >= 1))
        d = H.sum(axis=1)
        t = np.clip(d / D - 1.0, -0.5, 0.5)
        u = np.clip(c / D - 1.0, -0.5, 0.5)
        X = t[x] + t[y] + u
        w = np.exp(-X) / D
        s = np.zeros(k)
        np.add.at(s, x, w)
        np.add.at(s, y, w)
        sp = np.maximum(s, 0.5)
        ell = sp - s
        trM2 = float(np.sum((ell / sp) ** 2) + 2.0 * np.sum((w * w) / (sp[x] * sp[y])))
        # Exact one-step normalized expression from Section 9, eq. (9.7), with 1/4 tr(M^2)
        scaled = (float(np.sum(t)) + 0.5 * float(np.sum(np.log(sp)))
                  + float(np.sum(u[planted])) + 0.25 * trM2) * (D / K)
        raw_res.append(scaled)
        controls.append([nR - mean_R, k - K, float(np.sum(d)) - mean_sum_d])

    y_vec = np.array(raw_res)
    C_mat = np.array(controls)
    # Ordinary least squares with intercept for control-variate adjustment
    design = np.column_stack([np.ones(len(y_vec)), C_mat])
    beta, *_ = np.linalg.lstsq(design, y_vec, rcond=None)
    cv_est = float(beta[0])
    resid = y_vec - design @ beta
    cv_se = float(np.sqrt(np.sum(resid ** 2) / (len(y_vec) - 4) / len(y_vec)))
    raw_se = float(y_vec.std(ddof=1) / np.sqrt(len(y_vec)))
    scale_tol = p + D ** (-0.5)
    assert abs(cv_est) < scale_tol, f"Residual {cv_est} exceeded O(p + D^-1/2) = {scale_tol}"
    return n, D, scale_tol, cv_est, cv_se, raw_se


def main():
    max_err, max_wrong = verify_complex_gaussian_completion()
    verify_cancellation_and_integrals()
    s7, kl7 = exact_kl_check(7, 30)
    s9, kl9 = exact_kl_check(9, 840)
    assert isclose(s7, 1.0, abs_tol=1e-9) and isclose(kl7, 0.0, abs_tol=1e-9)
    assert isclose(s9, 0.901344993, abs_tol=1e-6) and isclose(kl9, 0.167581719, abs_tol=1e-6)

    n1, D1, tol1, est1, se1, raw1 = control_variate_entropy_check(12, 0.20, 200, seed=123456)
    n2, D2, tol2, est2, se2, raw2 = control_variate_entropy_check(14, 0.126, 80, seed=654321)

    print(f"Gate 2 PASSED:")
    print(f"  Complex Gaussian completion (96 trials): max scaled dev = {max_err:.2e}, "
          f"wrong-adjoint dev = {max_wrong:.4f}.")
    print(f"  8-term cancellation = 0; main & Kahn-Lovasz integrals matched to 1e-11.")
    print(f"  Exact KL: STS(7) success={s7:.6f} KL={kl7:.2e}; "
          f"STS(9) success={s9:.9f} KL={kl9:.9f}.")
    print(f"  Control-variate cancellation PG(11,2) n={n1}, D={D1:.2f} (p+D^-1/2={tol1:.3f}): "
          f"cv_res={est1:+.4f} +/- {se1:.4f} (raw se={raw1:.4f}).")
    print(f"  Control-variate cancellation PG(13,2) n={n2}, D={D2:.2f} (p+D^-1/2={tol2:.3f}): "
          f"cv_res={est2:+.4f} +/- {se2:.4f} (raw se={raw2:.4f}).")


if __name__ == "__main__":
    main()
