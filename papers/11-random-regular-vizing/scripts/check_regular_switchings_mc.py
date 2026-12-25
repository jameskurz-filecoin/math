"""Monte Carlo verification in simple random d-regular graphs G_{n,d}.

Checks:
  1. Switching degree ratio (Lemma 4.1): (j/a) * Pr[c_w=j | A_T] / Pr[c_w=j-1 | A_T].
  2. Near-domination switching ratio (Lemma 4.3): b * Pr[|R|=b] / (m_0 * Pr[|R|=b-1]).
  3. Deterministic extension inequality (n - t + 1) X_{t-1} <= t X_t on 60 graphs (n=16, d=4).
"""

import math
from itertools import combinations
import networkx as nx
import numpy as np


def run_mc_case(n: int, d: int, t: int, num_graphs: int, sets_per_graph: int, seed: int) -> None:
    rng = np.random.default_rng(seed)
    rho = t / n
    a = rho * d
    R = np.zeros(200, dtype=np.int64)
    C = np.zeros(60, dtype=np.int64)
    for _ in range(num_graphs):
        G = nx.random_regular_graph(d, n, seed=int(rng.integers(1 << 31)))
        A = nx.to_numpy_array(G, dtype=np.int16)
        idx = np.argsort(rng.random((sets_per_graph, n)), axis=1)[:, :t]
        ind = np.zeros((sets_per_graph, n), dtype=np.int16)
        np.put_along_axis(ind, idx, 1, 1)
        c = ind @ A
        out = ind == 0
        miss = ((c == 0) & out).sum(1)
        R += np.bincount(miss, minlength=200)[:200]
        ok = miss == 0
        if ok.any():
            C += np.bincount(c[ok][out[ok]], minlength=60)[:60]

    def hyp(j: int) -> float:
        return math.comb(t, j) * math.comb(n - 1 - t, d - j) / math.comb(n - 1, d)

    m0 = (n - t) * hyp(0) / (1.0 - hyp(0))
    near_ratios = [b * R[b] / (m0 * R[b - 1]) for b in range(1, 6) if R[b - 1] > 50]
    deg_ratios = [(j / a) * C[j] / C[j - 1] for j in range(2, 8) if C[j] > 50]
    print(f"n={n:3d} d={d:2d} t={t:2d} a={a:.2f} (Pr[A_T]={R[0] / R.sum():.3e}, count={int(R[0])})")
    print("  b*Pr[|R|=b]/(m_0*Pr[|R|=b-1]):    ", [f"{x:.3f}" for x in near_ratios])
    print("  (j/a)*Pr[c=j|A_T]/Pr[c=j-1|A_T]: ", [f"{x:.3f}" for x in deg_ratios])
    assert near_ratios and max(near_ratios) < 2.0, f"Unexpected near-domination ratio: {near_ratios}"
    assert deg_ratios and max(deg_ratios) < 2.0, f"Unexpected degree ratio: {deg_ratios}"


def check_extension_inequality(num_graphs: int = 60, seed: int = 2026) -> None:
    rng = np.random.default_rng(seed)
    nn = 16
    violations = 0
    for _ in range(num_graphs):
        H = nx.random_regular_graph(4, nn, seed=int(rng.integers(1 << 31)))
        nb = [sum(1 << u for u in H[v]) | (1 << v) for v in H]
        X = [0] * 9
        for s in range(1, 9):
            for S in combinations(range(nn), s):
                m = 0
                for v in S:
                    m |= nb[v]
                if m == (1 << nn) - 1:
                    X[s] += 1
        if any((nn - s + 1) * X[s - 1] > s * X[s] for s in range(2, 9)):
            violations += 1
    print(f"\nExtension inequality (n-t+1)X_{{t-1}} <= t*X_t on {num_graphs} graphs (n=16, d=4): {violations} violations")
    assert violations == 0


if __name__ == "__main__":
    run_mc_case(40, 8, 9, 200, 2000, 101)
    run_mc_case(60, 12, 10, 200, 2000, 102)
    run_mc_case(100, 10, 24, 200, 2000, 103)
    check_extension_inequality(60, 2026)
    print("\nREGULAR-GRAPH SWITCHING MONTE CARLO CHECKS PASSED.")
