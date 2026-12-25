"""Small-n exact dominating-set enumeration testing the size-biased overlap law in G(n, D).

Samples simple graphs with a fixed degree sequence D via a double-edge-swap chain and
exhaustively enumerates every dominating t-set via bitmasks, comparing:
  * size-biased mean vertex degree vs dbar and the Chung-Lu product prediction;
  * correlation corr(pi_v, d_v) between inclusion probability and degree;
  * uniform overlap t^2/n vs size-biased overlap sum pi_v^2 vs true pair-law overlap.

Usage:
  python3 check_sizebias_small_n.py                       # run default 3-case verification
  python3 check_sizebias_small_n.py 36 5 gnp:0.33 40 7    # single custom run
"""
import itertools
import sys
import networkx as nx
import numpy as np


def run_case(n, t, kind, S, seed):
    rng = np.random.default_rng(seed)
    if kind.startswith("gnp"):
        p = float(kind.split(":")[1])
        G = nx.gnp_random_graph(n, p, seed=int(rng.integers(1 << 30)))
    else:
        _, lo, hi = kind.split(":")
        lo, hi = int(lo), int(hi)
        while True:
            deg = [lo] * (n // 2) + [hi] * (n - n // 2)
            if sum(deg) % 2 == 0 and nx.is_graphical(deg):
                break
            hi += 1
        G = nx.havel_hakimi_graph(deg)
        nx.double_edge_swap(G, nswap=20 * G.number_of_edges(), max_tries=10 ** 7, seed=int(rng.integers(1 << 30)))

    deg = np.array([G.degree(v) for v in range(n)])
    m = deg.sum() // 2
    dbar = deg.mean()
    subs = np.array(list(itertools.combinations(range(n), t)), dtype=np.int16)
    full = np.uint64((1 << n) - 1)

    P = np.minimum(np.outer(deg, deg) / (2 * m), 1.0)
    np.fill_diagonal(P, 0)
    lm = np.log1p(-P)[subs].sum(1)
    pw = 1 - np.exp(lm)
    inT = np.zeros((len(subs), n), bool)
    np.put_along_axis(inT, subs.astype(np.int64), True, 1)
    pw[inT] = 1.0
    lpA = np.log(pw).sum(1)
    wA = np.exp(lpA - lpA.max())
    piCL = np.bincount(subs.ravel(), weights=np.repeat(wA, t), minlength=n) / wA.sum()

    EX = 0.0
    EXv = np.zeros(n)
    EX2 = 0.0
    EOV = 0.0
    EDT = 0.0
    for _ in range(S):
        nx.double_edge_swap(G, nswap=10 * m, max_tries=10 ** 7, seed=int(rng.integers(1 << 30)))
        mask = np.array([sum(1 << u for u in G[v]) | (1 << v) for v in range(n)], dtype=np.uint64)
        cov = np.bitwise_or.reduce(mask[subs], axis=1)
        dom = cov == full
        X = dom.sum()
        Xv = np.bincount(subs[dom].ravel(), minlength=n)
        EX += X
        EXv += Xv
        EX2 += X * X
        EOV += (Xv.astype(float) ** 2).sum()
        EDT += deg[subs[dom]].sum()

    EX /= S
    EXv /= S
    EX2 /= S
    EOV /= S
    EDT /= S
    pi = EXv / EX
    mean_deg_T = EDT / EX / t
    corr_pd = np.corrcoef(pi, deg)[0, 1]
    unif_ov = t * t / n
    sb_ov = (pi ** 2).sum()
    pair_ov = EOV / EX2

    assert mean_deg_T > dbar + 0.5, f"Expected size-biased mean degree > dbar: {mean_deg_T} vs {dbar}"
    assert corr_pd > 0.7, f"Expected strong degree-inclusion correlation: {corr_pd}"
    assert sb_ov > unif_ov * 1.1, f"Expected size-biased overlap > t^2/n: {sb_ov} vs {unif_ov}"

    print(
        f"n={n} t={t} kind={kind} m={m} dbar={dbar:.2f} var(d)={deg.var():.2f} samples={S}  "
        f"EX={EX:.1f}  EX2/EX^2={EX2 / EX ** 2:.4f}"
    )
    print(f"  mean deg in T: {mean_deg_T:.3f} (dbar {dbar:.3f}; Chung-Lu {np.dot(piCL, deg) / t:.3f}); corr(pi,d)={corr_pd:+.3f}")
    print(f"  mean overlap: uniform={unif_ov:.4f}  size-biased={sb_ov:.4f} (CL {(piCL ** 2).sum():.4f})  pair-law={pair_ov:.4f}")


if __name__ == "__main__":
    if len(sys.argv) == 6:
        run_case(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5]))
    else:
        for args in [(30, 4, "gnp:0.35", 40, 11), (36, 5, "two:8:16", 30, 17), (36, 5, "gnp:0.33", 30, 23)]:
            run_case(*args)
        print("Small-n size-biased overlap verification PASSED.")
