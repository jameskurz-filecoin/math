# Exact Vizing's Conjecture for Random Graphs Down to $(\ln n)^3 n^{-3/4}$ and Two-Point Concentration of $\gamma(G(n,m))$

**Author:** James Kurz (`james.kurz@gmail.com`, ORCID [0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

This folder contains the manuscript (`paper.tex`, `paper.pdf`) and the self-contained Python verification suite (`verify_all.sh`, `scripts/`) proving exact Vizing's conjecture $\gamma(G \square H) \ge \gamma(G)\gamma(H)$ for $H \sim G(n,p)$ simultaneously against every finite graph $G$ down to $p \ge (\ln n)^3 n^{-3/4}$, powered by two-point concentration of $\gamma(G(n,m))$ for $n^{5/4}(\ln n)^3 \le m \le \binom{n}{2}$. The companion Lean 4.37.0 formalization suite (`RandomVizing.*` and `PalomarRandViz.*`, located under `lean/random-vizing/` in `jameskurz-filecoin/math`) formally kernel-verifies the weighted coupled fair reception engine, the complete pin-free Theorem 4.2 (`Theorem E_0`) with its exact finite Bernoulli product measure, the probability-free pinned core (`Lemma E'`), and the finite negative-association and analytic cores of Lemmas 2.1(a) and 2.3(a),(b) with zero `sorry` and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

## Overview of Main Results

Prior random-graph Vizing results stalled at $p \asymp n^{-2/3}$ because edge-count fluctuations in $G(n,p)$ move $\gamma(G(n,p))$ by many integer steps below $n^{-2/3}$, breaking two-point concentration. Conditioning on the edge count $m = |E(H)|$ cancels the leading edge-count variance down to $m \ge n^{5/4}(\ln n)^3$ ($p \ge (\ln n)^3 n^{-3/4}$) without complex contour integration:

1. **Exact Vizing's Conjecture Down to $(\ln n)^3 n^{-3/4}$ (Theorem 1.1):** For $(\ln n)^3 n^{-3/4} \le p \le 1$, a random graph $H \sim G(n,p)$ satisfies $\gamma(G \square H) \ge \gamma(G)\gamma(H)$ simultaneously for every finite graph $G$ with high probability, pushing below Chen's (2026) $n^{-2/3}(\log n)^2 \ll p \le 1 - \varepsilon$ threshold by a polynomial factor $n^{1/12}$ (up to logarithms) and covering all $p \le 1$. Consequences include Contractor and Krop's Conjecture 2.5 in $G(n,p)$, exact Vizing against every partner for a $1 - o(1)$ fraction of labelled and unlabelled $n$-vertex graphs, and $\gamma(H^{\square k}) \ge \gamma(H)^k$ for all $k \ge 1$ whp.
2. **Two-Point Concentration of $\gamma(G(n,m))$ (Theorem 1.2):** For $n^{5/4}(\ln n)^3 \le m \le \binom{n}{2}$, $\gamma(G(n,m)) \in \{s-1, s\}$ whp for an explicit threshold $s = s(n,m)$. This settles the $n^{5/4}(\ln n)^3 \le m \ll n^{4/3}$ regime left open by Bohman, Warnke, and Zhu (2024) and gives the domination analogue of Bohman and Hofstad's (2024) independence-number theorem at $m > n^{5/4+\varepsilon}$, using only real exponential tilting, a three-line negative-association theorem for nonzero Bernoulli coins, and hypergeometric overlap bounds.
3. **Spread and Anti-Concentration of $\gamma(G(n,p))$ (Theorem 1.3):** Across $(\ln n)^3 n^{-3/4} \le p \le (\ln n)^3 n^{-2/3}$, $\gamma(G(n,p))$ fluctuates on scale $\Theta((\ln n)/(np^{3/2}))$ with all but $O(1)$ of the spread explained by the total edge count, answering Questions 1 and 2 of Bohman--Warnke--Zhu (2024) in this range.
4. **Sparse Polynomial-Error Vizing Down to $n^{-1+\varepsilon}$ (Theorem 1.4):** Combining the slope-four partial-cover inequality with Talagrand's inequality for certifiable functions gives $\gamma(G \square H) \ge (1 - (\ln n)^6/\sqrt{np})\gamma(G)\gamma(H)$ simultaneously for all finite $G$ whp throughout $n^{-1+\varepsilon} \le p \le (\ln n)^3 n^{-2/3}$.
5. **Classical Single-Set Fair Reception and the Ultra-Dense Regime (Theorem 1.5):** Above $n^{-1/2+\varepsilon}$, $G(n,p)$ satisfies the classical single-set Brešar--Rall weighted fair reception inequality whenever $\gamma(H) \ne 2, 3$ (and unconditionally for $p \le 1 - (4(\ln n)/n)^{1/3}$), and satisfies exact Vizing's conjecture for all $n^{-1/2+\varepsilon} \le p \le 1$.

## One-Command Verification

Requires Python 3 with `mpmath`. From inside this directory:

```bash
./verify_all.sh
```

This runs all four deterministic verification scripts:
- `scripts/check_exact_finite.py` — Exact finite enumeration of Lemmas 2.1(a), 2.3(a), and 2.3(b) ($9{,}042$ exact cases, $0$ violations).
- `scripts/check_large_n_asymptotics.py` — High-precision `mpmath` checks of the three-way tilt cancellation in (M1), (M2), and Lemma 5.1 up to $n = 10^{1000}$.
- `scripts/check_overlaps_and_dense.py` — Overlap ranges B, C, D and dense $p \ge 1/2$ second-moment checks.
- `scripts/check_adversarial_suite.py` — Independent 6-suite adversarial audit ($20{,}776$ pairs $(n,m)$ for $1/\beta \le 2n\sqrt{p}$, $300$ random shifted monotone negative-association tests, eight densities up to $n = 10^{1000}$, positive-tilt saddle accuracy, dense $p > 1/2$, and all explicit constants in Theorems 1.1, 1.3, 4.2, and Lemma 5.2).

## Directory Layout

- `paper.tex`, `paper.pdf` — Complete manuscript and compiled PDF.
- `verify_all.sh` — End-to-end verification runner executing all four scripts.
- `scripts/check_exact_finite.py`, `scripts/check_large_n_asymptotics.py`, `scripts/check_overlaps_and_dense.py`, `scripts/check_adversarial_suite.py` — Standalone Python verification scripts.
