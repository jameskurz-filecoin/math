# Paper 14: Concentration, Gaussian Limit Laws, and Non-Concentration of the Independence Number of $G(n, m)$ and $G(n, p)$ Below $m = n^{5/4}$

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

## Summary

Across the sparse degree regime $2 n^{1/5+\varepsilon} \le \bar{d} \le 2 n^{1/3-\varepsilon}$ (edge counts $n^{6/5+\varepsilon} \le m \le n^{4/3-\varepsilon}$ and edge probabilities $n^{-4/5+\varepsilon} \le p \le n^{-2/3-\varepsilon}$), this paper explains the mechanism behind Bohman and Hofstad's $m = n^{5/4}$ concentration barrier and pushes the analysis of $\alpha$ down to $m = n^{6/5+\varepsilon}$:

1. **Degree-sequence conditioning removes the $m = n^{5/4}$ barrier (Theorem 1):** Conditioning on any graphic degree sequence $\mathbf{d}$ in an explicit admissible class $\mathcal{D}_m^{\mathrm{adm}}$ (containing both typical degree sequences of $G(n,m)$ and the regular sequence $\mathbf{d}_{\mathrm{reg}}$ whenever $\bar{d}$ is an integer) restores uniform two-point concentration of $\alpha(G(n,\mathbf{d}))$ on $\{k^*(n,\mathbf{d}) - 1, k^*(n,\mathbf{d})\}$ across $n^{6/5+\varepsilon} \le m \le n^{4/3-\varepsilon}$. In particular, for random $d$-regular graphs $G_{n,d}$ with $dn$ even and $n^{1/5+\varepsilon} \le d \le n^{1/3-\varepsilon}$, $\alpha(G_{n,d})$ has two-point concentration with high probability.
2. **Gaussian CLT, sharp transition at $m \asymp n^{5/4}\ln n$, and extended refutation of Conjecture 15 (Theorem 2 & Corollary 2.1):** Re-integrating over the degree sequence via the degree-variance statistic $S_2(\mathbf{d}) = \sum_{v=1}^n (d_v - \bar{d})^2$ yields a Gaussian central limit theorem for $\alpha(G(n,m))$ around the deterministic quenched centre $\bar{k}^*(n,m)$ at scale $\sigma_2(n,m) = \sqrt{2}\,n^{5/2}\ln^2(2m/n)/m^2 \to \infty$ throughout $n^{6/5+\varepsilon} \le m \ll n^{5/4}\ln n$, tightness on $O(1)$ values at $m \asymp n^{5/4}\ln n$, and two-point concentration on $n^{5/4}\ln n \ll m \le n^{4/3-\varepsilon}$. For $m = \lfloor n^\eta\rfloor$ with $6/5 < \eta \le 5/4$, this extends the refutation of Bohman–Hofstad (2022) Conjecture 15 from $5/4 < \eta < 4/3$ down to $6/5 < \eta \le 5/4$, while establishing anti-concentration at scale $\sigma_2(n,m) = \Theta(n^{5/2 - 2\eta}\ln^2 n)$.
3. **Gaussian CLT for $\alpha(G(n,p))$ down to $p = n^{-4/5+\varepsilon}$ (Theorem 3):** Combining Theorems 1 and 2 with a closed-form evaluation of the annealed-versus-quenched shift $k^*(n,m) - \bar{k}^*(n,m) = o(\sigma_1(n,p))$ establishes a Gaussian CLT for $\alpha(G(n,p))$ at scale $\sigma_1(n,p) = 2\sqrt{2}\ln(np)/(n p^{3/2})$ throughout $n^{-4/5+\varepsilon} \le p \ll (\ln n / n)^{2/3}$, settling Question 14 of Bohman–Hofstad (2022) across $-4/5 < \gamma < -2/3$ (while leaving pointwise Conjecture 16 open).

## Files

- `paper.pdf` — Compiled 50-page manuscript.
- `paper.tex` — Standalone LaTeX source (compiles cleanly with `tectonic` or `pdflatex`).
- `verify_all.sh` — One-command verification runner (`python3 -W error` + Lean 4.37.0 `lake build --wfail` + `Audit.lean` + Palomar verbatim/term-mode check, exit code `0`).
- `scripts/verify_alpha_wall_breaker.py` — Standalone 9-gate Python verification script (Gates 1–5 and Gates A, B, C, D1/D2) using 42–320-digit `mpmath` precision and direct Monte Carlo checks.

## Lean 4 Formalization

- **[`lean/alpha-wall-breaker/`](../../lean/alpha-wall-breaker/):** Standalone Lean 4.37.0 library (`3,518` lines across 8 built proof, solution, and audit `module`-headed files — 80 audited core sub-identities across 5 modules + 26 verbatim Palomar twins = 106 audited declarations in `Audit.lean`, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero warnings under `lake build --wfail`; accompanied by the 358-line Mathlib-only challenge stub `PalomarChallenge.lean`, which intentionally contains 26 `sorry` placeholders by design).
- **Honest scope:** All probabilistic, combinatorial, and asymptotic arguments (the random-graph models $G(n,\mathbf{d})$, $G(n,m)$, and $G(n,p)$, sparse degree-sequence enumeration, local-CLT and Hölder second-moment assemblies, and Theorems 1–3 and Corollary 2.1) are proved on paper with no random-graph probability spaces formalized in Lean; the Lean 4.37.0 package verifies the 80 finite algebraic, combinatorial, and real-analytic sub-identities underpinning those proofs.

## Reproducing Locally

```sh
./verify_all.sh
```
