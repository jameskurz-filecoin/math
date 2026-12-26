# Paper 15: Sharp Concentration and Discrete-Gaussian Dichotomy for the Hadwiger Number of Dense Random Graphs

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

## Summary

For constant edge probability $p \in (0, 1)$ and $b := 1/(1 - p)$, Bollobás, Catlin, and Erdős (1980) established $h(G(n, p)) = (1 + o(1))\,n / \sqrt{\log_b n}$ whp, leaving an additive location uncertainty of order $\Theta(n / \ln n)$, while vertex-exposure martingales supply an unlocated concentration width of $\omega(n)\sqrt{n}$ in both $G(n, p)$ and $G(n, M)$. This paper closes the $\Theta(n / \ln n)$ location gap to $O(1)$ precision, collapses the concentration width in $G(n, M)$ to two points outside an explicit $N^{o(1)}$ crossover exceptional set (and one point on a set of natural density $1$), and establishes the sharp $G(n, M)$-versus-$G(n, p)$ dichotomy for every constant $p \in (0, 1)$:

1. **Two-point concentration outside an $N^{o(1)}$ crossover set and natural-density-$1$ one-point concentration in $G(n, M)$ (Theorem A):** For every constant $C > 0$ and edge-count sequence $|M_n - p\binom{n}{2}| \le C n$, we define an explicit integer staircase threshold $t^*(n, M)$ governed by a two-stage first-moment bottleneck together with an explicit crossover exceptional set $\mathcal{E}_{\mathrm{exc}}(M) \subseteq \mathcal{E}_{\mathrm{exc}}(p, C)$ satisfying $|\mathcal{E}_{\mathrm{exc}}(p, C) \cap [1, N]| \le \exp(2\sqrt{q \ln N} + O(\ln\ln N)) = N^{o(1)}$ (where $q = -\ln(1 - p)$). Outside $\mathcal{E}_{\mathrm{exc}}(M)$ (and in particular outside $\mathcal{E}_{\mathrm{exc}}(p, C)$), $h(G(n, M_n)) \in \{t^*(n, M_n) - 1, t^*(n, M_n)\}$ whp. For $M_0(n) = \lfloor p\binom{n}{2}\rfloor$, one-point concentration $h(G(n, M_0(n))) = t^*(n, M_0(n))$ holds whp on a set $\mathcal{G}_M$ of natural density $1$ with exceptional fraction $O((\omega(N) + \omega_0(N))/(\ln N)^2)$. Between successive branch-set jumps $n_{\mathrm{crit}}(s_0)$ and $n_{\mathrm{crit}}(s_0 + 1)$, the staircase $t^*(n, M)$ lies $\Theta(n / \ln n)$ below $n/\sqrt{\log_b n}$ across most of the logarithmic scale and $O(n\ln\ln n / (\ln n)^{3/2})$ above it near the upper end.
2. **Sharp discrete-Gaussian dichotomy and transition window in binomial $G(n, p)$ (Theorem B):** In $G(n, p)$, $h(G(n, p))$ retains one-point concentration on a set $\mathcal{G}_p$ of logarithmic density $1$ (with exceptional logarithmic density $O(\ln\ln N / \sqrt{\ln N})$) and upper natural density $1$, yet fails two-point concentration for all $n$ (and every one-point concentration set has lower natural density $0$). Along every critical subsequence $n_k \sim c\,n_{\mathrm{crit}}(s_0)$ ($c > 1$), global edge-count fluctuations induce a non-degenerate discrete-Gaussian limiting law with standard deviation $\sigma_{\mathrm{edge}}(p, c) = \frac{1}{c}\sqrt{\frac{2p}{1 - p}}$, interpolating smoothly as $\sigma_{\mathrm{edge}}(p; \kappa) = \frac{1}{1 + \kappa}\sqrt{\frac{2p}{1 - p}}$ across the transition window $n_k = (1 + n_k^{-\kappa + o(1)})n_{\mathrm{crit}}(s_0)$ ($\kappa \in [0, 1)$), and terminating at $c = 1$ in a clipped half-Gaussian with exact standard deviation $\sigma_{\mathrm{edge}}(p, 1) = \frac{1}{2}\sqrt{\frac{2p}{1 - p}}$.

## Files

- `paper.pdf` — Compiled 37-page manuscript.
- `paper.tex` — Standalone LaTeX source (compiles cleanly with `tectonic` or `pdflatex`).
- `verify_all.sh` — One-command verification runner (`python3 -W error` + Lean 4.37.0 `lake build --wfail` + `Audit.lean` + Palomar verbatim/term-mode check, exit code `0`).
- `scripts/verify_hadwiger.py` — Standalone 5-check Python verification script (brute-force 6-vertex graph enumeration across 4 non-isomorphic topologies, Section 5 / Section 4 bounds, high-precision Stage-2 crossover & 30-case exact integer generating-function check, non-circular Regime B 2D identity check, and Theorem B transition-window & staircase sign-change verification using adaptive `mpmath` precision up to 3,260 digits).

## Lean 4 Formalization

- **[`lean/hadwiger-gnp/`](../../lean/hadwiger-gnp/):** Standalone Lean 4.37.0 library (`3,384` lines across 8 built proof, solution, and audit `module`-headed files — 71 audited core theorems across 5 modules + 26 verbatim Palomar twins = 97 audited declarations in `Audit.lean`, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero warnings under `lake build --wfail`; accompanied by the 370-line Mathlib-only challenge stub `PalomarChallenge.lean`, which intentionally contains 26 `sorry` placeholders by design).
- **Honest scope:** All asymptotic and probabilistic arguments (the random-graph probability spaces $G(n, M)$ and $G(n, p)$, Stirling and local-CLT / Edgeworth asymptotic expansions, contingency-table MGF summation, and the full asymptotic Theorems A and B) are proved on paper with no random-graph probability spaces formalized in Lean; the Lean 4.37.0 package verifies the 71 finite algebraic, combinatorial, probabilistic, and real-analytic proof-engine theorems underpinning those proofs.

## Reproducing Locally

```sh
./verify_all.sh
```
