# Paper 13: Sharp Concentration of the Chromatic Number of Random Graphs up to the Lottery Onset $p = 2/\ln n$

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

## Summary

Across the full sparse-to-logarithmic density spectrum of Erdős–Rényi random graphs $G(n,p)$ and $G(n,m)$ ($m = \lfloor p\binom{n}{2}\rfloor$) up to $p = (2 - \varepsilon)/\ln n$, this monograph establishes four main groups of results:

1. **Zero-gap two-point concentration and almost-everywhere one-point concentration up to $p = (2 - \varepsilon)/\ln n$ (Theorem 1.1 & Corollary 1.2):** For every fixed $\varepsilon \in (0, 2)$ and every density sequence $n^{-2/3}(\ln n)^2 \ll p(n) \le (2 - \varepsilon)/\ln n$, both $\chi(G(n,m))$ and $\chi(G(n,p))$ concentrate with high probability on the two explicit values $\{K, K + 1\}$ at the unordered all-profile first-moment threshold $K = K(n,p)$. Combined with classical sparse two-point concentration, this closes the previously open crossover band above $p = n^{-1/2}$ all the way to $p = (2 - \varepsilon)/\ln n$ with zero density gap across all $0 \le p(n) \le (2 - \varepsilon)/\ln n$. Outside an explicit bad set of density at most $(1 + o(1))/\ln n$ (in $G(n,m)$) or natural density $0$ along smooth densities $p(n) = n^{-\beta}$ ($0 < \beta < 2/3$) and $p(n) = c/(\ln n)^\alpha$ (in $G(n,p)$), both $\chi(G(n,m))$ and $\chi(G(n,p))$ concentrate on the single value $K$.
2. **Exact breakdown at the lottery onset $p^* = 2/\ln n$ (Theorem 1.3):** Proves that $p^* = 2/\ln n$ is the exact threshold of both the all-profile first-moment method and every constant-fraction second-moment method. For every fixed $c > 2$ at $p = c/\ln n$: the unrestricted first-moment threshold $K_{\mathrm{all}}$ falls polynomially below $\chi(G)$ ($\chi(G) - K_{\mathrm{all}} \ge n^{1 - 2/c - o(1)}$ whp); every colouring subset retaining a constant fraction of $\mathbb{E}[Z_{\mathrm{all}}]$ suffers a super-polynomial second-moment explosion $\exp((\sqrt{c/2} - 1 - o(1))s)$ in both $G(n,p)$ and $G(n,m)$; colour classes of upper threshold size $\alpha_+$ first emerge in typical colourings at $c^* = 2$; and the $\alpha_+$-truncated count $Z_{\le \alpha_+}$ undergoes a polynomial variance explosion in $G(n,p)$ on natural density $2 - 4/c - o(1)$ for $c \in (2, 4]$ and for all $n$ once $c > 4$.
3. **Equitable chromatic concentration and diverging separation (Theorem 1.4):** Establishes explicit two-point and almost-everywhere one-point concentration of the equitable chromatic number $\chi_{\mathrm{eq}}$ across $n^{-2/3}(\ln n)^2 \ll p \le (2 - \varepsilon)/\ln n$, together with exact three-point concentration and two-sided asymptotic equality of the diverging gap $\chi_{\mathrm{eq}}(G) - \chi(G) = (1 + o(1))\frac{\ln(2\pi/p)}{2\ln(np)}\frac{K^2}{n}$ above $n^{-1/2}\ln n$.
4. **Laws of large numbers, Log-Normal CLT, and quiet planting (Theorem 1.5):** Proves a fixed-$m$ Law of Large Numbers, a conditional $G(n,p)$ Law of Large Numbers, an edge-driven Log-Normal Central Limit Theorem for colouring counts, and quiet planting with sharp two-colour information-theoretic detection thresholds $\{K - 1, K + 1\}$ and $\{K_{\mathrm{eq}} - 1, K_{\mathrm{eq}} + 1\}$.

The proof reduces the entire light-table second-moment analysis to two purely one-dimensional engines overlapping across $[n^{-0.15}, (\ln n)^{-3}]$: a row-aware one-dimensional conditioned-sum backward induction on $n^{-2/3}(\ln n)^2 \ll p \le (\ln n)^{-3}$ and a one-dimensional zero-leak transposition switching plus Chebyshev association bound on $n^{-0.15} \le p \le (2 - \varepsilon)/\ln n$, coupled with a single tame plus $L^2$ profile class $\mathcal{T}$ and a single $\mathcal{N}_{0.25}$ overlap landscape.

## Files

- `paper.pdf` — Compiled 49-page manuscript.
- `paper.tex` — Standalone LaTeX source (compiles cleanly with `tectonic` or `pdflatex`).
- `verify_all.sh` — One-command deterministic verification runner (`python3 -W error` + Lean 4.37.0 `lake build --wfail` + `Audit.lean` + Palomar verbatim/term-mode check, exit code `0`).
- `scripts/` — Three standalone Python verification scripts checking the first-moment root-finder and uniform LCLT, equitable steps and quiet planting, all Krawtchouk–Walsh cumulants and both 1D engines, the unified $\mathcal{N}_{0.25}$ landscape constants, the $c^* = 2$ breakdown bracket, and the `dps = 800` full-spectrum parameter table at $n = 10^{600}$.

## Lean 4 Formalization

- **[`lean/chi-gnp-unified/`](../../lean/chi-gnp-unified/):** Standalone Lean 4.37.0 library (`4,447` lines across 9 built proof, solution, and audit `module`-headed files — `3,965` lines across the 6 core modules, root, and `Audit.lean`, plus `482` lines in `PalomarSolution.lean` — with 63 audited core theorems + 36 Palomar-packaged twins = 99 audited declarations, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero warnings under `lake build --wfail`; accompanied by the 469-line Mathlib-only challenge stub `PalomarChallenge.lean`, which contains 36 intentional `sorry`s by design).
- **Honest scope:** All asymptotic probabilistic theorems in $G(n,m)$ and $G(n,p)$ are proved on paper in Sections 2–9; the Lean 4.37.0 library formally verifies the 63 exact finite algebraic, combinatorial, cumulant, complex-Fourier, log-concavity, hypergeometric-envelope, permutation-switching, Cauchy–Schwarz, zero-Stirling equitable-step, quiet-planting TV, LLN-sandwich, and $\mathcal{N}_{0.25}$ landscape engines underpinning those proofs.

## Reproducing Locally

```sh
./verify_all.sh
```
