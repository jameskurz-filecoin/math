# Paper 12: The Sharp $G(n,m)$ Domination Concentration Threshold at $m = n^{5/4}$ and Exact Vizing's Conjecture Down to $n^{-4/5+\varepsilon}$

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

## Summary

For every $\varepsilon \in (0, 1/20)$ and every $n^{-4/5+\varepsilon} \le p \le (\ln n)^3 n^{-3/4}$ (matching the $G(n,m)$ edge regime $n^{6/5+\varepsilon} \le m \le n^{5/4}(\ln n)^3$), this paper proves three headline results:

1. **Exact classical Vizing's conjecture down to $n^{-4/5+\varepsilon}$ (Theorem 1.1):** With high probability, $H \sim G(n,p)$ satisfies $\gamma(G \square H) \ge \gamma(G)\gamma(H)$ simultaneously for every finite graph $G$, pushing past the $n^{-3/4}(\ln n)^3$ barrier of Paper 10 and extending across the regime where $\gamma(G(n,m))$ itself is no longer two-point concentrated.
2. **Sharp $G(n,m)$ domination concentration threshold at $m = n^{5/4}$ (Theorem 1.2):** Combining Paper 10's two-point concentration above $m = n^{5/4}(\ln n)^3$ with a new uniform anti-concentration theorem below $m = n^{5/4}(\ln n)^{3/2}/\tau$ ($\max_k \Pr[\gamma(G(n,m)) \in \{k, \dots, k+j\}] \le 2(j+2)(\ln n)^2/\sqrt{R_2(m)} + o(1)$ for $n^{6/5+\varepsilon} \le m \le n^{5/4}(\ln n)^{3/2}/\tau$), this establishes the exact phase-transition exponent $m = n^{5/4}$ where two-point concentration of $\gamma(G(n,m))$ breaks down due to empirical degree-variance fluctuations $S_2 = \sum_v (d_v - \bar{d})^2$.
3. **Uniform two-point concentration of $\gamma(G(n,D))$ for typical degree sequences (Theorem 1.3):** Conditioning on the full degree sequence $D$ restores uniform two-point concentration $\Pr[\gamma(G(n,D)) \in \{s(D)-1, s(D)\}] \to 1$ across all typical $D \in \mathcal{D}_p$, down to the intrinsic $P_4$ / degree-assortativity wall at $p = n^{-4/5}$.

The proof combines exact degree-sequence block factorization, Krawtchouk Walsh-spectrum annihilation of stars and $2K_2$ (with $C_6$ vs. $2C_3$ witnessing $P_4$ non-measurability), an **unequal-block stratified-sample concavity theorem (Lemma 7-H)**, an affine reference profile (Lemma F), 10-piece heterogeneous simplicity cancellation (Lemma 10-H), and a bivariate conditional CLT for $(S_2, S_3)$ given $\sum d_v = 2m$ (Lemma C).

## Files

- `paper.pdf` — Compiled 37-page manuscript.
- `paper.tex` — Standalone LaTeX source (compiles cleanly with `tectonic` or `pdflatex`).
- `verify_all.sh` — One-command deterministic verification runner (`~84s`, exit code `0`).
- `scripts/` — Five standalone Python verification scripts checking Hypothesis S and size-biased overlap at $n = 10^{100}$ and $10^{300}$, exact 2-D convolution of Lemma 7-H, the bivariate conditional CLT (Lemma C), exact small-$n$ bitmask dominating-set enumeration, and a 6-suite adversarial audit of all 26 asymptotic exponents.

## Lean 4 Formalization

- **[`lean/degseq-vizing/`](../../lean/degseq-vizing/):** Standalone Lean 4.37.0 library (`7,541` lines across 14 `module`-headed files, 38 headline theorems / 76 audited declarations, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`) formalizing Propositions 2.1–2.3 over Mathlib `SimpleGraph`, Lemmas 1-H, 10-H, F, and the full unequal-block stratified-sample concavity engine Lemma 7-H, Lemma C's exact `intervalIntegral` Fourier inversion and CF bounds, unimodal averaging (`Lemma A'`), `Filter.atTop` reductions for Theorems 1.1–1.3, and all 7 non-absorbed domain-hypothesis verifications for the external sparse enumeration theorems (`MW91`, `GMW06`, `LW23`).

## Reproducing Locally

```sh
./verify_all.sh
```
