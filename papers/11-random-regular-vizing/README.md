# Paper 11: Two-Point Concentration of the Domination Number and Exact Vizing's Conjecture for Random Regular Graphs

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

## Summary

For every $\varepsilon \in (0, 1/4)$ and every degree $n^\varepsilon \le d = d(n) \le n^{1/2-\varepsilon}$ (with $dn$ even), this paper proves two headline results for the uniform simple $d$-regular random graph $G_{n,d}$:

1. **Two-point concentration of $\gamma(G_{n,d})$ (Theorem 1.1):** Letting $s = s(n, d)$ be the first-moment threshold $\min\{t : \mathbb{E}_{G_{n,d}}[X_t] \ge (\ln n)^{1/8}\}$, we prove $\Pr[\gamma(G_{n,d}) \in \{s - 1, s\}] \to 1$.
2. **Exact classical Vizing's conjecture for $G_{n,d}$ (Theorem 1.2):** With probability tending to $1$, $H = G_{n,d}$ satisfies $\gamma(G \square H) \ge \gamma(G)\gamma(H)$ simultaneously for every finite graph $G$:
   - for **every** $(n, d)$ in the range $n^{1/3}(\ln n)^2 \le d \le n^{1/2-\varepsilon}$; and
   - across the full range $n^\varepsilon \le d \le n^{1/2-\varepsilon}$ whenever $(n, d)$ lies outside the explicit pin window ($\phi_\sigma(n, d) \le -\ln\ln\binom{n}{\sigma} - \omega'(n)$ for any $\omega'(n) \to \infty$).

The proof avoids the forbidden configuration-model contiguity transfer ($e^{d^2/4}$) by combining exact block factorization of $G_{n,d}$, a new **stratified-sample concavity inequality** (bounding pair hitting probabilities by the square of single-set probabilities to all orders), McKay–Wormald (1991) and Greenhill–McKay–Wang (2006) sparse degree-sequence enumeration plus a 6-line bipartite exposure bound, and an exact 10-piece simplicity-weight cancellation.

## Files

- `paper.pdf` — Compiled 26-page manuscript.
- `paper.tex` — Standalone LaTeX source (compiles cleanly with `tectonic` or `pdflatex`).
- `verify_all.sh` — One-command deterministic verification runner (`~31s`, exit code `0`).
- `scripts/` — Four standalone Python verification scripts checking the finite stratified-sample concavity bound (`4z*`), marked-pair inequalities, bipartite exposure bound, 10-piece simplicity cancellation at $n = 10^{100}, 10^{300}$, and finite-$n$ switching ratios.

## Lean 4 Formalization

- **[`lean/random-regular/`](../../lean/random-regular/):** Standalone Lean 4.37.0 library (34 audited declarations, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`) formalizing Paper 11's seven core finite/analytic engines from first principles: Mathlib `SimpleGraph` dominating-set extension (`domSets_extension_ineq`), Lemma 2.1(a) block-reduction algebra (`block_simplicity_algebra`), Lemma 3.1 heterogeneous Poisson-binomial Fourier modulus (`poisson_binomial_cf_prod_le_exp`), Lemma 3.3 stratified-sample concavity at sharp `4z*` (`stratified_concavity_four_z`), Lemma 3.4 marked-pair concavity (`marked_pairs_concavity_core`), Lemma 6.2 bipartite exposure step & avoidance bounds, and Lemma 6.3 indicator & 10-piece simplicity cancellation.
- **[`lean/random-vizing/`](../../lean/random-vizing/):** Companion Lean 4.37.0 library verifying the deterministic single-set cover-free reception engines (`Theorem E_0` and `Lemma E'`) invoked by Theorem 1.2.

## Reproducing Locally

```sh
./verify_all.sh
```
