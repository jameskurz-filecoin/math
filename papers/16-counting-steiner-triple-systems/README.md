# Paper 16: Counting Steiner Triple Systems to Near-Linear Logarithmic Precision via Augmenting Link Matchings and Weighted Matching Entropy

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

## Summary

Let $S_n$ denote the number of labelled Steiner triple systems of admissible order $n \equiv 1, 3 \pmod{6}$, with unordered blocks and $b = n(n-1)/6$. This paper establishes the two-sided logarithmic count
$$b(\log n - 2) - O(n\log n) \le \log S_n \le b(\log n - 2) + O(n),$$
sharpening both sides simultaneously:

1. **Near-linear $O(n\log n)$ lower bound without absorbers (Theorems 1–2):** Compares consecutive partial-packing counts $a_i(N)$ down to logarithmic mean leave degree $h \ge C_0\log N$, proving $\frac{a_{i+1}(N)}{a_i(N)} = \frac{\binom{N}{3}p^3}{i+1}(1 + O(\varepsilon_h))$ via alternating-path switches, Cook–Goldstein–Johnson spectral concentration, and exactly reversible weighted augmenting-path double counting on the ambient link graph $G = A_{-x} + P$. A two-stage switch balancing step then converts typical leaves at $h \asymp \log n$ into $h$-regular expanders completed by Ferber–Jain's $1$-factorization theorem on a reserved set of $h$ vertices, improving the prior $O(n^{2-a})$ lower error to $O(n\log n)$.
2. **Sharp unrestricted partial Steiner triple system counts and middle-range vacancy (Theorem 3):** Combining Theorem 2 with an elementary sub-packing upper inequality refines the enumeration and mean size at fugacity $z = 1$ (for all $n \ge 3$) to $\log Z_n(1) = b(\log(n-2) - 2) + \frac{1}{2}n^{5/3} - \frac{1}{12}n^{4/3} + O(n\log n)$ and $\mathbb{E}_1|P| = b - \frac{1}{6}n^{5/3} + \frac{1}{18}n^{4/3} + O(n)$, and proves $\rho_n(t) = 1 - t + O_a(1/n)$ uniformly on $a \le t \le 1 - (\log n)^{20}/(n-1)$.
3. **Linear $O(n)$ upper bound (Theorem 1):** Introduces a codegree-tilted comparison process along a random vertex order together with a second-order weighted perfect-matching upper bound retaining $+\frac{1}{4}\operatorname{tr} M^2$ via complex Gaussian Takagi completion. Eight leading $K/D$-scale contributions cancel identically, eliminating both the $\frac{1}{24}n\log^2 n$ Kahn–Lovász baseline loss (Proposition 1.4) and the $O(n\log n)$ loss down to the linear scale $O(n)$.

## Files

- `paper.pdf` — Compiled 43-page manuscript.
- `paper.tex` — Standalone LaTeX source (compiles cleanly with `tectonic` or `pdflatex`).
- `verify_all.sh` — One-command verification runner (`python3 -W error` across Gates 1–3 + YAML metadata check + Lean 4.37.0 `lake build --wfail` + `Audit.lean` + Palomar verbatim/term-mode check, exit code `0`).
- `verify/verify_switches_and_paths.py` — Gate 1: exhaustive enumeration of all 5,596 partial STS on $N = 7$ vertices, 268,800 alternating-path switches, two-endpoint Laplacian identity, conditional invariances, and exact forward/reverse augmenting-path masses.
- `verify/verify_gaussian_and_entropy.py` — Gate 2: complex Gaussian completion and bilinear tilt checks across 96 trials, exact eight-term cancellation, finite KL on all 30 $\mathrm{STS}(7)$ and 840 $\mathrm{STS}(9)$ completions, and control-variate Monte Carlo verification on $\mathrm{PG}(11,2)$ and $\mathrm{PG}(13,2)$.
- `verify/verify_residues_and_subpacking.py` — Gate 3: exhaustive check of 26,289 admissible pairs $(n, h)$, 127 sub-packing inequalities on $Z_7$ and $Z_9$, strict positivity of exact marginal polynomials, $z = 1$ saddle expansion, and exact entropy ledger up to $n = 10^{12}$.

## Lean 4 Formalization

- **[`lean/sts-counting/`](../../lean/sts-counting/):** Standalone Lean 4.37.0 library (`1,867` lines across 8 built proof, solution, and audit `module`-headed files — 41 audited core theorems across 5 modules + 24 verbatim Palomar twins = 65 audited declarations in `Audit.lean`, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero warnings under `lake build --wfail`; accompanied by the 275-line Mathlib-only challenge stub `PalomarChallenge.lean`, which intentionally contains 24 `sorry` placeholders by design).
- **Honest scope:** The Lean package verifies *only* the deterministic finite combinatorial, algebraic, linear-algebraic, and real-integral backbone of the paper. All asymptotic and probabilistic theorems (Bernstein switch concentration, Cook–Goldstein–Johnson heavy-couples spectral norm bounds, conditional local bounds, scaling fixed points, path simplicity and root averaging, Ferber–Jain completion, complex Gaussian Takagi moment estimates, exposure trace bounds, and Theorems 1–3) are proved on paper outside Lean.

## Reproducing Locally

```sh
./verify_all.sh
```
