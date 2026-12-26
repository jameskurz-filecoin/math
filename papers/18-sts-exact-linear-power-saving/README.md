# Paper 18: Exact Linear Term and Polynomial Power Saving for the Number of Steiner Triple Systems

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

## Summary

Let $\mathrm{STS}(n)$ denote the set of labelled Steiner triple systems on $[n]$ with unordered blocks. Wilson (1974) conjectured that $\log |\mathrm{STS}(n)| = \frac{n(n-1)}{6}(\log n - 2) + o(n^2)$; Linial–Luria (2013) proved the upper bound, Keevash (2018) resolved the conjecture with logarithmic error $O(n^{2-a})$, and the author's earlier paper ([Paper 16](../16-counting-steiner-triple-systems/), `hexagon:2612.08151v1`) established two-sided logarithmic bounds $L_n - O(n\log n) \le \log |\mathrm{STS}(n)| \le L_n + O(n)$ where $L_n = \frac{n(n-1)}{6}(\log n - 2)$. This paper pins down the exact linear term on both sides with a polynomial power-saving error:

1. **Main asymptotic formula (Theorem 1):** For all admissible orders $n \equiv 1, 3 \pmod{6}$ and every fixed $\varepsilon > 0$ (with natural logarithms),
   $$\log |\mathrm{STS}(n)| = \frac{n(n-1)}{6}(\log n - 2) + \left(\frac{1}{12} + \frac{\log 2}{2}\right)n + O_\varepsilon\!\left(n^{22/23 + \varepsilon}\right).$$
2. **Concrete wide-margin specialization (Corollary 2):** Fixing the reserve size $H \asymp n^{0.4794}$ gives the explicit unconditional power-saving error $O(n^{24/25})$ with a wide positive cycle-charge margin ($0.0012$), while a deliberately conservative fallback choice ($H \asymp n^{0.4995}$) still delivers $O(n^{0.9995})$.
3. **Architecture of the exact linear term and power saving:**
   - **Regular-leave partial systems & level-ratio cancellation:** Counts partial triple systems on $N = n - H$ points whose uncovered pairs form an $H$-regular graph, sharpening consecutive packing-level ratios down to polynomial leave degrees via weighted augmenting-path comparison and exact four-term $1/h$ cancellation.
   - **Local central pinning & Stirling cancellation:** Conditioning successive vertex degrees to equal $H$ contributes a lattice factor $2/\sqrt{2\pi H}$ per vertex whose $\frac{1}{2}\log(2\pi H)$ term cancels the Stirling prefactor of $H$-regular $1$-factorizations, leaving the exact constant $\frac{1}{12} + \frac{\log 2}{2} = \log 2 - \frac{1}{3} + f(1)$ where $f(1) = \frac{5}{12} - \frac{\log 2}{2}$.
   - **Upper bound via two-coloring CLL & bipartite trace transfer:** Bounds the factorized matching upper count via injective color-cell encoding, Carlen–Lieb–Loss permanent inequalities, a $3$-matching split for fixed-point-free partial permutations yielding $\sum_{x \ne y} c_{xy}^2 \le 3 H^2 B$, and a $\delta$-refined complex Gaussian Takagi completion.
   - **Lower bound via oriented factors & deterministic open-clique reserve repair:** Replaces sparse matchings by oriented factors, bounds their cycle excess by entropy, and deterministically repairs all resulting defects inside the $H$-point reserve before invoking Barber–Kühn–Lo–Osthus dense triangle decomposition (with Dross's fractional threshold).

## Files

- `paper.pdf` — Compiled manuscript.
- `paper.tex` — Standalone LaTeX source (compiles cleanly with `tectonic` or `pdflatex`).
- `verify_all.sh` — One-command portable verification runner (`python3 -B -W error` across all 4 Python scripts + YAML metadata check + temp-dir LaTeX build + Lean 4.37.0 `lake build --wfail` + `PalomarChallenge` build + module-header/hygiene audit + 63-declaration `Audit.lean` axiom check + 24-theorem Palomar verbatim/term-mode check, exit code `0`).
- `scripts/verify_linear_constant_and_lp.py` — Symbolic verification of $6f'(t) = 3t/(1+t) - t$, exact constant $c = \frac{1}{12} + \frac{\log 2}{2}$, Eulerian factor identity ($1 \le s \le 30$), 440-digit Stirling ledger up to $n = 10^{120} + 3$, HiGHS numerical LP check + exact rational duality certificate for $22/23$, $22/23 + \varepsilon$ affine family, $24/25$ and $0.9995$ budgets, and automated check of Table 3 in `paper.tex`.
- `scripts/verify_two_coloring_and_splitting.py` — Random masked-host tests of Carlen–Lieb–Loss Theorem 1.1 and the two-coloring moment bound (270 masked hosts, 250 unequal), two-end exchangeability and entropy inequality checks (25 masked hosts + 5-color $K_6$), and $3$-matching split / trace-transfer ratio $\le 3$ checks across 200 random partial permutations and 9 regular host families.
- `scripts/verify_open_clique_repair.py` — Deterministic two-phase open-clique reserve repair on projective Steiner triple systems $\mathrm{PG}(k-1, 2)$ ($n = 63, 127, 255$) and concentrated Phase 2 stress tests ($n = 511$), verifying all post-repair invariants, $22m$ deficit budget, and bit-for-bit backwards decoding.
- `scripts/verify_link_paths.py` — Exhaustive enumeration of all 271 triangle packings on 6 points and 5,596 on 7 points, checking ordered deletion, weighted path reversal, and exact signed cancellation.

## Lean 4 Formalization

- **[`lean/sts-exact-linear-power-saving/`](../../lean/sts-exact-linear-power-saving/):** Standalone Lean 4.37.0 library (`1,801` lines across 8 built library, solution, and audit `module`-headed files — 39 audited core theorems across 5 modules in `StsExactLinear` + 24 verbatim Palomar twins in `PalomarSolution.lean` = 63 audited declarations in `Audit.lean`, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero warnings under `lake build --wfail`; accompanied by the separately compiled 322-line Mathlib-only challenge stub `PalomarChallenge.lean`, which intentionally contains 24 `sorry` placeholders by design).
- **Honest scope:** The Lean package verifies **only** the deterministic finite combinatorial, algebraic, real-analytic, and rational LP backbone (two-coloring injective encoding, constant row sums, Brégman mean monotonicity, reverse-sum bound taking Carlen–Lieb–Loss as an explicit hypothesis, log-sum recoloring inequality; partial-permutation conflict degree $\le 2$, exact $3$-matching split, bipartite trace transfer taking a convex decomposition as an explicit hypothesis, off-diagonal codegree substochasticity; exact derivative $6f'(t)$, exact linear constant $\frac{1}{12} + \frac{\log 2}{2}$, Stirling $\log(2\pi H)$ cancellation, Eulerian factor identity, cycle-closure entropy step and harmonic log-sum bound; exact rational LP duality $22/23$, $22/23 + \varepsilon$ family, $24/25$ and $0.9995$ budgets; and finite pairing lemmas, Phase 1/2 margins, helper-retirement arithmetic, and reserve divisibility by $3$). All probabilistic, spectral, matching, level-ratio, local-pinning, Barber–Kühn–Lo–Osthus dense triangle decomposition, and main asymptotic Theorem 1 proofs remain outside Lean and are proved on paper with companion Python checks in `scripts/`.
- **Disclosure:** Developed by James Kurz (independent researcher, no institutional or corporate affiliation) with AI assistance (Claude, Gemini, OpenAI models) and automated proof-checking tools. At the time of posting, the manuscript has not yet undergone independent human expert peer review.

## Reproducing Locally

```sh
./verify_all.sh
```
