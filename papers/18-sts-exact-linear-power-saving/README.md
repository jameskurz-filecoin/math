# Paper 18: The Number of Steiner Triple Systems Through the Linear Term, and Partial Systems to a Factor $1 + O(\log N / N)$

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
*(Versions 1 and 2 were titled **Exact Linear Term and Polynomial Power Saving for the Number of Steiner Triple Systems**.)*

## Summary

Let $S_n = |\mathrm{STS}(n)|$ be the number of labelled Steiner triple systems of order $n$. This 72-page third version establishes two main theorems (with natural logarithms throughout):

1. **Complete Steiner triple systems through the linear term with $\widetilde{O}(n^{4/5})$ error (Theorem 1.1):** For all admissible orders $n \equiv 1, 3 \pmod{6}$,
   $$\log S_n = \frac{n(n-1)}{6}(\log n - 2) + \left(\frac{1}{12} + \frac{\log 2}{2}\right)n + \widetilde{O}\!\left(n^{4/5}\right),$$
   where $\widetilde{O}$ hides a fixed power of $\log n$ (in particular $O_\varepsilon(n^{4/5+\varepsilon})$ for every $\varepsilon > 0$, improving version 2's $O_\varepsilon(n^{6/7+\varepsilon})$ and version 1's $O_\varepsilon(n^{22/23+\varepsilon})$). The reserve size $H = n^{2/5}(\log n)^B$ is the sole free parameter; $4/5$ balances the reserve cost $H^2$ against $N/\sqrt{H}$ from level counts, pinning, and matching splitting.
2. **Partial Steiner triple systems to a factor $1 + O(\log N / N)$ (Theorem 1.2):** Separately, for every fixed $\kappa_0 \in (0, 1)$, the number $a_I$ of sets of $I$ pairwise edge-disjoint triangles in $K_N$ is given by an explicit closed-form asymptotic formula up to a multiplicative factor $1 + O(\log N / N)$, uniformly while the mean uncovered degree $h = (N-1)(1 - Q)$ is at least $N^{\kappa_0}$, together with the second-order level ratio ($c_1, c_2$) and uncovered-degree variance $\mathrm{Var}(d_v) = 2hq/(1+q) + O(1)$. The proof uses an exact single-level linear loop identity and a sign-reversing involution on tuples of alternating paths; it is independent of Theorem 1.1 and stops short of complete systems.
3. **Exact pattern lemma and constant-term conjecture (Section 10):** Lemma 10.1 reduces a full $(1+o(1))$ relative formula for $S_n$ to two explicit problems about the uncovered graph. Conjecture 10.2 states $S_n \sim \sqrt{3/2}\,e^{19/72}(n/e^2)^b e^{cn}$ ($C_0 = \frac{19}{72} + \frac{1}{2}\log\frac{3}{2} \approx 0.466621$), accompanied by a comparison against every known exact value for $n \in \{7, 9, 13, 15, 19, 21\}$ (Table 3) and a linear-term conjecture for $S(2, k, n)$ (Remark 10.3).

## Contents

- `paper.pdf` / `paper.tex` — Version 3.0 preprint (72 pages).
- `scripts/` — Twelve reproducible `verify_*.py` checks plus the shared `loop_solver.py` module and two small C/C++ enumerators (`enum_sts.c`, `enum_packings.cpp`), orchestrated by `scripts/run_all.sh` (all 12 pass under `unset PYTHONOPTIMIZE` and `python3 -B -W error`).
- `verify_all.sh` — Runs the 12 Python verification scripts, checks `formalization.yaml`, and verifies the companion Lean 4.37.0 finite-identities library.

## Lean 4.37.0 Verification Scope

Two Lean 4.37.0 libraries accompany this paper; **neither contains an unconditional Lean proof of Theorem 1.1 or Theorem 1.2**, and the new arguments of version 3 (the $4/5$ upgrade and Sections 9–10) have not been formalized:

- **Finite identities ([`lean/sts-exact-linear-power-saving/`](../../lean/sts-exact-linear-power-saving/)):** `StsExactLinear` — 41 audited core theorems + 25 Palomar wrappers (66 declarations, 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`) covering finite deterministic identities and the version 2 LP exponents ($6/7$ and $43/50$).
- **Partial end-to-end development ([`lean/sts-e2e/`](../../lean/sts-e2e/)):** `StsE2E` — 49 Lean files (`76,776` lines, 0 `sorry` outside `PalomarChallenge.lean`, 419 named three-axiom checks, `6,180` declarations swept, `75` Palomar theorem wrappers with `0` comparator mismatches). Proves conditional asymptotic reductions for version 2's $6/7+\varepsilon$ and $43/50$ rates over native labelled STS counts from two explicit hypotheses: `DenseTriangleDecompProp` (Barber–Kühn–Lo–Osthus / Dross) and `SectionEstimates` (three internal estimates from version 2 that remain open in Lean).

## Links

- **Zenodo (Concept DOI):** [10.5281/zenodo.25651760](https://doi.org/10.5281/zenodo.25651760)
- **Hexagon Math:** [hexagonmath.org/2612.08276](https://hexagonmath.org/2612.08276)
