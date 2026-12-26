# Paper 17: Complete Resolution of Delcourt–Kelly–Postle Conjecture 11.3: Exact $K_q$-Absorber Density $d_{\mathrm{abs}}(K_q) = q$ for Every $q \ge 3$

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

## Summary

Delcourt, Kelly, and Postle (`arXiv:2402.17857`) introduced the $K_q$-absorber density threshold $d_{\mathrm{abs}}(K_q)$, proved $d_{\mathrm{abs}}(K_3) \le 3$, $d_{\mathrm{abs}}(K_q) \le q + \frac{1}{2}$, and $d_{\mathrm{abs}}(K_q) \ge q - 1$, and conjectured that $d_{\mathrm{abs}}(K_q) = q$ for every integer $q \ge 3$ (Conjecture 11.3). This paper resolves Conjecture 11.3 completely for every $q \ge 3$, proving $d_{\mathrm{abs}}(K_q) = q$ with strict non-attainment on explicit finite $K_q$-free leaves:

1. **Sharp closed-trade and multiset bounds for $q = 4, 5$ (Theorem 2):** Proves the stronger multiset trade inequality $w(F) = \frac{q-1}{2}|F| \ge 2|V(F)| - 4$ for every minimal closed family $F$ of $q$-multisets with $|F| > 2$ via simultaneous strong induction on closed and open families, twin-apex merges, pair-graph component replacements for dense $3$-low subfamilies at $q = 5$, and exact integer charging. Through the Doubling Reduction on explicit connected $(q-1)$-regular bipartite $K_q$-free $K_q$-divisible circulant leaves $L(q, m)$, this yields $d_{\mathrm{abs}}(K_4) \ge 4$ and $d_{\mathrm{abs}}(K_5) \ge 5$ with strict non-attainment.
2. **Sharp closed-trade lower bound for $q = 3$ and all $q \ge 6$ (Theorem 3):** Establishes $e(G) \ge q(|V(G)| - 2)$ for every simple edge-connected closed $K_q$-trade (attained by the $(q-1) \times (q-1)$ Grid Trade) via an $\mathbb{F}_2$ cycle-rank and girth-dependent combinatorial $2$-manifold barrier $e(H) \ge 3|U| + (\ell - 3)$ at $q = 3$, and for $q \ge 6$ via a weighted bipartite incidence-matrix rank inequality $\ell \ge 2(r + s - 1 - \operatorname{rank} M)$ over $\mathbb{F}_p$ ($p \mid q - 1$) combined with trail decompositions, residual-clique discharging ($q \ge 7$), and a block-graph cut-demand analysis ($q = 6$).
3. **Universal upper bound $d_{\mathrm{abs}}(K_q) \le q$ and random-graph exponent $1/q$ (Theorem 4 & Corollary 5):** Combines DKP Theorem 1.14 ($q = 3$) with an iterated anti-clique and bipartite line-graph star-transformer construction ($q \ge 4$, using finite initial $K_q$-absorbers with independent roots from Delcourt–Kelly–Postle `arXiv:2412.09710`, Theorem 1.2) and a merged $4$-degenerate two-layer analysis at $q = 4$. Plugging $d_{\mathrm{abs}}(K_q) \le q$ into DKP Theorems 1.11–1.12 sharpens the random-graph $K_q$-packing and regular-graph $K_q$-decomposition threshold exponents from $1/(q + \frac{1}{2})$ to $1/q$ for every $q \ge 4$, while the matching lower bound confirms $1/q$ is the exact limit for uniform constant-size $K_q$-absorbers.
4. **Companion structural results (Section 6):** Proves sharp $4$-vertex-connectivity ($\kappa(G) \ge 4$) for all edge-connected simple closed $K_q$-trades ($q \ge 4$), constructs Split-Grid networks giving generically $q$-flexible minimal trades for all $q \ge 5$ (and $6$-connected flexible minimal trades for all $q \ge 7$), exhibits the connected $C_6 + 2\,\mathrm{Oct}$ counterexample to un-rooted $e(A) \ge 3|U|$, and establishes the Master $V_{\ge 3}$ Identity.

## Files

- `paper.pdf` — Compiled 27-page manuscript.
- `paper.tex` — Standalone LaTeX source (compiles cleanly with `tectonic` or `pdflatex`).
- `verify_all.sh` — One-command verification runner (`python3 -B -W error` across all 4 Python suites + YAML metadata check + temp-dir LaTeX build + Lean 4.37.0 `lake build --wfail` + `PalomarChallenge` + module-header/hygiene audit + 159-declaration `Audit.lean` axiom check + 36-theorem Palomar verbatim/term-mode check, exit code `0`).
- `verify/verify_dkp_core.py` — 8 core structural and concrete-witness gates (absorber connectivity of $C_6 + 2\,\mathrm{Oct}$, finite-field rigidity ranks on Split-Grid and $6$-connected trades, Master $V_{\ge 3}$ identity, and Gate 8 checking the $q = 6$ [$v = 58, e = 345$] and $q = 7$ [$v = 81, e = 567$] residual witnesses).
- `verify/verify_q4_q5_local.py` — Exhaustive finite local checks for $q = 4, 5$: $4{,}060$ and $289{,}800$ link patterns, $350$ small bipartite graphs, $996$ $K_{3,2}$ and $61{,}614$ $K_{3,3}$ replacements, and the $6$-block $q = 4$ multiset trade.
- `verify/verify_q4_q5_trades.py` — Multiset induction stress verifier across simple closed trades, open subfamilies, and random vertex-merged multiset quotient trades at $q = 4, 5$.
- `verify/verify_all_q_rank_and_upper.py` — All-$q$ $\mathbb{F}_p$-rank, $q = 6$ local compatibility ($4{,}660$ unequal profiles and $2^{18}$ terminal subsets), concrete star-transformer min-cut checks ($q = 4..7$), $32$ merged-layer $4$-degeneracy checks, and explicit edge-by-edge decompositions of depth-$2$ $q = 4$ and $q = 5$ anti-clique absorbers.

## Lean 4 Formalization

- **[`lean/dkp-absorber-barrier/`](../../lean/dkp-absorber-barrier/):** Standalone Lean 4.37.0 library (`18,191` lines across 14 built proof, solution, and audit `module`-headed files — 123 audited core declarations across 11 modules + 36 verbatim Palomar twins = 159 audited declarations in `Audit.lean`, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero warnings under `lake build --wfail`; accompanied by the 568-line Mathlib-only challenge stub `PalomarChallenge.lean`, which intentionally contains 36 `sorry` placeholders by design).
- **Honest scope:** The Lean package verifies the literal threshold lower bounds $d_{\mathrm{abs}}(K_q) \ge q$ for $q = 3, 4, 5$ (conditional on nonemptiness of `Admissible q`, supplied on paper by DKP Theorems 1.14–1.15) with unconditional strict non-attainment (`Admissible q r -> q < r`), the simple closed-trade and girth barrier at $q = 3$, the full multiset closed/open and simple trade bounds at $q = 4, 5$, the weighted bipartite rank inequality over any field $K$, graph-level concatenation and $4$-degeneracy lemmas, arithmetic star-transformer/bridge steps, and core companion structural results. No upper bound $d_{\mathrm{abs}}(K_q) \le q$ or equality $d_{\mathrm{abs}}(K_q) = q$ is formalized in Lean; the $q \ge 6$ trail/discharging and $q = 6$ label-cut assembly, full anti-clique/star-transformer upper-bound graph assembly, random-graph $1/q$ corollary, and general-tree Split-Grid / continuous-flex / $6$-connected extensions are proved on paper and cross-checked in `verify/`.

## Reproducing Locally

```sh
./verify_all.sh
```
