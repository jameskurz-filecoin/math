# Typed SPQR Closure, All Wheels, and Interface Boundaries for Zero-Doubling $4/3$ Planar Half-Integral Metric TSP

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/metric-tsp/) · [Exact verifiers & receipts](verify/)

## Plain-English Summary

Every $2$-connected planar graph decomposes into a tree of series components, parallel components, and rigid $3$-connected building blocks called **SPQR R-nodes**. In the companion paper ([06A](../06a-planar-43-gadget-tait-sp/)), we proved an all-cost zero-doubling $4/3$ tour decomposition for every series-parallel planar half-integral TSP instance.

This paper lifts that closing law across arbitrary SPQR trees. It proves an exact SPQR-to-$4$-cut reduction (Theorem D), introduces a structure-aware typed interface with a class-free $Z$-test and Corner Lemma that reduces continuous parameters to finite checks, and gives a complete hand proof that **every wheel graph $W_k$ ($k \ge 3$)** is closed via a Klein-triple perfect $1$-factorization and Braid Pumping Lemma. Together with exact rational LP verification, this certifies zero-doubling $4/3$ TSP for every planar half-integral support whose R-nodes come from all $102$ skeletons with $\le 14$ edges, $156$ of $158$ skeletons at $15$ edges, and every wheel $W_k$. Finally, it pins down the exact $15$-edge boundary (pentagonal bipyramid $B_5$ and pentagonal prism $\mathrm{Pr}_5$), showing the obstruction belongs strictly to the uniform $K_1$ relaxation rather than to $4/3$ tour existence itself.

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| SPQR-to-$4$-cut bridge & inductive gluing theorem (Theorem D / D$'$) | All $2$-connected plane multigraphs $\Gamma$ | Analytic proof + exact audits (`verify/gp43_w20_*`) |
| Typed $G_\theta$ interface, Corner Lemma, and arbitrary-$\theta$ chain seeds ($25{,}410/25{,}410$) | Typed SPQR series/parallel blocks | Analytic proof + exact rational LP certification (`verify/gp43_w30a_opus_chainseeds.py`, `verify/data/seeds_g2.json`) |
| Complete hand proof that every wheel $W_k$ ($k \ge 3$) is $Z$-closed (Klein-triple $1$-factorization + Braid Pumping) | Infinite family of wheels $W_k$ ($k \ge 3$) | Analytic proof + exact verification through $W_{60}$ / $W_{40}$ (`verify/gp43_w30a_opus_p1f_verify.py`, `verify/gp43_w30a_opus_pump_verify.py`) |
| Universal $Z$-closure for all $102$ skeletons ($\le 14$ edges), $156/158$ at $15$ edges, and all wheels $W_k$ | Arbitrary nested SPQR trees over these R-nodes | Exact rational LP basis certification (`verify/gp43_w30a_opus_zcensus.py`, `verify/data/zc13.jsonl`, `verify/data/zc1415.jsonl`) |
| Exact $15$-edge uniform-$K_1$ boundary ($B_5$, $\mathrm{Pr}_5$): 14-vertex GMP hull & survival under concrete children | Minimal 15-edge $3$-connected planar graphs | Exact GMP / `pycddlib` & rational LP certificates (`verify/gp43_w30a_opus_bip_*.py`, `verify/data/bip_*.json`) |
| Base-atom theorems, Lemma E, $128.6$-million-graph census, and four structural barriers | Planar quadrangulations and single-polytope gluing | Exact C / Python backtracking and Farkas certificates (`verify/codex_round13_planar43.py`, `verify/opus_r13_acyc.c`, `verify/gp43_w22a_*`) |

## Scope Boundaries

- All computational results in this paper are verified in exact integer or rational arithmetic (`fractions.Fraction`, GMP `pycddlib`, `python-flint`, or exact C backtracking); floating-point HiGHS is used only to propose LP bases whose feasibility, reduced costs, and duality gap are re-verified in exact rationals.
- Compact JSON/JSONL receipts for the $Z$-census, wheel pumping, chain seeds, and $B_5$ boundary diagnostics are archived directly in `verify/data/`.
- Companion Lean 4.37 formalizations of the underlying 9-state SP closing law and concrete antiprism strips live in `lean/metric-tsp/` (documented in [06A](../06a-planar-43-gadget-tait-sp/)).

## Reproducing Locally

```sh
# Install exact arithmetic dependencies (python-flint, pycddlib with GMP, highspy, networkx)
pip install -r verify/requirements.txt

# Example exact checks (wheel pumping & Klein-triple 1-factorization)
(cd verify && python3 gp43_w30a_opus_p1f_verify.py && python3 gp43_w30a_opus_pump_verify.py)
```
