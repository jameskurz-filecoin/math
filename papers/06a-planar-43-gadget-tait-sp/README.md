# Zero-Doubling $4/3$ Planar Half-Integral Metric TSP: Gadget-Tait ($B_2 \le 1/12$) and the Series-Parallel Closing Law

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/metric-tsp/) · [Exact verifiers](verify/)

## Plain-English Summary

The $4/3$ conjecture for the Traveling Salesman Problem asks whether a tour can always be constructed within a factor of $4/3$ of the standard Held–Karp linear programming lower bound. A central testbed is **planar half-integral** instances, where every edge weight in the LP solution is $0$, $1/2$, or $1$ and the support embeds in the plane without crossings.

This paper establishes all-cost $4/3$ tour decompositions without doubling any edge on two broad planar half-integral families: (1) all triangulation medials, nested digon expansions, and $Y$-degree-$\le 3$ irreducible-core supports via an unconditional **Gadget-Tait** theorem ($B_2 \le \frac{1}{12} - \frac{1}{6\lvert E\rvert}$), and (2) all $2$-connected plane **series-parallel** medials via a **Series-Parallel Closing Law** that also hits exact $\frac{2}{3}$ crossing probabilities along both primal and dual axes simultaneously. Alongside these analytic results, the algebraic 9-state and 15-state closure laws, exact digon-chain polytopes, and a full-simplex realizability theorem for all antiprism strips $A_k - v$ ($k \ge 3$) are verified in Lean 4.37.

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| Gadget-Tait theorem: $B_2(H) \le \frac{1}{12} - \frac{1}{6\lvert E(H)\rvert}$ and Corollary S (18 fixed 4-coloring partitions) | Triangulation medials, nested digons, and $Y$-degree-$\le 3$ irreducible-core supports | Analytic proof + exact deterministic verifiers (`verify/gp43_w14_*`, `verify/gp43_w16_*`) |
| Sharp correlated-bit and 36-term bicolour barriers (Kleetope / $Y$-degree 4 boundary) | Planar radial 4-colorings | Analytic proof + exact verifiers (`verify/gp43_w21b_*`) |
| Series-Parallel Medials Closing Law ($G_p \cup \{\nu\}$) & Both-Axes Marked Parity | All $2$-connected plane series-parallel medials | Analytic proof + Lean 4 algebraic closure (`TSP.Wave20.sp_closing_law_chain_closure`) + exact verifiers (`verify/gp43_w18_*`) |
| Simple-subgraph $2$-ECSS fixed point on SP medials ($\mu^*$, all edge loads $\frac{2}{3}$) | All $2$-connected plane series-parallel medials | Lean 4 (`TSP.Wave20.sp2ECSS_muStar_realizable`) |
| Exact digon-chain polytopes $P_{D_L}^{\mathrm{open}}(\beta)$ and strict nesting ($L \ge 1$) | All concrete digon chains $D_L$ | End-to-end Lean 4 (`TSP.Wave17.digon_chain_exact_polytope`, `digon_chain_strict_nesting`) |
| Infinite full-simplex antiprism theorem: $P_{A_k - v}^{\mathrm{open}}(1/3) = \Delta_9$ for all $k \ge 3$ | All concrete Mathlib `SimpleGraph` antiprism strips $A_k - v$ | End-to-end Lean 4 (`TSP.Wave17.antiprism_full_simplex_convex`) |

## Scope Boundaries

- Concrete finite-graph formalizations in `lean/metric-tsp/` verify digon chains $D_L$ ($L \ge 1$) and antiprism strips $A_k - v$ ($k \ge 3$) directly from Mathlib primitives with standard axioms only (`[propext, Classical.choice, Quot.sound]`).
- For the SP Closing Law, Lean 4 verifies the 9-state frame bijections, the 5-vertex simplex characterization of $G_p$, Recipes A and B for all $k \ge 2$, chain-closure marginal identities, and the 15-state $2$-ECSS fixed point; planar medial-radial duality and recursive tree gluing are proved analytically in the manuscript.
- The Gadget-Tait theorem and barrier proofs are proved on paper and cross-checked by deterministic exact scripts in `verify/` (see `verify/requirements.txt`).

## Reproducing Locally

```sh
# 1. Lean 4.37 build & standard-axiom audit
(cd ../../lean/metric-tsp && lake build TSP && lake env lean Audit.lean)

# 2. Exact rational Python verifiers (install dependencies from verify/requirements.txt)
(cd verify && python3 gp43_w18_opus_spcl_chain_verify.py)
```
