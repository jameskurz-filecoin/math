# Formalized Combinatorics and Graph Theory in Lean 4

Research papers, machine-checked **Lean 4** proofs over Mathlib, and exact rational verification scripts by **James Kurz** ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675), `james.kurz@gmail.com`).

Every Lean 4 module listed in [formalization.yaml](formalization.yaml) compiles under Lean `v4.37.0` with zero `sorry`, zero `native_decide`, zero custom axioms, and `#print axioms` reporting strictly `[propext, Classical.choice, Quot.sound]`.

---

## Papers and Exhibits

| # | Paper | Headline Result | Verification | Links |
| :--- | :--- | :--- | :--- | :--- |
| **01** | **Vizing's Conjecture for Distance-Hereditary Graphs** | Proves hereditary disjoint integral fair reception and exact $\gamma(G \square H) \ge \gamma(G)\gamma(H)$ for every finite distance-hereditary graph $H$ (Bandelt–Mulder pendant/twin characterization) via a six-state split induction. | End-to-end Lean 4 (`Vizing.vizing_distanceHereditary`) | [Folder](papers/01-vizing-distance-hereditary/) · [PDF](papers/01-vizing-distance-hereditary/paper.pdf) · [Lean](lean/vizing/Vizing/DistanceHereditary.lean) · [Zenodo](https://doi.org/10.5281/zenodo.25581301) · [Hexagon](https://hexagonmath.org/2612.06756v1) · [Palomar](https://palomar-registry.org/entries/PALOMAR-2026-12-24-000167) |
| **02** | **Integer Domination on Cartesian Products (Brešar–Henning–Klavžar)** | Answers the 2006 Brešar–Henning–Klavžar question for every demand $k \ge 3$ ($\gamma_{\{k\}}(G \square H) \ge \gamma(G)\gamma(H)$ for all finite graphs, sharp constant $1$), proves the sharp hypergraph inequality $7\tau \le 2(\lvert E\rvert+\nu_3)$, and establishes $k = 2$ bounds: universal $\frac{289}{384}$ and exact $1$ for packing ratio $\le \frac15$ in Lean 4, plus $\frac{439}{500} = 0.878$ with exact rational certificates. | End-to-end Lean 4 (`Vizing.bhk_three`, `Vizing.two_universal`, `Vizing.two_of_either_bound200`) + exact rational certificates | [Folder](papers/02-integer-domination-bhk/) · [PDF](papers/02-integer-domination-bhk/paper.pdf) · [Lean](lean/integer-domination/) · [Zenodo](https://doi.org/10.5281/zenodo.25571314) · [Hexagon](https://hexagonmath.org/2612.06760v1) · [Palomar](https://palomar-registry.org/entries/PALOMAR-2026-12-24-000157) |
| **03** | **A Slope-Four Partial-Cover Invariant for Vizing's Conjecture** | Proves $4\gamma(G \square H) \ge \gamma(G)\,b_4(H)$, giving a uniform coordinate-free proof of Vizing's conjecture for all finite projective planes ($q \ge 3$), all finite affine planes ($q \ge 3$), and all Kneser graphs $KG(n,3)$ ($n \ge 7$), plus the one-factor packing bound $(1 - \frac{11}{12}f)\gamma(G)\gamma(H) \to 1$. | End-to-end Lean 4 (`Vizing.vizing_four_bound`, `vizing_projectivePlane`, `vizing_affinePlane`, `vizing_kneser3`, `vizing_cap60`) | [Folder](papers/03-vizing-slope4-planes-kneser/) · [PDF](papers/03-vizing-slope4-planes-kneser/paper.pdf) · [Lean](lean/vizing/Vizing/Round11.lean) · [Zenodo](https://doi.org/10.5281/zenodo.25581509) |
| **04** | **Claw-Free, Cubic, Cactus, and Coupled Fair-Reception Bounds for Vizing's Conjecture** | Proves the uniform bound $\frac{18751}{25000} > \frac34$ for all claw-free graphs and all Mathlib line graphs; proves $\frac{806}{1067}$ (unconditional) and $\frac{32}{39}$ (given Reed's $\frac38$ bound) for all cubic graphs; proves exact Vizing for all cacti (`IsCactus`), generalized theta graphs, and iterated triple subdivisions; proves a 38-vertex treewidth-2 obstruction showing weighted fair reception fails on treewidth $\le 2$; and introduces coupled fair reception with transfers. | End-to-end Lean 4 (`vizing_clawFree_uniform`, `vizing_lineGraph_uniform`, `vizing_cubic`, `vizing_subcubic_of_reed`, `vizing_of_isCactus`, `vizing_parallelPaths`, `FullExample.gap`, `cfair_bound`) | [Folder](papers/04-vizing-clawfree-cubic/) · [PDF](papers/04-vizing-clawfree-cubic/paper.pdf) · [Lean](lean/vizing/Vizing/LineCubicBoost.lean) · [Zenodo](https://doi.org/10.5281/zenodo.25581541) |
| **05** | **Star-Swap Potentials, Roman Vizing at $1/2$, and $O(1)$ / Exact-$1$ ($k \ge 4$) $k$-Rainbow Domination** | Introduces the Star-Swap Potential method for $\tau_k(G)$: proves by hand $\tau_k(G)\tau_k(H) \le (3k-1)\lvert D\rvert + \lvert U\rvert$, Roman Vizing $\frac25$, the first $O(1)$ $k$-rainbow bound $(4 - \frac{2}{k})$ (replacing $2k$), and exact constant $1$ for $\gamma_{rk}(G \square H) \ge \gamma(G)\gamma(H)$ ($k \ge 4$) and 3-factor products ($\lvert V(K)\rvert \ge 4$) in Lean 4; sharpens Roman Vizing to $\frac12$, mixed Roman to $\frac56$, uniform real-$k$ to $\frac{51}{20}$, and $2$-rainbow to $\frac{5323}{2000}$ via exact integer certificates. | End-to-end Lean 4 (`Vizing.tauK_star_swap_hand`, `roman_vizing_two_fifths`, `rainbow_vizing_four_minus_two_div_k`, `rainbow_vizing_ge_one_of_four_le`, `gamma_box_box_ge_of_four_le`, `vizing_of_tau3_robust`) + exact integer certificates | [Folder](papers/05-star-swap-roman-rainbow/) · [PDF](papers/05-star-swap-roman-rainbow/paper.pdf) · [Lean](lean/integer-domination/Vizing/Wave26StarSwapAndRainbowK4.lean) · [Zenodo](https://doi.org/10.5281/zenodo.25614725) · [Hexagon](https://hexagonmath.org/2612.07386) |
| **06A** | **Zero-Doubling $4/3$ Planar Half-Integral Metric TSP: Gadget-Tait and the Series-Parallel Closing Law** | Establishes zero-doubling all-cost $4/3$ tour decompositions on triangulation medials, nested digons, and $Y$-degree-$\le 3$ cores via Gadget-Tait ($B_2 \le \frac{1}{12} - \frac{1}{6\lvert E\rvert}$), and on all $2$-connected plane series-parallel medials with simultaneous Both-Axes Marked Parity via the SP Closing Law; proves exact digon-chain polytopes and the full-simplex antiprism theorem $P_{A_k - v}^{\mathrm{open}}(1/3) = \Delta_9$ for all $k \ge 3$ on concrete Mathlib `SimpleGraph`s. | Lean 4 (`TSP.Wave17.antiprism_full_simplex_convex`, `digon_chain_exact_polytope`, `TSP.Wave20.sp_closing_law_chain_closure`, `sp2ECSS_muStar_realizable`) + exact rational verifiers | [Folder](papers/06a-planar-43-gadget-tait-sp/) · [PDF](papers/06a-planar-43-gadget-tait-sp/paper.pdf) · [Lean](lean/metric-tsp/TSP/Wave17AntiprismFullSimplex.lean) · [Zenodo](https://doi.org/10.5281/zenodo.25614832) · [Hexagon](https://hexagonmath.org/2612.07387) |
| **06B** | **Typed SPQR Closure, All Wheels, and Interface Boundaries for Planar $4/3$ Half-Integral Metric TSP** | Lifts the SP Closing Law across SPQR trees via Theorem D, a typed $G_\theta$ interface, class-free $Z$-test, and Corner Lemma; gives a complete hand proof that every wheel $W_k$ ($k \ge 3$) is $Z$-closed; certifies zero-doubling $4/3$ across all $102$ skeletons ($\le 14$ edges), $156/158$ at $15$ edges, and all wheels $W_k$; pins down the exact $15$-edge uniform-$K_1$ boundary ($B_5$, $\mathrm{Pr}_5$); and documents base-atom theorems, a $128.6$M census, and four structural barriers. | Analytic proofs + exact rational LP / GMP hull / C verifiers & compact receipts | [Folder](papers/06b-planar-43-spqr-wheels/) · [PDF](papers/06b-planar-43-spqr-wheels/paper.pdf) · [Lean](lean/metric-tsp/) · [Zenodo](https://doi.org/10.5281/zenodo.25614932) · [Hexagon](https://hexagonmath.org/2612.07389) |
| **07** | **Half-Integral Metric TSP on Degree-Cut Graphs and Line Graphs** | Proves $\mathrm{Gap} \le \frac{187}{128} = 1.4609375$ on all degree-cut $4$-regular graphs ($n \ge 5$, no $O(1/n)$ error), $\frac76$ and $\frac{17}{15}$ on weighted cubic line graphs vs. a sharp bridgeless jump to $\frac43$ (explicit $39$-city positive metric $\frac{391}{327} > \frac76$), universal $\frac76$ Graphic TSP and simple $2$-ECSS on all $3$-connected line graphs of arbitrary degrees, Split-Edmonds modular $4/3$ gluing, Meredith $\frac65$, and universal rooted $3$-color certificates (Theorems C and W). | Lean 4 (`TSP.Graph.degreeCut187`, `Cubic.sevenSixths`, `seventeenFifteenths`, `Diamonds.metricPrices`, `Split.theoremT`, `Cubic.allPairings`, `UnitLift.*`) + exact verifiers | [Folder](papers/07-degree-cut-and-line-graph-tsp/) · [PDF](papers/07-degree-cut-and-line-graph-tsp/paper.pdf) · [Lean](lean/metric-tsp/) · [Zenodo](https://doi.org/10.5281/zenodo.25614979) · [Hexagon](https://hexagonmath.org/2612.07400) |

---

## Repository Layout

- `papers/`: Self-contained folders for each paper, containing the compiled PDF, single-file `pdflatex` LaTeX source, a plain-English `README.md`, and any exact rational verification scripts cited in the manuscript.
- `lean/`: Clean, shared Lean 4 packages (`vizing/`, `integer-domination/`, `metric-tsp/`) built against Lean `v4.37.0` and Mathlib `v4.37.0`.
- `formalization.yaml`: Machine-readable index mapping every theorem to its Lean file, exact declaration name, explicit hypotheses, and verification scope.
- `.github/workflows/verify.yml`: Automated CI workflow that checks source hygiene, rebuilds each Lean 4 library from scratch, and verifies `#print axioms`.

## Verifying Locally

Each Lean 4 library can be built and audited independently:

```sh
# Papers 02 & 05: BHK Integer Domination + Star-Swap / Roman / k-Rainbow Domination
(cd lean/integer-domination && lake build && lake env lean Audit.lean)

# Papers 01, 03, 04: Original Vizing's Conjecture (k = 1)
(cd lean/vizing && lake build Vizing Vizing.MathlibBridge && lake env lean Vizing.lean)

# Papers 06A, 06B, 07: Half-Integral Metric TSP, Planar 4/3, Antiprism & SP Closing Law
(cd lean/metric-tsp && lake build && lake env lean Audit.lean)
```

Exact rational verifiers for written-proof bounds live in each paper's `verify/` directory.

## About and Scope

This collection was developed by James Kurz with extensive AI assistance (large language models used for proof search, Lean 4 formalization, rational certificate generation, adversarial checking, and manuscript editing). The author takes responsibility for the repository and manuscripts.

Different claims carry different verification boundaries, documented explicitly in each paper and in [formalization.yaml](formalization.yaml):
- For end-to-end Lean 4 theorems over Mathlib's `SimpleGraph.boxProd` and `SimpleGraph.lineGraph`, mathematical correctness reduces to the Lean 4 kernel, the three standard axioms `[propext, Classical.choice, Quot.sound]`, and checking the short formal definitions printed verbatim in each manuscript.
- Where a Lean theorem takes an explicit external hypothesis (such as Reed's $\frac38$ bound in `vizing_subcubic_of_reed`, the Bandelt–Mulder constructive definition in `IsDistanceHereditary`, block-glued assembly in `vizing_blocks`, or classical polytope/tree-packing inputs `PolytopeFacts`, `Edmonds`, `Cographic` in `lean/metric-tsp/`), that hypothesis is printed directly in the `#check` signature and stated plainly in the text.
- Results proved outside Lean (such as the $k = 2$ universal constant `439/500 = 0.878`, Two-Draw Roman Vizing `1/2`, Gadget-Tait, and the typed SPQR $Z$-census) are labeled clearly as written proofs with exact rational or integer verifiers rather than Lean theorems.

## License

This repository is released under the **MIT License** (see [LICENSE](LICENSE)). The standalone Zenodo and Hexagon manuscripts in `papers/` are additionally distributed under CC BY 4.0 on Zenodo.
