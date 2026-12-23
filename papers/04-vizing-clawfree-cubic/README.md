# Claw-Free, Cubic, Cactus, and Coupled Fair-Reception Bounds for Vizing's Conjecture

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/vizing/) · [Verification scripts](verify/)  
**Zenodo DOI:** [`10.5281/zenodo.25581542`](https://doi.org/10.5281/zenodo.25581542) (Concept DOI: [`10.5281/zenodo.25581541`](https://doi.org/10.5281/zenodo.25581541))

## Plain-English Summary

This paper studies Vizing's conjecture $\gamma(G \square H) \ge \gamma(G)\gamma(H)$ when one factor $H$ lies in a classical graph class and the partner graph $G$ is arbitrary:

1. **Claw-free and line graphs uniformly above $\frac34$:** For every finite claw-free graph $H$ (and hence every line graph $L(F)$), we prove $\gamma(G \square H) \ge \left(\frac34 + \frac{1}{25000}\right)\gamma(G)\gamma(H)$. The margin over Brešar and Henning's (2020) $\frac34$ bound is tiny ($4 \times 10^{-5}$), but uniform across all claw-free graphs and all partner graphs $G$, with zero extra assumptions.
2. **Cubic and subcubic graphs against arbitrary $G$:** For every $3$-regular graph $H$, we prove $\gamma(G \square H) \ge \frac{806}{1067}\gamma(G)\gamma(H)$ ($\approx 0.7554$) unconditionally in Lean 4, and $\frac{32}{39}\gamma(G)\gamma(H)$ ($\approx 0.8205$) with Reed's $\gamma(H) \le \frac38 |V(H)|$ bound supplied as an explicit hypothesis.
3. **Weighted fair reception, exact classes, and a treewidth-2 barrier:** Allowing overlapping weighted target sets (an LP relaxation independently studied as $\mathrm{FR}^*(H)$ by Han, Zenodo `24539624`, for $L(K_{2m})$) gives exact Vizing ($\gamma(G \square H) \ge \gamma(G)\gamma(H)$) in Lean 4 for every cactus graph (`IsCactus`), every generalized theta graph, every block-glued graph whose blocks satisfy $\gamma \le 2$, iterated triple subdivisions, and odd $L(K_{2m+1})$ / complete-multipartite / dense / bipartite line graphs. Conversely, we exhibit and Lean-verify a $38$-vertex graph of treewidth $2$ ($\gamma = 16$) on which no weighted fair certificate achieves value $16$, proving that weighted fair reception cannot settle treewidth $\le 2$ on its own.
4. **Coupled fair reception with transfers:** Adding neighbor-row charges beats the weighted fair-reception ceiling on two explicit obstructions: the Franklin graph (ceiling $42/11$ raised to exact $\gamma = 4$) and the line graph of the Möbius ladder $L(M_{12})$ (ceiling $29/6$ raised to exact $\gamma = 5$), both verified in Lean 4, with $L(M_{18})$ verified in exact rational arithmetic in Python.

## Headline Lean 4 Theorems

All declarations below compile under Lean `v4.37.0` with zero `sorry`, zero `native_decide`, and strictly `[propext, Classical.choice, Quot.sound]`:

| Result | Lean 4 Declaration | Module | Explicit Hypotheses |
| :--- | :--- | :--- | :--- |
| Claw-free uniform $\frac{18751}{25000} > \frac34$ | `Vizing.Boost.vizing_clawFree_uniform` | `LineCubicBoost.lean` | `ClawFree H` |
| All Mathlib line graphs $\frac{18751}{25000} > \frac34$ | `Vizing.Boost.vizing_lineGraph_uniform` | `LineCubicBoost.lean` | None |
| Cubic unconditional $\frac{806}{1067}$ | `Vizing.Coupled.vizing_cubic` | `CoupledClasses.lean` | `H.IsRegularOfDegree 3` |
| Subcubic $\frac{32}{39}$ given Reed's $\frac38$ | `Vizing.Coupled.vizing_subcubic_of_reed` | `CoupledClasses.lean` | `forall v, H.degree v <= 3`, `8 * gamma H <= 3 * card W` |
| Exact Vizing for all cacti | `Vizing.FairCert.vizing_of_isCactus` | `CactusBridge.lean` | `IsCactus H` |
| Exact Vizing for generalized theta graphs | `Vizing.FairCert.vizing_parallelPaths` | `Treewidth2.lean` | `ParallelPaths H univ u v r` |
| $38$-vertex treewidth-2 weighted-fair barrier | `Vizing.FairCert.FullExample.gap` | `Treewidth2.lean` | None |
| Coupled reception & $L(M_{12})$ exact | `Vizing.Coupled.cfair_bound`, `vizing_lineM12` | `CoupledClasses.lean` | None |
| Franklin graph exact | `Vizing.Round13.vizing_franklin` | `Round13.lean` | None |

## Reproducing Locally

```sh
(cd ../../lean/vizing && lake build Vizing Vizing.MathlibBridge && lake env lean Vizing.lean)
python3 verify/check_clawfree_uniform.py
python3 verify/check_coupled_classes.py
python3 verify/check_tw2_cactus.py
```
