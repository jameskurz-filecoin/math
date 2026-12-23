# Vizing's Conjecture for Distance-Hereditary Graphs

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 proof](../../lean/vizing/Vizing/DistanceHereditary.lean) · [Verification scripts](verify/)  
**Zenodo DOI:** [`10.5281/zenodo.25581302`](https://doi.org/10.5281/zenodo.25581302) (Concept DOI: [`10.5281/zenodo.25581301`](https://doi.org/10.5281/zenodo.25581301)) · **Hexagon:** [`hexagon:2612.06756v1`](https://hexagonmath.org/abs/2612.06756v1)

## Plain-English Summary

A graph is **distance-hereditary** if every connected induced subgraph preserves all shortest-path distances of the whole graph. By the Bandelt–Mulder (1986) theorem, every finite connected distance-hereditary graph is built from a single vertex by repeatedly adding a pendant vertex, a true twin, or a false twin. The class strictly contains all trees, all cographs, all ptolemaic graphs, and all complete multipartite graphs, while lying outside chordal graphs (every $4$-cycle is distance-hereditary). An exhaustive C++ check (`verify/dh_decomposable_check.cpp`) shows that every connected distance-hereditary graph on up to $11$ vertices (all $270{,}071$ isomorphism classes) admits a Barcalkin–German spanning-subgraph partition; whether all distance-hereditary graphs do remains open.

This paper proves Vizing's conjecture $\gamma(G \square H) \ge \gamma(G)\gamma(H)$ with exact constant $1$ for every finite distance-hereditary graph $H$ and every finite simple graph $G$. The proof strengthens Brešar and Rall's (2009) integral fair reception from the full vertex set to arbitrary target subsets $X \subseteq V(H)$, decomposing every Bandelt–Mulder step into six structural states and verifying all $108$ transitions end to end in Lean 4.

## Headline Lean 4 Theorems

All declarations below compile under Lean `v4.37.0` with zero `sorry`, zero `native_decide`, and strictly `[propext, Classical.choice, Quot.sound]`:

| Result | Lean 4 Declaration | Explicit Hypothesis |
| :--- | :--- | :--- |
| Exact Vizing $\gamma(G \square H) \ge \gamma(G)\gamma(H)$ for all distance-hereditary $H$ | `Vizing.vizing_distanceHereditary` | `Vizing.IsDistanceHereditary H` (Bandelt–Mulder pendant/twin characterization) |
| Hereditary disjoint integral fair reception for every target $X \subseteq V(H)$ | `Vizing.IsDistanceHereditary.good` | `Vizing.IsDistanceHereditary H` |

## Formalization Scope

The Lean 4 formalization defines `Vizing.IsDistanceHereditary H` via the Bandelt–Mulder one-vertex extension operations (disjoint union / pendant / true twin / false twin) and proves `vizing_distanceHereditary` directly against Mathlib's `SimpleGraph.boxProd`. The classical equivalence between this constructive characterization and the isometric-induced-subgraph definition of distance-hereditary graphs is cited from Bandelt and Mulder (1986) rather than re-proved in Lean.

## Reproducing Locally

```sh
(cd ../../lean/vizing && lake build Vizing.DistanceHereditary && lake env lean Vizing.lean)
python3 verify/check_distance_hereditary.py
```
