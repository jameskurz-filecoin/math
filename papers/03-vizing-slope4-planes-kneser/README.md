# A Slope-Four Partial-Cover Invariant for Vizing's Conjecture

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/vizing/)  
**Zenodo DOI:** [`10.5281/zenodo.25581510`](https://doi.org/10.5281/zenodo.25581510) (Concept DOI: [`10.5281/zenodo.25581509`](https://doi.org/10.5281/zenodo.25581509))

## Plain-English Summary

For any finite simple graph $H$, define its slope-four partial-cover cost
$$b_4(H) = \min_{C \subseteq V(H)} \bigl(4|C| + |V(H) \setminus N[C]|\bigr).$$
We prove $4\,\gamma(G \square H) \ge \gamma(G)\,b_4(H)$ for every pair of finite simple graphs $G, H$. Whenever $b_4(H) = 4\gamma(H)$, Vizing's conjecture $\gamma(G \square H) \ge \gamma(G)\gamma(H)$ holds with exact constant $1$ against every partner graph $G$.

Using this invariant, we give a single uniform, coordinate-free, machine-checked Lean 4 proof of Vizing's conjecture for all finite projective planes ($q \ge 3$), all finite affine planes ($q \ge 3$), and all Kneser graphs $KG(n,3)$ ($n \ge 7$) (some individual members, such as the affine plane of order $3$ and $KG(12,3)$, also admit Barcalkin–German spanning-subgraph partitions), and derive the one-factor packing bound $\gamma(G \square H) \ge (1 - \frac{11}{12}f)\gamma(G)\gamma(H)$ tending to $1$ as the capacity-60 packing ratio $f \to 0$.

## Headline Lean 4 Theorems

All declarations below compile under Lean `v4.37.0` with zero `sorry` and strictly `[propext, Classical.choice, Quot.sound]`:

| Result | Lean 4 Declaration | Module |
| :--- | :--- | :--- |
| $4\gamma(G \square H) \ge \gamma(G)\,b_4(H)$ | `Vizing.vizing_four_bound` | `lean/vizing/Vizing/Round11.lean` |
| $b_4(H) = 4\gamma(H) \implies \gamma(G \square H) \ge \gamma(G)\gamma(H)$ | `Vizing.vizing_four_exact` | `lean/vizing/Vizing/Round11.lean` |
| One-factor packing bound $(1 - \frac{11}{12}f)\gamma(G)\gamma(H)$ | `Vizing.vizing_cap60` | `lean/vizing/Vizing/Round11.lean` |
| All finite projective planes of order $q \ge 3$ ($\gamma = 2q$) | `Vizing.vizing_projectivePlane` | `lean/vizing/Vizing/NamedClasses.lean` |
| All finite affine planes of order $q \ge 3$ ($\gamma = 2q - 1$) | `Vizing.vizing_affinePlane` | `lean/vizing/Vizing/NamedClasses.lean` |
| All Kneser graphs $KG(n, 3)$ for $n \ge 7$ ($\gamma \in \{4,5,6,7\}$) | `Vizing.vizing_kneser3` | `lean/vizing/Vizing/CactusAndKneser3.lean` |

## Reproducing Locally

```sh
(cd ../../lean/vizing && lake build Vizing.Round11 Vizing.NamedClasses Vizing.CactusAndKneser3 && lake env lean Vizing.lean)
```
