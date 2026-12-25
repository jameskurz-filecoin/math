# Target-Set Discharging and Capped Packing for $\{2\}$-Domination in Planar and Degenerate Graph Products

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/bhk2/) · [Exact rational verifiers](verify/)

## Plain-English Summary

Brešar, Henning, and Klavžar (2006) asked whether $\{2\}$-domination on every Cartesian product satisfies $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma(H)$. While the companion paper ([Paper 08A](../08a-bhk2-regular-and-sfr2/)) settles all regular, bounded-degree ($\Delta \le 4$), and nearly regular large-degree graphs, sparse topological families such as planar graphs can have arbitrarily high vertex degrees, so degree-regularity techniques do not apply.

This paper develops **target-set discharging**, **LP-duality adaptive reductions**, **$d$-degenerate capped packing**, and **Universal Max-Domination Rounding** for graphs of unbounded maximum degree. Using the column server potential $\theta_T(H)$, it proves $\theta_T(H) \ge \gamma_H(T)$ for every planar or projective-planar graph $H$ of girth at least $6$ and every target subset $T \subseteq V(H)$, settling $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma(H)$ against every finite graph $G$ with no maximum-degree restriction. At girth $5$, where full discharging remains open, an Adaptive Reduction Lemma certifies exact-rational reducibility of key $5$-cycle configurations. For general $d$-degenerate graphs, the paper proves the sharp capped-packing inequality $\gamma_H(T) \le \Phi_d(H; T) \le d\gamma_f(H; T)$ (strictly improving the $\alpha + 1$ arboricity bound to $d$ whenever $d = \alpha$ and giving $\gamma_{R,f}(H) \ge \gamma(H)$ for all $2$-degenerate graphs), proves Universal Max-Domination Rounding (settling all $1$-subdivisions), and pins down exact structural barriers separating $\mathrm{SFR}_2(H)$ from fractional Roman domination $\gamma_{R,f}(H)$.

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| Self-contained $\gamma_{\{2\}}(G \square H) \ge \mathrm{SFR}_2(H)\gamma(G) \ge \theta(H)\gamma(G)$ | All finite simple graphs $G, H$ | End-to-end Lean 4 (`BHK2.twoDom_boxProd_ge_sfr2`, `BHK2.twoDom_boxProd_ge_theta`) |
| Target-Set Reduction Lemma & girth-$\ge 5$ no-two-degree-2-neighbors theorem | All finite simple graphs / girth $\ge 5$ | End-to-end Lean 4 (`BHK2.theta_reduction_lemma`, `BHK2.no_two_deg2_neighbors_of_no_short_cycles`) |
| $\theta_T(H) \ge \gamma_H(T)$ and exact BHK $k = 2$ for planar and projective-planar graphs of girth $\ge 6$ | Unbounded maximum degree, all targets $T$, against every finite $G$ | Euler discharging + exact `Fraction` check of $149$ configurations ($20{,}781$ patterns, $55{,}163$ leaves, $1{,}000/1{,}000$ corruption rejections: `verify/verify_planar_g6.py`, `verify/ctrl6.py`) |
| LP-duality Adaptive Reduction Lemma & girth-$5$ $5$-cycle reducibility | Degree types $(3^5)$, $(2,3^4)$, $(2,4,3^3)$ (full girth-$5$ discharging remains open) | End-to-end Lean 4 (`BHK2.extreme_point_bound`, `BHK2.adaptive_theta_reduction_lemma`) + exact `Fraction` verifier (`verify/verify_girth5_5cycles.py`) |
| Sharp $d$-degenerate capped-packing bound $\gamma_H(T) \le \Phi_d(H; T) \le d\gamma_f(H; T)$ | All $d$-degenerate graphs $H$ and targets $T$; sharp on bipartite $d$-degenerate graphs | Analytic proof + sharpness verification (`verify/verify_theorems.py`) |
| Universal Max-Domination Rounding & exact BHK $k = 2$ for all $1$-subdivisions $S(G_0)$ | All finite simple graphs $H$, targets $T$, nonnegative costs $c$; all $1$-subdivisions | End-to-end Lean 4 (`BHK2.universal_maxDom_rounding`, `BHK2.bhk2_of_subdivision`) |
| Refutation of $\mathrm{SFR}_2(H) \ge \gamma_{R,f}(H)$ and matching self-paired row barrier | Outerplanar $G_{338}$, $H_8$, and $\mathrm{Tree}_8$; all self-paired distributions | Exact `Fraction` full $2^n - 1$ set-level weak duality (`verify/verify_b1_refutation.py`) + analytic proof |

## Scope Boundaries

- The server potential bounds, Target-Set Reduction Lemma, girth-$\ge 5$ two-degree-2-neighbors reduction, extreme-point inequality, LP-duality Adaptive Reduction Lemma, Universal Max-Domination Rounding, and exact $1$-subdivision theorem are kernel-checked in Lean 4.37.0 over Mathlib with strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
- The $149$-configuration planar/projective-planar girth-$\ge 6$ discharging certificates, girth-$5$ $5$-cycle certificates, and set-level dual refutations of $\mathrm{SFR}_2 \ge \gamma_{R,f}$ are checked outside Lean in exact arbitrary-precision Python `fractions.Fraction` arithmetic (zero floating-point trust) paired with explicit negative and corruption controls.
- Full girth-$5$ planar discharging remains an open problem, clearly documented in the paper.

## Reproducing Locally

```sh
# 1. Lean 4.37 build & standard-axiom audit
(cd ../../lean/bhk2 && lake build && lake env lean Audit.lean)

# 2. All exact-rational Python verifiers & negative controls
(cd verify && pip install -r requirements.txt && ./verify_all.sh)
```
