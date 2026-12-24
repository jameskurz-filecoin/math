# Star-Swap Potentials, Roman Vizing at 1/2, and $O(1)$ / Exact-$1$ ($k \ge 4$) $k$-Rainbow Domination in Cartesian Products

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/integer-domination/) · [Exact verifiers](verify/)

## Plain-English Summary

When two graphs are combined into a Cartesian product $G \square H$, Vizing's conjecture asks whether the domination cost of the product is at least the product of the individual domination costs. The same question arises for richer guarding models: **Roman domination** (where stations carry 1 or 2 guards so an undefended site is adjacent to a 2-guard station) and **$k$-rainbow domination** (where sites carry subsets of $k$ guard types so every empty site sees all $k$ types next door).

Prior published bounds for $k$-rainbow domination on products lost a factor of $2k$ that grew without bound as $k$ increased, and the best Roman-to-Roman product bound stood at $\frac{1}{3}$ since 2013. This paper introduces the **Star-Swap Potential** method around a single functional $\tau_k(G)$ that interpolates between ordinary domination ($\tau_1 = \gamma$) and Roman domination ($\tau_2 = \gamma_R$). It replaces the $2k$ rainbow factor with an absolute constant independent of $k$, sharpens the Roman-to-Roman bound to $\frac{1}{2}$ (and the mixed Roman bound from $\frac{2}{3}$ to $\frac{5}{6}$), and proves the exact cross-product constant $1$ for all $k \ge 4$ on both undirected and directed graphs.

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| $\tau_k(G)\tau_k(H) \le (3k - 1)\lvert D\rvert + \lvert U\rvert$ (by-hand Star-Swap) | All finite simple graphs $G, H$ and integers $k \ge 1$ | End-to-end Lean 4 (`Vizing.tauK_star_swap_hand`) |
| $\gamma_R(G \square H) \ge \frac{2}{5}\gamma_R(G)\gamma_R(H)$ | All finite simple graphs $G, H$ | End-to-end Lean 4 (`Vizing.roman_vizing_two_fifths`) |
| $\gamma_{rk}(G)\gamma_{rk}(H) \le (4 - \frac{2}{k})\gamma_{rk}(G \square H)$ (first $O(1)$ bound, replacing $2k$) | All finite simple graphs $G, H$ and integers $k \ge 1$ | End-to-end Lean 4 (`Vizing.rainbow_vizing_four_minus_two_div_k`) |
| $\gamma_{rk}(G \square H) \ge \gamma(G)\gamma(H)$ for all $k \ge 4$, and 3-factor $\gamma((G \square H) \square K) \ge \gamma(G)\gamma(H)$ ($\lvert V(K)\rvert \ge 4$) | All finite simple graphs $G, H, K$ (digraph extension proved by hand) | End-to-end Lean 4 (`Vizing.rainbow_vizing_ge_one_of_four_le`, `Vizing.gamma_box_box_ge_of_four_le`) |
| $\tau_3(G)\tau_3(H) \le 8\,\gamma(G \square H)$ (exact Vizing when $\tau_3(G)\tau_3(H) \ge 8\gamma(G)\gamma(H)$) | All finite simple graphs $G, H$ | End-to-end Lean 4 (`Vizing.tau3_mul_le_eight_gamma_box`, `Vizing.vizing_of_tau3_robust`) |
| Uniform real-$k$ constant $\frac{51}{20}$ ($\gamma_{rk}\gamma_{rk} \le (\frac{71}{20} - \frac{1}{k})\gamma_{rk}$) and total rainbow $\frac{91}{10} - \frac{4}{k}$ | All finite graphs and digraphs | Written proof + exact integer verifiers (`verify/bhk_w23b_opus_star_cert.py`, `verify/bhk_w23b_opus_unif_cert.py`) |
| $\gamma_R(G \square H) \ge \frac{1}{2}\gamma_R(G)\gamma_R(H)$ and mixed Roman $\gamma_R(G \square H) \ge \frac{5}{6}\gamma_R(G)\gamma(H)$ | All finite simple graphs $G, H$ | Written proof + exact integer verifier (`verify/bhk_w29b_opus_cert.py`, 31 segments, 114.3M cell checks) |
| Two-sided Star-Swap: $\gamma_{r2}(G)\gamma_{r2}(H) \le \frac{5323}{2000}\gamma_{r2}(G \square H)$ and $\tau_3(G)\tau_3(H) \le \frac{168}{25}\gamma(G \square H)$ | All finite simple graphs $G, H$ | Written proof + exact rational/integer verifier (`verify/bhk_w27d_opus_cert.py`) |

## Scope Boundaries

- The integer-$k$ by-hand Star-Swap theorem, Roman $\frac{2}{5}$, $O(1)$ rainbow $4 - \frac{2}{k}$, $\tau_3$-robust Vizing, and undirected $k \ge 4$ rainbow and 3-factor bounds are kernel-checked end to end in Lean 4.37 over Mathlib with strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
- Real-$k$ extensions, directed-graph extensions, total-rainbow corollaries, the single-draw $\frac{33}{16}$ ceiling, and the two-draw / two-sided general inequalities are proved analytically in the paper; all certified numerical constants outside Lean are checked in exact rational or conservatively rounded $2^{36}$-scaled integer arithmetic with zero floating-point trust.

## Reproducing Locally

```sh
# 1. Lean 4.37 build & standard-axiom audit
(cd ../../lean/integer-domination && lake build && lake env lean Audit.lean)

# 2. All exact Python integer/rational certificates (takes ~15-30 seconds)
(cd verify && ./verify_all.sh)
```
