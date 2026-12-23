# Integer Domination on Cartesian Products (Brešar–Henning–Klavžar)

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/integer-domination/) · [Exact verifiers](verify/)  
**Zenodo DOI (v2):** [`10.5281/zenodo.25581436`](https://doi.org/10.5281/zenodo.25581436) (Concept DOI: [`10.5281/zenodo.25571314`](https://doi.org/10.5281/zenodo.25571314)) · **Hexagon:** [`hexagon:2612.06760v1`](https://hexagonmath.org/abs/2612.06760v1)

## Plain-English Summary

Brešar, Henning, and Klavžar (2006) asked whether there is *any* integer demand $k \ge 2$ such that every pair of finite graphs $G, H$ satisfies $\gamma_{\{k\}}(G \square H) \ge \gamma(G)\gamma(H)$. Prior to this work, the question remained open even at $k = 1000$.

This paper settles the question for every **$k \ge 3$** (with sharp constant $1$) end to end in Lean 4 over Mathlib, establishes the sharp capacity-3 hypergraph inequality $7\tau \le 2(|E| + \nu_3)$, and maps the remaining $k = 2$ case with both Lean 4 theorems and written proofs backed by exact rational certificates.

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| $\gamma_{\{k\}}(G \square H) \ge \gamma(G)\gamma(H)$ for all $k \ge 3$ | All finite simple graphs $G, H$ | End-to-end Lean 4 (`Vizing.bhk_three`, `Vizing.bhk_k_ge_min`) |
| $7\tau \le 2(\lvert U\rvert + \nu_3)$ (sharp on $K_3$) | All finite block systems covering $U$ | End-to-end Lean 4 (`Vizing.Rung.seven_mul_tau_le`) |
| $\gamma_{\{2\}}(G \square H) \ge \frac{289}{384}\gamma(G)\gamma(H)$ ($\approx 0.7526$) | All finite simple graphs $G, H$ | End-to-end Lean 4 (`Vizing.two_universal`) |
| $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma(H)$ | Either factor has capacity-60 packing ratio $u \le \frac15$ | End-to-end Lean 4 (`Vizing.two_of_either_bound200`) |
| $\gamma_{\{2\}}(G \square H) \ge \frac{439}{500}\gamma(G)\gamma(H) = 0.878$ | All finite simple graphs $G, H$ | Written proof + exact rational certificates (`verify/verify_round10.py`, `verify/verify_round11_bhk2.py`, `verify/verify_round12_bhk2.py`) |

## Verbatim Lean 4 Signatures

All declarations below depend strictly on `[propext, Classical.choice, Quot.sound]`:

```lean
@Vizing.bhk_three : ∀ {V : Type u_1} {W : Type u_2} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
  [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj],
  Vizing.gamma G * Vizing.gamma H ≤ Vizing.gamma_k (G □ H) 3

@Vizing.two_universal : ∀ {V : Type u_1} {W : Type u_2} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
  [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj],
  289 * Vizing.gamma G * Vizing.gamma H ≤ 384 * Vizing.gamma_k (G □ H) 2

@Vizing.two_of_either_bound200 : ∀ {V : Type u_1} {W : Type u_2} [Fintype V]
  [DecidableEq V] [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
  [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj],
  Vizing.Bound G 200 ∨ Vizing.Bound H 200 →
    Vizing.gamma G * Vizing.gamma H ≤ Vizing.gamma_k (G □ H) 2
```

## Reproducing Locally

```sh
(cd ../../lean/integer-domination && lake build && lake env lean Audit.lean)
python3 verify/verify_round10.py
python3 verify/verify_round11_bhk2.py
python3 verify/verify_round12_bhk2.py
```
