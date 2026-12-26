module

public import DKPAbsorberBarrier.UpperBoundAllQ
public import DKPAbsorberBarrier.ResidualDischargingQGe7
public import DKPAbsorberBarrier.BlockCutsQ6

/-!
# Complete End-to-End Resolution of Delcourt–Kelly–Postle Conjecture 11.3 (`∀ q ≥ 3, dAbs q = q`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Unconditionally resolves Delcourt–Kelly–Postle (`arXiv:2402.17857`) Conjecture 11.3 for ALL
clique sizes `q ≥ 3`:
- **All-`q` Upper Bound (`dAbs q ≤ q`):** proved in `DKPAbsorberBarrier.UpperBoundAllQ` via the
  complete Wilson / Graver–Jurkat integral `K_q`-decomposition theorem, initial `K_q`-absorbers
  (DKP `arXiv:2412.09710`, Theorem 1.2 for graphs), triangular-cylinder (`q = 3`) and depth-`ℓ`
  bipartite-line-graph star-transformer (`q ≥ 4`) anti-clique absorbers, and rooted `2`-density
  concatenation (DKP `arXiv:2402.17857`, Lemmas 5.1 and 10.5).
- **All-`q` Strict Non-Attainment & Lower Bound (`Admissible q r → q < r` and `q ≤ dAbs q`):**
  combines `q = 3` (`TriangleBarrier`), `q = 4` (`MultisetTradeQ4`), `q = 5` (`MultisetTradeQ5Close`),
  `q = 6` (`BlockCutsQ6`), and `q ≥ 7` (`ResidualDischargingQGe7`) through the Doubling Reduction
  (`Basic.doubling_reduction`) applied to the explicit connected `(q - 1)`-regular bipartite
  circulant leave `L(q, 1)` (`bipCircLeaveNat_exists`).
- **Complete Equality (`dAbs_eq_all_q`):** `∀ q ≥ 3, dAbs q = (q : ℝ)`.
- **Sharp Extremal Stability Gap (`q ≥ 6`):** Every simple edge-connected closed `K_q`-trade
  satisfies `q * v ≤ e + 2 * q`, and any non-pure-twin-paired trade (`b > 0`) satisfies the
  strictly stronger bound `q * v ≤ e` (`q ≥ 7`, gap `+2q`) or `6 * v ≤ e + 3` (`q = 6`, gap `+9`).
-/

@[expose] public section

namespace DKPAbsorberBarrier.DAbsAllQ

open Finset

/-- **Sharp Closed-Trade Lower Bound for ALL `q ≥ 6`:**
Every simple edge-connected closed `K_q`-trade satisfies `q * |V(E)| ≤ |E| + 2 * q`. -/
theorem closed_kq_trade_sharp_bound_ge_six {V : Type*} [DecidableEq V] {q : ℕ} (hq6 : 6 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hTrade : IsClosedKqTrade q T₁ T₂) (hT₁ : IsKqDecomp q E T₁)
    (hconn : IsEdgeConnected T₁ T₂) :
    q * (vertsOf E).card ≤ E.card + 2 * q := by
  by_cases h6 : q = 6
  · subst h6
    exact BlockCutsQ6.closed_kq_trade_sharp_bound_six hTrade hT₁ hconn
  · exact ResidualDischargingQGe7.closed_kq_trade_sharp_bound_ge_seven (by omega) hTrade hT₁ hconn

/-- **Sharp Absorber Density Barrier for ALL `q ≥ 6`:**
Every `K_q`-absorber `(E_A, B₁, B₂)` of a connected `(q - 1)`-regular `K_q`-free leave `E_L`
on `V_L` (`E_L.Nonempty`) contains an active subgraph `E_H ⊆ E_A` with nonempty
`U = vertsOf E_H \ V_L` satisfying `4 * q * |U| + (q + 1) * |V_L| ≤ 4 * |E_H| + 4 * q`. -/
theorem kq_absorber_barrier_ge_six {V : Type*} [DecidableEq V] {q : ℕ} (hq6 : 6 ≤ q)
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber q E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree q E_L)
    (hLreg : ∀ v ∈ V_L, degOf E_L v = q - 1)
    (hLconn : IsGraphConnectedOn E_L V_L) :
    ∃ E_H : Finset (Finset V),
      E_H ⊆ E_A ∧
      (vertsOf E_H \ V_L).Nonempty ∧
      4 * q * (vertsOf E_H \ V_L).card + (q + 1) * V_L.card ≤ 4 * E_H.card + 4 * q := by
  have hred := doubling_reduction (C_q := 2 * q) (by omega)
    (fun D₁ D₂ E_G hTrade hD₁ hconn => closed_kq_trade_sharp_bound_ge_six hq6 hTrade hD₁ hconn)
    hAbs hLne hLfree hLreg hLconn
  rcases hred with ⟨E_H, hsub, hUne, hineq⟩
  exact ⟨E_H, hsub, hUne, by omega⟩

/-- **Strict Non-Attainment for ALL `q ≥ 6`:** Every admissible `K_q`-absorber density satisfies `q < r`. -/
theorem admissible_gt_ge_six {q : ℕ} {r : ℝ} (hq6 : 6 ≤ q) (h : Admissible q r) : (q : ℝ) < r := by
  obtain ⟨E, V_L, hc, hs, hv, hd, hdeg, hfree, hconn, hne⟩ := bipCircLeaveNat_exists q (by omega)
  obtain ⟨_, hAdm⟩ := h
  obtain ⟨C₂, hC₂⟩ := hAdm (2 * q)
  obtain ⟨E_A, V_A, B₁, B₂, _, _, _, hAbs, hDens, _⟩ :=
    hC₂ E V_L hc.le hs hv hd (fun v hvv => by rw [hdeg v hvv])
  obtain ⟨H, hH, hU, hb⟩ := kq_absorber_barrier_ge_six hq6 hAbs hne hfree hdeg hconn
  rw [hc] at hb
  have hsurplus : 4 * q * (vertsOf H \ V_L).card + 1 ≤ 4 * H.card := by
    have hq2 : 4 * q + 1 ≤ (q + 1) * (2 * q) := by nlinarith
    omega
  have hsurplusR : (4 : ℝ) * (q : ℝ) * ((vertsOf H \ V_L).card : ℝ) + 1 ≤ 4 * (H.card : ℝ) := by
    exact_mod_cast hsurplus
  have hp : (0 : ℝ) < ((vertsOf H \ V_L).card : ℝ) := by exact_mod_cast hU.card_pos
  have hle := hDens H hH hU
  have hmul : (H.card : ℝ) ≤ r * ((vertsOf H \ V_L).card : ℝ) := (div_le_iff₀ hp).mp hle
  nlinarith

/-- **Strict Non-Attainment for ALL `q ≥ 3`:** Every admissible `K_q`-absorber density satisfies `q < r`. -/
theorem admissible_gt_all_q {q : ℕ} {r : ℝ} (hq : 3 ≤ q) (h : Admissible q r) : (q : ℝ) < r := by
  by_cases h3 : q = 3
  · subst h3; simpa using admissible_gt_three h
  · by_cases h4 : q = 4
    · subst h4; simpa using admissible_gt_four h
    · by_cases h5 : q = 5
      · subst h5; simpa using admissible_gt_five h
      · exact admissible_gt_ge_six (by omega) h

/-- **Complete End-to-End Lower Bound for ALL `q ≥ 3`:** `q ≤ d_abs(K_q)`. -/
theorem dAbs_ge_all_q {q : ℕ} (hq : 3 ≤ q) : (q : ℝ) ≤ dAbs q :=
  le_csInf (UpperBoundAllQ.exists_admissible_all_q hq) fun _ hr => (admissible_gt_all_q hq hr).le

/-- **MAIN THEOREM (Complete Resolution of Delcourt–Kelly–Postle Conjecture 11.3):**
For EVERY integer `q ≥ 3`, the exact `K_q`-absorber rooted `2`-density threshold is
`d_abs(K_q) = q` (and by `admissible_gt_all_q`, this infimum is strictly unattained). -/
theorem dAbs_eq_all_q (q : ℕ) (hq : 3 ≤ q) : dAbs q = (q : ℝ) :=
  le_antisymm (UpperBoundAllQ.dAbs_le_all_q hq) (dAbs_ge_all_q hq)

/-- **Unified Sharp Closed-Trade Lower Bound for ALL `q ≥ 3`:**
Every simple edge-connected closed `K_q`-trade satisfies `q * |V(E)| ≤ |E| + 2 * q`. -/
theorem closed_kq_trade_sharp_bound_all_q {V : Type*} [DecidableEq V] {q : ℕ} (hq : 3 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    q * (vertsOf E).card ≤ E.card + 2 * q := by
  by_cases h3 : q = 3
  · subst h3; exact closed_k3_trade_euler_bound hT₁ hT₂ hdisj hne hconn
  · by_cases h4 : q = 4
    · subst h4; exact MultisetTrade.closed_k4_trade_sharp_bound hT₁ hT₂ hdisj hne hconn
    · by_cases h5 : q = 5
      · subst h5; exact MultisetTrade.closed_k5_trade_sharp_bound hT₁ hT₂ hdisj hne hconn
      · exact closed_kq_trade_sharp_bound_ge_six (by omega) ⟨hne, hdisj, E, hT₁, hT₂⟩ hT₁ hconn

/-- **Purity Corollary at `q = 6`:** Any simple edge-connected closed `K_6`-trade with
`|E| < 6 * |V(E)| - 3` has zero residual blocks (every block belongs to a `5`-overlap twin pair). -/
theorem closed_kq_trade_pure_of_lt_six {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 6 E T₁) (hT₂ : IsKqDecomp 6 E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hlt : E.card + 3 < 6 * (vertsOf E).card) :
    (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = 6 - 1)).image Prod.fst).card = 0 := by
  by_contra hne0
  let td : TradeTrailsAndRank.TradeData 6 E T₁ T₂ := ⟨by omega, hT₁, hT₂, hdisj, hconn, hne⟩
  have hb : 0 < td.b := Nat.pos_of_ne_zero hne0
  have hle := td.closed_kq_trade_mixed_six rfl hb
  omega

/-- **Purity Corollary for ALL `q ≥ 7`:** Any simple edge-connected closed `K_q`-trade with
`|E| < q * |V(E)|` has zero residual blocks (every block belongs to a `(q - 1)`-overlap twin pair). -/
theorem closed_kq_trade_pure_of_lt_ge_seven {V : Type*} [DecidableEq V] {q : ℕ} (hq7 : 7 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hlt : E.card < q * (vertsOf E).card) :
    (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).card = 0 := by
  by_contra hne0
  let td : TradeTrailsAndRank.TradeData q E T₁ T₂ := ⟨by omega, hT₁, hT₂, hdisj, hconn, hne⟩
  have hb : 0 < td.b := Nat.pos_of_ne_zero hne0
  have hle := td.closed_kq_trade_mixed_ge_seven hq7 hb
  omega

/-- **Strict Mixed-Trade Density Gap for ALL `q ≥ 8`:** Any simple edge-connected closed `K_q`-trade
with residual blocks (`b > 0`) satisfies `2 * q * |V(E)| + q ≤ 2 * |E|` (hence strictly `q * |V(E)| < |E|`,
and `|E| ≥ q * |V(E)| + q / 2` for even `q ≥ 8`). -/
theorem closed_kq_trade_mixed_strict_ge_eight {V : Type*} [DecidableEq V] {q : ℕ} (hq8 : 8 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).card) :
    2 * q * (vertsOf E).card + q ≤ 2 * E.card := by
  let td : TradeTrailsAndRank.TradeData q E T₁ T₂ := ⟨by omega, hT₁, hT₂, hdisj, hconn, hne⟩
  exact td.closed_kq_trade_mixed_strict_ge_eight hq8 hb

/-- **Sharp Odd-`q` Mixed-Trade Density Gap for ALL Odd `q ≥ 9`:** Any simple edge-connected closed
`K_q`-trade with residual blocks (`b > 0`) satisfies `q * |V(E)| + q ≤ |E|`. -/
theorem closed_kq_trade_mixed_odd_ge_nine {V : Type*} [DecidableEq V] {q : ℕ} (hq9 : 9 ≤ q)
    (hodd : q % 2 = 1)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).card) :
    q * (vertsOf E).card + q ≤ E.card := by
  let td : TradeTrailsAndRank.TradeData q E T₁ T₂ := ⟨by omega, hT₁, hT₂, hdisj, hconn, hne⟩
  exact td.closed_kq_trade_mixed_odd_ge_nine hq9 hodd hb

/-- **Strict Purity Corollary for ALL `q ≥ 8`:** Any simple edge-connected closed `K_q`-trade with
`2 * |E| < 2 * q * |V(E)| + q` (in particular, whenever `|E| ≤ q * |V(E)|`) is purely twin-paired (`b = 0`). -/
theorem closed_kq_trade_pure_of_lt_ge_eight {V : Type*} [DecidableEq V] {q : ℕ} (hq8 : 8 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hlt : 2 * E.card < 2 * q * (vertsOf E).card + q) :
    (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).card = 0 := by
  by_contra hne0
  have hle := closed_kq_trade_mixed_strict_ge_eight hq8 hT₁ hT₂ hdisj hne hconn (Nat.pos_of_ne_zero hne0)
  omega

end DKPAbsorberBarrier.DAbsAllQ

end
