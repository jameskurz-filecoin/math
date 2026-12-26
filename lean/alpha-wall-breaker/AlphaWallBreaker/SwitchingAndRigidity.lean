module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Pillar 4: Finite Switching Double-Counting, Deterministic Rigidity, `81/4` Witness Bounds & Cauchy–Schwarz Matching Reduction

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of Lemma 2.2(1), Lemma 3.2(2), Section 4.1
(Lemma 4.1 & Proposition 4.2), Section 4.2, and Section 4.4 (Lemma 4.7(2)):
1. **Finite-Set Switching & Overlap Double-Counting (Lemma 3.2(2), Lemma 2.2(1), Section 4.2):**
   - Exact bipartite `Finset` double-counting identity and switching ratio inequality
     `|A| / |B| ≤ r_max / f_min`;
   - Exact symmetric-graph bipartite degree double-counting and half-edge stratum conservation.
2. **Deterministic Rigidity & `u = 1` Impossibility (Lemma 4.1 & Proposition 4.2):**
   - Complete finite-graph formalization of extended independent set configurations `(T, P, m)`
     and forced sets `D(A) = {w ∈ U₁ : N(w) ∩ T₁ ⊆ A}`;
   - Deterministic proofs of **(R1)**, **(R2)**, **(R3)**, and **`u = |T₁ \ T₂| = 1` impossible**;
   - Exact Range D five-type matching conservation identities.
3. **Range D Analytic & Witness Bounds (Proposition 4.2):**
   - Exact inequality `(u / a)^a ≤ exp(u / e)` for all `a > 0, u > 0` (both `rpow` and `Nat`
     power versions);
   - Exact Type (V) witness constant `81/4` and its binomial exponential upper bound
     `∑_{q₂=0}^{r₁} C(r₁, q₂) ((81/4) x)^{q₂} ≤ exp((81/4) r₁ x)`.
4. **Cauchy–Schwarz Matching-Sum Reduction (Lemma 4.7(2), deleting matching sum from `(gD)`):**
   - Exact finite-matching inequality `∑_{e ∈ M₁} |δ(u_e) δ(v_e)| ≤ (1/2) ∑_{v ∈ P₁} δ(v)^2`,
     yielding `≤ 35 r₁ d̄` whenever `∑_{v ∈ P₁} δ(v)^2 ≤ 70 r₁ d̄`.
-/

@[expose] public section

namespace AlphaWallBreaker

open Finset

/-! ### Part A: Finite-Set Switching & Overlap Double-Counting -/

/-- Exact bipartite double-counting identity over `Finset`:
`∑ a ∈ A, |{b ∈ B : R a b}| = ∑ b ∈ B, |{a ∈ A : R a b}|`. -/
theorem finset_bipartite_double_counting {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    ∑ a ∈ A, (B.filter (R a)).card = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  have hL : ∀ a ∈ A, (B.filter (R a)).card = ∑ b ∈ B, if R a b then 1 else 0 := by
    intro a _
    rw [Finset.card_filter]
  have hR : ∀ b ∈ B, (A.filter (fun a => R a b)).card = ∑ a ∈ A, if R a b then 1 else 0 := by
    intro b _
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]

/-- Exact finite-set switching inequality (combinatorial engine of Lemma 3.2(2) and Lemma 2.2(1)):
if every `a ∈ A` has at least `fMin` forward switches in `B` and every `b ∈ B` has at most `rMax`
reverse switches from `A`, then `fMin * |A| ≤ rMax * |B|` and `|A| / |B| ≤ rMax / fMin`. -/
theorem finset_switching_double_counting {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    {fMin rMax : ℕ}
    (hfwd : ∀ a ∈ A, fMin ≤ (B.filter (R a)).card)
    (hrev : ∀ b ∈ B, (A.filter (fun a => R a b)).card ≤ rMax) :
    fMin * A.card ≤ rMax * B.card ∧
    (0 < fMin → 0 < B.card → (A.card : ℝ) / (B.card : ℝ) ≤ (rMax : ℝ) / (fMin : ℝ)) := by
  have hnat : fMin * A.card ≤ rMax * B.card := by
    calc
      fMin * A.card = ∑ _a ∈ A, fMin := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ A, (B.filter (R a)).card := Finset.sum_le_sum hfwd
      _ = ∑ b ∈ B, (A.filter (fun a => R a b)).card := finset_bipartite_double_counting A B R
      _ ≤ ∑ _b ∈ B, rMax := Finset.sum_le_sum hrev
      _ = rMax * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨hnat, ?_⟩
  intro hf hB
  have hfR : (0 : ℝ) < (fMin : ℝ) := Nat.cast_pos.mpr hf
  have hBR : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB
  rw [div_le_div_iff₀ hBR hfR]
  have hcast : ((fMin * A.card : ℕ) : ℝ) ≤ ((rMax * B.card : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hcast
  linarith

/-- Symmetric-graph bipartite degree double-counting identity:
`∑ v ∈ A, |N(v) ∩ B| = ∑ w ∈ B, |N(w) ∩ A|`. -/
theorem graph_bipartite_degree_double_counting {α : Type*} [DecidableEq α]
    (A B : Finset α) (adj : α → α → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) :
    ∑ v ∈ A, (B.filter (adj v)).card = ∑ w ∈ B, (A.filter (adj w)).card := by
  rw [finset_bipartite_double_counting A B adj]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  ext v
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hv, h⟩ => ⟨hv, hsym v w h⟩, fun ⟨hv, h⟩ => ⟨hv, hsym w v h⟩⟩

/-- Exact Section 4.2 half-edge stratum conservation identity:
given strata sizes `u₂ = m₁ - x₂ - y₂`, `u₃ = m₁ - x₃ - y₃`, `u₄ = m₄ - x₄ - y₄` with
`x₄ = DT₂ - x₂ - x₃`, `y₄ = DP₂ - y₂ - y₃`, and `2 m₁ + m₄ = 2 m`, we have
`u₂ + u₃ + u₄ = 2 m - DT₂ - DP₂`. -/
theorem halfEdge_stratum_conservation (m m1 m4 DT2 DP2 x2 y2 x3 y3 : ℝ)
    (hm : 2 * m1 + m4 = 2 * m) :
    let u2 := m1 - x2 - y2
    let u3 := m1 - x3 - y3
    let x4 := DT2 - x2 - x3
    let y4 := DP2 - y2 - y3
    let u4 := m4 - x4 - y4
    u2 + u3 + u4 = 2 * m - DT2 - DP2 := by
  dsimp only
  linarith

/-! ### Part B: Deterministic Rigidity & `u = 1` Impossibility (Lemma 4.1) -/

/-- Extended independent set configuration `(T, P, m)` on a finite graph `(V, adj)`
(Bohman–Hofstad Definition 3 / Section 1.1 of the companion manuscript):
- `T, P ⊆ V` disjoint;
- `T` is independent and has no edges to `P`;
- `m` is a fixed-point-free involution on `P` encoding the perfect matching `M ⊆ E(G[P])`;
- Every outside vertex `w ∈ U = V \ (T ∪ P)` has at least `2` neighbours in `T`. -/
def IsExtIndepConfig {α : Type*} [DecidableEq α]
    (V : Finset α) (adj : α → α → Prop) [DecidableRel adj]
    (T P : Finset α) (m : α → α) : Prop :=
  T ⊆ V ∧ P ⊆ V ∧ Disjoint T P ∧
  (∀ u ∈ T, ∀ v ∈ T, ¬ adj u v) ∧
  (∀ u ∈ T, ∀ v ∈ P, ¬ adj u v) ∧
  (∀ v ∈ P, m v ∈ P ∧ m v ≠ v ∧ m (m v) = v ∧ adj v (m v)) ∧
  (∀ w ∈ V \ (T ∪ P), 2 ≤ (T.filter (adj w)).card)

/-- Forced vertex set `D(A) = {w ∈ U₁ : N(w) ∩ T₁ ⊆ A}` where `A = T₁ \ T₂` (Lemma 4.1). -/
def forcedSet {α : Type*} [DecidableEq α]
    (V : Finset α) (adj : α → α → Prop) [DecidableRel adj]
    (T1 P1 T2 : Finset α) : Finset α :=
  (V \ (T1 ∪ P1)).filter (fun w => ∀ v ∈ T1, adj w v → v ∈ T1 \ T2)

/-- Lemma 4.1 **(R1)**: every vertex `w ∈ (T₂ ∪ P₂) \ (T₁ ∪ P₁)` lies in the forced set
`D(A) = {w ∈ U₁ : N(w) ∩ T₁ ⊆ T₁ \ T₂}`. -/
theorem rigidity_R1 {α : Type*} [DecidableEq α]
    {V T1 P1 T2 P2 : Finset α} {adj : α → α → Prop} [DecidableRel adj]
    {m1 m2 : α → α}
    (hsym : ∀ u v, adj u v → adj v u)
    (_h1 : IsExtIndepConfig V adj T1 P1 m1)
    (h2 : IsExtIndepConfig V adj T2 P2 m2) :
    (T2 ∪ P2) \ (T1 ∪ P1) ⊆ forcedSet V adj T1 P1 T2 := by
  intro w hw
  rw [Finset.mem_sdiff, Finset.mem_union] at hw
  rcases hw with ⟨hw2, hwn1⟩
  unfold forcedSet
  rw [Finset.mem_filter, Finset.mem_sdiff]
  refine ⟨⟨?_, hwn1⟩, ?_⟩
  · rcases hw2 with hwT2 | hwP2
    · exact h2.1 hwT2
    · exact h2.2.1 hwP2
  · intro v hvT1 hadj
    rw [Finset.mem_sdiff]
    refine ⟨hvT1, ?_⟩
    intro hvT2
    rcases hw2 with hwT2 | hwP2
    · exact h2.2.2.2.1 w hwT2 v hvT2 hadj
    · exact h2.2.2.2.2.1 v hvT2 w hwP2 (hsym w v hadj)

/-- Lemma 4.1 **(R2)**: every `w ∈ (T₂ \ T₁) ∩ P₁` has its `M₁`-partner `m₁ w ∈ U₂` and at least
`2` neighbours of `m₁ w` lie in `B = T₂ \ T₁` (hence `∃ w' ∈ B \ {w}` adjacent to `m₁ w`). -/
theorem rigidity_R2 {α : Type*} [DecidableEq α]
    {V T1 P1 T2 P2 : Finset α} {adj : α → α → Prop} [DecidableRel adj]
    {m1 m2 : α → α}
    (hsym : ∀ u v, adj u v → adj v u)
    (h1 : IsExtIndepConfig V adj T1 P1 m1)
    (h2 : IsExtIndepConfig V adj T2 P2 m2)
    {w : α} (hw : w ∈ (T2 \ T1) ∩ P1) :
    m1 w ∈ V \ (T2 ∪ P2) ∧
      2 ≤ ((T2 \ T1).filter (adj (m1 w))).card ∧
      ∃ w' ∈ T2 \ T1, w' ≠ w ∧ adj (m1 w) w' := by
  rw [Finset.mem_inter, Finset.mem_sdiff] at hw
  rcases hw with ⟨⟨hwT2, _hwNotT1⟩, hwP1⟩
  have hm1 := h1.2.2.2.2.2.1 w hwP1
  have hyP1 : m1 w ∈ P1 := hm1.1
  have hyV : m1 w ∈ V := h1.2.1 hyP1
  have hadj_wy : adj w (m1 w) := hm1.2.2.2
  have hadj_yw : adj (m1 w) w := hsym w (m1 w) hadj_wy
  have hyU2 : m1 w ∈ V \ (T2 ∪ P2) := by
    rw [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨hyV, ?_⟩
    rintro (hyT2 | hyP2)
    · exact h2.2.2.2.1 w hwT2 (m1 w) hyT2 hadj_wy
    · exact h2.2.2.2.2.1 w hwT2 (m1 w) hyP2 hadj_wy
  have hcov : 2 ≤ (T2.filter (adj (m1 w))).card := h2.2.2.2.2.2.2 (m1 w) hyU2
  have hsub : T2.filter (adj (m1 w)) ⊆ (T2 \ T1).filter (adj (m1 w)) := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_sdiff.mpr ⟨hu.1, ?_⟩, hu.2⟩
    intro huT1
    exact h1.2.2.2.2.1 u huT1 (m1 w) hyP1 (hsym (m1 w) u hu.2)
  have hcard : 2 ≤ ((T2 \ T1).filter (adj (m1 w))).card :=
    le_trans hcov (Finset.card_le_card hsub)
  have hex : ∃ w' ∈ T2 \ T1, w' ≠ w ∧ adj (m1 w) w' := by
    have hgt : 1 < ((T2 \ T1).filter (adj (m1 w))).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_filter] at ha hb
    by_cases haw : a = w
    · exact ⟨b, hb.1, fun hbw => hab (by rw [haw, hbw]), hb.2⟩
    · exact ⟨a, ha.1, haw, ha.2⟩
  exact ⟨hyU2, hcard, hex⟩

/-- Lemma 4.1 **(R3)**: writing `A = T₁ \ T₂`, `B = T₂ \ T₁`, `D = D(A)`:
- every `v ∈ A ∩ P₂` has `m₂ v ∈ D \ T₂`;
- every `v ∈ A ∩ U₂` has at least `2` neighbours in `D ∩ B`. -/
theorem rigidity_R3 {α : Type*} [DecidableEq α]
    {V T1 P1 T2 P2 : Finset α} {adj : α → α → Prop} [DecidableRel adj]
    {m1 m2 : α → α}
    (hsym : ∀ u v, adj u v → adj v u)
    (h1 : IsExtIndepConfig V adj T1 P1 m1)
    (h2 : IsExtIndepConfig V adj T2 P2 m2) :
    (∀ v ∈ (T1 \ T2) ∩ P2, m2 v ∈ forcedSet V adj T1 P1 T2 \ T2) ∧
    (∀ v ∈ (T1 \ T2) ∩ (V \ (T2 ∪ P2)),
      2 ≤ ((forcedSet V adj T1 P1 T2 ∩ (T2 \ T1)).filter (adj v)).card) := by
  constructor
  · intro v hv
    rw [Finset.mem_inter, Finset.mem_sdiff] at hv
    rcases hv with ⟨⟨hvT1, _⟩, hvP2⟩
    have hm2 := h2.2.2.2.2.2.1 v hvP2
    have hmvP2 : m2 v ∈ P2 := hm2.1
    have hadj : adj v (m2 v) := hm2.2.2.2
    have hmvNotT2 : m2 v ∉ T2 := Finset.disjoint_right.mp h2.2.2.1 hmvP2
    have hmvNotK1 : m2 v ∉ T1 ∪ P1 := by
      rw [Finset.mem_union]
      rintro (hT1 | hP1)
      · exact h1.2.2.2.1 v hvT1 (m2 v) hT1 hadj
      · exact h1.2.2.2.2.1 v hvT1 (m2 v) hP1 hadj
    have hmvD : m2 v ∈ forcedSet V adj T1 P1 T2 := by
      apply rigidity_R1 hsym h1 h2
      rw [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨Or.inr hmvP2, hmvNotK1⟩
    exact Finset.mem_sdiff.mpr ⟨hmvD, hmvNotT2⟩
  · intro v hv
    rw [Finset.mem_inter, Finset.mem_sdiff] at hv
    rcases hv with ⟨⟨hvT1, _⟩, hvU2⟩
    have hcov : 2 ≤ (T2.filter (adj v)).card := h2.2.2.2.2.2.2 v hvU2
    have hsub : T2.filter (adj v) ⊆ (forcedSet V adj T1 P1 T2 ∩ (T2 \ T1)).filter (adj v) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      rcases hw with ⟨hwT2, hadj⟩
      have hwNotT1 : w ∉ T1 := fun hwT1 => h1.2.2.2.1 v hvT1 w hwT1 hadj
      have hwNotP1 : w ∉ P1 := fun hwP1 => h1.2.2.2.2.1 v hvT1 w hwP1 hadj
      have hwD : w ∈ forcedSet V adj T1 P1 T2 := by
        apply rigidity_R1 hsym h1 h2
        rw [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨Or.inl hwT2, by rw [Finset.mem_union]; rintro (h | h) <;> contradiction⟩
      exact ⟨Finset.mem_inter.mpr ⟨hwD, Finset.mem_sdiff.mpr ⟨hwT2, hwNotT1⟩⟩, hadj⟩
    exact le_trans hcov (Finset.card_le_card hsub)

/-- Lemma 4.1 deterministic rigidity exclusion: for ANY two extended independent set
configurations `(T₁, P₁, m₁)` and `(T₂, P₂, m₂)` on a finite graph `(V, adj)`,
`u = |T₁ \ T₂| = 1` is deterministically impossible. -/
theorem rigidity_u_eq_one_impossible {α : Type*} [DecidableEq α]
    {V T1 P1 T2 P2 : Finset α} {adj : α → α → Prop} [DecidableRel adj]
    {m1 m2 : α → α}
    (hsym : ∀ u v, adj u v → adj v u)
    (h1 : IsExtIndepConfig V adj T1 P1 m1)
    (h2 : IsExtIndepConfig V adj T2 P2 m2) :
    (T1 \ T2).card ≠ 1 := by
  intro hu1
  -- Step 1: `forcedSet V adj T1 P1 T2 = ∅` because every `w ∈ U₁` has `|N(w) ∩ T₁| ≥ 2 > 1 = |A|`.
  have hD_empty : forcedSet V adj T1 P1 T2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    unfold forcedSet at hw
    rw [Finset.mem_filter] at hw
    have hcov : 2 ≤ (T1.filter (adj w)).card := h1.2.2.2.2.2.2 w hw.1
    have hsub : T1.filter (adj w) ⊆ T1 \ T2 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact hw.2 x hx.1 hx.2
    have hle : (T1.filter (adj w)).card ≤ (T1 \ T2).card := Finset.card_le_card hsub
    omega
  -- Step 2: Take the unique vertex `v ∈ T₁ \ T₂`. It lies in `P₂` or `U₂`; both contradict `D = ∅`.
  obtain ⟨v, hvA⟩ := Finset.card_eq_one.mp hu1
  have hv_mem : v ∈ T1 \ T2 := by rw [hvA]; exact Finset.mem_singleton_self v
  have hvT1 : v ∈ T1 := (Finset.mem_sdiff.mp hv_mem).1
  have hvNotT2 : v ∉ T2 := (Finset.mem_sdiff.mp hv_mem).2
  have hvV : v ∈ V := h1.1 hvT1
  have ⟨hR3a, hR3b⟩ := rigidity_R3 hsym h1 h2
  by_cases hvP2 : v ∈ P2
  · have hmv := hR3a v (Finset.mem_inter.mpr ⟨hv_mem, hvP2⟩)
    rw [hD_empty] at hmv
    simp at hmv
  · have hvU2 : v ∈ V \ (T2 ∪ P2) := by
      rw [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨hvV, by rintro (h | h) <;> contradiction⟩
    have hge := hR3b v (Finset.mem_inter.mpr ⟨hv_mem, hvU2⟩)
    rw [hD_empty] at hge
    simp at hge

/-- Exact Range D five-type matching conservation identities (Proposition 4.2):
`ℓ + s₂ + b₀ + q₁ + q₂ = r₁`, `2 m_PP + m_DP = q₁ + 2 s₂`, `m_DP + 2 m_DD = d₀` imply
`2 (m_PP + m_DP + m_DD) = q₁ + 2 s₂ + d₀` and `2 s₂ + q₁ ≤ 2 r₁`. -/
theorem rangeD_type_conservation {l s2 b0 q1 q2 r1 mPP mDP mDD d0 : ℕ}
    (htypes : l + s2 + b0 + q1 + q2 = r1)
    (hmP : 2 * mPP + mDP = q1 + 2 * s2)
    (hd0 : mDP + 2 * mDD = d0) :
    2 * (mPP + mDP + mDD) = q1 + 2 * s2 + d0 ∧ 2 * s2 + q1 ≤ 2 * r1 := by
  omega

/-! ### Part C: Proposition 4.2 Analytic Inequality `(u / a)^a ≤ exp(u / e)` & Type (V) `81/4` Bound -/

/-- Proposition 4.2 exact analytic inequality: for ALL `a > 0` and `u > 0`,
`(u / a) ^ a ≤ exp(u / e)`. -/
theorem rpow_div_le_exp_div_e {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    (u / a) ^ a ≤ Real.exp (u / Real.exp 1) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hua : 0 < u / a := div_pos hu ha
  have hlog : Real.log (u / (Real.exp 1 * a)) ≤ u / (Real.exp 1 * a) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu (mul_pos he ha))
  have hrew : Real.log (u / (Real.exp 1 * a)) = Real.log (u / a) - 1 := by
    have : u / (Real.exp 1 * a) = (u / a) / Real.exp 1 := by
      field_simp [ne_of_gt ha, ne_of_gt he]
    rw [this, Real.log_div (ne_of_gt hua) (ne_of_gt he), Real.log_exp]
  rw [hrew] at hlog
  have hlin : Real.log (u / a) ≤ u / (Real.exp 1 * a) := by linarith
  have hmul : a * Real.log (u / a) ≤ u / Real.exp 1 := by
    have h1 := mul_le_mul_of_nonneg_left hlin (le_of_lt ha)
    have h2 : a * (u / (Real.exp 1 * a)) = u / Real.exp 1 := by
      field_simp [ne_of_gt ha, ne_of_gt he]
    linarith
  rw [Real.rpow_def_of_pos hua]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Natural-number exponent specialization of `rpow_div_le_exp_div_e` for Proposition 4.2 item 2:
for every integer `a ≥ 1` and `u > 0`, `(u / a)^a ≤ exp(u / e)`. -/
theorem pow_div_le_exp_div_e {a : ℕ} {u : ℝ} (ha : 1 ≤ a) (hu : 0 < u) :
    (u / (a : ℝ)) ^ a ≤ Real.exp (u / Real.exp 1) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  simpa [Real.rpow_natCast] using rpow_div_le_exp_div_e haR hu

/-- Proposition 4.2 exact Type (V) per-edge constant `81/4`:
each dropped edge of `M₁` has two endpoints in `Q₂`, each choosing `C(|B|, 2) ≤ |B|^2 / 2`
witness pairs into `B` at edge cost `3 d̄ / n`, yielding `((C(|B|, 2) (3 d̄/n)^2)^2) ≤ (81/4)(|B| d̄/n)^4`. -/
theorem typeV_per_edge_bound_81_div_4 (B : ℕ) (dbar n : ℝ) :
    (((B.choose 2 : ℝ) * (3 * dbar / n) ^ 2) ^ 2) ≤
      (81 / 4 : ℝ) * ((B : ℝ) * dbar / n) ^ 4 := by
  have hchoose : (B.choose 2 : ℝ) ≤ (B : ℝ) ^ 2 / 2 := by
    have hnat : 2 * B.choose 2 ≤ B ^ 2 := by
      rw [Nat.choose_two_right]
      have hdiv := Nat.mul_div_le (B * (B - 1)) 2
      have hle : B * (B - 1) ≤ B * B := Nat.mul_le_mul_left B (Nat.sub_le B 1)
      have hsq : B * B = B ^ 2 := by ring
      omega
    have hcast : ((2 * B.choose 2 : ℕ) : ℝ) ≤ ((B ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    linarith
  have hbase_nn : 0 ≤ (B.choose 2 : ℝ) * (3 * dbar / n) ^ 2 := by positivity
  have hstep : (B.choose 2 : ℝ) * (3 * dbar / n) ^ 2 ≤
      ((B : ℝ) ^ 2 / 2) * (3 * dbar / n) ^ 2 :=
    mul_le_mul_of_nonneg_right hchoose (sq_nonneg _)
  have hsq : ((B.choose 2 : ℝ) * (3 * dbar / n) ^ 2) ^ 2 ≤
      (((B : ℝ) ^ 2 / 2) * (3 * dbar / n) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hbase_nn hstep 2
  have heq : (((B : ℝ) ^ 2 / 2) * (3 * dbar / n) ^ 2) ^ 2 =
      (81 / 4 : ℝ) * ((B : ℝ) * dbar / n) ^ 4 := by
    ring
  linarith

/-- Proposition 4.2 Type (V) binomial-sum exponential bound with exact constant `81/4`:
`∑_{q₂=0}^{r₁} C(r₁, q₂) ((81/4) x)^{q₂} ≤ exp((81/4) r₁ x)` for all `r₁ : ℕ` and `x ≥ 0`. -/
theorem typeV_binomial_exp_bound_81_div_4 (r1 : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ q2 ∈ Finset.range (r1 + 1), (r1.choose q2 : ℝ) * ((81 / 4 : ℝ) * x) ^ q2 ≤
      Real.exp ((81 / 4 : ℝ) * (r1 : ℝ) * x) := by
  have hbinom :
      ∑ q2 ∈ Finset.range (r1 + 1), (r1.choose q2 : ℝ) * ((81 / 4 : ℝ) * x) ^ q2 =
      (1 + (81 / 4 : ℝ) * x) ^ r1 := by
    rw [add_comm (1 : ℝ), add_pow]
    refine Finset.sum_congr rfl fun q2 _ => by ring
  rw [hbinom]
  have h1 : 1 + (81 / 4 : ℝ) * x ≤ Real.exp ((81 / 4 : ℝ) * x) := by
    linarith [Real.add_one_le_exp ((81 / 4 : ℝ) * x)]
  have hpow : (1 + (81 / 4 : ℝ) * x) ^ r1 ≤ (Real.exp ((81 / 4 : ℝ) * x)) ^ r1 :=
    pow_le_pow_left₀ (by positivity) h1 r1
  rw [← Real.exp_natCast_mul] at hpow
  have hmul : (r1 : ℝ) * ((81 / 4 : ℝ) * x) = (81 / 4 : ℝ) * (r1 : ℝ) * x := by ring
  rwa [hmul] at hpow

/-! ### Part D: Cauchy–Schwarz Matching-Sum Reduction (Lemma 3.2(3) & Lemma 4.7(2)) -/

/-- Elementary AM–GM / Cauchy–Schwarz pair bound `|x * y| ≤ (x^2 + y^2) / 2`. -/
theorem abs_mul_le_half_sq_add_sq (x y : ℝ) :
    |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  have h1 : 0 ≤ (|x| - |y|) ^ 2 := sq_nonneg _
  rw [abs_mul]
  have hx : |x| ^ 2 = x ^ 2 := sq_abs x
  have hy : |y| ^ 2 = y ^ 2 := sq_abs y
  nlinarith

/-- Involution-form Cauchy–Schwarz matching-sum reduction (Lemma 4.7(2)):
for any finite set `P₁` equipped with a fixed-point-free involution `m : α → α` on `P₁`
(representing a perfect matching `M₁` on `P₁`), `∑_{v ∈ P₁} |δ v * δ (m v)| ≤ ∑_{v ∈ P₁} δ v ^ 2`
(where each undirected edge `{u, v} ∈ M₁` is summed twice on the left-hand side!). -/
theorem involution_matching_sum_le {α : Type*} [DecidableEq α]
    (P1 : Finset α) (m : α → α) (δ : α → ℝ)
    (hm_mem : ∀ v ∈ P1, m v ∈ P1)
    (hm_inv : ∀ v ∈ P1, m (m v) = v) :
    ∑ v ∈ P1, |δ v * δ (m v)| ≤ ∑ v ∈ P1, δ v ^ 2 := by
  have hpair : ∑ v ∈ P1, |δ v * δ (m v)| ≤ ∑ v ∈ P1, (δ v ^ 2 + δ (m v) ^ 2) / 2 :=
    Finset.sum_le_sum fun v _ => abs_mul_le_half_sq_add_sq (δ v) (δ (m v))
  have hbij : ∑ v ∈ P1, δ (m v) ^ 2 = ∑ v ∈ P1, δ v ^ 2 := by
    refine Finset.sum_bij (fun v _ => m v) hm_mem ?_ ?_ ?_
    · intro a ha b hb hab
      have h := congrArg m hab
      rwa [hm_inv a ha, hm_inv b hb] at h
    · intro b hb
      exact ⟨m b, hm_mem b hb, hm_inv b hb⟩
    · intro _ _; rfl
  have hsplit : ∑ v ∈ P1, (δ v ^ 2 + δ (m v) ^ 2) / 2 =
      ((∑ v ∈ P1, δ v ^ 2) + (∑ v ∈ P1, δ (m v) ^ 2)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [hsplit, hbij] at hpair
  linarith

/-- Edge-indexed Cauchy–Schwarz matching-sum reduction (Lemma 4.7(2), deleting the matching-sum
condition from `(gD)`): for any matching of `r₁` vertex-disjoint pairs `(u i, v i)` inside `P₁`,
`∑_{i ∈ M₁} |δ (u i) * δ (v i)| ≤ (1/2) ∑_{x ∈ P₁} δ x ^ 2`, and whenever
`∑_{x ∈ P₁} δ x ^ 2 ≤ 70 r₁ d̄`, this yields `∑_{i ∈ M₁} |δ (u i) * δ (v i)| ≤ 35 r₁ d̄`. -/
theorem matching_sum_cauchy_schwarz_reduction {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (P1 : Finset α) (M1 : Finset ι) (u v : ι → α) (δ : α → ℝ)
    (hu_mem : ∀ e ∈ M1, u e ∈ P1)
    (hv_mem : ∀ e ∈ M1, v e ∈ P1)
    (hu_inj : Set.InjOn u M1)
    (hv_inj : Set.InjOn v M1)
    (hdisj : ∀ e₁ ∈ M1, ∀ e₂ ∈ M1, u e₁ ≠ v e₂) :
    ∑ e ∈ M1, |δ (u e) * δ (v e)| ≤ (1 / 2) * ∑ x ∈ P1, δ x ^ 2 ∧
    (∀ B : ℝ, ∑ x ∈ P1, δ x ^ 2 ≤ 70 * B → ∑ e ∈ M1, |δ (u e) * δ (v e)| ≤ 35 * B) := by
  have hpair : ∑ e ∈ M1, |δ (u e) * δ (v e)| ≤
      (1 / 2) * ((∑ e ∈ M1, δ (u e) ^ 2) + (∑ e ∈ M1, δ (v e) ^ 2)) := by
    have h1 := Finset.sum_le_sum (s := M1) fun e _ => abs_mul_le_half_sq_add_sq (δ (u e)) (δ (v e))
    have h2 : ∑ e ∈ M1, (δ (u e) ^ 2 + δ (v e) ^ 2) / 2 =
        (1 / 2) * ((∑ e ∈ M1, δ (u e) ^ 2) + (∑ e ∈ M1, δ (v e) ^ 2)) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      ring
    linarith
  have hU_eq : ∑ e ∈ M1, δ (u e) ^ 2 = ∑ x ∈ M1.image u, δ x ^ 2 :=
    (Finset.sum_image (f := fun x => δ x ^ 2) hu_inj).symm
  have hV_eq : ∑ e ∈ M1, δ (v e) ^ 2 = ∑ x ∈ M1.image v, δ x ^ 2 :=
    (Finset.sum_image (f := fun x => δ x ^ 2) hv_inj).symm
  have hdisj_img : Disjoint (M1.image u) (M1.image v) := by
    rw [Finset.disjoint_left]
    intro x hxU hxV
    rw [Finset.mem_image] at hxU hxV
    rcases hxU with ⟨e₁, he₁, rfl⟩
    rcases hxV with ⟨e₂, he₂, hEq⟩
    exact hdisj e₁ he₁ e₂ he₂ hEq.symm
  have hsub_union : M1.image u ∪ M1.image v ⊆ P1 := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact hu_mem e he
    · exact hv_mem e he
  have hsum_le : (∑ e ∈ M1, δ (u e) ^ 2) + (∑ e ∈ M1, δ (v e) ^ 2) ≤ ∑ x ∈ P1, δ x ^ 2 := by
    rw [hU_eq, hV_eq, ← Finset.sum_union hdisj_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun x _ _ => sq_nonneg (δ x)
  have hmain : ∑ e ∈ M1, |δ (u e) * δ (v e)| ≤ (1 / 2) * ∑ x ∈ P1, δ x ^ 2 := by
    linarith
  exact ⟨hmain, fun B hB => by linarith⟩

end AlphaWallBreaker

end
