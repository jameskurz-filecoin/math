module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Basic
import StsExactLinear

/-!
# Exact Linear Term and `6/7 + ε` Power Saving for Steiner Triple Systems — Palomar Solution

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Discharges all 25 declarations of `PalomarChallenge` directly from `StsExactLinear` using pure
explicit term-mode forwarding wrappers, zero tactic blocks, zero `private` declarations,
zero unproven placeholders, and strictly standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace PalomarStsExactLinear

open Finset

/-! ### Self-Contained Definitions Matching `PalomarChallenge` -/

def colorCell {E : Type*} {s : ℕ} (c₁ c₂ : E → Option (Fin s)) (i j : Fin s) (e : E) : Prop :=
  c₁ e = some i ∧ c₂ e = some j

def earlierColorCount {V : Type*} {s : ℕ} (S : Finset V) (π : V → Equiv.Perm (Fin s))
    (i j : Fin s) : ℕ :=
  (S.filter (fun w => π w i = j)).card

noncomputable def bregmanMean (d : ℕ) : ℝ :=
  if d = 0 then 0 else Real.log (Nat.factorial d : ℝ) / (d : ℝ)

def prefixOf {n : ℕ} {α : Type*} (π : Fin n → α) (t : Fin n) : Fin t.1 → α :=
  fun j => π ⟨j.1, lt_trans j.2 t.2⟩

def fibreCard {Ω Γ : Type*} [Fintype Ω] [DecidableEq Γ] (U : Ω → Γ) (u : Γ) : ℕ :=
  (Finset.univ.filter (fun x : Ω => U x = u)).card

def IsPartialPerm {V : Type*} (E : Finset (V × V)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2) ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.2 = e₂.2 → e₁ = e₂)

def ArcsConflict {V : Type*} (e₁ e₂ : V × V) : Prop :=
  e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2

instance {V : Type*} [DecidableEq V] : DecidableRel (@ArcsConflict V) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

def IsVertexDisjoint {V : Type*} (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ≠ e.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ¬ ArcsConflict e₁ e₂)

noncomputable def denseCorrection (t : ℝ) : ℝ :=
  (t - Real.log (1 + t)) / 2 - t ^ 2 / 12

noncomputable def gRate (r : ℕ) : ℝ :=
  if r = 0 then 0 else Real.log (Nat.factorial r : ℝ) - (r : ℝ) / 2 * Real.log (r : ℝ)

/-! ### Pillar 1: Two-Coloring Encoding & Conditional CLL Bound (5 Theorems) -/

theorem two_coloring_cell_encoding_injective {E : Type*} {s : ℕ}
    (c₁ c₂ c₁' c₂' : E → Option (Fin s))
    (hSupp : ∀ e, c₁ e = none ↔ c₂ e = none)
    (hSupp' : ∀ e, c₁' e = none ↔ c₂' e = none)
    (hCells : ∀ i j e, colorCell c₁ c₂ i j e ↔ colorCell c₁' c₂' i j e) :
    c₁ = c₁' ∧ c₂ = c₂' :=
  StsExactLinear.two_coloring_cell_encoding_injective c₁ c₂ c₁' c₂' hSupp hSupp' hCells

theorem identity_extension_row_sum_eq {V : Type*} [DecidableEq V] {s : ℕ}
    (S : Finset V) (π : V → Equiv.Perm (Fin s)) (i : Fin s) :
    ∑ j : Fin s, (1 + earlierColorCount S π i j) = s + S.card :=
  StsExactLinear.identity_extension_row_sum_eq S π i

theorem bregmanMean_mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    bregmanMean d₁ ≤ bregmanMean d₂ :=
  StsExactLinear.bregmanMean_mono hle

theorem two_coloring_weighted_sum_bound_of_CLL
    (n s : ℕ) (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hCLL : ∀ (t : Fin n) (p : Fin t.1 → Equiv.Perm (Fin s)),
      let prevNb : Finset (Fin t.1) := Finset.univ.filter (fun w => adj ⟨w.1, lt_trans w.2 t.2⟩ t)
      let k_t : ℕ := prevNb.card
      ∑ σ : Equiv.Perm (Fin s),
        ∏ i : Fin s, Real.sqrt ((1 + earlierColorCount prevNb p i (σ i) : ℕ) : ℝ) ≤
        ((Nat.factorial s : ℝ) / ((s : ℝ) ^ ((s : ℝ) / 2))) *
          (((s + k_t : ℕ) : ℝ) ^ ((s : ℝ) / 2))) :
    ∑ π : Fin n → Equiv.Perm (Fin s),
      ∏ t : Fin n,
        ∏ i : Fin s,
          Real.sqrt ((1 + earlierColorCount
            (Finset.univ.filter (fun w : Fin t.1 => adj ⟨w.1, lt_trans w.2 t.2⟩ t))
            (prefixOf π t) i (π t i) : ℕ) : ℝ) ≤
    ∏ t : Fin n,
      (((Nat.factorial s : ℝ) / ((s : ℝ) ^ ((s : ℝ) / 2))) *
        (((s + (Finset.univ.filter (fun w : Fin t.1 => adj ⟨w.1, lt_trans w.2 t.2⟩ t)).card : ℕ) : ℝ) ^
          ((s : ℝ) / 2))) :=
  StsExactLinear.two_coloring_weighted_sum_bound_of_CLL n s adj hCLL

theorem log_sum_recoloring_ineq {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    [Nonempty Ω] (U : Ω → Γ) (p : Ω → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : Ω, p x = 1) :
    (-∑ x : Ω, p x * Real.log (p x)) + ∑ x : Ω, p x * Real.log (fibreCard U (U x) : ℝ) ≤
      Real.log (∑ u : Γ, ((fibreCard U u : ℝ) ^ 2)) :=
  StsExactLinear.log_sum_recoloring_ineq U p hp_nonneg hp_sum

/-! ### Pillar 2: Bipartite Directed-Graph 3-Matching Split & Trace Transfer (4 Theorems) -/

theorem partial_perm_conflict_deg_le_two {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hP : IsPartialPerm E) (e : V × V) (he : e ∈ E) :
    (E.filter (fun e' => e' ≠ e ∧ ArcsConflict e' e)).card ≤ 2 :=
  StsExactLinear.partial_perm_conflict_deg_le_two E hP e he

theorem partial_perm_three_disjoint_split {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hP : IsPartialPerm E) :
    ∃ χ : V × V → Fin 3, ∀ k : Fin 3, IsVertexDisjoint (E.filter (fun e => χ e = k)) :=
  StsExactLinear.partial_perm_three_disjoint_split E hP

theorem bipartite_trace_transfer_splitting {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (c : V × V → ℝ) (H B : ℝ) (hH : 0 < H)
    (w : ι → ℝ) (E : ι → Finset (V × V))
    (hw_nonneg : ∀ t, 0 ≤ w t)
    (hw_sum : ∑ t : ι, w t = 1)
    (hE_perm : ∀ t, IsPartialPerm (E t))
    (hB : ∀ M : Finset (V × V), IsVertexDisjoint M → ∑ e ∈ M, c e ≤ B)
    (hDecomp : ∀ x y : V, x ≠ y →
      c (x, y) / H ^ 2 = ∑ t : ι, w t * (if (x, y) ∈ E t then (1 : ℝ) else 0)) :
    (∑ x : V, ∑ y : V, if x ≠ y then c (x, y) ^ 2 else 0) ≤ 3 * H ^ 2 * B :=
  StsExactLinear.bipartite_trace_transfer_splitting c H B hH w E hw_nonneg hw_sum hE_perm hB hDecomp

theorem codegree_offdiag_substochastic {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (H : ℝ) (hH : 0 < H)
    (hSym : ∀ u v, A u v = A v u)
    (hBin : ∀ u v, A u v * A u v = A u v)
    (hReg : ∀ u, ∑ v : V, A u v = H)
    (x : V) :
    (∑ y : V, if y ≠ x then (∑ w : V, A x w * A y w) / H ^ 2 else 0) ≤ 1 :=
  StsExactLinear.codegree_offdiag_substochastic A H hH hSym hBin hReg x

/-! ### Pillar 3: Exact Linear Constant, Stirling Cancellation & Cycle Closure (6 Theorems) -/

theorem dense_correction_hasDerivAt (t : ℝ) (ht : -1 < t) :
    HasDerivAt denseCorrection ((3 * t / (1 + t) - t) / 6) t :=
  StsExactLinear.dense_correction_hasDerivAt t ht

theorem linear_constant_exact_identity :
    Real.log 2 - 1 / 3 + denseCorrection 1 = 1 / 12 + Real.log 2 / 2 :=
  StsExactLinear.linear_constant_exact_identity

theorem stirling_log_2piH_cancellation (H : ℝ) (hH : 0 < H) :
    Real.log (2 / Real.sqrt (2 * Real.pi * H)) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * H) =
      Real.log 2 :=
  StsExactLinear.stirling_log_2piH_cancellation H hH

theorem relaxed_factor_count_identity (s : ℕ) (hs : 1 ≤ s) :
    Real.log ((Nat.factorial (2 * s) : ℝ) / ((2 : ℝ) ^ s * (Nat.factorial s : ℝ) ^ 2)) +
        2 * gRate s =
      gRate (2 * s) :=
  StsExactLinear.relaxed_factor_count_identity s hs

theorem cycle_closure_entropy_step {k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin k, p i = 1)
    (i₀ : Fin k) (u : ℝ) (hu : 1 ≤ u) :
    (-∑ i : Fin k, p i * Real.log (p i)) + p i₀ * Real.log u ≤
      Real.log ((k : ℝ) - 1 + u) :=
  StsExactLinear.cycle_closure_entropy_step hk p hp_nonneg hp_sum i₀ u hu

theorem cycle_closure_log_sum_bound (h : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    ∑ k ∈ Finset.Icc 1 h, Real.log ((k : ℝ) - 1 + u) ≤
      Real.log (Nat.factorial h : ℝ) + (u - 1) * ∑ k ∈ Finset.Icc 1 h, (1 / (k : ℝ)) :=
  StsExactLinear.cycle_closure_log_sum_bound h u hu

/-! ### Pillar 4: Exact Rational LP Exponent Budget `6/7`, `43/50`, `10/11` (5 Theorems) -/

theorem lp_optimum_6_7_lower_bound (α σ t : ℚ)
    (h1 : 2 * α ≤ t)
    (h2 : 1 + 2 * σ - α ≤ t)
    (h3 : 1 - σ ≤ t) :
    (6 / 7 : ℚ) ≤ t :=
  StsExactLinear.lp_optimum_6_7_lower_bound α σ t h1 h2 h3

theorem lp_optimum_6_7_witness (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    let α : ℚ := 3 / 7 + ε / 3
    let σ : ℚ := 1 / 7 + ε / 10
    let δ : ℚ := 3 / 14
    let ξ : ℚ := 3 / 14 - 1 / 1000
    let β : ℚ := 1 / 6
    let B : ℚ := 6 / 7 + 2 * ε / 3
    (2 * α ≤ B ∧ 1 / 2 + 2 * β ≤ B ∧ 1 - α / 2 ≤ B ∧ 1 - β ≤ B ∧
     1 - ξ ≤ B ∧ 1 - α / 2 ≤ B ∧ 1 / 2 + α / 2 ≤ B ∧ 3 * α / 2 ≤ B ∧
     1 + 2 * σ - α ≤ B ∧ 1 - σ ≤ B ∧ 1 - α ≤ B ∧ 1 - δ ≤ B ∧ 1 + δ - α ≤ B) ∧
    (1 + 2 * σ - α ≤ 2 * α - 23 * ε / 30 ∧
     1 - σ ≤ 2 * α - 23 * ε / 30 ∧
     1 - α ≤ 2 * α - 23 * ε / 30 ∧
     1 - δ ≤ 2 * α - 23 * ε / 30 ∧
     1 + δ - α ≤ 2 * α - 23 * ε / 30) ∧
    ((1 / 3 : ℚ) < α ∧ α ≤ 12 / 25 ∧ 0 < σ ∧ σ < α ∧
     0 < δ ∧ δ < 2 * α / 3 ∧ 0 < ξ ∧ ξ < α / 2 ∧
     0 < β ∧ β < 1 / 2 ∧ α + β < 1 ∧
     α + ξ < 1 ∧ 3 * α / 2 + ξ < 1) :=
  StsExactLinear.lp_optimum_6_7_witness ε hε0 hε1

theorem concrete_43_50_budget_certified :
    let α : ℚ := 859 / 2000
    let σ : ℚ := 57 / 400
    let δ : ℚ := 107 / 500
    let ξ : ℚ := 21 / 100
    let β : ℚ := 1667 / 10000
    (2 * α ≤ 859 / 1000 ∧ 1 / 2 + 2 * β ≤ 859 / 1000 ∧ 1 - α / 2 ≤ 859 / 1000 ∧
     1 - β ≤ 859 / 1000 ∧ 1 - ξ ≤ 859 / 1000 ∧ 1 - α / 2 ≤ 859 / 1000 ∧
     1 / 2 + α / 2 ≤ 859 / 1000 ∧ 3 * α / 2 ≤ 859 / 1000 ∧ 1 + 2 * σ - α ≤ 859 / 1000 ∧
     1 - σ ≤ 859 / 1000 ∧ 1 - α ≤ 859 / 1000 ∧ 1 - δ ≤ 859 / 1000 ∧
     1 + δ - α ≤ 859 / 1000) ∧
    (859 / 1000 : ℚ) < 43 / 50 ∧
    (1 + 2 * σ - α ≤ 2 * α - 3 / 2000 ∧
     1 - σ ≤ 2 * α - 3 / 2000 ∧
     1 - α ≤ 2 * α - 3 / 2000 ∧
     1 - δ ≤ 2 * α - 3 / 2000 ∧
     1 + δ - α ≤ 2 * α - 3 / 2000) ∧
    ((1 / 3 : ℚ) < α ∧ α ≤ 12 / 25 ∧ 0 < σ ∧ σ < α ∧
     0 < δ ∧ δ < 2 * α / 3 ∧ 0 < ξ ∧ ξ < α / 2 ∧
     0 < β ∧ β < 1 / 2 ∧ α + β < 1 ∧
     α + ξ < 1 ∧ 3 * α / 2 + ξ < 1) :=
  StsExactLinear.concrete_43_50_budget_certified

theorem lp_optimum_10_11_lower_bound (α σ t : ℚ)
    (h1 : 2 * α ≤ t)
    (h2 : 1 + 2 * σ - α ≤ t)
    (h3 : 1 - σ / 2 ≤ t) :
    (10 / 11 : ℚ) ≤ t :=
  StsExactLinear.lp_optimum_10_11_lower_bound α σ t h1 h2 h3

theorem fallback_10_11_witness (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    let α : ℚ := 5 / 11 + ε / 3
    let σ : ℚ := 2 / 11 + ε / 10
    let δ : ℚ := 1 / 5
    let ξ : ℚ := 1 / 5
    let β : ℚ := 1 / 6
    let B : ℚ := 10 / 11 + 2 * ε / 3
    (2 * α ≤ B ∧ 1 / 2 + 2 * β ≤ B ∧ 1 - α / 2 ≤ B ∧ 1 - β ≤ B ∧
     1 - ξ ≤ B ∧ 1 - α / 2 ≤ B ∧ 1 / 2 + α / 2 ≤ B ∧ 3 * α / 2 ≤ B ∧
     1 + 2 * σ - α ≤ B ∧ 1 - σ / 2 ≤ B ∧ 1 - α / 2 ≤ B ∧
     1 - δ / 2 ≤ B ∧ 1 + δ - α ≤ B) ∧
    (1 + 2 * σ - α ≤ 2 * α - 43 * ε / 60 ∧
     1 - σ / 2 ≤ 2 * α - 43 * ε / 60 ∧
     1 - α / 2 ≤ 2 * α - 43 * ε / 60 ∧
     1 - δ / 2 ≤ 2 * α - 43 * ε / 60 ∧
     1 + δ - α ≤ 2 * α - 43 * ε / 60) ∧
    ((1 / 3 : ℚ) < α ∧ α ≤ 12 / 25 ∧ 0 < σ ∧ σ < α ∧
     (7 / 50 : ℚ) < δ ∧ 2 * δ < α ∧ 0 < ξ ∧ ξ < α / 2 ∧
     0 < β ∧ β < 1 / 2 ∧ α + β < 1 ∧
     α + ξ < 1 ∧ 3 * α / 2 + ξ < 1) :=
  StsExactLinear.fallback_10_11_witness ε hε0 hε1

/-! ### Pillar 5: Open-Clique Reserve Repair Combinatorics (5 Theorems) -/

theorem majority_pairing_contains_internal_pair {V : Type*} [DecidableEq V]
    (E P : Finset V) (mate : V → V)
    (hSub : P ⊆ E)
    (hMap : ∀ x ∈ E, mate x ∈ E)
    (hInvol : ∀ x ∈ E, mate (mate x) = x)
    (hNoFix : ∀ x ∈ E, mate x ≠ x)
    (hMaj : E.card < 2 * P.card) :
    ∃ p ∈ P, mate p ∈ P ∧ mate p ≠ p :=
  StsExactLinear.majority_pairing_contains_internal_pair E P mate hSub hMap hInvol hNoFix hMaj

theorem asymmetric_pairing_escapes_bad {V : Type*} [DecidableEq V]
    (E P B : Finset V) (mate : V → V)
    (hPsub : P ⊆ E)
    (hMap : ∀ x ∈ E, mate x ∈ E)
    (hInvol : ∀ x ∈ E, mate (mate x) = x)
    (hCard : B.card < P.card) :
    ∃ p ∈ P, mate p ∈ E \ B :=
  StsExactLinear.asymmetric_pairing_escapes_bad E P B mate hPsub hMap hInvol hCard

theorem repair_phase1_cleaning_margin (H Tcard s d Pcard Ecard : ℕ)
    (hH : 1000 ≤ H) (hT : 5 * Tcard ≤ H)
    (hs : 100 * s ≤ H) (hd : 100 * d ≤ H)
    (hP : H ≤ Pcard + Tcard + 22 * s + d + 2)
    (hE : Ecard ≤ H + d) :
    Ecard < 2 * Pcard :=
  StsExactLinear.repair_phase1_cleaning_margin H Tcard s d Pcard Ecard hH hT hs hd hP hE

theorem repair_explicit_operation_and_deficit_budget (H m s ops defTotal retired : ℕ)
    (hH : 1000 ≤ H)
    (hm : 25000 * m ≤ H * H)
    (hs_lb : m + H ≤ s * s)
    (hops : ops ≤ 3 * m + 2 * m + 25 * m)
    (hdef : defTotal ≤ 22 * m)
    (hret : retired * (10 * s) ≤ defTotal) :
    ops ≤ 30 * m ∧ defTotal ≤ 22 * m ∧ 10 * retired ≤ H :=
  StsExactLinear.repair_explicit_operation_and_deficit_budget H m s ops defTotal retired hH hm hs_lb hops hdef hret

theorem reserve_completion_divisibility (n i : ℕ) (hn : n % 6 = 1 ∨ n % 6 = 3)
    (hi : 3 * i ≤ n * (n - 1) / 2) :
    3 ∣ (n * (n - 1) / 2 - 3 * i) :=
  StsExactLinear.reserve_completion_divisibility n i hn hi

end PalomarStsExactLinear
