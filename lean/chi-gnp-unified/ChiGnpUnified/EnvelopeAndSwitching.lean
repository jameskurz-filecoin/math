module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Exact Hypergeometric Tangent Envelopes and Zero-Leak Permutation Switching on `Equiv.Perm (Fin n)`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4 proofs of two foundational combinatorial engines for the unified
chromatic-number second moment in `G(n, m)` and `G(n, p)`:

1. **Exact Global Log-Concavity and Tangent Upper Envelope of `R(C)`:**
   - `choose_sq_ge_choose_pred_mul_succ` & `choose_sq_gt_choose_pred_mul_succ`: exact discrete
     binomial log-concavity `C(A - 1, m) * C(A + 1, m) < C(A, m)^2` for all `1 ≤ m ≤ A`,
     proved directly from `Nat.choose` absorption identities.
   - `hypergeom_choose_log_concave`: strict log-concavity of `C ↦ C(N - F₁ - F₂ + C, m)` and
     its `Real.log` second difference `< 0` for `1 ≤ m < N - F₁ - F₂ + C`.
   - `discrete_concave_tangent_envelope` & `hypergeom_overlap_global_tangent_envelope`: exact
     global tangent upper envelope `ln R(C) ≤ ln R(c₀) + (C - c₀) * θ_{c₀}` (and its exponential
     form) for EVERY `C ≥ 0` and EVERY anchor `c₀ ≥ 0`.
2. **Actual `Equiv.Perm (Fin n)` Zero-Leak 1D Transposition Switching & Chebyshev Association:**
   - Arbitrary block colourings `σ τ : Fin n → Fin k` with arbitrary margins `a_i, b_j`,
     cell counts `m_{ij}(π)`, shared monochromatic pair count `N₂(π)`, and centered bilinear
     functional `Q₀(π)`.
   - `centered_bilinear_identity` & `sum_perm_Q0_eq_zero`: exact centering identity
     `∑_{i,j} m_{ij}(π) (a_i - 1) (b_j - 1) = 4 F₁ F₂ / n + Q₀(π)` and exact group-average
     vanishing `∑_{π ∈ S_n} Q₀(π) = 0`.
   - `Q0_swap_diff_exact` & `Q0_swap_lipschitz`: exact transposition difference
     `Q₀(π * swap u v) - Q₀(π) = (x_{σ u} - x_{σ v}) * (y_{τ (π v)} - y_{τ (π u)})` and
     uniform Lipschitz bound `|Q₀(π * swap u v) - Q₀(π)| ≤ Δ_Q`.
   - `zero_leak_switching_double_count` & `zero_leak_switching_card_ratio`: first-principles
     bipartite double counting on `Equiv.Perm (Fin n)` over shrinking cutoff strata `E₀(m)`,
     proving `∑_{π ∈ E₀(m)} F₂(π) ≤ ∑_{π' ∈ E₀(m - 1)} B₂(π')` with zero boundary leakage.
   - `chebyshev_sum_antitone_monotone` & `chebyshev_sum_antitone_exp`: exact weighted 1D
     Chebyshev association inequality `(∑ w_m Φ_m e^{t m})(∑ w_m) ≤ (∑ w_m Φ_m)(∑ w_m e^{t m})`.
-/

@[expose] public section

namespace ChiGnpUnified

open Finset
open scoped Classical

/-! ### Pillar 1: Exact Global Log-Concavity and Tangent Upper Envelope of `R(C)` -/

/-- Exact binomial absorption identity `(A + 1 - m) * C(A + 1, m) = (A + 1) * C(A, m)` for `m ≤ A`. -/
private lemma choose_succ_mul_sub (A m : ℕ) (hm : m ≤ A) :
    (A + 1 - m) * (A + 1).choose m = (A + 1) * A.choose m := by
  have h1 := Nat.choose_mul_succ_eq A m
  -- `(A + 1 - m) * C(A + 1, m) * m! * (A - m)! = (A + 1)!`
  -- Use `Nat.add_one_mul_choose_eq` on `m' = A + 1 - m` via `Nat.choose_symm`:
  have hle1 : m ≤ A + 1 := Nat.le_succ_of_le hm
  have hsym1 : (A + 1).choose m = (A + 1).choose (A + 1 - m) := (Nat.choose_symm hle1).symm
  have hsym2 : A.choose m = A.choose (A - m) := (Nat.choose_symm hm).symm
  have hsucc : A + 1 - m = (A - m) + 1 := by omega
  rw [hsym1, hsym2, hsucc]
  have habs := Nat.add_one_mul_choose_eq A (A - m)
  linarith

/-- Exact binomial log-concavity product identity in `ℕ`:
`A * (A + 1 - m) * (C(A - 1, m) * C(A + 1, m)) = (A + 1) * (A - m) * C(A, m)^2`
for all `1 ≤ A` and `m ≤ A`. -/
private lemma choose_pred_mul_succ_identity {A m : ℕ} (hA : 1 ≤ A) (hm : m ≤ A) :
    A * (A + 1 - m) * ((A - 1).choose m * (A + 1).choose m)
      = (A + 1) * (A - m) * (A.choose m) ^ 2 := by
  have hup : (A + 1 - m) * (A + 1).choose m = (A + 1) * A.choose m :=
    choose_succ_mul_sub A m hm
  by_cases hlt : m ≤ A - 1
  · have hdn : ((A - 1) + 1 - m) * ((A - 1) + 1).choose m = ((A - 1) + 1) * (A - 1).choose m :=
      choose_succ_mul_sub (A - 1) m hlt
    have hAeq : (A - 1) + 1 = A := by omega
    rw [hAeq] at hdn
    calc
      A * (A + 1 - m) * ((A - 1).choose m * (A + 1).choose m)
          = (A * (A - 1).choose m) * ((A + 1 - m) * (A + 1).choose m) := by ring
      _ = ((A - m) * A.choose m) * ((A + 1) * A.choose m) := by rw [← hdn, hup]
      _ = (A + 1) * (A - m) * (A.choose m) ^ 2 := by ring
  · have hmeq : m = A := by omega
    subst hmeq
    have hzero : (m - 1).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]

/-- **Exact Binomial Log-Concavity (Non-Strict, All `m : ℕ`):**
For every `A ≥ 1` and every `m : ℕ`, `C(A - 1, m) * C(A + 1, m) ≤ C(A, m)^2`. -/
theorem choose_sq_ge_choose_pred_mul_succ {A : ℕ} (hA : 1 ≤ A) (m : ℕ) :
    (A - 1).choose m * (A + 1).choose m ≤ (A.choose m) ^ 2 := by
  by_cases hm : m ≤ A
  · have hid := choose_pred_mul_succ_identity hA hm
    have hcoef : (A + 1) * (A - m) ≤ A * (A + 1 - m) := by
      zify [hm, Nat.le_succ_of_le hm]
      nlinarith
    have hpos : 0 < A * (A + 1 - m) := by
      have : 0 < A + 1 - m := by omega
      exact Nat.mul_pos (by omega) this
    have hmul : A * (A + 1 - m) * ((A - 1).choose m * (A + 1).choose m)
        ≤ A * (A + 1 - m) * (A.choose m) ^ 2 := by
      rw [hid]
      exact Nat.mul_le_mul_right _ hcoef
    exact Nat.le_of_mul_le_mul_left hmul hpos
  · have hgt : A < m := Nat.lt_of_not_le hm
    have h0 : (A - 1).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

/-- **Exact Binomial Log-Concavity (Strict, `1 ≤ m ≤ A`):**
For every `A ≥ 1` and `1 ≤ m ≤ A`, `C(A - 1, m) * C(A + 1, m) < C(A, m)^2`. -/
theorem choose_sq_gt_choose_pred_mul_succ {A m : ℕ} (hA : 1 ≤ A) (hm1 : 1 ≤ m) (hmA : m ≤ A) :
    (A - 1).choose m * (A + 1).choose m < (A.choose m) ^ 2 := by
  have hid := choose_pred_mul_succ_identity hA hmA
  have hcoef : (A + 1) * (A - m) < A * (A + 1 - m) := by
    zify [hmA, Nat.le_succ_of_le hmA]
    nlinarith
  have hch_pos : 0 < (A.choose m) ^ 2 := pow_pos (Nat.choose_pos hmA) 2
  have hpos : 0 < A * (A + 1 - m) := by
    have : 0 < A + 1 - m := by omega
    exact Nat.mul_pos (by omega) this
  have hmul : A * (A + 1 - m) * ((A - 1).choose m * (A + 1).choose m)
      < A * (A + 1 - m) * (A.choose m) ^ 2 := by
    rw [hid]
    exact Nat.mul_lt_mul_of_pos_right hcoef hch_pos
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Theorem 15a (Exact Hypergeometric Second-Difference Log-Concavity):**
For all `N, m, F₁, F₂, C : ℕ` with `F₁ + F₂ ≤ N`, `1 ≤ m`, and `m < N - F₁ - F₂ + C`, we have:
1. Strict `Nat.choose` log-concavity
   `C(N - F₁ - F₂ + C - 1, m) * C(N - F₁ - F₂ + C + 1, m) < C(N - F₁ - F₂ + C, m)^2`, and
2. Strict `Real.log` second-difference negativity
   `ln C(N - F₁ - F₂ + C + 1, m) - 2 ln C(N - F₁ - F₂ + C, m) + ln C(N - F₁ - F₂ + C - 1, m) < 0`. -/
theorem hypergeom_choose_log_concave {N m F₁ F₂ C : ℕ}
    (hm1 : 1 ≤ m) (hmA : m < N - F₁ - F₂ + C) :
    (N - F₁ - F₂ + C - 1).choose m * (N - F₁ - F₂ + C + 1).choose m
        < ((N - F₁ - F₂ + C).choose m) ^ 2
    ∧ Real.log (((N - F₁ - F₂ + C + 1).choose m : ℕ) : ℝ)
        - 2 * Real.log (((N - F₁ - F₂ + C).choose m : ℕ) : ℝ)
        + Real.log (((N - F₁ - F₂ + C - 1).choose m : ℕ) : ℝ) < 0 := by
  set A := N - F₁ - F₂ + C
  have hA1 : 1 ≤ A := by omega
  have hstrict : (A - 1).choose m * (A + 1).choose m < (A.choose m) ^ 2 :=
    choose_sq_gt_choose_pred_mul_succ hA1 hm1 (Nat.le_of_lt hmA)
  refine ⟨hstrict, ?_⟩
  have hpos_m : (0 : ℝ) < (((A - 1).choose m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ A - 1)
  have hpos_0 : (0 : ℝ) < ((A.choose m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt hmA)
  have hpos_p : (0 : ℝ) < (((A + 1).choose m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ A + 1)
  have hstrictR : (((A - 1).choose m : ℕ) : ℝ) * (((A + 1).choose m : ℕ) : ℝ)
      < ((A.choose m : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hstrict
  have hlog : Real.log ((((A - 1).choose m : ℕ) : ℝ) * (((A + 1).choose m : ℕ) : ℝ))
      < Real.log (((A.choose m : ℕ) : ℝ) ^ 2) :=
    Real.log_lt_log (mul_pos hpos_m hpos_p) hstrictR
  rw [Real.log_mul (ne_of_gt hpos_m) (ne_of_gt hpos_p), Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **General Discrete-Concave Global Tangent Upper Envelope:**
If `f : ℕ → ℝ` has non-increasing discrete forward differences
`f (c + 2) - f (c + 1) ≤ f (c + 1) - f c` for all `c : ℕ`, then at every anchor `c₀ : ℕ`
with discrete tangent slope `θ := f (c₀ + 1) - f c₀`, we have the global upper bound
`f C ≤ f c₀ + ((C : ℝ) - (c₀ : ℝ)) * θ` for EVERY `C : ℕ`. -/
theorem discrete_concave_tangent_envelope (f : ℕ → ℝ)
    (hconc : ∀ c : ℕ, f (c + 2) - f (c + 1) ≤ f (c + 1) - f c)
    (c₀ C : ℕ) :
    f C ≤ f c₀ + ((C : ℝ) - (c₀ : ℝ)) * (f (c₀ + 1) - f c₀) := by
  have hanti : ∀ a b : ℕ, a ≤ b → f (b + 1) - f b ≤ f (a + 1) - f a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact le_trans (hconc k) ih
  rcases le_total c₀ C with hle | hle
  · induction C, hle using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hstep : f (k + 1) - f k ≤ f (c₀ + 1) - f c₀ := hanti c₀ k hk
      push_cast
      linarith
  · -- `C ≤ c₀`: prove by induction on `d = c₀ - C` that `f c₀ - f C ≥ (c₀ - C) * θ`
    have hdown : ∀ d : ℕ, d ≤ c₀ →
        ((d : ℝ)) * (f (c₀ + 1) - f c₀) ≤ f c₀ - f (c₀ - d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hd_le : d ≤ c₀ := Nat.le_of_succ_le hd
        have hprev := ih hd_le
        have hstep_le : c₀ - (d + 1) ≤ c₀ := Nat.sub_le c₀ (d + 1)
        have hdiff := hanti (c₀ - (d + 1)) c₀ hstep_le
        have hidx : c₀ - (d + 1) + 1 = c₀ - d := by omega
        rw [hidx] at hdiff
        push_cast
        linarith
    have hC := hdown (c₀ - C) (Nat.sub_le c₀ C)
    have hsub : c₀ - (c₀ - C) = C := Nat.sub_sub_self hle
    rw [hsub] at hC
    have hcast : ((c₀ - C : ℕ) : ℝ) = (c₀ : ℝ) - (C : ℝ) := Nat.cast_sub hle
    rw [hcast] at hC
    linarith

/-- Exact fixed-edge-count hypergeometric overlap ratio
`R(C) = C(N - F₁ - F₂ + C, m) * C(N, m) / (C(N - F₁, m) * C(N - F₂, m))`. -/
noncomputable def hypergeomOverlapRatio (N m F₁ F₂ C : ℕ) : ℝ :=
  (((N - F₁ - F₂ + C).choose m : ℕ) : ℝ) * ((N.choose m : ℕ) : ℝ)
    / ((((N - F₁).choose m : ℕ) : ℝ) * (((N - F₂).choose m : ℕ) : ℝ))

/-- **Theorem 15b (Exact Global Tangent Upper Envelope of `R(C)`):**
For all `N, m, F₁, F₂ : ℕ` with `F₁ + F₂ ≤ N` and `m ≤ N - F₁ - F₂`, let
`θ(c₀) := ln((N - F₁ - F₂ + c₀ + 1) / (N - F₁ - F₂ + c₀ + 1 - m))`.
Then for EVERY anchor `c₀ : ℕ` and EVERY `C : ℕ`:
1. `ln R(C) ≤ ln R(c₀) + (C - c₀) * θ(c₀)`, and
2. `R(C) ≤ R(c₀) * exp((C - c₀) * θ(c₀))`. -/
theorem hypergeom_overlap_global_tangent_envelope {N m F₁ F₂ : ℕ}
    (hF : F₁ + F₂ ≤ N) (hm : m ≤ N - F₁ - F₂) (c₀ C : ℕ) :
    let θ := Real.log (((N - F₁ - F₂ + c₀ + 1 : ℕ) : ℝ)
      / ((N - F₁ - F₂ + c₀ + 1 - m : ℕ) : ℝ))
    Real.log (hypergeomOverlapRatio N m F₁ F₂ C)
      ≤ Real.log (hypergeomOverlapRatio N m F₁ F₂ c₀) + ((C : ℝ) - (c₀ : ℝ)) * θ
    ∧ hypergeomOverlapRatio N m F₁ F₂ C
      ≤ hypergeomOverlapRatio N m F₁ F₂ c₀ * Real.exp (((C : ℝ) - (c₀ : ℝ)) * θ) := by
  intro θ
  set M := N - F₁ - F₂
  have hN_pos : (0 : ℝ) < (N.choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ N)
  have hF1_pos : (0 : ℝ) < (((N - F₁).choose m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ N - F₁)
  have hF2_pos : (0 : ℝ) < (((N - F₂).choose m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ N - F₂)
  have hR_pos : ∀ c : ℕ, 0 < hypergeomOverlapRatio N m F₁ F₂ c := by
    intro c
    unfold hypergeomOverlapRatio
    have hc_pos : (0 : ℝ) < (((M + c).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c)
    exact div_pos (mul_pos hc_pos hN_pos) (mul_pos hF1_pos hF2_pos)
  have hlogR : ∀ c : ℕ,
      Real.log (hypergeomOverlapRatio N m F₁ F₂ c)
        = Real.log (((M + c).choose m : ℕ) : ℝ)
          + Real.log ((N.choose m : ℕ) : ℝ)
          - Real.log (((N - F₁).choose m : ℕ) : ℝ)
          - Real.log (((N - F₂).choose m : ℕ) : ℝ) := by
    intro c
    unfold hypergeomOverlapRatio
    have hc_pos : (0 : ℝ) < (((M + c).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c)
    rw [Real.log_div (ne_of_gt (mul_pos hc_pos hN_pos)) (ne_of_gt (mul_pos hF1_pos hF2_pos)),
        Real.log_mul (ne_of_gt hc_pos) (ne_of_gt hN_pos),
        Real.log_mul (ne_of_gt hF1_pos) (ne_of_gt hF2_pos)]
    ring
  have hconc : ∀ c : ℕ,
      Real.log (hypergeomOverlapRatio N m F₁ F₂ (c + 2))
        - Real.log (hypergeomOverlapRatio N m F₁ F₂ (c + 1))
      ≤ Real.log (hypergeomOverlapRatio N m F₁ F₂ (c + 1))
        - Real.log (hypergeomOverlapRatio N m F₁ F₂ c) := by
    intro c
    rw [hlogR (c + 2), hlogR (c + 1), hlogR c]
    have hA1 : 1 ≤ M + c + 1 := by omega
    have hlc : ((M + c).choose m) * ((M + c + 2).choose m) ≤ ((M + c + 1).choose m) ^ 2 := by
      have h := choose_sq_ge_choose_pred_mul_succ hA1 m
      have h1 : M + c + 1 - 1 = M + c := by omega
      have h2 : M + c + 1 + 1 = M + c + 2 := by omega
      rw [h1, h2] at h
      exact h
    have hpos0 : (0 : ℝ) < (((M + c).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c)
    have hpos1 : (0 : ℝ) < (((M + c + 1).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c + 1)
    have hpos2 : (0 : ℝ) < (((M + c + 2).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c + 2)
    have hlcR : (((M + c).choose m : ℕ) : ℝ) * (((M + c + 2).choose m : ℕ) : ℝ)
        ≤ (((M + c + 1).choose m : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hlc
    have hlog := Real.log_le_log (mul_pos hpos0 hpos2) hlcR
    rw [Real.log_mul (ne_of_gt hpos0) (ne_of_gt hpos2), Real.log_pow] at hlog
    have heq1 : M + (c + 1) = M + c + 1 := by omega
    have heq2 : M + (c + 2) = M + c + 2 := by omega
    rw [heq1, heq2]
    push_cast at hlog
    linarith
  have hslope : Real.log (hypergeomOverlapRatio N m F₁ F₂ (c₀ + 1))
      - Real.log (hypergeomOverlapRatio N m F₁ F₂ c₀) = θ := by
    rw [hlogR (c₀ + 1), hlogR c₀]
    have heq : M + (c₀ + 1) = M + c₀ + 1 := by omega
    rw [heq]
    have hpos0 : (0 : ℝ) < (((M + c₀).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c₀)
    have hpos1 : (0 : ℝ) < (((M + c₀ + 1).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c₀ + 1)
    have hnum_pos : (0 : ℝ) < ((M + c₀ + 1 : ℕ) : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < ((M + c₀ + 1 - m : ℕ) : ℝ) := by
      have : 0 < M + c₀ + 1 - m := by omega
      exact_mod_cast this
    have habs : ((M + c₀ + 1 - m : ℕ) : ℝ) * (((M + c₀ + 1).choose m : ℕ) : ℝ)
        = ((M + c₀ + 1 : ℕ) : ℝ) * (((M + c₀).choose m : ℕ) : ℝ) := by
      exact_mod_cast choose_succ_mul_sub (M + c₀) m (by omega)
    have hdiv : (((M + c₀ + 1).choose m : ℕ) : ℝ) / (((M + c₀).choose m : ℕ) : ℝ)
        = ((M + c₀ + 1 : ℕ) : ℝ) / ((M + c₀ + 1 - m : ℕ) : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt hpos0) (ne_of_gt hden_pos)]
      linarith
    have hlog_sub : Real.log (((M + c₀ + 1).choose m : ℕ) : ℝ)
        - Real.log (((M + c₀).choose m : ℕ) : ℝ)
        = θ := by
      rw [← Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos0), hdiv]
    linarith
  have hlog_bound := discrete_concave_tangent_envelope
    (fun c => Real.log (hypergeomOverlapRatio N m F₁ F₂ c)) hconc c₀ C
  rw [hslope] at hlog_bound
  refine ⟨hlog_bound, ?_⟩
  have hexp := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log (hR_pos C), Real.exp_add, Real.exp_log (hR_pos c₀)] at hexp
  exact hexp

/-! ### Pillar 3: Actual `Equiv.Perm (Fin n)` Zero-Leak 1D Transposition Switching & Chebyshev Association -/

/-- Row block size `a_i = |{v : Fin n | σ v = i}|` of a colouring `σ : Fin n → Fin k`. -/
def rowSize {n k : ℕ} (σ : Fin n → Fin k) (i : Fin k) : ℕ :=
  (univ.filter (fun v : Fin n => σ v = i)).card

/-- Column block size `b_j = |{v : Fin n | τ v = j}|` of a colouring `τ : Fin n → Fin k`. -/
def colSize {n k : ℕ} (τ : Fin n → Fin k) (j : Fin k) : ℕ :=
  (univ.filter (fun v : Fin n => τ v = j)).card

/-- Contingency-table cell count `m_{ij}(π) = |{v : Fin n | σ v = i ∧ τ (π v) = j}|`. -/
def cellCount {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) (i j : Fin k) : ℕ :=
  (univ.filter (fun v : Fin n => σ v = i ∧ τ (π v) = j)).card

/-- Total monochromatic unordered pair count `F(σ) = ∑_i C(a_i, 2)`. -/
def monoPairs {n k : ℕ} (σ : Fin n → Fin k) : ℕ :=
  ∑ i : Fin k, (rowSize σ i).choose 2

/-- Overlap pair count `N₂(π) = ∑_{i, j} C(m_{ij}(π), 2)` of unordered pairs monochromatic in
both `σ` and `τ ∘ π`. -/
def overlapPairs {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin k, ∑ j : Fin k, (cellCount σ τ π i j).choose 2

/-- Centered row weight `x_i = (a_i - 1) - 2 F₁ / n`. -/
noncomputable def centeredX {n k : ℕ} (σ : Fin n → Fin k) (i : Fin k) : ℝ :=
  ((rowSize σ i : ℝ) - 1) - (2 * (monoPairs σ : ℝ)) / (n : ℝ)

/-- Centered column weight `y_j = (b_j - 1) - 2 F₂ / n`. -/
noncomputable def centeredY {n k : ℕ} (τ : Fin n → Fin k) (j : Fin k) : ℝ :=
  ((colSize τ j : ℝ) - 1) - (2 * (monoPairs τ : ℝ)) / (n : ℝ)

/-- Centered bilinear functional `Q₀(π) = ∑_{i, j} m_{ij}(π) * x_i * y_j`. -/
noncomputable def Q0 {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k,
    (cellCount σ τ π i j : ℝ) * centeredX σ i * centeredY τ j

private lemma sum_rowSize {n k : ℕ} (σ : Fin n → Fin k) :
    ∑ i : Fin k, rowSize σ i = n := by
  unfold rowSize
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin k))) (f := σ)
    (fun _ _ => mem_univ _)
  simpa using h.symm

private lemma sum_colSize {n k : ℕ} (τ : Fin n → Fin k) :
    ∑ j : Fin k, colSize τ j = n :=
  sum_rowSize τ

private lemma sum_cellCount_col {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n))
    (i : Fin k) :
    ∑ j : Fin k, cellCount σ τ π i j = rowSize σ i := by
  unfold cellCount rowSize
  have h := Finset.card_eq_sum_card_fiberwise
    (s := univ.filter (fun v : Fin n => σ v = i))
    (t := (univ : Finset (Fin k))) (f := fun v => τ (π v))
    (fun _ _ => mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext v
  simp

private lemma sum_cellCount_row {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n))
    (j : Fin k) :
    ∑ i : Fin k, cellCount σ τ π i j = colSize τ j := by
  unfold cellCount colSize
  have h := Finset.card_eq_sum_card_fiberwise
    (s := univ.filter (fun v : Fin n => τ (π v) = j))
    (t := (univ : Finset (Fin k))) (f := σ)
    (fun _ _ => mem_univ _)
  have hcard : (univ.filter (fun v : Fin n => τ (π v) = j)).card
      = (univ.filter (fun v : Fin n => τ v = j)).card := by
    refine Finset.card_bij (fun v _ => π v) ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact hv
    · intro u _ v _ huv
      exact π.injective huv
    · intro w hw
      refine ⟨π.symm w, ?_, π.apply_symm_apply w⟩
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      simpa using hw
  rw [← hcard, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext v
  simp [and_comm]

private lemma sum_cellCount_weighted {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n))
    (f g : Fin k → ℝ) :
    ∑ i : Fin k, ∑ j : Fin k, (cellCount σ τ π i j : ℝ) * f i * g j
      = ∑ v : Fin n, f (σ v) * g (τ (π v)) := by
  have hfiber : ∀ i j : Fin k,
      (cellCount σ τ π i j : ℝ) * f i * g j
        = ∑ v ∈ univ.filter (fun v : Fin n => σ v = i ∧ τ (π v) = j), f (σ v) * g (τ (π v)) := by
    intro i j
    unfold cellCount
    rw [Finset.sum_congr rfl (fun v hv => by
      simp only [mem_filter, mem_univ, true_and] at hv
      rw [hv.1, hv.2])]
    simp [mul_assoc]
  simp_rw [hfiber]
  have hpair : ∑ i : Fin k, ∑ j : Fin k,
        ∑ v ∈ univ.filter (fun v : Fin n => σ v = i ∧ τ (π v) = j), f (σ v) * g (τ (π v))
      = ∑ p : Fin k × Fin k,
        ∑ v ∈ univ.filter (fun v : Fin n => (σ v, τ (π v)) = p), f (σ v) * g (τ (π v)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v
    simp [Prod.ext_iff]
  rw [hpair]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

private lemma Q0_eq_vertex_sum {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) :
    Q0 σ τ π = ∑ v : Fin n, centeredX σ (σ v) * centeredY τ (τ (π v)) :=
  sum_cellCount_weighted σ τ π (centeredX σ) (centeredY τ)

private lemma two_mul_choose_two_real (m : ℕ) :
    2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  have hnat : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    obtain ⟨t, ht⟩ := Nat.even_mul_pred_self m
    omega
  cases m with
  | zero => simp
  | succ r =>
    have hR : 2 * (((r + 1).choose 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (r : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR ⊢
    linarith

private lemma sum_rowSize_mul_sub_one {n k : ℕ} (σ : Fin n → Fin k) :
    ∑ i : Fin k, (rowSize σ i : ℝ) * ((rowSize σ i : ℝ) - 1) = 2 * (monoPairs σ : ℝ) := by
  unfold monoPairs
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => (two_mul_choose_two_real (rowSize σ i)).symm

private lemma sum_rowSize_centeredX {n k : ℕ} (hn : 0 < n) (σ : Fin n → Fin k) :
    ∑ i : Fin k, (rowSize σ i : ℝ) * centeredX σ i = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold centeredX
  have hsplit : ∀ i : Fin k,
      (rowSize σ i : ℝ) * (((rowSize σ i : ℝ) - 1) - (2 * (monoPairs σ : ℝ)) / (n : ℝ))
        = (rowSize σ i : ℝ) * ((rowSize σ i : ℝ) - 1)
          - ((2 * (monoPairs σ : ℝ)) / (n : ℝ)) * (rowSize σ i : ℝ) := by
    intro i; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_a : ∑ i : Fin k, (rowSize σ i : ℝ) = (n : ℝ) := by exact_mod_cast sum_rowSize σ
  rw [sum_rowSize_mul_sub_one, hsum_a]
  field_simp [hn_ne]
  ring

private lemma sum_colSize_centeredY {n k : ℕ} (hn : 0 < n) (τ : Fin n → Fin k) :
    ∑ j : Fin k, (colSize τ j : ℝ) * centeredY τ j = 0 :=
  sum_rowSize_centeredX hn τ

private lemma sum_vertex_centeredY {n k : ℕ} (hn : 0 < n) (τ : Fin n → Fin k) :
    ∑ v : Fin n, centeredY τ (τ v) = 0 := by
  have h := sum_colSize_centeredY hn τ
  have hfib : ∑ j : Fin k, (colSize τ j : ℝ) * centeredY τ j
      = ∑ v : Fin n, centeredY τ (τ v) := by
    have h1 : ∀ j : Fin k,
        (colSize τ j : ℝ) * centeredY τ j
          = ∑ v ∈ univ.filter (fun v : Fin n => τ v = j), centeredY τ (τ v) := by
      intro j
      unfold colSize
      rw [Finset.sum_congr rfl (fun v hv => by
        simp only [mem_filter, mem_univ, true_and] at hv; rw [hv])]
      simp
    simp_rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  linarith

/-- **Theorem 16a (Exact Centered Bilinear Identity on `Equiv.Perm (Fin n)`):**
For any `n > 0`, any block colourings `σ τ : Fin n → Fin k`, and any permutation
`π : Equiv.Perm (Fin n)`,
`∑_{i, j} m_{ij}(π) * (a_i - 1) * (b_j - 1) = 4 * F₁ * F₂ / n + Q₀(π)`. -/
theorem centered_bilinear_identity {n k : ℕ} (hn : 0 < n)
    (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) :
    ∑ i : Fin k, ∑ j : Fin k,
        (cellCount σ τ π i j : ℝ) * ((rowSize σ i : ℝ) - 1) * ((colSize τ j : ℝ) - 1)
      = 4 * (monoPairs σ : ℝ) * (monoPairs τ : ℝ) / (n : ℝ) + Q0 σ τ π := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  set xbar : ℝ := 2 * (monoPairs σ : ℝ) / (n : ℝ)
  set ybar : ℝ := 2 * (monoPairs τ : ℝ) / (n : ℝ)
  have hterm : ∀ i j : Fin k,
      (cellCount σ τ π i j : ℝ) * ((rowSize σ i : ℝ) - 1) * ((colSize τ j : ℝ) - 1)
        = (cellCount σ τ π i j : ℝ) * centeredX σ i * centeredY τ j
          + ybar * ((cellCount σ τ π i j : ℝ) * centeredX σ i)
          + xbar * ((cellCount σ τ π i j : ℝ) * centeredY τ j)
          + (xbar * ybar) * (cellCount σ τ π i j : ℝ) := by
    intro i j
    unfold centeredX centeredY
    dsimp only [xbar, ybar]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hQ : ∑ i : Fin k, ∑ j : Fin k, (cellCount σ τ π i j : ℝ) * centeredX σ i * centeredY τ j
      = Q0 σ τ π := rfl
  have hX : ∑ i : Fin k, ∑ j : Fin k, (cellCount σ τ π i j : ℝ) * centeredX σ i = 0 := by
    have h1 : ∀ i : Fin k, ∑ j : Fin k, (cellCount σ τ π i j : ℝ) * centeredX σ i
        = (rowSize σ i : ℝ) * centeredX σ i := by
      intro i
      rw [← Finset.sum_mul]
      have hc : ∑ j : Fin k, (cellCount σ τ π i j : ℝ) = (rowSize σ i : ℝ) := by
        exact_mod_cast sum_cellCount_col σ τ π i
      rw [hc]
    simp_rw [h1]
    exact sum_rowSize_centeredX hn σ
  have hY : ∑ i : Fin k, ∑ j : Fin k, (cellCount σ τ π i j : ℝ) * centeredY τ j = 0 := by
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin k, ∑ i : Fin k, (cellCount σ τ π i j : ℝ) * centeredY τ j
        = (colSize τ j : ℝ) * centeredY τ j := by
      intro j
      rw [← Finset.sum_mul]
      have hc : ∑ i : Fin k, (cellCount σ τ π i j : ℝ) = (colSize τ j : ℝ) := by
        exact_mod_cast sum_cellCount_row σ τ π j
      rw [hc]
    simp_rw [h1]
    exact sum_colSize_centeredY hn τ
  have hN : ∑ i : Fin k, ∑ j : Fin k, (cellCount σ τ π i j : ℝ) = (n : ℝ) := by
    have h1 : ∀ i : Fin k, ∑ j : Fin k, (cellCount σ τ π i j : ℝ) = (rowSize σ i : ℝ) := by
      intro i; exact_mod_cast sum_cellCount_col σ τ π i
    simp_rw [h1]
    exact_mod_cast sum_rowSize σ
  rw [hQ, hX, hY, hN]
  dsimp only [xbar, ybar]
  field_simp [hn_ne]
  ring

/-- **Theorem 16b (Exact Zero Group-Sum of `Q₀` over `Equiv.Perm (Fin n)`):**
For all `n, k : ℕ` and arbitrary block colourings `σ τ : Fin n → Fin k`,
`∑_{π : Equiv.Perm (Fin n)} Q₀(π) = 0`. -/
theorem sum_perm_Q0_eq_zero {n k : ℕ} (σ τ : Fin n → Fin k) :
    ∑ π : Equiv.Perm (Fin n), Q0 σ τ π = 0 := by
  simp_rw [Q0_eq_vertex_sum]
  rw [Finset.sum_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine Finset.sum_eq_zero fun v _ => ?_
    simp_rw [← Finset.mul_sum]
    suffices h : ∑ π : Equiv.Perm (Fin n), centeredY τ (τ (π v)) = 0 by
      rw [h, mul_zero]
    let w₀ : Fin n := ⟨0, hn⟩
    have hcard_eq : ∀ w : Fin n,
        (univ.filter (fun π : Equiv.Perm (Fin n) => π v = w)).card
          = (univ.filter (fun π : Equiv.Perm (Fin n) => π v = w₀)).card := by
      intro w
      refine Finset.card_bij (fun π _ => Equiv.swap w w₀ * π) ?_ ?_ ?_
      · intro π hπ
        simp only [mem_filter, mem_univ, true_and] at hπ ⊢
        simp [Equiv.Perm.mul_apply, hπ]
      · intro π₁ _ π₂ _ heq
        exact mul_left_cancel heq
      · intro π' hπ'
        refine ⟨Equiv.swap w w₀ * π', ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hπ' ⊢
          simp [Equiv.Perm.mul_apply, hπ']
        · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    have hfib : ∑ π : Equiv.Perm (Fin n), centeredY τ (τ (π v))
        = ∑ w : Fin n,
            ((univ.filter (fun π : Equiv.Perm (Fin n) => π v = w)).card : ℝ)
              * centeredY τ (τ w) := by
      have h := (Finset.sum_fiberwise_of_maps_to
        (s := (univ : Finset (Equiv.Perm (Fin n))))
        (t := (univ : Finset (Fin n)))
        (g := fun π => π v)
        (f := fun π => centeredY τ (τ (π v)))
        (fun _ _ => mem_univ _)).symm
      rw [h]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_congr rfl (fun π hπ => by
        simp only [mem_filter, mem_univ, true_and] at hπ
        rw [hπ])]
      simp
    rw [hfib]
    simp_rw [hcard_eq, ← Finset.mul_sum]
    rw [sum_vertex_centeredY hn τ, mul_zero]

/-- **Theorem 16c (Exact Transposition Difference Formula for `Q₀`):**
For any permutation `π : Equiv.Perm (Fin n)` and any indices `u v : Fin n`,
`Q₀(π * Equiv.swap u v) - Q₀(π) = (x_{σ u} - x_{σ v}) * (y_{τ (π v)} - y_{τ (π u)})`. -/
theorem Q0_swap_diff_exact {n k : ℕ} (σ τ : Fin n → Fin k)
    (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π
      = (centeredX σ (σ u) - centeredX σ (σ v))
          * (centeredY τ (τ (π v)) - centeredY τ (τ (π u))) := by
  by_cases huv : u = v
  · subst huv
    have h1 : π * Equiv.swap u u = π := by ext w; simp
    rw [h1, sub_self]
    ring
  · rw [Q0_eq_vertex_sum, Q0_eq_vertex_sum, ← Finset.sum_sub_distrib]
    have hzero : ∀ w : Fin n, w ∉ ({u, v} : Finset (Fin n)) →
        centeredX σ (σ w) * centeredY τ (τ ((π * Equiv.swap u v) w))
          - centeredX σ (σ w) * centeredY τ (τ (π w)) = 0 := by
      intro w hw
      simp only [mem_insert, mem_singleton, not_or] at hw
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hw.1 hw.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Fin n)))
          (fun w _ hw => hzero w hw)]
    rw [Finset.sum_pair huv]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring

/-- **Theorem 16d (Uniform Transposition Lipschitz Bound for `Q₀`):**
If `|x_{i₁} - x_{i₂}| ≤ Δ_x` and `|y_{j₁} - y_{j₂}| ≤ Δ_y` for all `i₁ i₂ j₁ j₂ : Fin k`
(or equivalently `|a_{i₁} - a_{i₂}| ≤ Δ_x`, `|b_{j₁} - b_{j₂}| ≤ Δ_y`), then every transposition
changes `Q₀` by at most `Δ_x * Δ_y`. -/
theorem Q0_swap_lipschitz {n k : ℕ} (σ τ : Fin n → Fin k)
    (π : Equiv.Perm (Fin n)) (u v : Fin n) {Δ_x Δ_y : ℝ}
    (hx : ∀ i₁ i₂ : Fin k, |centeredX σ i₁ - centeredX σ i₂| ≤ Δ_x)
    (hy : ∀ j₁ j₂ : Fin k, |centeredY τ j₁ - centeredY τ j₂| ≤ Δ_y) :
    |Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π| ≤ Δ_x * Δ_y := by
  rw [Q0_swap_diff_exact, abs_mul]
  have h1 := hx (σ u) (σ v)
  have h2 := hy (τ (π v)) (τ (π u))
  exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)

/-- Single-transposition switching relation on `Equiv.Perm (Fin n)`:
`π'` is obtained from `π` by a single transposition that strictly reduces the overlap count
`N₂` by exactly `1`. -/
def Switch {n k : ℕ} (σ τ : Fin n → Fin k) (π π' : Equiv.Perm (Fin n)) : Prop :=
  ∃ u v : Fin n, π' = π * Equiv.swap u v ∧ overlapPairs σ τ π = overlapPairs σ τ π' + 1

/-- Shrinking cutoff stratum `E₀(m) = {π ∈ S_n | N₂(π) = m ∧ |Q₀(π)| ≤ Q_max - m * Δ_Q}`. -/
noncomputable def E0 {n k : ℕ} (σ τ : Fin n → Fin k) (Q_max Δ_Q : ℝ) (m : ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun π => overlapPairs σ τ π = m ∧ |Q0 σ τ π| ≤ Q_max - (m : ℝ) * Δ_Q)

/-- Forward switching degree `F₂(π) = |{π' ∈ S_n | Switch σ τ π π'}|`. -/
noncomputable def forwardSwitchDeg {n k : ℕ} (σ τ : Fin n → Fin k)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun π' => Switch σ τ π π')).card

/-- Backward switching degree `B₂(π') = |{π ∈ S_n | Switch σ τ π π'}|`. -/
noncomputable def backwardSwitchDeg {n k : ℕ} (σ τ : Fin n → Fin k)
    (π' : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun π => Switch σ τ π π')).card

/-- **Theorem 17a (Zero-Leak Switching Double-Counting Inequality on `Equiv.Perm (Fin n)`):**
Under the uniform transposition Lipschitz bound `|Q₀(π * swap u v) - Q₀(π)| ≤ Δ_Q`, every
forward switch out of the shrinking cutoff stratum `E₀(m)` (`m ≥ 1`) lands strictly inside
`E₀(m - 1)` (zero boundary leakage), yielding via bipartite double counting:
`∑_{π ∈ E₀(m)} F₂(π) ≤ ∑_{π' ∈ E₀(m - 1)} B₂(π')`. -/
theorem zero_leak_switching_double_count {n k : ℕ} (σ τ : Fin n → Fin k)
    (Q_max Δ_Q : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hlip : ∀ (π : Equiv.Perm (Fin n)) (u v : Fin n),
      |Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π| ≤ Δ_Q) :
    ∑ π ∈ E0 σ τ Q_max Δ_Q m, forwardSwitchDeg σ τ π
      ≤ ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), backwardSwitchDeg σ τ π' := by
  have hzero_leak : ∀ π ∈ E0 σ τ Q_max Δ_Q m, ∀ π' : Equiv.Perm (Fin n),
      Switch σ τ π π' → π' ∈ E0 σ τ Q_max Δ_Q (m - 1) := by
    intro π hπ π' hsw
    rcases hsw with ⟨u, v, rfl, hN2⟩
    simp only [E0, mem_filter, mem_univ, true_and] at hπ ⊢
    refine ⟨by omega, ?_⟩
    have hstep := hlip π u v
    have htri : |Q0 σ τ (π * Equiv.swap u v)|
        ≤ |Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π| + |Q0 σ τ π| := by
      have h := abs_add_le (Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π) (Q0 σ τ π)
      simpa using h
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    rw [hcast]
    linarith [hπ.2]
  have hlhs : ∑ π ∈ E0 σ τ Q_max Δ_Q m, forwardSwitchDeg σ τ π
      = ∑ π ∈ E0 σ τ Q_max Δ_Q m,
          ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), if Switch σ τ π π' then 1 else 0 := by
    refine Finset.sum_congr rfl fun π hπ => ?_
    unfold forwardSwitchDeg
    rw [Finset.card_filter]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro π' _ hnot
    split_ifs with hsw
    · exact False.elim (hnot (hzero_leak π hπ π' hsw))
    · rfl
  have hrhs : ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), backwardSwitchDeg σ τ π'
      = ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1),
          ∑ π : Equiv.Perm (Fin n), if Switch σ τ π π' then 1 else 0 := by
    refine Finset.sum_congr rfl fun π' _ => ?_
    unfold backwardSwitchDeg
    rw [Finset.card_filter]
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_le_sum fun π' _ => ?_
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- **Theorem 17b (Zero-Leak Stratum Cardinality Ratio Bound):**
If every `π ∈ E₀(m)` has forward switching degree `F₂(π) ≥ f_lo > 0` and every `π' ∈ E₀(m - 1)`
has backward switching degree `B₂(π') ≤ b_hi`, then
`f_lo * |E₀(m)| ≤ b_hi * |E₀(m - 1)|`. -/
theorem zero_leak_switching_card_ratio {n k : ℕ} (σ τ : Fin n → Fin k)
    (Q_max Δ_Q f_lo b_hi : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hlip : ∀ (π : Equiv.Perm (Fin n)) (u v : Fin n),
      |Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π| ≤ Δ_Q)
    (hF : ∀ π ∈ E0 σ τ Q_max Δ_Q m, f_lo ≤ (forwardSwitchDeg σ τ π : ℝ))
    (hB : ∀ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), (backwardSwitchDeg σ τ π' : ℝ) ≤ b_hi) :
    f_lo * ((E0 σ τ Q_max Δ_Q m).card : ℝ)
      ≤ b_hi * ((E0 σ τ Q_max Δ_Q (m - 1)).card : ℝ) := by
  have hdcR : (∑ π ∈ E0 σ τ Q_max Δ_Q m, (forwardSwitchDeg σ τ π : ℝ))
      ≤ ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), (backwardSwitchDeg σ τ π' : ℝ) := by
    exact_mod_cast zero_leak_switching_double_count σ τ Q_max Δ_Q hm hlip
  have hlo : f_lo * ((E0 σ τ Q_max Δ_Q m).card : ℝ)
      ≤ ∑ π ∈ E0 σ τ Q_max Δ_Q m, (forwardSwitchDeg σ τ π : ℝ) := by
    calc
      f_lo * ((E0 σ τ Q_max Δ_Q m).card : ℝ)
          = ∑ _π ∈ E0 σ τ Q_max Δ_Q m, f_lo := by simp [mul_comm]
      _ ≤ ∑ π ∈ E0 σ τ Q_max Δ_Q m, (forwardSwitchDeg σ τ π : ℝ) := Finset.sum_le_sum hF
  have hhi : ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), (backwardSwitchDeg σ τ π' : ℝ)
      ≤ b_hi * ((E0 σ τ Q_max Δ_Q (m - 1)).card : ℝ) := by
    calc
      ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), (backwardSwitchDeg σ τ π' : ℝ)
          ≤ ∑ _π' ∈ E0 σ τ Q_max Δ_Q (m - 1), b_hi := Finset.sum_le_sum hB
      _ = b_hi * ((E0 σ τ Q_max Δ_Q (m - 1)).card : ℝ) := by simp [mul_comm]
  exact le_trans hlo (le_trans hdcR hhi)

/-- **Theorem 18a (Weighted 1D Chebyshev Sum Inequality, Antitone × Monotone):**
For any linearly ordered finite index set `s : Finset ι`, non-negative weights `w : ι → ℝ`,
antitone `Φ : ι → ℝ`, and monotone `ψ : ι → ℝ`,
`(∑ m ∈ s, w m * Φ m * ψ m) * (∑ m ∈ s, w m) ≤ (∑ m ∈ s, w m * Φ m) * (∑ m ∈ s, w m * ψ m)`. -/
theorem chebyshev_sum_antitone_monotone {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (w Φ ψ : ι → ℝ)
    (hw : ∀ m ∈ s, 0 ≤ w m)
    (hΦ : Antitone Φ)
    (hψ : Monotone ψ) :
    (∑ m ∈ s, w m * Φ m * ψ m) * (∑ m ∈ s, w m)
      ≤ (∑ m ∈ s, w m * Φ m) * (∑ m ∈ s, w m * ψ m) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (Φ i - Φ j) * (ψ j - ψ i) := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    have hw_nn : 0 ≤ w i * w j := mul_nonneg (hw i hi) (hw j hj)
    rcases le_total i j with hij | hji
    · have h1 : 0 ≤ Φ i - Φ j := sub_nonneg.mpr (hΦ hij)
      have h2 : 0 ≤ ψ j - ψ i := sub_nonneg.mpr (hψ hij)
      exact mul_nonneg (mul_nonneg hw_nn h1) h2
    · have h1 : Φ i - Φ j ≤ 0 := sub_nonpos.mpr (hΦ hji)
      have h2 : ψ j - ψ i ≤ 0 := sub_nonpos.mpr (hψ hji)
      have hprod : 0 ≤ (Φ i - Φ j) * (ψ j - ψ i) := mul_nonneg_of_nonpos_of_nonpos h1 h2
      rw [mul_assoc]
      exact mul_nonneg hw_nn hprod
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, w i * w j * (Φ i - Φ j) * (ψ j - ψ i)
      = 2 * ((∑ i ∈ s, w i * Φ i) * (∑ j ∈ s, w j * ψ j)
          - (∑ i ∈ s, w i * Φ i * ψ i) * (∑ j ∈ s, w j)) := by
    have hsplit : ∀ i j : ι,
        w i * w j * (Φ i - Φ j) * (ψ j - ψ i)
          = (w i * Φ i) * (w j * ψ j)
            + (w i * ψ i) * (w j * Φ j)
            - (w i * Φ i * ψ i) * w j
            - w i * (w j * Φ j * ψ j) := by
      intro i j; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- **Theorem 18b (1D Chebyshev Exponential-Tilt Association Bound):**
For any finite set `s : Finset ℕ`, non-negative weights `w : ℕ → ℝ`, antitone ratio `Φ : ℕ → ℝ`,
and tilt `t ≥ 0`,
`(∑ m ∈ s, w m * Φ m * exp (t * m)) * (∑ m ∈ s, w m) ≤ (∑ m ∈ s, w m * Φ m) * (∑ m ∈ s, w m * exp (t * m))`. -/
theorem chebyshev_sum_antitone_exp (s : Finset ℕ) (w Φ : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ m ∈ s, 0 ≤ w m) (hΦ : Antitone Φ) :
    (∑ m ∈ s, w m * Φ m * Real.exp (t * (m : ℝ))) * (∑ m ∈ s, w m)
      ≤ (∑ m ∈ s, w m * Φ m) * (∑ m ∈ s, w m * Real.exp (t * (m : ℝ))) := by
  have hmono : Monotone (fun m : ℕ => Real.exp (t * (m : ℝ))) := by
    intro a b hab
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) ht
  exact chebyshev_sum_antitone_monotone s w Φ (fun m => Real.exp (t * (m : ℝ))) hw hΦ hmono

end ChiGnpUnified

end
