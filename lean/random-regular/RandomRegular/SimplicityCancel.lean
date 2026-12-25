module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Bipartite Exposure Step & 10-Piece Simplicity Cancellation (`RandomRegular.SimplicityCancel`)

Formalizes the finite combinatorial and algebraic cores of **Lemma 6.2** (*Bipartite exposure bound*)
and **Lemma 6.3** (*Ten-piece simplicity cancellation*) of Paper 11:

1. **Exact Indicator Lower Bound (`indicator_ge_two_lower_bound`):**
   For every `x : ℕ`, `(1/2) x (x - 1) - (1/2) x (x - 1) (x - 2) ≤ 1_{x ≥ 2}`, and summed over
   `w ∈ O`, `(1/2) (D₃ - D₅) ≤ |{w ∈ O : c_I(w) ≥ 2}|` (`high_deg_count_ge_half_D3_sub_D5`).

2. **Lemma 6.2 Sequential Exposure Step Bound (`bipartite_exposure_step_bound`,
   `bipartite_exposure_avoidance_bound`):**
   Removing at most `h` left half-edges from a left degree sequence bounded by `d_max` lowers
   `S₂ = ∑_v d_v (d_v - 1)` by at most `2 d_max h`, so each vertex in `H` avoids a collision
   with probability at most `1 - S₂' / (E' (E' - 1)) ≤ exp(-(S₂ - 2 d_max h) / E^2)`.

3. **Lemma 6.3 Exact 10-Piece Simplicity Cancellation (`ten_piece_simplicity_cancellation`,
   `ten_piece_scalar_cancellation`):**
   Substituting the typical Table 2 statistics at arbitrary overlap `r = μ (1 + x)` into
   eq. (6.3) cancels all nine leading `a^2` terms identically to `0`.
-/

@[expose] public section

namespace RandomRegular

open Finset

section SimplicityCancel

/-- **Lemma 6.3 Exact Indicator Lower Bound:**
For every natural number `x`,
`(1/2) x (x - 1) - (1/2) x (x - 1) (x - 2) ≤ 1_{x ≥ 2}`. -/
theorem indicator_ge_two_lower_bound (x : ℕ) :
    (1 / 2 : ℝ) * (x : ℝ) * ((x : ℝ) - 1) -
      (1 / 2 : ℝ) * (x : ℝ) * ((x : ℝ) - 1) * ((x : ℝ) - 2) ≤
      if 2 ≤ x then (1 : ℝ) else 0 := by
  match x with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | n + 3 =>
    have h2 : 2 ≤ n + 3 := by omega
    simp only [h2, ↓reduceIte]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    have hfactor :
        (1 / 2 : ℝ) * ((n : ℝ) + 3) * ((n : ℝ) + 3 - 1) -
          (1 / 2 : ℝ) * ((n : ℝ) + 3) * ((n : ℝ) + 3 - 1) * ((n : ℝ) + 3 - 2) =
          -(1 / 2 : ℝ) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * (n : ℝ) := by ring
    rw [hfactor]
    have hneg : 0 ≤ (1 / 2 : ℝ) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * (n : ℝ) := by positivity
    linarith

/-- Summed version of the indicator bound (Paper 11 line 729):
`(1/2) (D₃ - D₅) ≤ |{w ∈ O : c_I(w) ≥ 2}|`. -/
theorem high_deg_count_ge_half_D3_sub_D5 {V : Type*} (O : Finset V) (cI : V → ℕ) :
    let D3 : ℝ := ∑ w ∈ O, (cI w : ℝ) * ((cI w : ℝ) - 1)
    let D5 : ℝ := ∑ w ∈ O, (cI w : ℝ) * ((cI w : ℝ) - 1) * ((cI w : ℝ) - 2)
    (1 / 2 : ℝ) * (D3 - D5) ≤ ((O.filter (fun w => 2 ≤ cI w)).card : ℝ) := by
  intro D3 D5
  have hcard :
      ((O.filter (fun w => 2 ≤ cI w)).card : ℝ) =
        ∑ w ∈ O, if 2 ≤ cI w then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> simp
  have hlhs :
      (1 / 2 : ℝ) * (D3 - D5) =
        ∑ w ∈ O, ((1 / 2 : ℝ) * (cI w : ℝ) * ((cI w : ℝ) - 1) -
          (1 / 2 : ℝ) * (cI w : ℝ) * ((cI w : ℝ) - 1) * ((cI w : ℝ) - 2)) := by
    simp only [D3, D5]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _; ring
  rw [hcard, hlhs]
  apply Finset.sum_le_sum
  intro w _
  exact indicator_ge_two_lower_bound (cI w)

/-- **Lemma 6.2 Sequential Exposure Step Bound:**
Removing at most `h` left half-edges from a degree vector `d` bounded by `d_max` lowers
`∑_v d_v (d_v - 1)` by at most `2 d_max h`. -/
theorem bipartite_exposure_step_bound {α : Type*} (V : Finset α)
    (d d' : α → ℕ) (d_max h : ℕ)
    (hd_le : ∀ v ∈ V, d v ≤ d_max)
    (hd'_le : ∀ v ∈ V, d' v ≤ d v)
    (hh : ∑ v ∈ V, (d v - d' v) ≤ h) :
    let S2 : ℝ := ∑ v ∈ V, (d v : ℝ) * ((d v : ℝ) - 1)
    let S2' : ℝ := ∑ v ∈ V, (d' v : ℝ) * ((d' v : ℝ) - 1)
    S2 - 2 * (d_max : ℝ) * (h : ℝ) ≤ S2' := by
  intro S2 S2'
  have hdiff : S2 - S2' ≤ 2 * (d_max : ℝ) * ∑ v ∈ V, ((d v - d' v : ℕ) : ℝ) := by
    simp only [S2, S2']
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have hcast : ((d v - d' v : ℕ) : ℝ) = (d v : ℝ) - (d' v : ℝ) := Nat.cast_sub (hd'_le v hv)
    rw [hcast]
    have hdv : (d v : ℝ) ≤ (d_max : ℝ) := Nat.cast_le.mpr (hd_le v hv)
    have hd'v : (d' v : ℝ) ≤ (d v : ℝ) := Nat.cast_le.mpr (hd'_le v hv)
    have hfactor :
        (d v : ℝ) * ((d v : ℝ) - 1) - (d' v : ℝ) * ((d' v : ℝ) - 1) =
          ((d v : ℝ) - (d' v : ℝ)) * ((d v : ℝ) + (d' v : ℝ) - 1) := by ring
    rw [hfactor]
    have hsum_le : (d v : ℝ) + (d' v : ℝ) - 1 ≤ 2 * (d_max : ℝ) := by linarith
    have hsub_nn : 0 ≤ (d v : ℝ) - (d' v : ℝ) := sub_nonneg.mpr hd'v
    nlinarith
  have hh_real : ∑ v ∈ V, ((d v - d' v : ℕ) : ℝ) ≤ (h : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr hh
  have hdm_nn : (0 : ℝ) ≤ 2 * (d_max : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hh_real hdm_nn
  linarith

/-- **Lemma 6.2 Step Avoidance Probability Bound:**
At any exposure step with remaining degree sum `E' > 1` (`E' ≤ E`) and `S₂ - 2 d_max h ≥ 0`,
`1 - S₂' / (E' (E' - 1)) ≤ exp(-(S₂ - 2 d_max h) / E^2)`. -/
theorem bipartite_exposure_avoidance_bound {α : Type*} (V : Finset α)
    (d d' : α → ℕ) (d_max h : ℕ)
    (hd_le : ∀ v ∈ V, d v ≤ d_max)
    (hd'_le : ∀ v ∈ V, d' v ≤ d v)
    (hh : ∑ v ∈ V, (d v - d' v) ≤ h)
    (hE' : 1 < ∑ v ∈ V, (d' v : ℝ))
    (hS2_nn : 0 ≤ (∑ v ∈ V, (d v : ℝ) * ((d v : ℝ) - 1)) - 2 * (d_max : ℝ) * (h : ℝ)) :
    let S2 : ℝ := ∑ v ∈ V, (d v : ℝ) * ((d v : ℝ) - 1)
    let S2' : ℝ := ∑ v ∈ V, (d' v : ℝ) * ((d' v : ℝ) - 1)
    let E : ℝ := ∑ v ∈ V, (d v : ℝ)
    let E' : ℝ := ∑ v ∈ V, (d' v : ℝ)
    1 - S2' / (E' * (E' - 1)) ≤ Real.exp (-(S2 - 2 * (d_max : ℝ) * (h : ℝ)) / E ^ 2) := by
  intro S2 S2' E E'
  have hS2' := bipartite_exposure_step_bound V d d' d_max h hd_le hd'_le hh
  have hE'_le_E : E' ≤ E := by
    apply Finset.sum_le_sum
    intro v hv
    exact Nat.cast_le.mpr (hd'_le v hv)
  have hE'_pos : 0 < E' := by linarith
  have hE_pos : 0 < E := by linarith
  have hdenom_pos : 0 < E' * (E' - 1) := mul_pos hE'_pos (by linarith)
  have hdenom_le : E' * (E' - 1) ≤ E ^ 2 := by nlinarith
  have hcoll :
      (S2 - 2 * (d_max : ℝ) * (h : ℝ)) / E ^ 2 ≤ S2' / (E' * (E' - 1)) := by
    calc (S2 - 2 * (d_max : ℝ) * (h : ℝ)) / E ^ 2
        ≤ (S2 - 2 * (d_max : ℝ) * (h : ℝ)) / (E' * (E' - 1)) :=
          div_le_div_of_nonneg_left hS2_nn hdenom_pos hdenom_le
      _ ≤ S2' / (E' * (E' - 1)) :=
          div_le_div_of_nonneg_right hS2' (le_of_lt hdenom_pos)
  rw [neg_div]
  have hexp := Real.add_one_le_exp (-((S2 - 2 * (d_max : ℝ) * (h : ℝ)) / E ^ 2))
  linarith

/-- **Lemma 6.3 Exact 10-Piece Simplicity-Weight Cancellation (Table 2 & eq. (6.3)):**
Substituting the typical Table 2 statistics at overlap `r = μ (1 + x)` (`a = t d / n`, `μ = t^2 / n`,
`E_IO = r d`, `E_AB = a t`, `D_1 = D_2 = (r / t) a^2 n`, `D_3 = (r / t)^2 a^2 n`,
`D_4 = a^2 n`, `P_A = P_B = t a^2`) into eq. (6.3) yields `0` identically for all `n, d, t, x`
with `n, d, t, 1 + x ≠ 0`. -/
theorem ten_piece_simplicity_cancellation (n d t x : ℝ)
    (hn : n ≠ 0) (hd : d ≠ 0) (ht : t ≠ 0) (hx : 1 + x ≠ 0) :
    let a : ℝ := t * d / n
    let μ : ℝ := t ^ 2 / n
    let r : ℝ := μ * (1 + x)
    let E_IO : ℝ := r * d
    let E_AB : ℝ := a * t
    let D_1 : ℝ := (r / t) * a ^ 2 * n
    let D_2 : ℝ := (r / t) * a ^ 2 * n
    let D_3 : ℝ := (r / t) ^ 2 * a ^ 2 * n
    let D_4 : ℝ := a ^ 2 * n
    let P_A : ℝ := t * a ^ 2
    let P_B : ℝ := t * a ^ 2
    (3 / 2 : ℝ) * a ^ 2
      - d * E_IO / (2 * n)
      - d * E_AB / n
      - D_4 / n
      + (2 * D_1 + 2 * D_2 - 2 * a * E_IO + P_A + P_B) / (2 * t)
      - (1 / 2 : ℝ) * d * D_3 / E_IO
      - P_A * P_B / (2 * E_AB ^ 2) = 0 := by
  intro a μ r E_IO E_AB D_1 D_2 D_3 D_4 P_A P_B
  have ha : a ≠ 0 := by
    simp only [a]
    exact div_ne_zero (mul_ne_zero ht hd) hn
  have hEIO : E_IO ≠ 0 := by
    simp only [E_IO, r, μ]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 2 ht) hn) hx) hd
  have hEAB : E_AB ≠ 0 := by
    simp only [E_AB]
    exact mul_ne_zero ha ht
  simp only [E_IO, E_AB, D_1, D_2, D_3, D_4, P_A, P_B, r, μ, a]
  field_simp [hn, hd, ht, hx]
  ring

/-- **Lemma 6.3 Scalar Nine-Term Cancellation Identity:**
The explicit sum of the right-hand column of Table 2 cancels identically to `0` for all `a, x ∈ ℝ`. -/
theorem ten_piece_scalar_cancellation (a x : ℝ) :
    (3 / 2 : ℝ) * a ^ 2
      - (1 / 2 : ℝ) * a ^ 2 * (1 + x)
      - a ^ 2 * (1 + x)
      - a ^ 2
      - a ^ 2
      + 2 * a ^ 2 * (1 + x)
      - (1 / 2 : ℝ) * a ^ 2 * (1 + x)
      + a ^ 2
      - (1 / 2 : ℝ) * a ^ 2 = 0 := by
  ring

end SimplicityCancel

end RandomRegular
