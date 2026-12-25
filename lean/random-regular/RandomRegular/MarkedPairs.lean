module

public import RandomRegular.StratifiedConcavity
public import Mathlib.Tactic

/-!
# Marked-Pair Stratification Concavity Core (`RandomRegular.MarkedPairs`)

Formalizes the finite algebraic and concavity core of **Lemma 3.4 (Marked pairs across four strata)**
of Paper 11:

1. **Cross-Term Cancellation & AM–GM Bound (`marked_pairs_cross_term_bound`):**
   For any finite pairing `E` of half-edges across strata `J` with stratum sizes
   `α_j = ∑_{e ∈ E} (1_{j₁(e)=j} + 1_{j₂(e)=j})` and weighted mean
   `∑_{j ∈ J} α_j ρ_j = (∑_{j ∈ J} α_j) ρ`,
   `∑_{e ∈ E} (ρ_{j₁(e)} ρ_{j₂(e)} - ρ^2) ≥ -(1/2) Δ` where `Δ = ∑_{j ∈ J} α_j (ρ_j - ρ)^2`.
2. **Four-Stratum Specialization (`marked_pairs_four_strata_bound`):**
   Explicit instantiation for `α₁–α₁`, `α₂–α₃`, `α₄–α₄` pairs.
3. **Marked-Pair Entropy & Log Pair-Weight Concavity (`marked_pairs_concavity_core`):**
   For `0 < κ ≤ 11/10`, `ρ_j, ρ ∈ [0, 1/2]`, and `τ ∈ [0, 1]`:
   - `∑_{j ∈ J} α_j KL(ρ_j ‖ κ ρ_j) - (∑_{j ∈ J} α_j) KL(ρ ‖ κ ρ) ≤ 5 (κ - 1)^2 Δ`,
   - `∑_{e ∈ E} ln(1 - (1 - τ) g_{j₁(e)} g_{j₂(e)}) - |E| ln(1 - (1 - τ) g^2)
      ≤ ((1 - τ) κ^2 / (2 (1 - (1 - τ) g^2))) Δ`.
-/

@[expose] public section

namespace RandomRegular

open Finset

section MarkedPairs

/-- Incidence sum identity: for any function `F : ι → ℝ`, summing `F (j₁ e) + F (j₂ e)` over
all pairs `e ∈ E` equals `∑ j ∈ J, α j * F j` whenever `α j` counts the endpoints in stratum `j`. -/
lemma sum_pair_endpoints {ε ι : Type*} [DecidableEq ι]
    (E : Finset ε) (J : Finset ι) (j₁ j₂ : ε → ι) (α : ι → ℝ) (F : ι → ℝ)
    (hj : ∀ e ∈ E, j₁ e ∈ J ∧ j₂ e ∈ J)
    (hα : ∀ j ∈ J, α j = ∑ e ∈ E, ((if j₁ e = j then (1 : ℝ) else 0) +
      (if j₂ e = j then (1 : ℝ) else 0))) :
    ∑ e ∈ E, (F (j₁ e) + F (j₂ e)) = ∑ j ∈ J, α j * F j := by
  calc ∑ e ∈ E, (F (j₁ e) + F (j₂ e))
      = ∑ e ∈ E, ∑ j ∈ J,
          ((if j₁ e = j then (1 : ℝ) else 0) + (if j₂ e = j then (1 : ℝ) else 0)) * F j := by
          apply Finset.sum_congr rfl
          intro e he
          have h1 : ∑ j ∈ J, (if j₁ e = j then (1 : ℝ) else 0) * F j = F (j₁ e) := by
            simp [(hj e he).1]
          have h2 : ∑ j ∈ J, (if j₂ e = j then (1 : ℝ) else 0) * F j = F (j₂ e) := by
            simp [(hj e he).2]
          rw [← h1, ← h2, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _; ring
    _ = ∑ j ∈ J, ∑ e ∈ E,
          ((if j₁ e = j then (1 : ℝ) else 0) + (if j₂ e = j then (1 : ℝ) else 0)) * F j :=
          Finset.sum_comm
    _ = ∑ j ∈ J, α j * F j := by
          apply Finset.sum_congr rfl
          intro j hjJ
          rw [← Finset.sum_mul, hα j hjJ]

/-- **Lemma 3.4 (General Pair Cross-Term Cancellation & AM–GM Bound):**
`∑_{e ∈ E} (ρ_{j₁(e)} ρ_{j₂(e)} - ρ^2) ≥ -(1/2) ∑_{j ∈ J} α_j (ρ_j - ρ)^2`. -/
theorem marked_pairs_cross_term_bound {ε ι : Type*} [DecidableEq ι]
    (E : Finset ε) (J : Finset ι) (j₁ j₂ : ε → ι) (α ρ_j : ι → ℝ) (ρ : ℝ)
    (hj : ∀ e ∈ E, j₁ e ∈ J ∧ j₂ e ∈ J)
    (hα : ∀ j ∈ J, α j = ∑ e ∈ E, ((if j₁ e = j then (1 : ℝ) else 0) +
      (if j₂ e = j then (1 : ℝ) else 0)))
    (hmean : ∑ j ∈ J, α j * ρ_j j = (∑ j ∈ J, α j) * ρ) :
    -(1 / 2 : ℝ) * ∑ j ∈ J, α j * (ρ_j j - ρ) ^ 2 ≤
      ∑ e ∈ E, (ρ_j (j₁ e) * ρ_j (j₂ e) - ρ ^ 2) := by
  have hlin : ∑ e ∈ E, ((ρ_j (j₁ e) - ρ) + (ρ_j (j₂ e) - ρ)) = 0 := by
    rw [sum_pair_endpoints E J j₁ j₂ α (fun j => ρ_j j - ρ) hj hα]
    have hsub : ∑ j ∈ J, α j * (ρ_j j - ρ) = ∑ j ∈ J, α j * ρ_j j - (∑ j ∈ J, α j) * ρ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    linarith
  have hquad : ∑ e ∈ E, ((ρ_j (j₁ e) - ρ) ^ 2 + (ρ_j (j₂ e) - ρ) ^ 2) =
      ∑ j ∈ J, α j * (ρ_j j - ρ) ^ 2 :=
    sum_pair_endpoints E J j₁ j₂ α (fun j => (ρ_j j - ρ) ^ 2) hj hα
  have hdecomp :
      ∑ e ∈ E, (ρ_j (j₁ e) * ρ_j (j₂ e) - ρ ^ 2) =
        ∑ e ∈ E, (ρ_j (j₁ e) - ρ) * (ρ_j (j₂ e) - ρ) +
          ρ * ∑ e ∈ E, ((ρ_j (j₁ e) - ρ) + (ρ_j (j₂ e) - ρ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _; ring
  rw [hdecomp, hlin, mul_zero, add_zero, ← hquad, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  nlinarith [sq_nonneg ((ρ_j (j₁ e) - ρ) + (ρ_j (j₂ e) - ρ))]

/-- **Lemma 3.4 (Four-Stratum Specialization):**
For four strata `α₁, α₂, α₃, α₄` with `m₁` pairs in `α₁–α₁`, `k'` pairs in `α₂–α₃`, and `m₄`
pairs in `α₄–α₄` satisfying `2 m₁ ρ₁ + k' ρ₂ + k' ρ₃ + 2 m₄ ρ₄ = (2 m₁ + 2 k' + 2 m₄) ρ`:
`m₁ (ρ₁^2 - ρ^2) + k' (ρ₂ ρ₃ - ρ^2) + m₄ (ρ₄^2 - ρ^2) ≥ -(1/2) Δ`. -/
theorem marked_pairs_four_strata_bound (m₁ k' m₄ ρ₁ ρ₂ ρ₃ ρ₄ ρ : ℝ)
    (hm₁ : 0 ≤ m₁) (hk' : 0 ≤ k') (hm₄ : 0 ≤ m₄)
    (hmean : 2 * m₁ * ρ₁ + k' * ρ₂ + k' * ρ₃ + 2 * m₄ * ρ₄ =
      (2 * m₁ + 2 * k' + 2 * m₄) * ρ) :
    -(1 / 2 : ℝ) * (2 * m₁ * (ρ₁ - ρ) ^ 2 + k' * (ρ₂ - ρ) ^ 2 +
        k' * (ρ₃ - ρ) ^ 2 + 2 * m₄ * (ρ₄ - ρ) ^ 2) ≤
      m₁ * (ρ₁ * ρ₁ - ρ ^ 2) + k' * (ρ₂ * ρ₃ - ρ ^ 2) + m₄ * (ρ₄ * ρ₄ - ρ ^ 2) := by
  have h1 : 0 ≤ m₁ * (ρ₁ - ρ) ^ 2 := mul_nonneg hm₁ (sq_nonneg _)
  have h2 : 0 ≤ k' * ((ρ₂ - ρ) + (ρ₃ - ρ)) ^ 2 := mul_nonneg hk' (sq_nonneg _)
  have h3 : 0 ≤ m₄ * (ρ₄ - ρ) ^ 2 := mul_nonneg hm₄ (sq_nonneg _)
  have hid :
      (m₁ * (ρ₁ * ρ₁ - ρ ^ 2) + k' * (ρ₂ * ρ₃ - ρ ^ 2) + m₄ * (ρ₄ * ρ₄ - ρ ^ 2)) -
        (-(1 / 2 : ℝ) * (2 * m₁ * (ρ₁ - ρ) ^ 2 + k' * (ρ₂ - ρ) ^ 2 +
          k' * (ρ₃ - ρ) ^ 2 + 2 * m₄ * (ρ₄ - ρ) ^ 2)) =
      2 * m₁ * (ρ₁ - ρ) ^ 2 + (1 / 2 : ℝ) * k' * ((ρ₂ - ρ) + (ρ₃ - ρ)) ^ 2 +
        2 * m₄ * (ρ₄ - ρ) ^ 2 +
        ρ * (2 * m₁ * ρ₁ + k' * ρ₂ + k' * ρ₃ + 2 * m₄ * ρ₄ - (2 * m₁ + 2 * k' + 2 * m₄) * ρ) := by
    ring
  rw [hmean, sub_self, mul_zero, add_zero] at hid
  linarith

/-- **Lemma 3.4 (`5 (κ - 1)^2 Δ` KL-Entropy Bound):**
For `0 < κ ≤ 11/10` and `ρ_j, ρ ∈ [0, 1/2]` with weighted mean `∑ α_j ρ_j = (∑ α_j) ρ`:
`∑ α_j KL(ρ_j ‖ κ ρ_j) - (∑ α_j) KL(ρ ‖ κ ρ) ≤ 5 (κ - 1)^2 ∑ α_j (ρ_j - ρ)^2`. -/
theorem marked_pairs_kl_excess {ι : Type*} (J : Finset ι) (α ρ_j : ι → ℝ) (ρ κ : ℝ)
    (hα : ∀ j ∈ J, 0 ≤ α j)
    (hρj : ∀ j ∈ J, 0 ≤ ρ_j j ∧ ρ_j j ≤ 1 / 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 11 / 10)
    (hmean : ∑ j ∈ J, α j * ρ_j j = (∑ j ∈ J, α j) * ρ) :
    ∑ j ∈ J, α j * klDiv (ρ_j j) (κ * ρ_j j) -
      (∑ j ∈ J, α j) * klDiv ρ (κ * ρ) ≤
      5 * (κ - 1) ^ 2 * ∑ j ∈ J, α j * (ρ_j j - ρ) ^ 2 := by
  apply weighted_kl_excess_of_bound J α ρ_j ρ κ (5 * (κ - 1) ^ 2) hα hρj hρ0 hρ1 hκ0 hmean
  · intro t ht
    nlinarith [ht.1, ht.2, hκ0, hκ1]
  · intro t ht
    have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
    have h1kt : (9 / 20 : ℝ) ≤ 1 - κ * t := by nlinarith [ht.1, ht.2, hκ0, hκ1]
    have hdenom : (1 / 10 : ℝ) ≤ (1 - t) * (1 - κ * t) ^ 2 := by nlinarith
    have hdenom_pos : 0 < (1 - t) * (1 - κ * t) ^ 2 := by linarith
    rw [div_le_iff₀ hdenom_pos]
    have hsq : (1 - κ) ^ 2 = (κ - 1) ^ 2 := by ring
    rw [hsq]
    nlinarith [sq_nonneg (κ - 1)]

/-- **Lemma 3.4 (Complete Marked-Pair Stratification Concavity Core):**
Combines the `5 (κ - 1)^2 Δ` KL-entropy bound and the log pair-weight concavity bound
`∑_{e ∈ E} ln(1 - (1 - τ) g_{j₁(e)} g_{j₂(e)}) - |E| ln(1 - (1 - τ) g^2)
  ≤ ((1 - τ) κ^2 / (2 (1 - (1 - τ) g^2))) Δ`. -/
theorem marked_pairs_concavity_core {ε ι : Type*} [DecidableEq ι]
    (E : Finset ε) (J : Finset ι) (j₁ j₂ : ε → ι) (α ρ_j : ι → ℝ) (ρ κ τ : ℝ)
    (hj : ∀ e ∈ E, j₁ e ∈ J ∧ j₂ e ∈ J)
    (hα : ∀ j ∈ J, α j = ∑ e ∈ E, ((if j₁ e = j then (1 : ℝ) else 0) +
      (if j₂ e = j then (1 : ℝ) else 0)))
    (hρj : ∀ j ∈ J, 0 ≤ ρ_j j ∧ ρ_j j ≤ 1 / 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 11 / 10)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hmean : ∑ j ∈ J, α j * ρ_j j = (∑ j ∈ J, α j) * ρ) :
    let Δ : ℝ := ∑ j ∈ J, α j * (ρ_j j - ρ) ^ 2
    let g : ι → ℝ := fun j => κ * ρ_j j
    let gbar : ℝ := κ * ρ
    (∑ j ∈ J, α j * klDiv (ρ_j j) (g j) - (∑ j ∈ J, α j) * klDiv ρ gbar ≤
      5 * (κ - 1) ^ 2 * Δ) ∧
    (∑ e ∈ E, Real.log (1 - (1 - τ) * g (j₁ e) * g (j₂ e)) -
      (E.card : ℝ) * Real.log (1 - (1 - τ) * gbar ^ 2) ≤
      ((1 - τ) * κ ^ 2 / (2 * (1 - (1 - τ) * gbar ^ 2))) * Δ) := by
  intro Δ g gbar
  have hα_nn : ∀ j ∈ J, 0 ≤ α j := by
    intro j hjJ
    rw [hα j hjJ]
    apply Finset.sum_nonneg
    intro e _
    split_ifs <;> norm_num
  have hkl := marked_pairs_kl_excess J α ρ_j ρ κ hα_nn hρj hρ0 hρ1 hκ0 hκ1 hmean
  have h1tg_pos : 0 < 1 - (1 - τ) * gbar ^ 2 := by
    have hgbar_le : gbar ≤ 11 / 20 := by
      change κ * ρ ≤ 11 / 20
      nlinarith
    have hgbar_nn : 0 ≤ gbar := mul_nonneg (le_of_lt hκ0) hρ0
    nlinarith
  have hpair_pos : ∀ e ∈ E, 0 < 1 - (1 - τ) * g (j₁ e) * g (j₂ e) := by
    intro e he
    have hg1_nn : 0 ≤ g (j₁ e) := mul_nonneg (le_of_lt hκ0) (hρj _ (hj e he).1).1
    have hg2_nn : 0 ≤ g (j₂ e) := mul_nonneg (le_of_lt hκ0) (hρj _ (hj e he).2).1
    have hg1_le : g (j₁ e) ≤ 11 / 20 := by
      change κ * ρ_j (j₁ e) ≤ 11 / 20; nlinarith [(hρj _ (hj e he).1).1, (hρj _ (hj e he).1).2]
    have hg2_le : g (j₂ e) ≤ 11 / 20 := by
      change κ * ρ_j (j₂ e) ≤ 11 / 20; nlinarith [(hρj _ (hj e he).2).1, (hρj _ (hj e he).2).2]
    have hprod_le : g (j₁ e) * g (j₂ e) ≤ (11 / 20 : ℝ) * (11 / 20 : ℝ) :=
      mul_le_mul hg1_le hg2_le hg2_nn (by norm_num)
    have hprod_nn : 0 ≤ g (j₁ e) * g (j₂ e) := mul_nonneg hg1_nn hg2_nn
    nlinarith
  have hlog_step :
      ∑ e ∈ E, Real.log (1 - (1 - τ) * g (j₁ e) * g (j₂ e)) -
        (E.card : ℝ) * Real.log (1 - (1 - τ) * gbar ^ 2) ≤
        -((1 - τ) * κ ^ 2 / (1 - (1 - τ) * gbar ^ 2)) *
          ∑ e ∈ E, (ρ_j (j₁ e) * ρ_j (j₂ e) - ρ ^ 2) := by
    have hsub :
        ∑ e ∈ E, Real.log (1 - (1 - τ) * g (j₁ e) * g (j₂ e)) -
          (E.card : ℝ) * Real.log (1 - (1 - τ) * gbar ^ 2) =
          ∑ e ∈ E, (Real.log (1 - (1 - τ) * g (j₁ e) * g (j₂ e)) -
            Real.log (1 - (1 - τ) * gbar ^ 2)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsub, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have hpos := hpair_pos e he
    have hrat := div_pos hpos h1tg_pos
    have hle := Real.log_le_sub_one_of_pos hrat
    rw [Real.log_div (ne_of_gt hpos) (ne_of_gt h1tg_pos)] at hle
    have halg :
        (1 - (1 - τ) * g (j₁ e) * g (j₂ e)) / (1 - (1 - τ) * gbar ^ 2) - 1 =
          -((1 - τ) * κ ^ 2 / (1 - (1 - τ) * gbar ^ 2)) *
            (ρ_j (j₁ e) * ρ_j (j₂ e) - ρ ^ 2) := by
      have hd : 1 - (1 - τ) * gbar ^ 2 ≠ 0 := ne_of_gt h1tg_pos
      rw [div_sub_one hd, neg_mul, div_mul_eq_mul_div, ← neg_div]
      congr 1
      simp only [g, gbar]
      ring
    linarith
  have hcross := marked_pairs_cross_term_bound E J j₁ j₂ α ρ_j ρ hj hα hmean
  have hcoeff_nn : 0 ≤ (1 - τ) * κ ^ 2 / (1 - (1 - τ) * gbar ^ 2) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hτ1) (sq_nonneg κ)) (le_of_lt h1tg_pos)
  have hweight :
      ∑ e ∈ E, Real.log (1 - (1 - τ) * g (j₁ e) * g (j₂ e)) -
        (E.card : ℝ) * Real.log (1 - (1 - τ) * gbar ^ 2) ≤
        ((1 - τ) * κ ^ 2 / (2 * (1 - (1 - τ) * gbar ^ 2))) * Δ := by
    have hmul := mul_le_mul_of_nonneg_left hcross hcoeff_nn
    have halg :
        ((1 - τ) * κ ^ 2 / (1 - (1 - τ) * gbar ^ 2)) * (-(1 / 2 : ℝ) * Δ) =
          -(((1 - τ) * κ ^ 2 / (2 * (1 - (1 - τ) * gbar ^ 2))) * Δ) := by
      field_simp [ne_of_gt h1tg_pos]
    linarith
  exact ⟨hkl, hweight⟩

end MarkedPairs

end RandomRegular
