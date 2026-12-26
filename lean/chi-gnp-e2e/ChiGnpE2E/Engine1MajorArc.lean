module

public import ChiGnpE2E.Engine1DoobRecursion

/-!
# Engine 1: Single-Column Tilted Moments, Variance Shift, and 3rd-Order Major-Arc Ratio

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module closes the Case 0 (`J_> = ∅`) major-arc Fourier ratio and variance-tilt cancellation
for Engine 1 on `n^{-2/3} (ln n)^2 ≤ p(n) ≤ n^{-0.14}` using pure 3rd-order `Complex.exp`
telescoping (zero `Complex.log`, zero `u`-interpolation, zero `R_6`):

1. **Part 1 — Single-Column Binomial Moment & Linear-Tilt Absorption Helpers:**
   - `binom_abs_Z_cube_le`, `binom_abs_Z_cube_kwQ_le`, `binom_abs_Z_kwQ_sq_le`
   - `binom_kwQ_recenter`, `binomPMF_mul_exp_linear`
2. **Part 2 — Single-Column Tilted Perturbation, Existence of `α*`, and Variance Shift:**
   - Likelihood ratio & TV vs `Bin(b_j, x_α)` (feeds `engine1_minor_arc_decay` verbatim).
   - Mean shift `|μ̃_j - x̃_j b_j|` and IVT existence of `α* ∈ [-2 t μ_i, 2 t μ_i]` solving
     `∑_j μ̃_j(α*) = a_i`.
   - Exact variance shift `-(1/2) log (Σ̃_i / Σ_i) ≤ -(t + γ') (x(1-x)/n_i) ∑ C(b_j, 2) + ...`.
3. **Part 3 — Zero-`Complex.log` 3rd-Order Major-Arc Ratio (`engine1_major_arc_ratio_le`):**
   - Factoring out `exp(-(1/2) Σ_i (θ')^2)` via `ũ_j(θ') := colCharFnCent ... * exp(+(1/2) σ̃_j^2 r^2 (θ')^2)`
     and telescoping `∏ ũ_j - ∏ u_j` directly with 3rd-order Bernoulli and `H_j`-tilt bounds.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

@[expose] public section

open Finset BigOperators Real Complex MeasureTheory

namespace ChiGnpE2E

/-! ### Part 1: Single-Column Binomial Moment & Linear-Tilt Absorption Helpers -/

/-- Exact 3rd absolute central moment upper bound for `Bin(b, x)`:
`E[|Y - xb|^3] ≤ 5 * (1 + √(xb)) * (b x (1 - x))`. -/
public theorem binom_abs_Z_cube_le (b : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3
      ≤ 5 * (1 + Real.sqrt (x * (b : ℝ))) * ((b : ℝ) * x * (1 - x)) := by
  set σ2 : ℝ := (b : ℝ) * x * (1 - x)
  have h1x0 : 0 ≤ 1 - x := by linarith
  have hσ2_nn : 0 ≤ σ2 := by dsimp only [σ2]; positivity
  have hpmf_nn : ∀ m, 0 ≤ binomPMF b x m := fun m => by unfold binomPMF; positivity
  rcases le_or_gt σ2 1 with hsmall | hbig
  · have hpt : ∀ m ∈ range (b + 1),
        binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3
          ≤ binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2
            + binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 4 := fun m _ => by
      set z : ℝ := |(m : ℝ) - x * (b : ℝ)|
      have hz0 : 0 ≤ z := abs_nonneg _
      have hz2 : ((m : ℝ) - x * (b : ℝ)) ^ 2 = z ^ 2 := (sq_abs _).symm
      have hz4 : ((m : ℝ) - x * (b : ℝ)) ^ 4 = z ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [hz2, hz4]
      have hineq : z ^ 3 ≤ z ^ 2 + z ^ 4 := by
        nlinarith only [sq_nonneg (z * (z - 1)), hz0, sq_nonneg z]
      have hmul := mul_le_mul_of_nonneg_left hineq (hpmf_nn m)
      linarith only [hmul]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, binom_central_pow_2] at hsum
    have h4 := binom_central_pow_4_le b hx0 hx1
    dsimp only at h4
    have hsq_le : σ2 ^ 2 ≤ σ2 := by nlinarith only [hσ2_nn, hsmall]
    have hsqrt_nn : 0 ≤ Real.sqrt (x * (b : ℝ)) := Real.sqrt_nonneg _
    nlinarith only [hsum, h4, hsq_le, hσ2_nn, hsqrt_nn]
  · -- Cauchy–Schwarz: `(∑ p |z|^3)^2 ≤ (∑ p z^2)(∑ p z^4) ≤ σ2 * (3 σ2^2 + σ2) ≤ 4 σ2^3`
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range (b + 1))
      (fun m => Real.sqrt (binomPMF b x m) * |(m : ℝ) - x * (b : ℝ)|)
      (fun m => Real.sqrt (binomPMF b x m) * ((m : ℝ) - x * (b : ℝ)) ^ 2)
    have hlhs : ∑ m ∈ range (b + 1),
        (Real.sqrt (binomPMF b x m) * |(m : ℝ) - x * (b : ℝ)|)
          * (Real.sqrt (binomPMF b x m) * ((m : ℝ) - x * (b : ℝ)) ^ 2)
        = ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsq := Real.mul_self_sqrt (hpmf_nn m)
      have hz2 : ((m : ℝ) - x * (b : ℝ)) ^ 2 = |(m : ℝ) - x * (b : ℝ)| ^ 2 := (sq_abs _).symm
      rw [hz2]
      calc (Real.sqrt (binomPMF b x m) * |(m : ℝ) - x * (b : ℝ)|)
            * (Real.sqrt (binomPMF b x m) * |(m : ℝ) - x * (b : ℝ)| ^ 2)
          = (Real.sqrt (binomPMF b x m) * Real.sqrt (binomPMF b x m)) * |(m : ℝ) - x * (b : ℝ)| ^ 3 := by ring
        _ = binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3 := by rw [hsq]
    have hr1 : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * |(m : ℝ) - x * (b : ℝ)|) ^ 2 = σ2 := by
      have heq : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * |(m : ℝ) - x * (b : ℝ)|) ^ 2
          = ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_pow, Real.sq_sqrt (hpmf_nn m), sq_abs]
      rw [heq, binom_central_pow_2]
    have hr2 : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * ((m : ℝ) - x * (b : ℝ)) ^ 2) ^ 2
        ≤ 3 * σ2 ^ 2 + σ2 := by
      have heq : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * ((m : ℝ) - x * (b : ℝ)) ^ 2) ^ 2
          = ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 4 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_pow, Real.sq_sqrt (hpmf_nn m)]; ring
      rw [heq]; exact binom_central_pow_4_le b hx0 hx1
    rw [hlhs, hr1] at hcs
    have h4le : 3 * σ2 ^ 2 + σ2 ≤ 4 * σ2 ^ 2 := by nlinarith only [hbig]
    have hsq_le : (∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3) ^ 2
        ≤ (2 * Real.sqrt (x * (b : ℝ)) * σ2) ^ 2 := by
      have hσ_xb : σ2 ≤ x * (b : ℝ) := by
        dsimp only [σ2]
        have hxb : 0 ≤ (b : ℝ) * x := mul_nonneg (Nat.cast_nonneg b) hx0
        nlinarith only [hxb, hx0, hx1]
      have hsq_rhs : (2 * Real.sqrt (x * (b : ℝ)) * σ2) ^ 2 = 4 * (x * (b : ℝ)) * σ2 ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hsq_rhs]
      nlinarith only [hcs, hr2, h4le, hσ_xb, hσ2_nn, sq_nonneg σ2]
    have hsum_nn : 0 ≤ ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3 :=
      Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_nn m) (pow_nonneg (abs_nonneg _) 3)
    have hlin : ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3
        ≤ 2 * Real.sqrt (x * (b : ℝ)) * σ2 := by
      nlinarith only [hsq_le, hsum_nn, (show 0 ≤ 2 * Real.sqrt (x * (b : ℝ)) * σ2 by positivity)]
    have hsqrt_nn : 0 ≤ Real.sqrt (x * (b : ℝ)) := Real.sqrt_nonneg _
    nlinarith only [hlin, hσ2_nn, hsqrt_nn]

/-- Uniform sparse/dense bound on `E_{Bin(b, x)}[|Y - xb|^3 * |kwQ b x Y|]` for `x ∈ [0, 4/5]`:
`∑ m, binomPMF b x m * |m - x b|^3 * |kwQ b x m| ≤ 500 * (x b) * (1 + √(x b)) * (b x (1 - x))`. -/
public theorem binom_abs_Z_cube_kwQ_le (b : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx45 : x ≤ 4 / 5) :
    ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3 * |kwQ b x m|
      ≤ 500 * (x * (b : ℝ)) * (1 + Real.sqrt (x * (b : ℝ))) * ((b : ℝ) * x * (1 - x)) := by
  have hx1 : x ≤ 1 := by linarith
  have h1x5 : 1 / 5 ≤ 1 - x := by linarith
  have hpmf_nn : ∀ m, 0 ≤ binomPMF b x m := fun m => by unfold binomPMF; positivity
  by_cases hb2 : b ≤ 1
  · have hzero : ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3 * |kwQ b x m| = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hq0 : kwQ b x m = 0 := by
        unfold kwQ; interval_cases b <;> interval_cases m <;> (simp only [Nat.cast_zero, Nat.cast_one]; ring)
      simp [hq0]
    rw [hzero]; positivity
  · push Not at hb2
    have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    set μ : ℝ := x * (b : ℝ)
    set σ2 : ℝ := (b : ℝ) * x * (1 - x)
    have hμ_nn : 0 ≤ μ := by dsimp only [μ]; positivity
    have hσ2_nn : 0 ≤ σ2 := by dsimp only [σ2]; positivity
    have hσ2_ge : μ / 5 ≤ σ2 := by dsimp only [μ, σ2]; nlinarith only [h1x5, hμ_nn]
    have hσ2_le : σ2 ≤ μ := by dsimp only [μ, σ2]; nlinarith only [hx0, hx1, hμ_nn]
    rcases le_or_gt μ 1 with hsparse | hdense
    · -- Sparse (`μ ≤ 1`): split `m = 0`, `m = 1`, `m ≥ 2`!
      have hsplit : ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - μ| ^ 3 * |kwQ b x m|
          = binomPMF b x 0 * |(0 : ℝ) - μ| ^ 3 * |kwQ b x 0|
            + binomPMF b x 1 * |(1 : ℝ) - μ| ^ 3 * |kwQ b x 1|
            + ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * |(m : ℝ) - μ| ^ 3 * |kwQ b x m| := by
        have h01 := Finset.sum_filter_add_sum_filter_not (range (b + 1)) (fun m => m < 2)
          (fun m => binomPMF b x m * |(m : ℝ) - μ| ^ 3 * |kwQ b x m|)
        have hnot : (range (b + 1)).filter (fun m => ¬ m < 2) = (range (b + 1)).filter (fun m => 2 ≤ m) := by
          ext m; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
        rw [← h01, hnot]; congr 1
        have hset : (range (b + 1)).filter (fun m => m < 2) = {0, 1} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hset, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
        simp only [Nat.cast_zero, Nat.cast_one]
      rw [hsplit]
      -- `m = 0`:
      have ht0 : binomPMF b x 0 * |(0 : ℝ) - μ| ^ 3 * |kwQ b x 0| ≤ μ ^ 2 := by
        have hq0 : kwQ b x 0 = x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) := by unfold kwQ; simp; ring
        have hq0_le : |kwQ b x 0| ≤ μ ^ 2 := by
          have hb1_nn : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) := by nlinarith only [hb_ge2]
          rw [hq0, abs_of_nonneg (by rw [mul_assoc]; exact mul_nonneg (sq_nonneg x) hb1_nn)]
          have hb2_le : (b : ℝ) * ((b : ℝ) - 1) ≤ (b : ℝ) ^ 2 := by nlinarith only [hb_ge2]
          have hmul := mul_le_mul_of_nonneg_left hb2_le (sq_nonneg x)
          dsimp only [μ]; linarith only [hmul, show x ^ 2 * ((b : ℝ) * ((b : ℝ) - 1)) = x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) by ring,
            show x ^ 2 * (b : ℝ) ^ 2 = (x * (b : ℝ)) ^ 2 by ring]
        have hp0 : binomPMF b x 0 ≤ 1 := by
          unfold binomPMF; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
          exact pow_le_one₀ (by linarith) (by linarith)
        have hz0 : |(0 : ℝ) - μ| ^ 3 ≤ 1 := by
          rw [zero_sub, abs_neg, abs_of_nonneg hμ_nn]; exact pow_le_one₀ hμ_nn hsparse
        have h1 : binomPMF b x 0 * |(0 : ℝ) - μ| ^ 3 ≤ 1 := by nlinarith only [hp0, hz0, hpmf_nn 0]
        nlinarith only [h1, hq0_le, abs_nonneg (kwQ b x 0), hpmf_nn 0]
      -- `m = 1`:
      have ht1 : binomPMF b x 1 * |(1 : ℝ) - μ| ^ 3 * |kwQ b x 1| ≤ 2 * μ ^ 2 := by
        have hp1 : binomPMF b x 1 ≤ μ := by
          unfold binomPMF; simp only [Nat.choose_one_right, pow_one]
          have hpow : (1 - x) ^ (b - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          dsimp only [μ]; nlinarith only [hpow, hμ_nn]
        have hz1 : |(1 : ℝ) - μ| ^ 3 ≤ 1 := by
          rw [abs_of_nonneg (by linarith)]; exact pow_le_one₀ (by linarith) (by linarith)
        have hq1 : |kwQ b x 1| ≤ 2 * μ := by
          have hid : kwQ b x 1 = x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) - 2 * x * ((b : ℝ) - 1) := by
            unfold kwQ; simp; ring
          rw [hid, abs_le]
          have hb1_nn : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) := by nlinarith only [hb_ge2]
          have ha : 0 ≤ x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) := by rw [mul_assoc]; exact mul_nonneg (sq_nonneg x) hb1_nn
          have hb : x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) ≤ μ ^ 2 := by
            have hb2_le : (b : ℝ) * ((b : ℝ) - 1) ≤ (b : ℝ) ^ 2 := by nlinarith only [hb_ge2]
            have hmul := mul_le_mul_of_nonneg_left hb2_le (sq_nonneg x)
            dsimp only [μ]; linarith only [hmul, show x ^ 2 * ((b : ℝ) * ((b : ℝ) - 1)) = x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) by ring,
              show x ^ 2 * (b : ℝ) ^ 2 = (x * (b : ℝ)) ^ 2 by ring]
          have hc : 0 ≤ 2 * x * ((b : ℝ) - 1) := by nlinarith only [hx0, hb_ge2]
          have hd : 2 * x * ((b : ℝ) - 1) ≤ 2 * μ := by dsimp only [μ]; nlinarith only [hx0, hb_ge2]
          constructor <;> nlinarith only [ha, hb, hc, hd, hμ_nn, hsparse]
        have h1 : binomPMF b x 1 * |(1 : ℝ) - μ| ^ 3 ≤ μ := by
          nlinarith only [hp1, hz1, hpmf_nn 1, pow_nonneg (abs_nonneg ((1 : ℝ) - μ)) 3]
        nlinarith only [h1, hq1, abs_nonneg (kwQ b x 1), hpmf_nn 1, hμ_nn]
      -- `m ≥ 2`: `|m - μ| ≤ m`, `|kwQ b x m| ≤ m^2`, so `|m - μ|^3 |kwQ| ≤ m^5 ≤ falling(m,5) + 10 f4 + 25 f3 + 16 f2`!
      have ht2 : ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * |(m : ℝ) - μ| ^ 3 * |kwQ b x m|
          ≤ 52 * μ ^ 2 := by
        have hpt : ∀ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m),
            binomPMF b x m * |(m : ℝ) - μ| ^ 3 * |kwQ b x m|
              ≤ binomPMF b x m * (fallingReal (m : ℝ) 5 + 10 * fallingReal (m : ℝ) 4
                  + 25 * fallingReal (m : ℝ) 3 + 16 * fallingReal (m : ℝ) 2) := fun m hm => by
          have hm2 : 2 ≤ m := (Finset.mem_filter.mp hm).2
          have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          have hz_le : |(m : ℝ) - μ| ≤ (m : ℝ) := by
            rw [abs_of_nonneg (by linarith only [hmR, hsparse])]; linarith only [hμ_nn]
          have hq_le : |kwQ b x m| ≤ (m : ℝ) ^ 2 := by
            have hid : kwQ b x m = (m : ℝ) * ((m : ℝ) - 1) - 2 * x * ((b : ℝ) - 1) * (m : ℝ)
                + x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) := by unfold kwQ; ring
            rw [hid, abs_le]
            have hb1_nn : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) := by nlinarith only [hb_ge2]
            have ha : 0 ≤ x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) := by rw [mul_assoc]; exact mul_nonneg (sq_nonneg x) hb1_nn
            have hb : x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) ≤ 1 := by
              have hb2_le : (b : ℝ) * ((b : ℝ) - 1) ≤ (b : ℝ) ^ 2 := by nlinarith only [hb_ge2]
              have hmul := mul_le_mul_of_nonneg_left hb2_le (sq_nonneg x)
              have h1 : x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) ≤ μ ^ 2 := by
                dsimp only [μ]; linarith only [hmul, show x ^ 2 * ((b : ℝ) * ((b : ℝ) - 1)) = x ^ 2 * (b : ℝ) * ((b : ℝ) - 1) by ring,
                  show x ^ 2 * (b : ℝ) ^ 2 = (x * (b : ℝ)) ^ 2 by ring]
              nlinarith only [h1, hsparse, hμ_nn]
            have hc : 0 ≤ 2 * x * ((b : ℝ) - 1) * (m : ℝ) := by
              have hxb1 : 0 ≤ 2 * x * ((b : ℝ) - 1) := by nlinarith only [hx0, hb_ge2]
              exact mul_nonneg hxb1 (by linarith only [hmR])
            have hd : 2 * x * ((b : ℝ) - 1) * (m : ℝ) ≤ 2 * (m : ℝ) := by
              have h1 : x * ((b : ℝ) - 1) ≤ μ := by dsimp only [μ]; nlinarith only [hx0]
              nlinarith only [h1, hsparse, hmR]
            constructor <;> nlinarith only [ha, hb, hc, hd, hmR]
          have hprod : |(m : ℝ) - μ| ^ 3 * |kwQ b x m| ≤ (m : ℝ) ^ 5 := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) hz_le 3
            have h2 := mul_le_mul h1 hq_le (abs_nonneg _) (by positivity)
            linarith only [h2, show (m : ℝ) ^ 3 * (m : ℝ) ^ 2 = (m : ℝ) ^ 5 by ring]
          have hm5 : (m : ℝ) ^ 5 ≤ fallingReal (m : ℝ) 5 + 10 * fallingReal (m : ℝ) 4
              + 25 * fallingReal (m : ℝ) 3 + 16 * fallingReal (m : ℝ) 2 := by
            simp only [fallingReal, mul_one]
            nlinarith only [hmR]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_trans hprod hm5) (hpmf_nn m)
        have hfall_nn : ∀ r : ℕ, ∀ m : ℕ, 0 ≤ fallingReal (m : ℝ) r := fun r m => by
          induction r generalizing m with
          | zero => simp [fallingReal]
          | succ r ih =>
            simp only [fallingReal]
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · simp
            · have hm1 : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hmpos, Nat.cast_one]
              rw [hm1]; exact mul_nonneg (Nat.cast_nonneg m) (ih (m - 1))
        calc ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * |(m : ℝ) - μ| ^ 3 * |kwQ b x m|
            ≤ ∑ m ∈ (range (b + 1)).filter (fun m => 2 ≤ m), binomPMF b x m * (fallingReal (m : ℝ) 5
                + 10 * fallingReal (m : ℝ) 4 + 25 * fallingReal (m : ℝ) 3 + 16 * fallingReal (m : ℝ) 2) :=
              Finset.sum_le_sum hpt
          _ ≤ ∑ m ∈ range (b + 1), binomPMF b x m * (fallingReal (m : ℝ) 5
                + 10 * fallingReal (m : ℝ) 4 + 25 * fallingReal (m : ℝ) 3 + 16 * fallingReal (m : ℝ) 2) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => ?_
              exact mul_nonneg (hpmf_nn m) (by linarith only [hfall_nn 5 m, hfall_nn 4 m, hfall_nn 3 m, hfall_nn 2 m])
          _ = fallingReal (b : ℝ) 5 * x ^ 5 + 10 * (fallingReal (b : ℝ) 4 * x ^ 4)
                + 25 * (fallingReal (b : ℝ) 3 * x ^ 3) + 16 * (fallingReal (b : ℝ) 2 * x ^ 2) := by
              have hsp : ∀ m : ℕ, binomPMF b x m * (fallingReal (m : ℝ) 5 + 10 * fallingReal (m : ℝ) 4
                  + 25 * fallingReal (m : ℝ) 3 + 16 * fallingReal (m : ℝ) 2)
                = binomPMF b x m * fallingReal (m : ℝ) 5 + 10 * (binomPMF b x m * fallingReal (m : ℝ) 4)
                  + 25 * (binomPMF b x m * fallingReal (m : ℝ) 3) + 16 * (binomPMF b x m * fallingReal (m : ℝ) 2) :=
                fun m => by ring
              simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, binom_falling_moment]
          _ ≤ μ ^ 5 + 10 * μ ^ 4 + 25 * μ ^ 3 + 16 * μ ^ 2 := by
              have hfb : ∀ r : ℕ, fallingReal (b : ℝ) r ≤ (b : ℝ) ^ r := fun r => by
                have hgen : ∀ k : ℕ, ∀ n : ℕ, fallingReal (n : ℝ) k ≤ (n : ℝ) ^ k := fun k => by
                  induction k with
                  | zero => intro n; simp [fallingReal]
                  | succ k ih =>
                    intro n; simp only [fallingReal]
                    rcases Nat.eq_zero_or_pos n with rfl | hnpos
                    · simp [pow_succ]
                    · have h1 : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hnpos, Nat.cast_one]
                      rw [h1, pow_succ']
                      have h2 : fallingReal ((n - 1 : ℕ) : ℝ) k ≤ ((n - 1 : ℕ) : ℝ) ^ k := ih (n - 1)
                      have h3 : ((n - 1 : ℕ) : ℝ) ^ k ≤ (n : ℝ) ^ k :=
                        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) k
                      exact mul_le_mul_of_nonneg_left (le_trans h2 h3) (Nat.cast_nonneg n)
                exact hgen r b
              have h5 : fallingReal (b : ℝ) 5 * x ^ 5 ≤ μ ^ 5 := by
                have := mul_le_mul_of_nonneg_right (hfb 5) (pow_nonneg hx0 5)
                dsimp only [μ]; linarith only [this, show (b : ℝ) ^ 5 * x ^ 5 = (x * (b : ℝ)) ^ 5 by ring]
              have h4 : fallingReal (b : ℝ) 4 * x ^ 4 ≤ μ ^ 4 := by
                have := mul_le_mul_of_nonneg_right (hfb 4) (pow_nonneg hx0 4)
                dsimp only [μ]; linarith only [this, show (b : ℝ) ^ 4 * x ^ 4 = (x * (b : ℝ)) ^ 4 by ring]
              have h3 : fallingReal (b : ℝ) 3 * x ^ 3 ≤ μ ^ 3 := by
                have := mul_le_mul_of_nonneg_right (hfb 3) (pow_nonneg hx0 3)
                dsimp only [μ]; linarith only [this, show (b : ℝ) ^ 3 * x ^ 3 = (x * (b : ℝ)) ^ 3 by ring]
              have h2 : fallingReal (b : ℝ) 2 * x ^ 2 ≤ μ ^ 2 := by
                have := mul_le_mul_of_nonneg_right (hfb 2) (pow_nonneg hx0 2)
                dsimp only [μ]; linarith only [this, show (b : ℝ) ^ 2 * x ^ 2 = (x * (b : ℝ)) ^ 2 by ring]
              linarith only [h5, h4, h3, h2]
          _ ≤ 52 * μ ^ 2 := by
              have h3 : μ ^ 3 ≤ μ ^ 2 := by nlinarith only [hμ_nn, hsparse, sq_nonneg μ]
              have h4 : μ ^ 4 ≤ μ ^ 2 := by nlinarith only [h3, hμ_nn, hsparse]
              have h5 : μ ^ 5 ≤ μ ^ 2 := by nlinarith only [h4, hμ_nn, hsparse]
              linarith only [h3, h4, h5]
      have htot : μ ^ 2 + 2 * μ ^ 2 + 52 * μ ^ 2 = 55 * μ ^ 2 := by ring
      have hsqrt_nn : 0 ≤ Real.sqrt μ := Real.sqrt_nonneg μ
      have h55 : 55 * μ ^ 2 ≤ 275 * μ * σ2 := by nlinarith only [hσ2_ge, hμ_nn]
      nlinarith only [ht0, ht1, ht2, htot, h55, hμ_nn, hσ2_nn, hsqrt_nn]
    · -- Dense (`μ > 1`): Cauchy–Schwarz with `E[Z^6]` and `E[Q^2]`!
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range (b + 1))
        (fun m => Real.sqrt (binomPMF b x m) * |(m : ℝ) - μ| ^ 3)
        (fun m => Real.sqrt (binomPMF b x m) * |kwQ b x m|)
      have hlhs : ∑ m ∈ range (b + 1),
          (Real.sqrt (binomPMF b x m) * |(m : ℝ) - μ| ^ 3)
            * (Real.sqrt (binomPMF b x m) * |kwQ b x m|)
          = ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - μ| ^ 3 * |kwQ b x m| := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hsq := Real.mul_self_sqrt (hpmf_nn m)
        calc (Real.sqrt (binomPMF b x m) * |(m : ℝ) - μ| ^ 3) * (Real.sqrt (binomPMF b x m) * |kwQ b x m|)
            = (Real.sqrt (binomPMF b x m) * Real.sqrt (binomPMF b x m)) * |(m : ℝ) - μ| ^ 3 * |kwQ b x m| := by ring
          _ = binomPMF b x m * |(m : ℝ) - μ| ^ 3 * |kwQ b x m| := by rw [hsq]
      have hr1 : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * |(m : ℝ) - μ| ^ 3) ^ 2
          ≤ 15 * σ2 ^ 3 + 25 * σ2 ^ 2 + σ2 := by
        have heq : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * |(m : ℝ) - μ| ^ 3) ^ 2
            = ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - μ) ^ 6 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_pow, Real.sq_sqrt (hpmf_nn m),
              show (|(m : ℝ) - μ| ^ 3) ^ 2 = ((m : ℝ) - μ) ^ 6 by
                rw [← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, sq_abs]; ring]
        rw [heq]; exact binom_central_pow_6_le b hx0 hx1
      have hr2 : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * |kwQ b x m|) ^ 2 ≤ 2 * σ2 ^ 2 := by
        have heq : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * |kwQ b x m|) ^ 2
            = ∑ m ∈ range (b + 1), binomPMF b x m * (kwQ b x m) ^ 2 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_pow, Real.sq_sqrt (hpmf_nn m), sq_abs]
        rw [heq, binom_var_Q_exact]
        dsimp only [σ2]
        have h1 : (b : ℝ) * ((b : ℝ) - 1) / 2 ≤ (b : ℝ) ^ 2 / 2 := by nlinarith only [hb_ge2]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * x ^ 2 * (1 - x) ^ 2 by positivity)
        linarith only [h2, show 4 * x ^ 2 * (1 - x) ^ 2 * ((b : ℝ) ^ 2 / 2) = 2 * ((b : ℝ) * x * (1 - x)) ^ 2 by ring]
      rw [hlhs] at hcs
      have hσ_15 : 1 / 5 < σ2 := by linarith only [hσ2_ge, hdense]
      have h165 : 15 * σ2 ^ 3 + 25 * σ2 ^ 2 + σ2 ≤ 165 * σ2 ^ 3 := by
        have h1 : σ2 ^ 2 ≤ 5 * σ2 ^ 3 := by nlinarith only [hσ_15, sq_nonneg σ2]
        have h2 : σ2 ≤ 25 * σ2 ^ 3 := by nlinarith only [hσ_15, h1]
        linarith only [h1, h2]
      have hsq_le : (∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - μ| ^ 3 * |kwQ b x m|) ^ 2
          ≤ (20 * μ * Real.sqrt μ * σ2) ^ 2 := by
        have hrhs : (20 * μ * Real.sqrt μ * σ2) ^ 2 = 400 * μ ^ 3 * σ2 ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hμ_nn]; ring
        rw [hrhs]
        have hσ3 : σ2 ^ 3 ≤ μ ^ 3 := pow_le_pow_left₀ hσ2_nn hσ2_le 3
        have hr1_nn : 0 ≤ ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * |(m : ℝ) - μ| ^ 3) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hprod := mul_le_mul (le_trans hr1 h165) hr2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        have h330 : 165 * σ2 ^ 3 * (2 * σ2 ^ 2) = 330 * σ2 ^ 3 * σ2 ^ 2 := by ring
        nlinarith only [hcs, hprod, h330, hσ3, sq_nonneg σ2, pow_nonneg hμ_nn 3]
      have hsum_nn : 0 ≤ ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - μ| ^ 3 * |kwQ b x m| :=
        Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (hpmf_nn m) (pow_nonneg (abs_nonneg _) 3)) (abs_nonneg _)
      have hlin : ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - μ| ^ 3 * |kwQ b x m|
          ≤ 20 * μ * Real.sqrt μ * σ2 := by
        nlinarith only [hsq_le, hsum_nn, (show 0 ≤ 20 * μ * Real.sqrt μ * σ2 by positivity)]
      have hsqrt_nn : 0 ≤ Real.sqrt μ := Real.sqrt_nonneg μ
      have hμσ : 0 ≤ μ * σ2 := mul_nonneg hμ_nn hσ2_nn
      nlinarith only [hlin, hμσ, hsqrt_nn]

/-- Uniform sparse/dense bound on `E_{Bin(b, x)}[|Y - xb| * (kwQ b x Y)^2]` via Cauchy–Schwarz
from `binom_Zsq_kwQsq_le` and `binom_var_Q_exact`. -/
public theorem binom_abs_Z_kwQ_sq_le (b : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx45 : x ≤ 4 / 5) :
    ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| * (kwQ b x m) ^ 2
      ≤ 300 * Real.sqrt (1 + x * (b : ℝ)) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
  have hx1 : x ≤ 1 := by linarith
  have hpmf_nn : ∀ m, 0 ≤ binomPMF b x m := fun m => by unfold binomPMF; positivity
  set μ : ℝ := x * (b : ℝ)
  set C0 : ℝ := x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)
  have hμ_nn : 0 ≤ μ := by dsimp only [μ]; positivity
  have hC0_nn : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range (b + 1))
    (fun m => Real.sqrt (binomPMF b x m) * |(m : ℝ) - μ| * |kwQ b x m|)
    (fun m => Real.sqrt (binomPMF b x m) * |kwQ b x m|)
  have hlhs : ∑ m ∈ range (b + 1),
      (Real.sqrt (binomPMF b x m) * |(m : ℝ) - μ| * |kwQ b x m|)
        * (Real.sqrt (binomPMF b x m) * |kwQ b x m|)
      = ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - μ| * (kwQ b x m) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsq := Real.mul_self_sqrt (hpmf_nn m)
    have hq2 : |kwQ b x m| * |kwQ b x m| = (kwQ b x m) ^ 2 := by rw [← sq, sq_abs]
    calc (Real.sqrt (binomPMF b x m) * |(m : ℝ) - μ| * |kwQ b x m|) * (Real.sqrt (binomPMF b x m) * |kwQ b x m|)
        = (Real.sqrt (binomPMF b x m) * Real.sqrt (binomPMF b x m)) * |(m : ℝ) - μ| * (|kwQ b x m| * |kwQ b x m|) := by ring
      _ = binomPMF b x m * |(m : ℝ) - μ| * (kwQ b x m) ^ 2 := by rw [hsq, hq2]
  have hr1 : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * |(m : ℝ) - μ| * |kwQ b x m|) ^ 2
      ≤ 15000 * (1 + μ) * C0 := by
    have heq : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * |(m : ℝ) - μ| * |kwQ b x m|) ^ 2
        = ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - μ) ^ 2 * (kwQ b x m) ^ 2 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (hpmf_nn m), sq_abs, sq_abs]
    rw [heq]
    have h := binom_Zsq_kwQsq_le b hx0 hx45
    dsimp only [μ, C0]; linarith only [h,
      show 15000 * (1 + x * (b : ℝ)) * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
          = 15000 * (1 + x * (b : ℝ)) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by ring]
  have hr2 : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * |kwQ b x m|) ^ 2 = 4 * C0 := by
    have heq : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x m) * |kwQ b x m|) ^ 2
        = ∑ m ∈ range (b + 1), binomPMF b x m * (kwQ b x m) ^ 2 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, Real.sq_sqrt (hpmf_nn m), sq_abs]
    rw [heq, binom_var_Q_exact, ← choose_two_cast]; dsimp only [C0]; ring
  rw [hlhs, hr2] at hcs
  have hsq_le : (∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - μ| * (kwQ b x m) ^ 2) ^ 2
      ≤ (300 * Real.sqrt (1 + μ) * C0) ^ 2 := by
    have hrhs : (300 * Real.sqrt (1 + μ) * C0) ^ 2 = 90000 * (1 + μ) * C0 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hμ_nn])]; ring
    rw [hrhs]
    have h1 := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ 4 * C0 by positivity)
    nlinarith only [hcs, h1, hμ_nn, sq_nonneg C0]
  have hsum_nn : 0 ≤ ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - μ| * (kwQ b x m) ^ 2 :=
    Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (hpmf_nn m) (abs_nonneg _)) (sq_nonneg _)
  have hlin : ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - μ| * (kwQ b x m) ^ 2
      ≤ 300 * Real.sqrt (1 + μ) * C0 := by
    nlinarith only [hsq_le, hsum_nn, (show 0 ≤ 300 * Real.sqrt (1 + μ) * C0 by positivity)]
  dsimp only [μ, C0] at hlin
  linarith only [hlin, show 300 * Real.sqrt (1 + x * (b : ℝ)) * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ))
      = 300 * Real.sqrt (1 + x * (b : ℝ)) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) by ring]

/-- Exact recentering identity for the second orthogonal Krawtchouk polynomial `kwQ`. -/
public theorem binom_kwQ_recenter (b : ℕ) (x x' : ℝ) (m : ℕ) :
    kwQ b x m
      = kwQ b x' m
        + 2 * (x' - x) * ((b : ℝ) - 1) * ((m : ℝ) - x' * (b : ℝ))
        + (x' - x) ^ 2 * (b : ℝ) * ((b : ℝ) - 1) := by
  unfold kwQ; ring

/-- Exact linear-tilt absorption for `Bin(b, x)`:
multiplying `binomPMF b x m` by `exp(c * m)` produces `(1 - x + x * exp c)^b * binomPMF b x' m`
with `x' = x * exp c / (1 - x + x * exp c)`, and sharp first/second-order perturbation bounds on
`x' - x` when `|c| ≤ 1 / 2`. -/
public theorem binomPMF_mul_exp_linear (b : ℕ) {x c : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let D : ℝ := 1 - x + x * Real.exp c
    let x' : ℝ := x * Real.exp c / D
    0 < D ∧ 0 < x' ∧ x' < 1 ∧ 1 - x' = (1 - x) / D
    ∧ (∀ m ≤ b, binomPMF b x m * Real.exp (c * (m : ℝ)) = D ^ b * binomPMF b x' m)
    ∧ x' - x = x * (1 - x) * (Real.exp c - 1) / D
    ∧ (|c| ≤ 1 / 2 → |x' - x| ≤ 4 * |c| * x * (1 - x))
    ∧ (|c| ≤ 1 / 2 → |(x' - x) - c * x * (1 - x)| ≤ 6 * c ^ 2 * x * (1 - x)) := by
  intro D x'
  have h1x : 0 < 1 - x := by linarith
  have he_pos : 0 < Real.exp c := Real.exp_pos c
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hx'_pos : 0 < x' := div_pos (mul_pos hx0 he_pos) hD_pos
  have h1x'_eq : 1 - x' = (1 - x) / D := by
    dsimp only [x', D]; field_simp [hD_pos.ne']; ring
  have hx'_lt1 : x' < 1 := by
    have : 0 < 1 - x' := by rw [h1x'_eq]; positivity
    linarith
  have hpmf : ∀ m ≤ b, binomPMF b x m * Real.exp (c * (m : ℝ)) = D ^ b * binomPMF b x' m := fun m hmb => by
    unfold binomPMF
    rw [h1x'_eq, show x' = (x * Real.exp c) / D from rfl, div_pow, div_pow, mul_pow,
        ← Real.exp_natCast_mul, mul_comm (m : ℝ) c]
    have hDpow : D ^ b = D ^ m * D ^ (b - m) := by rw [← pow_add, Nat.add_sub_of_le hmb]
    rw [hDpow]
    field_simp [hD_pos.ne']
  have hdiff_eq : x' - x = x * (1 - x) * (Real.exp c - 1) / D := by
    dsimp only [x', D]; field_simp [hD_pos.ne']; ring
  have hpert : |c| ≤ 1 / 2 → |(x' - x) - c * x * (1 - x)| ≤ 6 * c ^ 2 * x * (1 - x) := fun hc => by
    have hrem := abs_exp_sub_one_sub_le hc
    have hexp_1 : |Real.exp c - 1| ≤ 2 * |c| := by
      have h1 : |Real.exp c - 1| ≤ |Real.exp c - 1 - c| + |c| := by
        simpa [sub_add_cancel] using abs_add_le (Real.exp c - 1 - c) c
      have hc2 : c ^ 2 ≤ |c| := by rw [← sq_abs c]; nlinarith only [hc, abs_nonneg c]
      linarith only [h1, hrem, hc2]
    have hD_ge : 1 / 2 ≤ D := by
      dsimp only [D]
      have he_lo : 1 / 2 ≤ Real.exp c := by
        have hc_lo : -(1 / 2 : ℝ) ≤ c := (abs_le.mp hc).1
        linarith only [Real.add_one_le_exp c, hc_lo]
      nlinarith only [he_lo, hx0, hx1]
    have hrew : (x' - x) - c * x * (1 - x)
        = x * (1 - x) * (((Real.exp c - 1 - c) - c * x * (Real.exp c - 1)) / D) := by
      rw [hdiff_eq]; dsimp only [D]; field_simp [hD_pos.ne']; ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos hx0, abs_of_pos h1x, abs_div, abs_of_pos hD_pos]
    have hnum : |(Real.exp c - 1 - c) - c * x * (Real.exp c - 1)| ≤ 3 * c ^ 2 := by
      have htri := abs_sub (Real.exp c - 1 - c) (c * x * (Real.exp c - 1))
      have h2 : |c * x * (Real.exp c - 1)| ≤ 2 * c ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hx0]
        have h2a := mul_le_mul_of_nonneg_left hexp_1 (mul_nonneg (abs_nonneg c) hx0.le)
        have h2b : |c| * x * (2 * |c|) ≤ 2 * c ^ 2 := by
          rw [← sq_abs c]; nlinarith only [hx1, sq_nonneg |c|]
        linarith only [h2a, h2b]
      linarith only [htri, hrem, h2]
    have hdiv : |(Real.exp c - 1 - c) - c * x * (Real.exp c - 1)| / D ≤ 6 * c ^ 2 := by
      rw [div_le_iff₀ hD_pos]; nlinarith only [hnum, hD_ge, sq_nonneg c]
    have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hx0.le h1x.le)
    linarith only [hmul, show x * (1 - x) * (6 * c ^ 2) = 6 * c ^ 2 * x * (1 - x) by ring]
  have habs_le : |c| ≤ 1 / 2 → |x' - x| ≤ 4 * |c| * x * (1 - x) := fun hc => by
    have h1 := hpert hc
    have htri : |x' - x| ≤ |(x' - x) - c * x * (1 - x)| + |c * x * (1 - x)| := by
      simpa [sub_add_cancel] using abs_add_le ((x' - x) - c * x * (1 - x)) (c * x * (1 - x))
    rw [abs_mul, abs_mul, abs_of_pos hx0, abs_of_pos h1x] at htri
    have hc2 : 6 * c ^ 2 ≤ 3 * |c| := by rw [← sq_abs c]; nlinarith only [hc, abs_nonneg c]
    have h2 : 6 * c ^ 2 * x * (1 - x) ≤ 3 * |c| * x * (1 - x) := by
      have hx1x : 0 ≤ x * (1 - x) := mul_nonneg hx0.le h1x.le
      nlinarith only [hc2, hx1x]
    linarith only [htri, h1, h2]
  exact ⟨hD_pos, hx'_pos, hx'_lt1, h1x'_eq, hpmf, hdiff_eq, habs_le, hpert⟩

/-! ### Part 2: Single-Column Tilted Perturbation, Existence of `α*`, & Variance Shift -/

/-- Exact normalized single-column tilted PMF `p(m) ∝ binomPMF b x m * exp (A m - α m)`. -/
public noncomputable def tiltedColPMF (b : ℕ) (x : ℝ) (A : ℕ → ℝ) (α : ℝ) (m : ℕ) : ℝ :=
  binomPMF b x m * Real.exp (A m - α * (m : ℝ))
    / ∑ r ∈ range (b + 1), binomPMF b x r * Real.exp (A r - α * (r : ℝ))

/-- Exact partition function `Z(b, x, A, α)` of `tiltedColPMF`. -/
public noncomputable def tiltedColZ (b : ℕ) (x : ℝ) (A : ℕ → ℝ) (α : ℝ) : ℝ :=
  ∑ r ∈ range (b + 1), binomPMF b x r * Real.exp (A r - α * (r : ℝ))

theorem tiltedColZ_pos (b : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (A : ℕ → ℝ) (α : ℝ) :
    0 < tiltedColZ b x A α := by
  unfold tiltedColZ
  have h1x : 0 < 1 - x := by linarith
  refine Finset.sum_pos' (fun r _ => by unfold binomPMF; positivity)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
  unfold binomPMF; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  positivity

theorem tiltedColPMF_nonneg (b : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (A : ℕ → ℝ) (α : ℝ) (m : ℕ) :
    0 ≤ tiltedColPMF b x A α m := by
  unfold tiltedColPMF
  have hZ := tiltedColZ_pos b hx0 hx1 A α
  have h1x : 0 < 1 - x := by linarith
  exact div_nonneg (mul_nonneg (by unfold binomPMF; positivity) (Real.exp_pos _).le) hZ.le

theorem tiltedColPMF_sum_eq_one (b : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (A : ℕ → ℝ) (α : ℝ) :
    ∑ m ∈ range (b + 1), tiltedColPMF b x A α m = 1 := by
  unfold tiltedColPMF
  rw [← Finset.sum_div]
  exact div_self (tiltedColZ_pos b hx0 hx1 A α).ne'

/-- Exact ratio factorization absorbing `-α` into `x_α = x * exp(-α) / (1 - x + x * exp(-α))`:
if `∀ m ≤ b, |A m| ≤ M` with `M ≤ 1/4`, then globally
`exp(-2 M) * binomPMF b x_α m ≤ tiltedColPMF b x A α m ≤ exp(2 M) * binomPMF b x_α m`. -/
public theorem tiltedColPMF_ratio_x_alpha (b : ℕ) {x M : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (A : ℕ → ℝ) (α : ℝ) (hA : ∀ m ∈ range (b + 1), |A m| ≤ M) :
    let D_α : ℝ := 1 - x + x * Real.exp (-α)
    let x_α : ℝ := x * Real.exp (-α) / D_α
    ∀ m ∈ range (b + 1),
      Real.exp (-(2 * M)) * binomPMF b x_α m ≤ tiltedColPMF b x A α m
      ∧ tiltedColPMF b x A α m ≤ Real.exp (2 * M) * binomPMF b x_α m := by
  intro D_α x_α m hm
  have hlin := binomPMF_mul_exp_linear b (c := -α) hx0 hx1
  dsimp only at hlin
  have hD_pos : 0 < D_α := hlin.1
  have hrew : ∀ r ∈ range (b + 1),
      binomPMF b x r * Real.exp (A r - α * (r : ℝ))
        = D_α ^ b * (binomPMF b x_α r * Real.exp (A r)) := fun r hr => by
    have hrb : r ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show A r - α * (r : ℝ) = (-α) * (r : ℝ) + A r by ring, Real.exp_add, ← mul_assoc,
        hlin.2.2.2.2.1 r hrb]; ring
  have hZ_eq : tiltedColZ b x A α = D_α ^ b * ∑ r ∈ range (b + 1), binomPMF b x_α r * Real.exp (A r) := by
    unfold tiltedColZ; rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  set Z' : ℝ := ∑ r ∈ range (b + 1), binomPMF b x_α r * Real.exp (A r)
  have hpmf_α_nn : ∀ r, 0 ≤ binomPMF b x_α r := fun r => by
    unfold binomPMF
    have h1 := hlin.2.1
    have h2 := hlin.2.2.1
    have h3 : 0 ≤ 1 - x_α := by linarith
    positivity
  have hZ'_lo : Real.exp (-M) ≤ Z' := by
    calc Real.exp (-M) = ∑ r ∈ range (b + 1), binomPMF b x_α r * Real.exp (-M) := by
            rw [← Finset.sum_mul, binomPMF_sum_eq_one, one_mul]
      _ ≤ Z' := Finset.sum_le_sum fun r hr =>
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hA r hr)).1) (hpmf_α_nn r)
  have hZ'_hi : Z' ≤ Real.exp M := by
    calc Z' ≤ ∑ r ∈ range (b + 1), binomPMF b x_α r * Real.exp M :=
            Finset.sum_le_sum fun r hr =>
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hA r hr)).2) (hpmf_α_nn r)
      _ = Real.exp M := by rw [← Finset.sum_mul, binomPMF_sum_eq_one, one_mul]
  have hZ'_pos : 0 < Z' := lt_of_lt_of_le (Real.exp_pos _) hZ'_lo
  have htil_eq : tiltedColPMF b x A α m = binomPMF b x_α m * Real.exp (A m) / Z' := by
    unfold tiltedColPMF
    change binomPMF b x m * Real.exp (A m - α * (m : ℝ)) / tiltedColZ b x A α = _
    rw [hrew m hm, hZ_eq]
    have hDb_ne : D_α ^ b ≠ 0 := (pow_pos hD_pos b).ne'
    field_simp [hDb_ne, hZ'_pos.ne']
  rw [htil_eq]
  have he_lo : Real.exp (-M) ≤ Real.exp (A m) := Real.exp_le_exp.mpr (abs_le.mp (hA m hm)).1
  have he_hi : Real.exp (A m) ≤ Real.exp M := Real.exp_le_exp.mpr (abs_le.mp (hA m hm)).2
  constructor
  · rw [mul_div_assoc, mul_comm (Real.exp (-(2 * M)))]
    refine mul_le_mul_of_nonneg_left ?_ (hpmf_α_nn m)
    rw [le_div_iff₀ hZ'_pos]
    calc Real.exp (-(2 * M)) * Z' ≤ Real.exp (-(2 * M)) * Real.exp M :=
            mul_le_mul_of_nonneg_left hZ'_hi (Real.exp_pos _).le
      _ = Real.exp (-M) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (A m) := he_lo
  · rw [mul_div_assoc, mul_comm (Real.exp (2 * M))]
    refine mul_le_mul_of_nonneg_left ?_ (hpmf_α_nn m)
    rw [div_le_iff₀ hZ'_pos]
    calc Real.exp (A m) ≤ Real.exp M := he_hi
      _ = Real.exp (2 * M) * Real.exp (-M) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * M) * Z' := mul_le_mul_of_nonneg_left hZ'_lo (Real.exp_pos _).le

/-- Elementary single-Bernoulli Gaussian-stripped factor `g(q, w) = bernCentCF q w * exp((1/2) q (1 - q) w^2)`. -/
public noncomputable def bernStripCF (q w : ℝ) : ℂ :=
  bernCentCF q w * Complex.exp ((((1 / 2 : ℝ) * q * (1 - q) * w ^ 2 : ℝ) : ℂ))

/-- Scaling difference bound for `bernStripCF q (r * θ) - bernStripCF q θ` (Piece III, zero `Complex.log`). -/
public theorem norm_bernStripCF_scale_diff_le {q r θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hθ1 : |θ| ≤ 1 / 2) :
    ‖bernStripCF q (r * θ) - bernStripCF q θ‖
      ≤ 40 * q * (1 - q) * |r - 1| * |θ| ^ 3 := by
  set v₁ : ℝ := (1 / 2) * q * (1 - q) * (r * θ) ^ 2
  set v₂ : ℝ := (1 / 2) * q * (1 - q) * θ ^ 2
  have h1q0 : 0 ≤ 1 - q := by linarith
  have hq1q : q * (1 - q) ≤ 1 / 4 := by nlinarith only [sq_nonneg (q - 1 / 2)]
  have hθ2 : θ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg θ) hθ1 2; rw [sq_abs] at this; linarith only [this]
  have hv1_nn : 0 ≤ v₁ := by dsimp only [v₁]; positivity
  have hv2_nn : 0 ≤ v₂ := by dsimp only [v₂]; positivity
  have hv1_le : v₁ ≤ 1 / 4 := by
    dsimp only [v₁]
    have h1 : (r * θ) ^ 2 ≤ 4 * θ ^ 2 := by
      have : r ^ 2 ≤ 4 := by nlinarith only [hr0, hr2]
      nlinarith only [this, sq_nonneg θ]
    nlinarith only [h1, hq1q, hθ2]
  have hv2_le : v₂ ≤ 1 / 4 := by dsimp only [v₂]; nlinarith only [hq1q, hθ2]
  have he1_le : Real.exp v₁ ≤ 2 := by
    have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := v₁) (by rw [abs_of_nonneg hv1_nn]; linarith only [hv1_le]))).2
    nlinarith only [h, hv1_nn, hv1_le]
  have he2_le : Real.exp v₂ ≤ 2 := by
    have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := v₂) (by rw [abs_of_nonneg hv2_nn]; linarith only [hv2_le]))).2
    nlinarith only [h, hv2_nn, hv2_le]
  -- Exact decomposition:
  -- `bernStripCF q w = (1 - v + bernRem3 q w) * exp(v) = ((1 - v) * exp v) + bernRem3 q w * exp v`!
  have hdecomp : ∀ w : ℝ, bernStripCF q w
      = ((((1 - (1 / 2) * q * (1 - q) * w ^ 2) * Real.exp ((1 / 2) * q * (1 - q) * w ^ 2) : ℝ) : ℂ))
        + bernRem3 q w * Complex.exp ((((1 / 2 : ℝ) * q * (1 - q) * w ^ 2 : ℝ) : ℂ)) := fun w => by
    unfold bernStripCF bernRem3
    push_cast [Complex.ofReal_exp]
    ring
  rw [hdecomp (r * θ), hdecomp θ]
  have hsplit : ((((1 - v₁) * Real.exp v₁ : ℝ) : ℂ) + bernRem3 q (r * θ) * Complex.exp (v₁ : ℂ))
      - ((((1 - v₂) * Real.exp v₂ : ℝ) : ℂ) + bernRem3 q θ * Complex.exp (v₂ : ℂ))
      = ((((1 - v₁) * Real.exp v₁ - (1 - v₂) * Real.exp v₂ : ℝ) : ℂ))
        + (bernRem3 q (r * θ) - bernRem3 q θ) * Complex.exp (v₁ : ℂ)
        + bernRem3 q θ * (Complex.exp (v₁ : ℂ) - Complex.exp (v₂ : ℂ)) := by
    push_cast; ring
  rw [hsplit]
  -- Piece 1: `|(1 - v₁) e^{v₁} - (1 - v₂) e^{v₂}| ≤ 2 * (max v₁ v₂) * |v₁ - v₂|` (since `d/dv [(1 - v) e^v] = -v e^v`!):
  have hp1 : ‖((((1 - v₁) * Real.exp v₁ - (1 - v₂) * Real.exp v₂ : ℝ) : ℂ))‖
      ≤ 2 * q * (1 - q) * |r - 1| * |θ| ^ 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    let f : ℝ → ℝ := fun v => (1 - v) * Real.exp v
    have hfd : ∀ v : ℝ, HasDerivAt f (-v * Real.exp v) v := fun v => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) v := by simpa using (hasDerivAt_id v).const_sub 1
      have h2 := h1.mul (Real.hasDerivAt_exp v)
      convert h2 using 1; ring
    have hbd : ∀ v ∈ Set.Icc (0 : ℝ) (1 / 4), ‖-v * Real.exp v‖ ≤ 1 / 2 := fun v hv => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hv.1, abs_of_pos (Real.exp_pos v)]
      have hev : Real.exp v ≤ 2 := by
        have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := v) (by rw [abs_of_nonneg hv.1]; linarith only [hv.2]))).2
        nlinarith only [h, hv.1, hv.2]
      nlinarith only [hv.1, hv.2, hev]
    -- Wait: we need `|f(v₁) - f(v₂)| ≤ 2 * (max v₁ v₂) * |v₁ - v₂|` (NOT just `(1/2) |v₁ - v₂|`, to get `|θ|^4 ≤ |θ|^3`!).
    have hbd2 : ∀ v ∈ Set.Icc (0 : ℝ) (max v₁ v₂), ‖-v * Real.exp v‖ ≤ 2 * max v₁ v₂ := fun v hv => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hv.1, abs_of_pos (Real.exp_pos v)]
      have hv14 : v ≤ 1 / 4 := le_trans hv.2 (max_le hv1_le hv2_le)
      have hev : Real.exp v ≤ 2 := by
        have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := v) (by rw [abs_of_nonneg hv.1]; linarith only [hv14]))).2
        nlinarith only [h, hv.1, hv14]
      nlinarith only [hv.1, hv.2, hev]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
      (s := Set.Icc 0 (max v₁ v₂)) (C := 2 * max v₁ v₂)
      (fun v _ => (hfd v).hasDerivWithinAt) hbd2 (convex_Icc 0 (max v₁ v₂))
      ⟨hv2_nn, le_max_right _ _⟩ ⟨hv1_nn, le_max_left _ _⟩
    simp only [f, Real.norm_eq_abs] at hmvt
    have hmax_le : max v₁ v₂ ≤ 2 * q * (1 - q) * θ ^ 2 := by
      have hqθ_nn : 0 ≤ q * (1 - q) * θ ^ 2 := by positivity
      refine max_le ?_ ?_
      · dsimp only [v₁]; have : r ^ 2 ≤ 4 := by nlinarith only [hr0, hr2]
        nlinarith only [this, hqθ_nn]
      · dsimp only [v₂]; nlinarith only [hqθ_nn]
    have hv_diff : |v₁ - v₂| ≤ (3 / 2) * q * (1 - q) * |r - 1| * θ ^ 2 := by
      have hid : v₁ - v₂ = (1 / 2) * q * (1 - q) * (r + 1) * (r - 1) * θ ^ 2 := by dsimp only [v₁, v₂]; ring
      rw [hid, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hq0, abs_of_nonneg h1q0,
          abs_of_nonneg (by linarith only [hr0]), abs_of_nonneg (sq_nonneg θ)]
      have : r + 1 ≤ 3 := by linarith only [hr2]
      have hnn : 0 ≤ q * (1 - q) * |r - 1| * θ ^ 2 := by positivity
      nlinarith only [this, hnn]
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hmax_le zero_le_two) hv_diff (abs_nonneg _) (by positivity)
    have hsimp : 2 * (2 * q * (1 - q) * θ ^ 2) * ((3 / 2) * q * (1 - q) * |r - 1| * θ ^ 2)
        = (6 * (q * (1 - q)) * |θ|) * (q * (1 - q) * |r - 1| * |θ| ^ 3) := by
      rw [← sq_abs θ]; ring
    have hcoef : 6 * (q * (1 - q)) * |θ| ≤ 2 := by nlinarith only [hq1q, hθ1, abs_nonneg θ]
    have hrest : 0 ≤ q * (1 - q) * |r - 1| * |θ| ^ 3 := by positivity
    nlinarith only [hmvt, hmul, hsimp, hcoef, hrest]
  -- Piece 2: `‖(bernRem3 q (r θ) - bernRem3 q θ) * exp(v₁)‖ ≤ 32 * q(1-q) |r-1| |θ|^3`:
  have hp2 : ‖(bernRem3 q (r * θ) - bernRem3 q θ) * Complex.exp (v₁ : ℂ)‖
      ≤ 32 * q * (1 - q) * |r - 1| * |θ| ^ 3 := by
    rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos v₁)]
    have h1 := norm_bernRem3_scale_diff_le hq0 hq1 hr0 θ
    have hmax2 : (max 1 r) ^ 2 ≤ 4 := by
      have : max 1 r ≤ 2 := max_le (by norm_num) hr2
      nlinarith only [this, le_max_left (1 : ℝ) r]
    have h2 : 4 * q * (1 - q) * |r - 1| * (max 1 r) ^ 2 * |θ| ^ 3 ≤ 16 * q * (1 - q) * |r - 1| * |θ| ^ 3 := by
      have hnn : 0 ≤ q * (1 - q) * |r - 1| * |θ| ^ 3 := by positivity
      nlinarith only [hmax2, hnn]
    have h3 := mul_le_mul (le_trans h1 h2) he1_le (Real.exp_pos _).le (by positivity)
    linarith only [h3, show 16 * q * (1 - q) * |r - 1| * |θ| ^ 3 * 2 = 32 * q * (1 - q) * |r - 1| * |θ| ^ 3 by ring]
  -- Piece 3: `‖bernRem3 q θ * (exp v₁ - exp v₂)‖ ≤ 6 * q(1-q) |r-1| |θ|^3`:
  have hp3 : ‖bernRem3 q θ * (Complex.exp (v₁ : ℂ) - Complex.exp (v₂ : ℂ))‖
      ≤ 6 * q * (1 - q) * |r - 1| * |θ| ^ 3 := by
    rw [norm_mul, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    have hrem3 : ‖bernRem3 q θ‖ ≤ 4 * q * (1 - q) * |θ| ^ 3 := by
      rw [bernRem3_eq_g3]
      have htri := norm_add_le (((1 - q : ℝ) : ℂ) * g3Rem θ (-q)) ((q : ℂ) * g3Rem θ (1 - q))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg h1q0, abs_of_nonneg hq0] at htri
      have hg1 := cexp_I_taylor3_bound θ (-q)
      have hg2 := cexp_I_taylor3_bound θ (1 - q)
      rw [abs_neg, abs_of_nonneg hq0] at hg1
      rw [abs_of_nonneg h1q0] at hg2
      have h1 := mul_le_mul_of_nonneg_left hg1 h1q0
      have h2 := mul_le_mul_of_nonneg_left hg2 hq0
      have hq3 : q ^ 2 + (1 - q) ^ 2 ≤ 1 := by nlinarith only [hq0, hq1]
      have hnn : 0 ≤ q * (1 - q) * |θ| ^ 3 := by positivity
      have hid : (1 - q) * (4 * |θ| ^ 3 * q ^ 3) + q * (4 * |θ| ^ 3 * (1 - q) ^ 3)
          = 4 * (q * (1 - q) * |θ| ^ 3) * (q ^ 2 + (1 - q) ^ 2) := by ring
      nlinarith only [htri, h1, h2, hq3, hnn, hid]
    have hediff : |Real.exp v₁ - Real.exp v₂| ≤ 2 * |v₁ - v₂| := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp)
        (s := Set.Icc (0 : ℝ) (1 / 4)) (C := 2)
        (fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt)
        (fun v hv => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos v)]
          have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := v) (by rw [abs_of_nonneg hv.1]; linarith only [hv.2]))).2
          nlinarith only [h, hv.1, hv.2])
        (convex_Icc 0 (1 / 4)) ⟨hv2_nn, hv2_le⟩ ⟨hv1_nn, hv1_le⟩
      simpa [Real.norm_eq_abs] using hmvt
    have hv_diff : |v₁ - v₂| ≤ (3 / 2) * q * (1 - q) * |r - 1| * θ ^ 2 := by
      have hid : v₁ - v₂ = (1 / 2) * q * (1 - q) * (r + 1) * (r - 1) * θ ^ 2 := by dsimp only [v₁, v₂]; ring
      rw [hid, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hq0, abs_of_nonneg h1q0,
          abs_of_nonneg (by linarith only [hr0]), abs_of_nonneg (sq_nonneg θ)]
      have : r + 1 ≤ 3 := by linarith only [hr2]
      have hnn : 0 ≤ q * (1 - q) * |r - 1| * θ ^ 2 := by positivity
      nlinarith only [this, hnn]
    have hmul := mul_le_mul hrem3 (le_trans hediff (mul_le_mul_of_nonneg_left hv_diff zero_le_two))
      (abs_nonneg _) (by positivity)
    have hcoef : 12 * (q * (1 - q)) * θ ^ 2 ≤ 6 := by nlinarith only [hq1q, hθ2]
    have hnn : 0 ≤ q * (1 - q) * |r - 1| * |θ| ^ 3 := by positivity
    nlinarith only [hmul, hcoef, hnn,
      show 4 * q * (1 - q) * |θ| ^ 3 * (2 * ((3 / 2) * q * (1 - q) * |r - 1| * θ ^ 2))
          = (12 * (q * (1 - q)) * θ ^ 2) * (q * (1 - q) * |r - 1| * |θ| ^ 3) by ring]
  have htri1 := norm_add_le ((((1 - v₁) * Real.exp v₁ - (1 - v₂) * Real.exp v₂ : ℝ) : ℂ)
      + (bernRem3 q (r * θ) - bernRem3 q θ) * Complex.exp (v₁ : ℂ))
    (bernRem3 q θ * (Complex.exp (v₁ : ℂ) - Complex.exp (v₂ : ℂ)))
  have htri2 := norm_add_le ((((1 - v₁) * Real.exp v₁ - (1 - v₂) * Real.exp v₂ : ℝ) : ℂ))
    ((bernRem3 q (r * θ) - bernRem3 q θ) * Complex.exp (v₁ : ℂ))
  linarith only [htri1, htri2, hp1, hp2, hp3]

/-- Probability-shift difference bound for `bernStripCF q₁ θ - bernStripCF q₂ θ` (Piece II, zero `Complex.log`). -/
public theorem norm_bernStripCF_prob_diff_le {q₁ q₂ θ : ℝ}
    (hq10 : 0 ≤ q₁) (hq11 : q₁ ≤ 1) (hq20 : 0 ≤ q₂) (hq21 : q₂ ≤ 1) (hθ1 : |θ| ≤ 1 / 2) :
    ‖bernStripCF q₁ θ - bernStripCF q₂ θ‖
      ≤ 50 * |q₁ - q₂| * |θ| ^ 3 := by
  set v₁ : ℝ := (1 / 2) * q₁ * (1 - q₁) * θ ^ 2
  set v₂ : ℝ := (1 / 2) * q₂ * (1 - q₂) * θ ^ 2
  have hθ2 : θ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg θ) hθ1 2; rw [sq_abs] at this; linarith only [this]
  have hq1_14 : q₁ * (1 - q₁) ≤ 1 / 4 := by nlinarith only [sq_nonneg (q₁ - 1 / 2)]
  have hq2_14 : q₂ * (1 - q₂) ≤ 1 / 4 := by nlinarith only [sq_nonneg (q₂ - 1 / 2)]
  have h1q1 : 0 ≤ 1 - q₁ := by linarith
  have h1q2 : 0 ≤ 1 - q₂ := by linarith
  have hv1_nn : 0 ≤ v₁ := by dsimp only [v₁]; positivity
  have hv2_nn : 0 ≤ v₂ := by dsimp only [v₂]; positivity
  have hv1_le : v₁ ≤ 1 / 4 := by dsimp only [v₁]; nlinarith only [hq1_14, hθ2]
  have hv2_le : v₂ ≤ 1 / 4 := by dsimp only [v₂]; nlinarith only [hq2_14, hθ2]
  have he1_le : Real.exp v₁ ≤ 2 := by
    have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := v₁) (by rw [abs_of_nonneg hv1_nn]; linarith only [hv1_le]))).2
    nlinarith only [h, hv1_nn, hv1_le]
  have hdecomp : ∀ q : ℝ, bernStripCF q θ
      = ((((1 - (1 / 2) * q * (1 - q) * θ ^ 2) * Real.exp ((1 / 2) * q * (1 - q) * θ ^ 2) : ℝ) : ℂ))
        + bernRem3 q θ * Complex.exp ((((1 / 2 : ℝ) * q * (1 - q) * θ ^ 2 : ℝ) : ℂ)) := fun q => by
    unfold bernStripCF bernRem3
    push_cast [Complex.ofReal_exp]
    ring
  rw [hdecomp q₁, hdecomp q₂]
  have hsplit : ((((1 - v₁) * Real.exp v₁ : ℝ) : ℂ) + bernRem3 q₁ θ * Complex.exp (v₁ : ℂ))
      - ((((1 - v₂) * Real.exp v₂ : ℝ) : ℂ) + bernRem3 q₂ θ * Complex.exp (v₂ : ℂ))
      = ((((1 - v₁) * Real.exp v₁ - (1 - v₂) * Real.exp v₂ : ℝ) : ℂ))
        + (bernRem3 q₁ θ - bernRem3 q₂ θ) * Complex.exp (v₁ : ℂ)
        + bernRem3 q₂ θ * (Complex.exp (v₁ : ℂ) - Complex.exp (v₂ : ℂ)) := by
    push_cast; ring
  rw [hsplit]
  have hv_diff : |v₁ - v₂| ≤ (1 / 2) * |q₁ - q₂| * θ ^ 2 := by
    have hid : v₁ - v₂ = (1 / 2) * (1 - q₁ - q₂) * (q₁ - q₂) * θ ^ 2 := by dsimp only [v₁, v₂]; ring
    rw [hid, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg θ)]
    have h1 : |1 - q₁ - q₂| ≤ 1 := abs_le.mpr ⟨by linarith only [hq11, hq21], by linarith only [hq10, hq20]⟩
    have hnn : 0 ≤ |q₁ - q₂| * θ ^ 2 := by positivity
    nlinarith only [h1, hnn]
  -- Piece 1:
  have hp1 : ‖((((1 - v₁) * Real.exp v₁ - (1 - v₂) * Real.exp v₂ : ℝ) : ℂ))‖ ≤ 2 * |q₁ - q₂| * |θ| ^ 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    let f : ℝ → ℝ := fun v => (1 - v) * Real.exp v
    have hfd : ∀ v : ℝ, HasDerivAt f (-v * Real.exp v) v := fun v => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) v := by simpa using (hasDerivAt_id v).const_sub 1
      convert h1.mul (Real.hasDerivAt_exp v) using 1; ring
    have hbd : ∀ v ∈ Set.Icc (0 : ℝ) (max v₁ v₂), ‖-v * Real.exp v‖ ≤ 2 * max v₁ v₂ := fun v hv => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hv.1, abs_of_pos (Real.exp_pos v)]
      have hv14 : v ≤ 1 / 4 := le_trans hv.2 (max_le hv1_le hv2_le)
      have hev : Real.exp v ≤ 2 := by
        have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := v) (by rw [abs_of_nonneg hv.1]; linarith only [hv14]))).2
        nlinarith only [h, hv.1, hv14]
      nlinarith only [hv.1, hv.2, hev]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
      (s := Set.Icc 0 (max v₁ v₂)) (C := 2 * max v₁ v₂)
      (fun v _ => (hfd v).hasDerivWithinAt) hbd (convex_Icc 0 (max v₁ v₂))
      ⟨hv2_nn, le_max_right _ _⟩ ⟨hv1_nn, le_max_left _ _⟩
    simp only [f, Real.norm_eq_abs] at hmvt
    have hmax_le : max v₁ v₂ ≤ (1 / 8) * θ ^ 2 := max_le
      (by dsimp only [v₁]; nlinarith only [hq1_14, sq_nonneg θ])
      (by dsimp only [v₂]; nlinarith only [hq2_14, sq_nonneg θ])
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hmax_le zero_le_two) hv_diff (abs_nonneg _) (by positivity)
    have hrew : 2 * ((1 / 8) * θ ^ 2) * ((1 / 2) * |q₁ - q₂| * θ ^ 2) = ((1 / 8) * |θ|) * (|q₁ - q₂| * |θ| ^ 3) := by
      rw [← sq_abs θ]; ring
    have hnn : 0 ≤ |q₁ - q₂| * |θ| ^ 3 := by positivity
    nlinarith only [hmvt, hmul, hrew, hθ1, abs_nonneg θ, hnn]
  -- Piece 2:
  have hp2 : ‖(bernRem3 q₁ θ - bernRem3 q₂ θ) * Complex.exp (v₁ : ℂ)‖ ≤ 40 * |q₁ - q₂| * |θ| ^ 3 := by
    rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos v₁)]
    have h1 := norm_bernRem3_prob_diff_le hq10 hq11 hq20 hq21 θ
    have h2 := mul_le_mul h1 he1_le (Real.exp_pos _).le (by positivity)
    linarith only [h2]
  -- Piece 3:
  have hp3 : ‖bernRem3 q₂ θ * (Complex.exp (v₁ : ℂ) - Complex.exp (v₂ : ℂ))‖ ≤ 8 * |q₁ - q₂| * |θ| ^ 3 := by
    rw [norm_mul, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    have hrem3 : ‖bernRem3 q₂ θ‖ ≤ 4 * |θ| ^ 3 := by
      rw [bernRem3_eq_g3]
      have h1q2 : 0 ≤ 1 - q₂ := by linarith
      have htri := norm_add_le (((1 - q₂ : ℝ) : ℂ) * g3Rem θ (-q₂)) ((q₂ : ℂ) * g3Rem θ (1 - q₂))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg h1q2, abs_of_nonneg hq20] at htri
      have hg1 := cexp_I_taylor3_bound θ (-q₂)
      have hg2 := cexp_I_taylor3_bound θ (1 - q₂)
      rw [abs_neg, abs_of_nonneg hq20] at hg1
      rw [abs_of_nonneg h1q2] at hg2
      have hq3a : q₂ ^ 3 ≤ 1 := pow_le_one₀ hq20 hq21
      have hq3b : (1 - q₂) ^ 3 ≤ 1 := pow_le_one₀ h1q2 (by linarith)
      have h1 : (1 - q₂) * ‖g3Rem θ (-q₂)‖ ≤ (1 - q₂) * (4 * |θ| ^ 3) :=
        mul_le_mul_of_nonneg_left (le_trans hg1 (by nlinarith only [hq3a, pow_nonneg (abs_nonneg θ) 3])) h1q2
      have h2 : q₂ * ‖g3Rem θ (1 - q₂)‖ ≤ q₂ * (4 * |θ| ^ 3) :=
        mul_le_mul_of_nonneg_left (le_trans hg2 (by nlinarith only [hq3b, pow_nonneg (abs_nonneg θ) 3])) hq20
      linarith only [htri, h1, h2]
    have hediff : |Real.exp v₁ - Real.exp v₂| ≤ 2 * |v₁ - v₂| := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp)
        (s := Set.Icc (0 : ℝ) (1 / 4)) (C := 2)
        (fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt)
        (fun v hv => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos v)]
          have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := v) (by rw [abs_of_nonneg hv.1]; linarith only [hv.2]))).2
          nlinarith only [h, hv.1, hv.2])
        (convex_Icc 0 (1 / 4)) ⟨hv2_nn, hv2_le⟩ ⟨hv1_nn, hv1_le⟩
      simpa [Real.norm_eq_abs] using hmvt
    have hmul := mul_le_mul hrem3 (le_trans hediff (mul_le_mul_of_nonneg_left hv_diff zero_le_two))
      (abs_nonneg _) (by positivity)
    have hnn : 0 ≤ |q₁ - q₂| * |θ| ^ 3 := by positivity
    nlinarith only [hmul, hθ2, hnn,
      show 4 * |θ| ^ 3 * (2 * ((1 / 2) * |q₁ - q₂| * θ ^ 2)) = (4 * θ ^ 2) * (|q₁ - q₂| * |θ| ^ 3) by ring]
  have htri1 := norm_add_le ((((1 - v₁) * Real.exp v₁ - (1 - v₂) * Real.exp v₂ : ℝ) : ℂ)
      + (bernRem3 q₁ θ - bernRem3 q₂ θ) * Complex.exp (v₁ : ℂ))
    (bernRem3 q₂ θ * (Complex.exp (v₁ : ℂ) - Complex.exp (v₂ : ℂ)))
  have htri2 := norm_add_le ((((1 - v₁) * Real.exp v₁ - (1 - v₂) * Real.exp v₂ : ℝ) : ℂ))
    ((bernRem3 q₁ θ - bernRem3 q₂ θ) * Complex.exp (v₁ : ℂ))
  linarith only [htri1, htri2, hp1, hp2, hp3]

/-- Upper bound `‖bernStripCF q w‖ ≤ exp(6 * q * (1 - q) * |w|^3)` on `|w| ≤ 1 / 2`. -/
public theorem norm_bernStripCF_le_exp {q w : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hw : |w| ≤ 1 / 2) :
    ‖bernStripCF q w‖ ≤ Real.exp (6 * q * (1 - q) * |w| ^ 3) := by
  have h1q0 : 0 ≤ 1 - q := by linarith
  have hq1q : q * (1 - q) ≤ 1 / 4 := by nlinarith only [sq_nonneg (q - 1 / 2)]
  have hw2 : w ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg w) hw 2; rw [sq_abs] at this; linarith only [this]
  set v : ℝ := (1 / 2) * q * (1 - q) * w ^ 2
  have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
  have hv_le : v ≤ 1 / 4 := by dsimp only [v]; nlinarith only [hq1q, hw2]
  have hev : Real.exp v ≤ 2 := by
    have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := v) (by rw [abs_of_nonneg hv_nn]; linarith only [hv_le]))).2
    nlinarith only [h, hv_nn, hv_le]
  have h1v : (1 - v) * Real.exp v ≤ 1 := by
    have h := Real.add_one_le_exp (-v)
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos v).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith only [hmul]
  have hdecomp : bernStripCF q w
      = ((((1 - v) * Real.exp v : ℝ) : ℂ)) + bernRem3 q w * Complex.exp (v : ℂ) := by
    unfold bernStripCF bernRem3
    dsimp only [v]
    push_cast [Complex.ofReal_exp]
    ring
  rw [hdecomp]
  have hrem3 : ‖bernRem3 q w‖ ≤ 4 * q * (1 - q) * |w| ^ 3 := by
    rw [bernRem3_eq_g3]
    have htri := norm_add_le (((1 - q : ℝ) : ℂ) * g3Rem w (-q)) ((q : ℂ) * g3Rem w (1 - q))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg h1q0, abs_of_nonneg hq0] at htri
    have hg1 := cexp_I_taylor3_bound w (-q)
    have hg2 := cexp_I_taylor3_bound w (1 - q)
    rw [abs_neg, abs_of_nonneg hq0] at hg1; rw [abs_of_nonneg h1q0] at hg2
    have h1 := mul_le_mul_of_nonneg_left hg1 h1q0
    have h2 := mul_le_mul_of_nonneg_left hg2 hq0
    have hq3 : q ^ 2 + (1 - q) ^ 2 ≤ 1 := by nlinarith only [hq0, hq1]
    have hnn : 0 ≤ q * (1 - q) * |w| ^ 3 := by positivity
    nlinarith only [htri, h1, h2, hq3, hnn,
      show (1 - q) * (4 * |w| ^ 3 * q ^ 3) + q * (4 * |w| ^ 3 * (1 - q) ^ 3)
          = 4 * (q * (1 - q) * |w| ^ 3) * (q ^ 2 + (1 - q) ^ 2) by ring]
  have htri := norm_add_le ((((1 - v) * Real.exp v : ℝ) : ℂ)) (bernRem3 q w * Complex.exp (v : ℂ))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith only [hv_le]) (Real.exp_pos _).le),
      norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos v)] at htri
  rw [Complex.ofReal_exp] at htri
  -- Wait: `1 + 8 * q(1-q) |w|^3 ≤ exp(8 * q(1-q) |w|^3)` (use `8`, wait we wrote `6` in signature — `exp v ≤ 3/2` since `v ≤ 1/32`!!).
  have hv_132 : v ≤ 1 / 32 := by dsimp only [v]; nlinarith only [hq1q, hw2]
  have hev_32 : Real.exp v ≤ 3 / 2 := by
    have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := v) (by rw [abs_of_nonneg hv_nn]; linarith only [hv_132]))).2
    nlinarith only [h, hv_nn, hv_132]
  have hmul := mul_le_mul hrem3 hev_32 (Real.exp_pos _).le (by positivity)
  have hexp := Real.add_one_le_exp (6 * q * (1 - q) * |w| ^ 3)
  linarith only [htri, h1v, hmul, hexp,
    show 4 * q * (1 - q) * |w| ^ 3 * (3 / 2) = 6 * q * (1 - q) * |w| ^ 3 by ring]

/-- Telescoping bound for complex products over a `Finset`:
if `∀ j ∈ s, ‖u j‖ ≤ M j ∧ ‖v j‖ ≤ M j` (with `M j ≥ 0`), then
`‖∏ j ∈ s, u j - ∏ j ∈ s, v j‖ ≤ (∏ j ∈ s, M j) * ∑ j ∈ s, ‖u j - v j‖ / M j`
(more cleanly, without division: `‖∏ u - ∏ v‖ ≤ ∑ j ∈ s, ‖u j - v j‖ * ∏ k ∈ s.erase j, M k`). -/
public theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u v : ι → ℂ) (M : ι → ℝ) (hM : ∀ j ∈ s, 0 ≤ M j)
    (hu : ∀ j ∈ s, ‖u j‖ ≤ M j) (hv : ∀ j ∈ s, ‖v j‖ ≤ M j) :
    ‖∏ j ∈ s, u j - ∏ j ∈ s, v j‖
      ≤ ∑ j ∈ s, ‖u j - v j‖ * ∏ k ∈ s.erase j, M k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hMs : ∀ j ∈ s, 0 ≤ M j := fun j hj => hM j (Finset.mem_insert_of_mem hj)
    have hus : ∀ j ∈ s, ‖u j‖ ≤ M j := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have hvs : ∀ j ∈ s, ‖v j‖ ≤ M j := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    have ih' := ih hMs hus hvs
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hsplit : u a * ∏ j ∈ s, u j - v a * ∏ j ∈ s, v j
        = (u a - v a) * ∏ j ∈ s, u j + v a * (∏ j ∈ s, u j - ∏ j ∈ s, v j) := by ring
    rw [hsplit]
    have htri := norm_add_le ((u a - v a) * ∏ j ∈ s, u j) (v a * (∏ j ∈ s, u j - ∏ j ∈ s, v j))
    rw [norm_mul, norm_mul, norm_prod] at htri
    have hprod_u : ∏ j ∈ s, ‖u j‖ ≤ ∏ j ∈ s, M j := by
      gcongr with j hj; exact hus j hj
    have ht1 : ‖u a - v a‖ * ∏ j ∈ s, ‖u j‖ ≤ ‖u a - v a‖ * ∏ j ∈ s, M j :=
      mul_le_mul_of_nonneg_left hprod_u (norm_nonneg _)
    have ht2 : ‖v a‖ * ‖∏ j ∈ s, u j - ∏ j ∈ s, v j‖
        ≤ M a * ∑ j ∈ s, ‖u j - v j‖ * ∏ k ∈ s.erase j, M k :=
      mul_le_mul (hv a (Finset.mem_insert_self a s)) ih' (norm_nonneg _) (hM a (Finset.mem_insert_self a s))
    have hsum_rew : M a * ∑ j ∈ s, ‖u j - v j‖ * ∏ k ∈ s.erase j, M k
        = ∑ j ∈ s, ‖u j - v j‖ * ∏ k ∈ (insert a s).erase j, M k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have haj : a ≠ j := fun h => ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne haj, Finset.prod_insert (by simp [ha])]; ring
    linarith only [htri, ht1, ht2, hsum_rew]

/-! ### Part 2B: Single-Column Tilted Perturbation (Likelihood Ratio, TV, Mean, Variance, Stripped CF) -/

/-- Smoothed single-column exponent `Â(m)` (without constant `C_0(b)`):
equals `h * kwQ b x m + δ_lin * (b - 1) * (m - x b)` on the core `|m - x b| ≤ R_star`,
and equals `M_A` on the tail `|m - x b| > R_star`. -/
public noncomputable def engine1ColExp (b : ℕ) (x h δ_lin R_star M_A : ℝ) (m : ℕ) : ℝ :=
  if |(m : ℝ) - x * (b : ℝ)| ≤ R_star then
    h * kwQ b x m + δ_lin * ((b : ℝ) - 1) * ((m : ℝ) - x * (b : ℝ))
  else M_A

/-- Uniform pointwise bound `|engine1ColExp b x h δ_lin R_star M_A m| ≤ 1 / 10` for all `m : ℕ`. -/
public theorem engine1ColExp_abs_le {b : ℕ} {x h δ_lin R_star M_A μ_i : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hh0 : 0 ≤ h)
    (hμ_ge : x * (b : ℝ) ≤ μ_i)
    (hcore_h : h * (R_star ^ 2 + R_star + μ_i) ≤ 1 / 20)
    (hcore_δ : |δ_lin * ((b : ℝ) - 1)| * R_star ≤ 1 / 20)
    (hMA0 : 0 ≤ M_A) (hMA_le : M_A ≤ 1 / 10) (m : ℕ) :
    |engine1ColExp b x h δ_lin R_star M_A m| ≤ 1 / 10 := by
  unfold engine1ColExp
  split_ifs with hcore
  · have hR0 : 0 ≤ R_star := le_trans (abs_nonneg _) hcore
    have hq_le : |kwQ b x m| ≤ R_star ^ 2 + R_star + μ_i := by
      have hid : kwQ b x m = ((m : ℝ) - x * (b : ℝ)) ^ 2 - (1 - 2 * x) * ((m : ℝ) - x * (b : ℝ))
          - x * (1 - x) * (b : ℝ) := by unfold kwQ; ring
      rw [hid]
      have h1 := abs_sub (((m : ℝ) - x * (b : ℝ)) ^ 2 - (1 - 2 * x) * ((m : ℝ) - x * (b : ℝ))) (x * (1 - x) * (b : ℝ))
      have h2 := abs_sub (((m : ℝ) - x * (b : ℝ)) ^ 2) ((1 - 2 * x) * ((m : ℝ) - x * (b : ℝ)))
      have ha : |((m : ℝ) - x * (b : ℝ)) ^ 2| ≤ R_star ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcore 2
      have hb : |(1 - 2 * x) * ((m : ℝ) - x * (b : ℝ))| ≤ R_star := by
        rw [abs_mul]
        have h12 : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith only [h12, hcore, abs_nonneg ((m : ℝ) - x * (b : ℝ)), hR0]
      have hc : |x * (1 - x) * (b : ℝ)| ≤ μ_i := by
        have h1x : 0 ≤ 1 - x := by linarith
        have hnn : 0 ≤ x * (1 - x) * (b : ℝ) := by positivity
        rw [abs_of_nonneg hnn]
        have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg hx0 (Nat.cast_nonneg b)
        nlinarith only [hμ_ge, hxb, hx0, hx1]
      linarith only [h1, h2, ha, hb, hc]
    have htri := abs_add_le (h * kwQ b x m) (δ_lin * ((b : ℝ) - 1) * ((m : ℝ) - x * (b : ℝ)))
    rw [abs_mul, abs_of_nonneg hh0, abs_mul] at htri
    have h1 := mul_le_mul_of_nonneg_left hq_le hh0
    have h2 := mul_le_mul_of_nonneg_left hcore (abs_nonneg (δ_lin * ((b : ℝ) - 1)))
    linarith only [htri, h1, h2, hcore_h, hcore_δ]
  · rw [abs_of_nonneg hMA0]; exact hMA_le

/-- Likelihood ratio and total-variation bounds for `tiltedColPMF` against `Bin(b, x_α)`. -/
public theorem tiltedCol_lr_and_tv {b : ℕ} {x t h δ_lin α R_star M_A μ_i τ_tail : ℝ}
    (hx0 : 0 < x) (hx45 : x ≤ 4 / 5)
    (ht0 : 0 < t) (hh0 : 0 < h) (hh_le : h ≤ 3 * t / 2)
    (hμ_nn : 0 ≤ μ_i) (hμ_ge : x * (b : ℝ) ≤ μ_i)
    (hδ_le : |δ_lin * ((b : ℝ) - 1)| ≤ t * μ_i)
    (hα_le : |α| ≤ 2 * t * μ_i)
    (hMA0 : 0 ≤ M_A) (hMA_le : M_A ≤ 1 / 10)
    (htμ : t * μ_i ≤ 1 / 1000) (htμ2 : t * μ_i ^ 2 ≤ 1 / 10000)
    (hcore_h : h * (R_star ^ 2 + R_star + μ_i) ≤ 1 / 20)
    (hcore_δ : |δ_lin * ((b : ℝ) - 1)| * R_star ≤ 1 / 20)
    (hτ_nn : 0 ≤ τ_tail)
    (htail : ∀ y : ℝ, 0 < y → y ≤ 9 / 10 → |y - x| * (b : ℝ) ≤ 1 / 2 →
      ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x * (b : ℝ)|), binomPMF b y m ≤ τ_tail) :
    let A := engine1ColExp b x h δ_lin R_star M_A
    let p := tiltedColPMF b x A α
    let D_α : ℝ := 1 - x + x * Real.exp (-α)
    let x_α : ℝ := x * Real.exp (-α) / D_α
    (∀ m ∈ range (b + 1), Real.exp (-(1 / 2 : ℝ)) * binomPMF b x_α m ≤ p m
      ∧ p m ≤ Real.exp (1 / 2 : ℝ) * binomPMF b x_α m)
    ∧ ∑ m ∈ range (b + 1), |p m - binomPMF b x_α m|
        ≤ 40 * t * μ_i * (1 + Real.sqrt μ_i) + 10 * τ_tail := by
  intro A p D_α x_α
  have hx1 : x < 1 := by linarith
  have hA10 : ∀ m ∈ range (b + 1), |A m| ≤ 1 / 10 := fun m _ =>
    engine1ColExp_abs_le hx0.le hx1.le hh0.le hμ_ge hcore_h hcore_δ hMA0 hMA_le m
  have hlin := binomPMF_mul_exp_linear b (c := -α) hx0 hx1
  dsimp only at hlin
  have hD_pos : 0 < D_α := hlin.1
  have hxα0 : 0 < x_α := hlin.2.1
  have hxα1 : x_α < 1 := hlin.2.2.1
  have hα_half : |-α| ≤ 1 / 2 := by rw [abs_neg]; linarith only [hα_le, htμ]
  have h1x_pos : 0 < 1 - x := by linarith
  have h1xα_pos : 0 < 1 - x_α := by linarith
  have hdiff_x : |x_α - x| ≤ 8 * t * μ_i * x * (1 - x) := by
    have h1 := hlin.2.2.2.2.2.2.1 hα_half
    rw [abs_neg] at h1
    have h2 := mul_le_mul_of_nonneg_right hα_le (show 0 ≤ 4 * x * (1 - x) by positivity)
    linarith only [h1, h2, show 4 * |α| * x * (1 - x) = |α| * (4 * x * (1 - x)) by ring,
      show 2 * t * μ_i * (4 * x * (1 - x)) = 8 * t * μ_i * x * (1 - x) by ring]
  have hxα_910 : x_α ≤ 9 / 10 := by
    have h1 : |x_α - x| ≤ 1 / 10 := by
      have hx1x : x * (1 - x) ≤ 1 := by nlinarith only [hx0, hx1]
      have h8t : 0 ≤ 8 * t * μ_i := by positivity
      have h2 := mul_le_mul_of_nonneg_left hx1x h8t
      linarith only [hdiff_x, h2, htμ, show 8 * t * μ_i * (x * (1 - x)) = 8 * t * μ_i * x * (1 - x) by ring]
    linarith only [(abs_le.mp h1).2, hx45]
  have hdiff_b : |x_α - x| * (b : ℝ) ≤ 1 / 2 := by
    have h1 : |x_α - x| * (b : ℝ) ≤ 8 * t * μ_i ^ 2 := by
      have h1a := mul_le_mul_of_nonneg_right hdiff_x (Nat.cast_nonneg b)
      have h1b : x * (1 - x) * (b : ℝ) ≤ μ_i := by
        have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg hx0.le (Nat.cast_nonneg b)
        nlinarith only [hμ_ge, hxb, hx0, hx1]
      have h1c := mul_le_mul_of_nonneg_left h1b (show 0 ≤ 8 * t * μ_i by positivity)
      linarith only [h1a, h1c, show 8 * t * μ_i * x * (1 - x) * (b : ℝ) = 8 * t * μ_i * (x * (1 - x) * (b : ℝ)) by ring,
        show 8 * t * μ_i * μ_i = 8 * t * μ_i ^ 2 by ring]
    linarith only [h1, htμ2]
  have hpmf_α_nn : ∀ m, 0 ≤ binomPMF b x_α m := fun m => by
    unfold binomPMF; positivity
  -- Part 1: Likelihood ratio from `tiltedColPMF_ratio_x_alpha`!
  have hlr_raw := tiltedColPMF_ratio_x_alpha b hx0 hx1 A α hA10
  dsimp only at hlr_raw
  have hlr : ∀ m ∈ range (b + 1), Real.exp (-(1 / 2 : ℝ)) * binomPMF b x_α m ≤ p m
      ∧ p m ≤ Real.exp (1 / 2 : ℝ) * binomPMF b x_α m := fun m hm => by
    obtain ⟨hlo, hhi⟩ := hlr_raw m hm
    constructor
    · refine le_trans ?_ hlo
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (hpmf_α_nn m)
    · refine le_trans hhi ?_
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (hpmf_α_nn m)
  refine ⟨hlr, ?_⟩
  -- Part 2: TV bound `∑ |p m - binomPMF b x_α m| ≤ 4 * ∑ binomPMF b x_α m * |A m|`!
  set Z' : ℝ := ∑ r ∈ range (b + 1), binomPMF b x_α r * Real.exp (A r)
  have hrew_m : ∀ r ∈ range (b + 1),
      binomPMF b x r * Real.exp (A r - α * (r : ℝ))
        = D_α ^ b * (binomPMF b x_α r * Real.exp (A r)) := fun r hr => by
    have hrb : r ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show A r - α * (r : ℝ) = (-α) * (r : ℝ) + A r by ring, Real.exp_add, ← mul_assoc,
        hlin.2.2.2.2.1 r hrb]; ring
  have hZ_eq : tiltedColZ b x A α = D_α ^ b * Z' := by
    unfold tiltedColZ; rw [Finset.sum_congr rfl hrew_m, ← Finset.mul_sum]
  have hZ'_lo : 1 / 2 ≤ Z' := by
    have h1 : Real.exp (-(1 / 10 : ℝ)) ≤ Z' := by
      calc Real.exp (-(1 / 10 : ℝ)) = ∑ r ∈ range (b + 1), binomPMF b x_α r * Real.exp (-(1 / 10 : ℝ)) := by
              rw [← Finset.sum_mul, binomPMF_sum_eq_one, one_mul]
        _ ≤ Z' := Finset.sum_le_sum fun r hr =>
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hA10 r hr)).1) (hpmf_α_nn r)
    have h2 : 1 / 2 ≤ Real.exp (-(1 / 10 : ℝ)) := by linarith only [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    linarith only [h1, h2]
  have hZ'_pos : 0 < Z' := by linarith only [hZ'_lo]
  have hp_eq : ∀ m ∈ range (b + 1), p m = binomPMF b x_α m * Real.exp (A m) / Z' := fun m hm => by
    dsimp only [p]; unfold tiltedColPMF
    change binomPMF b x m * Real.exp (A m - α * (m : ℝ)) / tiltedColZ b x A α = _
    rw [hrew_m m hm, hZ_eq]
    have hDb : D_α ^ b ≠ 0 := (pow_pos hD_pos b).ne'
    field_simp [hDb, hZ'_pos.ne']
  have hexp_lip : ∀ m ∈ range (b + 1), |Real.exp (A m) - 1| ≤ 2 * |A m| := fun m hm => by
    have h1 := abs_exp_sub_one_sub_le (u := A m) (by linarith only [hA10 m hm])
    have h2 : |Real.exp (A m) - 1| ≤ |Real.exp (A m) - 1 - A m| + |A m| := by
      simpa [sub_add_cancel] using abs_add_le (Real.exp (A m) - 1 - A m) (A m)
    have h3 : (A m) ^ 2 ≤ |A m| := by rw [← sq_abs (A m)]; nlinarith only [hA10 m hm, abs_nonneg (A m)]
    linarith only [h1, h2, h3]
  have hZ'_diff : |Z' - 1| ≤ 2 * ∑ r ∈ range (b + 1), binomPMF b x_α r * |A r| := by
    have h1 : Z' - 1 = ∑ r ∈ range (b + 1), binomPMF b x_α r * (Real.exp (A r) - 1) := by
      dsimp only [Z']
      have : ∑ r ∈ range (b + 1), binomPMF b x_α r * (Real.exp (A r) - 1)
          = (∑ r ∈ range (b + 1), binomPMF b x_α r * Real.exp (A r)) - ∑ r ∈ range (b + 1), binomPMF b x_α r := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one]
      rw [this, binomPMF_sum_eq_one]
    rw [h1]
    calc |∑ r ∈ range (b + 1), binomPMF b x_α r * (Real.exp (A r) - 1)|
        ≤ ∑ r ∈ range (b + 1), |binomPMF b x_α r * (Real.exp (A r) - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ range (b + 1), binomPMF b x_α r * (2 * |A r|) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [abs_mul, abs_of_nonneg (hpmf_α_nn r)]
          exact mul_le_mul_of_nonneg_left (hexp_lip r hr) (hpmf_α_nn r)
      _ = 2 * ∑ r ∈ range (b + 1), binomPMF b x_α r * |A r| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
  have htv_le : ∑ m ∈ range (b + 1), |p m - binomPMF b x_α m|
      ≤ 8 * ∑ m ∈ range (b + 1), binomPMF b x_α m * |A m| := by
    have hpt : ∀ m ∈ range (b + 1),
        |p m - binomPMF b x_α m| ≤ 2 * (binomPMF b x_α m * (2 * |A m| + |Z' - 1|)) := fun m hm => by
      rw [hp_eq m hm]
      have hrew : binomPMF b x_α m * Real.exp (A m) / Z' - binomPMF b x_α m
          = binomPMF b x_α m * ((Real.exp (A m) - 1) - (Z' - 1)) / Z' := by field_simp [hZ'_pos.ne']; ring
      rw [hrew, abs_div, abs_mul, abs_of_nonneg (hpmf_α_nn m), abs_of_pos hZ'_pos]
      have hnum : |(Real.exp (A m) - 1) - (Z' - 1)| ≤ 2 * |A m| + |Z' - 1| :=
        le_trans (abs_sub _ _) (add_le_add (hexp_lip m hm) le_rfl)
      rw [div_le_iff₀ hZ'_pos]
      have h1 := mul_le_mul_of_nonneg_left hnum (hpmf_α_nn m)
      have hnn : 0 ≤ binomPMF b x_α m * (2 * |A m| + |Z' - 1|) := by
        exact mul_nonneg (hpmf_α_nn m) (by positivity)
      nlinarith only [h1, hZ'_lo, hnn]
    calc ∑ m ∈ range (b + 1), |p m - binomPMF b x_α m|
        ≤ ∑ m ∈ range (b + 1), 2 * (binomPMF b x_α m * (2 * |A m| + |Z' - 1|)) := Finset.sum_le_sum hpt
      _ = 4 * (∑ m ∈ range (b + 1), binomPMF b x_α m * |A m|) + 2 * |Z' - 1| := by
          have hsp : ∀ m : ℕ, 2 * (binomPMF b x_α m * (2 * |A m| + |Z' - 1|))
              = 4 * (binomPMF b x_α m * |A m|) + (2 * |Z' - 1|) * binomPMF b x_α m := fun m => by ring
          simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, binomPMF_sum_eq_one, mul_one]
      _ ≤ 8 * ∑ m ∈ range (b + 1), binomPMF b x_α m * |A m| := by linarith only [hZ'_diff]
  -- Now bound `∑ binomPMF b x_α m * |A m|` by splitting core + tail!
  have hEA : ∑ m ∈ range (b + 1), binomPMF b x_α m * |A m|
      ≤ 5 * t * μ_i * (1 + Real.sqrt μ_i) + τ_tail := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (range (b + 1))
      (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star) (fun m : ℕ => binomPMF b x_α m * |A m|)).symm
    rw [hsplit]
    have htail_bd : ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => ¬ |(m : ℝ) - x * (b : ℝ)| ≤ R_star),
        binomPMF b x_α m * |A m| ≤ τ_tail := by
      have h1 : (range (b + 1)).filter (fun m : ℕ => ¬ |(m : ℝ) - x * (b : ℝ)| ≤ R_star)
          = (range (b + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x * (b : ℝ)|) := by
        ext m; simp [not_le]
      rw [h1]
      calc ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x * (b : ℝ)|), binomPMF b x_α m * |A m|
          ≤ ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x * (b : ℝ)|), binomPMF b x_α m * 1 :=
            Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
              (le_trans (hA10 m (Finset.mem_filter.mp hm).1) (by norm_num)) (hpmf_α_nn m)
        _ ≤ τ_tail := by simp_rw [mul_one]; exact htail x_α hxα0 hxα_910 hdiff_b
    -- On core, `|A m| ≤ h * |kwQ b x m| + (t μ_i) * |m - x b|`!
    -- Bound under `Bin(b, x_α)` via `binom_kwQ_recenter` and Cauchy–Schwarz!
    have hcore_bd : ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star),
        binomPMF b x_α m * |A m| ≤ 5 * t * μ_i * (1 + Real.sqrt μ_i) := by
      set σ2α : ℝ := (b : ℝ) * x_α * (1 - x_α)
      have hσ2α_nn : 0 ≤ σ2α := by dsimp only [σ2α]; positivity
      have hσ2α_le : σ2α ≤ 2 * μ_i := by
        have h1 : x_α * (b : ℝ) ≤ x * (b : ℝ) + |x_α - x| * (b : ℝ) := by
          have := (abs_le.mp (le_refl |x_α - x|)).2
          nlinarith only [this, (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
        -- Actually `|x_α - x| * b ≤ 8 t μ_i^2 ≤ μ_i`!
        have h2 : |x_α - x| * (b : ℝ) ≤ μ_i := by
          have h1a := mul_le_mul_of_nonneg_right hdiff_x (Nat.cast_nonneg b)
          have h1b : x * (1 - x) * (b : ℝ) ≤ μ_i := by
            have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg hx0.le (Nat.cast_nonneg b)
            nlinarith only [hμ_ge, hxb, hx0, hx1]
          have h1c := mul_le_mul_of_nonneg_left h1b (show 0 ≤ 8 * t * μ_i by positivity)
          have h1d : 8 * t * μ_i * μ_i ≤ μ_i := by nlinarith only [htμ, hμ_nn]
          linarith only [h1a, h1c, h1d, show 8 * t * μ_i * x * (1 - x) * (b : ℝ) = 8 * t * μ_i * (x * (1 - x) * (b : ℝ)) by ring]
        dsimp only [σ2α]
        have hxbα : 0 ≤ x_α * (b : ℝ) := mul_nonneg hxα0.le (Nat.cast_nonneg b)
        nlinarith only [h1, h2, hμ_ge, hxbα, hxα0, hxα1]
      have hshift_b : |x_α - x| * (b : ℝ) ≤ 8 * t * μ_i ^ 2 := by
        have h1a := mul_le_mul_of_nonneg_right hdiff_x (Nat.cast_nonneg b)
        have h1b : x * (1 - x) * (b : ℝ) ≤ μ_i := by
          have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg hx0.le (Nat.cast_nonneg b)
          nlinarith only [hμ_ge, hxb, hx0, hx1]
        have h1c := mul_le_mul_of_nonneg_left h1b (show 0 ≤ 8 * t * μ_i by positivity)
        linarith only [h1a, h1c, show 8 * t * μ_i * x * (1 - x) * (b : ℝ) = 8 * t * μ_i * (x * (1 - x) * (b : ℝ)) by ring,
          show 8 * t * μ_i * μ_i = 8 * t * μ_i ^ 2 by ring]
      have hEZα : ∑ m ∈ range (b + 1), binomPMF b x_α m * |(m : ℝ) - x_α * (b : ℝ)| ≤ Real.sqrt σ2α := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range (b + 1))
          (fun m => Real.sqrt (binomPMF b x_α m))
          (fun m => Real.sqrt (binomPMF b x_α m) * |(m : ℝ) - x_α * (b : ℝ)|)
        have hlhs : ∑ m ∈ range (b + 1), Real.sqrt (binomPMF b x_α m) * (Real.sqrt (binomPMF b x_α m) * |(m : ℝ) - x_α * (b : ℝ)|)
            = ∑ m ∈ range (b + 1), binomPMF b x_α m * |(m : ℝ) - x_α * (b : ℝ)| := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← mul_assoc, Real.mul_self_sqrt (hpmf_α_nn m)]
        have hr1 : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x_α m)) ^ 2 = 1 := by
          simp_rw [Real.sq_sqrt (hpmf_α_nn _)]; exact binomPMF_sum_eq_one b x_α
        have hr2 : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x_α m) * |(m : ℝ) - x_α * (b : ℝ)|) ^ 2 = σ2α := by
          have heq : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x_α m) * |(m : ℝ) - x_α * (b : ℝ)|) ^ 2
              = ∑ m ∈ range (b + 1), binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [mul_pow, Real.sq_sqrt (hpmf_α_nn m), sq_abs]
          rw [heq, binom_central_pow_2]
        rw [hlhs, hr1, hr2, one_mul] at hcs
        have hsum_nn : 0 ≤ ∑ m ∈ range (b + 1), binomPMF b x_α m * |(m : ℝ) - x_α * (b : ℝ)| :=
          Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_α_nn m) (abs_nonneg _)
        nlinarith only [hcs, Real.sq_sqrt hσ2α_nn, hsum_nn, Real.sqrt_nonneg σ2α]
      have hEQα : ∑ m ∈ range (b + 1), binomPMF b x_α m * |kwQ b x_α m| ≤ 2 * σ2α := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range (b + 1))
          (fun m => Real.sqrt (binomPMF b x_α m))
          (fun m => Real.sqrt (binomPMF b x_α m) * |kwQ b x_α m|)
        have hlhs : ∑ m ∈ range (b + 1), Real.sqrt (binomPMF b x_α m) * (Real.sqrt (binomPMF b x_α m) * |kwQ b x_α m|)
            = ∑ m ∈ range (b + 1), binomPMF b x_α m * |kwQ b x_α m| := by
          refine Finset.sum_congr rfl fun m _ => ?_; rw [← mul_assoc, Real.mul_self_sqrt (hpmf_α_nn m)]
        have hr1 : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x_α m)) ^ 2 = 1 := by
          simp_rw [Real.sq_sqrt (hpmf_α_nn _)]; exact binomPMF_sum_eq_one b x_α
        have hr2 : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x_α m) * |kwQ b x_α m|) ^ 2 ≤ 2 * σ2α ^ 2 := by
          have heq : ∑ m ∈ range (b + 1), (Real.sqrt (binomPMF b x_α m) * |kwQ b x_α m|) ^ 2
              = ∑ m ∈ range (b + 1), binomPMF b x_α m * (kwQ b x_α m) ^ 2 := by
            refine Finset.sum_congr rfl fun m _ => ?_; rw [mul_pow, Real.sq_sqrt (hpmf_α_nn m), sq_abs]
          rw [heq, binom_var_Q_exact]
          rcases Nat.eq_zero_or_pos b with rfl | hbpos
          · simp [σ2α]
          · have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbpos
            have h1 : (b : ℝ) * ((b : ℝ) - 1) / 2 ≤ (b : ℝ) ^ 2 / 2 := by nlinarith only [hb1]
            have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * x_α ^ 2 * (1 - x_α) ^ 2 by positivity)
            dsimp only [σ2α]; linarith only [h2,
              show 4 * x_α ^ 2 * (1 - x_α) ^ 2 * ((b : ℝ) ^ 2 / 2) = 2 * ((b : ℝ) * x_α * (1 - x_α)) ^ 2 by ring]
        rw [hlhs, hr1, one_mul] at hcs
        have hsum_nn : 0 ≤ ∑ m ∈ range (b + 1), binomPMF b x_α m * |kwQ b x_α m| :=
          Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_α_nn m) (abs_nonneg _)
        nlinarith only [hcs, hr2, hsum_nn, hσ2α_nn]
      -- On the core, bound `|A m|` pointwise by `h |kwQ b x_α m| + (2 h |x_α - x| b + t μ_i) |m - x_α b| + h (|x_α - x| b)^2 + t μ_i |x_α - x| b`:
      have hpt : ∀ m ∈ (range (b + 1)).filter (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star),
          binomPMF b x_α m * |A m|
            ≤ binomPMF b x_α m * (h * |kwQ b x_α m|
                + (2 * h * (|x_α - x| * (b : ℝ)) + t * μ_i) * |(m : ℝ) - x_α * (b : ℝ)|
                + (h * (|x_α - x| * (b : ℝ)) ^ 2 + t * μ_i * (|x_α - x| * (b : ℝ)))) := fun m hm => by
        have hcore := (Finset.mem_filter.mp hm).2
        have hAm : A m = h * kwQ b x m + δ_lin * ((b : ℝ) - 1) * ((m : ℝ) - x * (b : ℝ)) := by
          dsimp only [A]; unfold engine1ColExp; simp only [hcore, ↓reduceIte]
        rw [hAm]
        refine mul_le_mul_of_nonneg_left ?_ (hpmf_α_nn m)
        have hrec := binom_kwQ_recenter b x x_α m
        have hq_bd : |kwQ b x m| ≤ |kwQ b x_α m| + 2 * (|x_α - x| * (b : ℝ)) * |(m : ℝ) - x_α * (b : ℝ)|
            + (|x_α - x| * (b : ℝ)) ^ 2 := by
          rw [hrec]
          have h1 := abs_add_le (kwQ b x_α m + 2 * (x_α - x) * ((b : ℝ) - 1) * ((m : ℝ) - x_α * (b : ℝ)))
            ((x_α - x) ^ 2 * (b : ℝ) * ((b : ℝ) - 1))
          have h2 := abs_add_le (kwQ b x_α m) (2 * (x_α - x) * ((b : ℝ) - 1) * ((m : ℝ) - x_α * (b : ℝ)))
          rcases Nat.eq_zero_or_pos b with rfl | hbpos
          · have hm0 : m = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
            subst hm0; simp [kwQ]
          · have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbpos
            have hb_sub : |(b : ℝ) - 1| ≤ (b : ℝ) := by rw [abs_of_nonneg (by linarith only [hb1])]; linarith only [hb1]
            have ha : |2 * (x_α - x) * ((b : ℝ) - 1) * ((m : ℝ) - x_α * (b : ℝ))|
                ≤ 2 * (|x_α - x| * (b : ℝ)) * |(m : ℝ) - x_α * (b : ℝ)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
              have h3 := mul_le_mul_of_nonneg_left hb_sub (show 0 ≤ 2 * |x_α - x| by positivity)
              have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg ((m : ℝ) - x_α * (b : ℝ)))
              linarith only [h4, show 2 * |x_α - x| * (b : ℝ) * |(m : ℝ) - x_α * (b : ℝ)|
                  = 2 * (|x_α - x| * (b : ℝ)) * |(m : ℝ) - x_α * (b : ℝ)| by ring]
            have hb : |(x_α - x) ^ 2 * (b : ℝ) * ((b : ℝ) - 1)| ≤ (|x_α - x| * (b : ℝ)) ^ 2 := by
              have hnn : 0 ≤ (x_α - x) ^ 2 * (b : ℝ) * ((b : ℝ) - 1) := by
                have : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) := by nlinarith only [hb1]
                rw [mul_assoc]; exact mul_nonneg (sq_nonneg _) this
              rw [abs_of_nonneg hnn]
              have h3 : (b : ℝ) * ((b : ℝ) - 1) ≤ (b : ℝ) ^ 2 := by nlinarith only [hb1]
              have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (x_α - x))
              rw [mul_pow, sq_abs]
              linarith only [h4, show (x_α - x) ^ 2 * ((b : ℝ) * ((b : ℝ) - 1)) = (x_α - x) ^ 2 * (b : ℝ) * ((b : ℝ) - 1) by ring]
            linarith only [h1, h2, ha, hb]
        have hz_bd : |(m : ℝ) - x * (b : ℝ)| ≤ |(m : ℝ) - x_α * (b : ℝ)| + |x_α - x| * (b : ℝ) := by
          have hid : (m : ℝ) - x * (b : ℝ) = ((m : ℝ) - x_α * (b : ℝ)) + (x_α - x) * (b : ℝ) := by ring
          rw [hid]
          have := abs_add_le ((m : ℝ) - x_α * (b : ℝ)) ((x_α - x) * (b : ℝ))
          have hb_abs : |(b : ℝ)| = (b : ℝ) := abs_of_nonneg (Nat.cast_nonneg b)
          rwa [abs_mul (x_α - x) (b : ℝ), hb_abs] at this
        have htri := abs_add_le (h * kwQ b x m) (δ_lin * ((b : ℝ) - 1) * ((m : ℝ) - x * (b : ℝ)))
        rw [abs_mul, abs_of_pos hh0, abs_mul] at htri
        have h1 := mul_le_mul_of_nonneg_left hq_bd hh0.le
        have h2 := mul_le_mul hδ_le hz_bd (abs_nonneg _) (by positivity)
        linarith only [htri, h1, h2]
      calc ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star), binomPMF b x_α m * |A m|
          ≤ ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star),
              binomPMF b x_α m * (h * |kwQ b x_α m|
                + (2 * h * (|x_α - x| * (b : ℝ)) + t * μ_i) * |(m : ℝ) - x_α * (b : ℝ)|
                + (h * (|x_α - x| * (b : ℝ)) ^ 2 + t * μ_i * (|x_α - x| * (b : ℝ)))) :=
            Finset.sum_le_sum hpt
        _ ≤ ∑ m ∈ range (b + 1),
              binomPMF b x_α m * (h * |kwQ b x_α m|
                + (2 * h * (|x_α - x| * (b : ℝ)) + t * μ_i) * |(m : ℝ) - x_α * (b : ℝ)|
                + (h * (|x_α - x| * (b : ℝ)) ^ 2 + t * μ_i * (|x_α - x| * (b : ℝ)))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => ?_
            exact mul_nonneg (hpmf_α_nn m) (by positivity)
        _ = h * (∑ m ∈ range (b + 1), binomPMF b x_α m * |kwQ b x_α m|)
            + (2 * h * (|x_α - x| * (b : ℝ)) + t * μ_i) * (∑ m ∈ range (b + 1), binomPMF b x_α m * |(m : ℝ) - x_α * (b : ℝ)|)
            + (h * (|x_α - x| * (b : ℝ)) ^ 2 + t * μ_i * (|x_α - x| * (b : ℝ))) := by
            have hsp : ∀ m : ℕ,
                binomPMF b x_α m * (h * |kwQ b x_α m|
                  + (2 * h * (|x_α - x| * (b : ℝ)) + t * μ_i) * |(m : ℝ) - x_α * (b : ℝ)|
                  + (h * (|x_α - x| * (b : ℝ)) ^ 2 + t * μ_i * (|x_α - x| * (b : ℝ))))
                = h * (binomPMF b x_α m * |kwQ b x_α m|)
                  + (2 * h * (|x_α - x| * (b : ℝ)) + t * μ_i) * (binomPMF b x_α m * |(m : ℝ) - x_α * (b : ℝ)|)
                  + (h * (|x_α - x| * (b : ℝ)) ^ 2 + t * μ_i * (|x_α - x| * (b : ℝ))) * binomPMF b x_α m :=
              fun m => by ring
            simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, binomPMF_sum_eq_one, mul_one]
        _ ≤ h * (2 * σ2α) + (2 * h * (|x_α - x| * (b : ℝ)) + t * μ_i) * Real.sqrt σ2α
            + (h * (|x_α - x| * (b : ℝ)) ^ 2 + t * μ_i * (|x_α - x| * (b : ℝ))) := by
            have h1 := mul_le_mul_of_nonneg_left hEQα hh0.le
            have h2 := mul_le_mul_of_nonneg_left hEZα (show 0 ≤ 2 * h * (|x_α - x| * (b : ℝ)) + t * μ_i by positivity)
            linarith only [h1, h2]
        _ ≤ 5 * t * μ_i * (1 + Real.sqrt μ_i) := by
            -- Note: `h * (2 σ2α) ≤ 3 t * (2 μ_i) = 6 t μ_i`! Wait: `6 > 5`! Let's bound `2 σ2α ≤ 2.2 μ_i`!
            -- Better yet: `h * 2 σ2α ≤ 3 t * 2 μ_i` — wait, `x_α * b ≤ μ_i + 8 t μ_i^2 ≤ 1.001 μ_i`, so `σ2α ≤ 1.001 μ_i`, `h * 2 σ2α ≤ 3.003 t μ_i`!!
            have hσ2α_tight : σ2α ≤ (101 / 100 : ℝ) * μ_i := by
              have h1 : x_α * (b : ℝ) ≤ x * (b : ℝ) + |x_α - x| * (b : ℝ) := by
                have := (abs_le.mp (le_refl |x_α - x|)).2
                nlinarith only [this, (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
              have h2 : |x_α - x| * (b : ℝ) ≤ (1 / 100 : ℝ) * μ_i := by
                have h2a : 8 * t * μ_i ^ 2 ≤ (1 / 100 : ℝ) * μ_i := by nlinarith only [htμ, hμ_nn]
                linarith only [hshift_b, h2a]
              dsimp only [σ2α]
              have hxbα : 0 ≤ x_α * (b : ℝ) := mul_nonneg hxα0.le (Nat.cast_nonneg b)
              nlinarith only [h1, h2, hμ_ge, hxbα, hxα0, hxα1]
            have hterm1 : h * (2 * σ2α) ≤ (303 / 100 : ℝ) * t * μ_i := by
              have h1 := mul_le_mul hh_le (mul_le_mul_of_nonneg_left hσ2α_tight zero_le_two) (by positivity) (by positivity)
              linarith only [h1, show 3 * t / 2 * (2 * ((101 / 100 : ℝ) * μ_i)) = (303 / 100 : ℝ) * t * μ_i by ring]
            have hsqrt_le : Real.sqrt σ2α ≤ (3 / 2 : ℝ) * Real.sqrt μ_i := by
              have hsq : Real.sqrt σ2α ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt μ_i) ^ 2 := by
                rw [Real.sq_sqrt hσ2α_nn, mul_pow, Real.sq_sqrt hμ_nn]
                nlinarith only [hσ2α_tight, hμ_nn]
              nlinarith only [hsq, Real.sqrt_nonneg σ2α, Real.sqrt_nonneg μ_i]
            have hsh_small : |x_α - x| * (b : ℝ) ≤ (1 / 100 : ℝ) * μ_i := by
              have h2a : 8 * t * μ_i ^ 2 ≤ (1 / 100 : ℝ) * μ_i := by nlinarith only [htμ, hμ_nn]
              linarith only [hshift_b, h2a]
            have hsh_le1 : |x_α - x| * (b : ℝ) ≤ 1 := by linarith only [hdiff_b]
            have hterm2 : (2 * h * (|x_α - x| * (b : ℝ)) + t * μ_i) * Real.sqrt σ2α
                ≤ 2 * t * μ_i * Real.sqrt μ_i := by
              have hc : 2 * h * (|x_α - x| * (b : ℝ)) + t * μ_i ≤ (103 / 100 : ℝ) * t * μ_i := by
                have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hh_le zero_le_two) hsh_small (by positivity) (by positivity)
                linarith only [h1]
              have h1 := mul_le_mul hc hsqrt_le (Real.sqrt_nonneg _) (by positivity)
              have hnn : 0 ≤ t * μ_i * Real.sqrt μ_i := by positivity
              nlinarith only [h1, hnn]
            have hterm3 : h * (|x_α - x| * (b : ℝ)) ^ 2 + t * μ_i * (|x_α - x| * (b : ℝ)) ≤ (3 / 2 : ℝ) * t * μ_i := by
              have hsq : (|x_α - x| * (b : ℝ)) ^ 2 ≤ |x_α - x| * (b : ℝ) := by
                nlinarith only [hsh_le1, mul_nonneg (abs_nonneg (x_α - x)) (Nat.cast_nonneg b)]
              have ha := mul_le_mul hh_le (le_trans hsq hsh_small) (sq_nonneg _) (by positivity)
              have hb := mul_le_mul_of_nonneg_left hsh_le1 (show 0 ≤ t * μ_i by positivity)
              have hnn : 0 ≤ t * μ_i := by positivity
              linarith only [ha, hb, hnn]
            have hnn1 : 0 ≤ t * μ_i := by positivity
            have hnn2 : 0 ≤ t * μ_i * Real.sqrt μ_i := by positivity
            linarith only [hterm1, hterm2, hterm3, hnn1, hnn2,
              show 5 * t * μ_i * (1 + Real.sqrt μ_i) = 5 * (t * μ_i) + 5 * (t * μ_i * Real.sqrt μ_i) by ring]
    linarith only [hcore_bd, htail_bd]
  linarith only [htv_le, hEA, hτ_nn]

/-! ### Exact `m ↦ b - m` Symmetry Upgrade of Krawtchouk–Walsh Moment Bounds to ALL `x ∈ [0, 1]` -/

private lemma binomPMF_reflect (b : ℕ) (x : ℝ) {m : ℕ} (hm : m ≤ b) :
    binomPMF b x (b - m) = binomPMF b (1 - x) m := by
  unfold binomPMF
  rw [Nat.choose_symm hm, Nat.sub_sub_self hm, sub_sub_cancel]; ring

private lemma kwQ_reflect (b : ℕ) (x : ℝ) {m : ℕ} (hm : m ≤ b) :
    kwQ b x (b - m) = kwQ b (1 - x) m := by
  unfold kwQ
  rw [Nat.cast_sub hm]; ring

/-- Upgrade of `binom_Zsq_kwQsq_le` to ALL `x ∈ [0, 1]` by `m ↦ b - m` reflection. -/
public theorem binom_Zsq_kwQsq_le_all (b : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x m) ^ 2
      ≤ 15000 * (1 + x * (b : ℝ)) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
  rcases le_or_gt x (4 / 5) with hx45 | hx45
  · exact binom_Zsq_kwQsq_le b hx0 hx45
  · have h1x0 : 0 ≤ 1 - x := by linarith
    have h1x45 : 1 - x ≤ 4 / 5 := by linarith
    have hrefl : ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * (kwQ b x m) ^ 2
        = ∑ m ∈ range (b + 1), binomPMF b (1 - x) m * ((m : ℝ) - (1 - x) * (b : ℝ)) ^ 2 * (kwQ b (1 - x) m) ^ 2 := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : b + 1 - 1 - m = b - m := by omega
      rw [hsub, binomPMF_reflect b x hmb, kwQ_reflect b x hmb, Nat.cast_sub hmb]
      ring
    rw [hrefl]
    have h := binom_Zsq_kwQsq_le b h1x0 h1x45
    have h1x_le_x : (1 - x) * (b : ℝ) ≤ x * (b : ℝ) := by nlinarith only [hx45, (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    have hsym : (1 - x) ^ 2 * (1 - (1 - x)) ^ 2 = x ^ 2 * (1 - x) ^ 2 := by ring
    have hnn : 0 ≤ 15000 * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) := by positivity
    nlinarith only [h, h1x_le_x, hsym, hnn]

/-- Upgrade of `binom_abs_Z_kwQ_sq_le` to ALL `x ∈ [0, 1]` by `m ↦ b - m` reflection. -/
public theorem binom_abs_Z_kwQ_sq_le_all (b : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| * (kwQ b x m) ^ 2
      ≤ 300 * Real.sqrt (1 + x * (b : ℝ)) * x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ) := by
  rcases le_or_gt x (4 / 5) with hx45 | hx45
  · exact binom_abs_Z_kwQ_sq_le b hx0 hx45
  · have h1x0 : 0 ≤ 1 - x := by linarith
    have h1x45 : 1 - x ≤ 4 / 5 := by linarith
    have hrefl : ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| * (kwQ b x m) ^ 2
        = ∑ m ∈ range (b + 1), binomPMF b (1 - x) m * |(m : ℝ) - (1 - x) * (b : ℝ)| * (kwQ b (1 - x) m) ^ 2 := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : b + 1 - 1 - m = b - m := by omega
      rw [hsub, binomPMF_reflect b x hmb, kwQ_reflect b x hmb, Nat.cast_sub hmb]
      have habs : |((b : ℝ) - (m : ℝ)) - x * (b : ℝ)| = |(m : ℝ) - (1 - x) * (b : ℝ)| := by
        rw [show ((b : ℝ) - (m : ℝ)) - x * (b : ℝ) = -((m : ℝ) - (1 - x) * (b : ℝ)) by ring, abs_neg]
      rw [habs]
    rw [hrefl]
    have h := binom_abs_Z_kwQ_sq_le b h1x0 h1x45
    have hsq : Real.sqrt (1 + (1 - x) * (b : ℝ)) ≤ Real.sqrt (1 + x * (b : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith only [hx45, (Nat.cast_nonneg b : (0 : ℝ) ≤ b)])
    have hsym : (1 - x) ^ 2 * (1 - (1 - x)) ^ 2 = x ^ 2 * (1 - x) ^ 2 := by ring
    have hnn : 0 ≤ 300 * (x ^ 2 * (1 - x) ^ 2 * (b.choose 2 : ℝ)) := by positivity
    nlinarith only [h, hsq, hsym, hnn]

/-- Upgrade of `binom_abs_Z_cube_kwQ_le` to ALL `x ∈ [0, 1]` by `m ↦ b - m` reflection. -/
public theorem binom_abs_Z_cube_kwQ_le_all (b : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3 * |kwQ b x m|
      ≤ 500 * (x * (b : ℝ)) * (1 + Real.sqrt (x * (b : ℝ))) * ((b : ℝ) * x * (1 - x)) := by
  rcases le_or_gt x (4 / 5) with hx45 | hx45
  · exact binom_abs_Z_cube_kwQ_le b hx0 hx45
  · have h1x0 : 0 ≤ 1 - x := by linarith
    have h1x45 : 1 - x ≤ 4 / 5 := by linarith
    have hrefl : ∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3 * |kwQ b x m|
        = ∑ m ∈ range (b + 1), binomPMF b (1 - x) m * |(m : ℝ) - (1 - x) * (b : ℝ)| ^ 3 * |kwQ b (1 - x) m| := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : b + 1 - 1 - m = b - m := by omega
      rw [hsub, binomPMF_reflect b x hmb, kwQ_reflect b x hmb, Nat.cast_sub hmb]
      have habs : |((b : ℝ) - (m : ℝ)) - x * (b : ℝ)| = |(m : ℝ) - (1 - x) * (b : ℝ)| := by
        rw [show ((b : ℝ) - (m : ℝ)) - x * (b : ℝ) = -((m : ℝ) - (1 - x) * (b : ℝ)) by ring, abs_neg]
      rw [habs]
    rw [hrefl]
    have h := binom_abs_Z_cube_kwQ_le b h1x0 h1x45
    have h1x_le_x : (1 - x) * (b : ℝ) ≤ x * (b : ℝ) := by nlinarith only [hx45, (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    have hsq : Real.sqrt ((1 - x) * (b : ℝ)) ≤ Real.sqrt (x * (b : ℝ)) := Real.sqrt_le_sqrt h1x_le_x
    have hprod_le : (1 - x) * (b : ℝ) * (1 + Real.sqrt ((1 - x) * (b : ℝ)))
        ≤ x * (b : ℝ) * (1 + Real.sqrt (x * (b : ℝ))) :=
      mul_le_mul h1x_le_x (by linarith only [hsq]) (by positivity) (by positivity)
    have hsym : (b : ℝ) * (1 - x) * (1 - (1 - x)) = (b : ℝ) * x * (1 - x) := by ring
    have hnn : 0 ≤ 500 * ((b : ℝ) * x * (1 - x)) := by positivity
    nlinarith only [h, hprod_le, hsym, hnn]

/-- Exact 3rd central moment of `Bin(b, x)`: `E[(Y - xb)^3] = (1 - 2x) b x (1 - x)`. -/
public theorem binom_central_pow_3 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 3
      = (1 - 2 * x) * ((b : ℝ) * x * (1 - x)) := by
  have h1 := binom_falling_moment 1 b x
  have h2 := binom_falling_moment 2 b x
  have h3 := binom_falling_moment 3 b x
  simp only [fallingReal, pow_one, mul_one] at h1 h2 h3
  have hm1 : ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) = (b : ℝ) * x := h1
  have hm2 : ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 2
      = (b : ℝ) * ((b : ℝ) - 1) * x ^ 2 + (b : ℝ) * x := by
    have hsp : ∀ m : ℕ, binomPMF b x m * (m : ℝ) ^ 2
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)) + binomPMF b x m * (m : ℝ) := fun m => by ring
    simp_rw [hsp, Finset.sum_add_distrib, h2, hm1]
  have hm3 : ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 3
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3
        + 3 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x := by
    have hsp : ∀ m : ℕ, binomPMF b x m * (m : ℝ) ^ 3
        = binomPMF b x m * ((m : ℝ) * (((m : ℝ) - 1) * ((m : ℝ) - 1 - 1)))
          + 3 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1))) + binomPMF b x m * (m : ℝ) := fun m => by ring
    simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h3, h2, hm1]; ring
  set u : ℝ := -x * (b : ℝ)
  have hsp : ∀ m : ℕ, binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 3
      = binomPMF b x m * (m : ℝ) ^ 3 + (3 * u) * (binomPMF b x m * (m : ℝ) ^ 2)
        + (3 * u ^ 2) * (binomPMF b x m * (m : ℝ)) + u ^ 3 * binomPMF b x m := fun m => by dsimp only [u]; ring
  simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, hm3, hm2, hm1, binomPMF_sum_eq_one]
  dsimp only [u]; ring


end ChiGnpE2E
