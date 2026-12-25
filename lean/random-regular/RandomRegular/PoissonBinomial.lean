module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Poisson-Binomial Fourier Modulus Bound (`RandomRegular.PoissonBinomial`)

Formalizes the characteristic-function modulus bound of Lemma 3.1 of Paper 11
(*Fourier bound for Poisson-binomial point probabilities*): for any finite family of
probabilities `p_i` and any `φ ∈ ℝ`,

  `∏_{i ∈ s} ‖(1 - p_i) + p_i e^{i φ}‖^2 ≤ exp(-2 * (∑_{i ∈ s} p_i (1 - p_i)) * (1 - cos φ))`,

and equivalently for the characteristic function `φ_S(t) = ∏_{i ∈ s} ((1 - p_i) + p_i e^{i t})`,

  `‖∏_{i ∈ s} ((1 - p_i) + p_i e^{i φ})‖^2 ≤ exp(-2 * (∑_{i ∈ s} p_i (1 - p_i)) * (1 - cos φ))`.
-/

@[expose] public section

namespace RandomRegular

open Finset

section PoissonBinomial

/-- Exact modulus-squared identity for a single Bernoulli characteristic function factor:
`‖(1 - p) + p e^{i φ}‖^2 = 1 - 2 p (1 - p) (1 - cos φ)`. -/
lemma bernoulli_cf_norm_sq_eq (p φ : ℝ) :
    ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 =
      1 - 2 * p * (1 - p) * (1 - Real.cos φ) := by
  have hexp : Complex.exp ((φ : ℂ) * Complex.I) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (φ : ℂ)
  have hnormSq :
      Complex.normSq ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
        ((1 - p) + p * Real.cos φ) ^ 2 + (p * Real.sin φ) ^ 2 := by
    rw [hexp]
    have hre : ((1 - (p : ℂ)) + (p : ℂ) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I)).re =
        (1 - p) + p * Real.cos φ := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : ((1 - (p : ℂ)) + (p : ℂ) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I)).im =
        p * Real.sin φ := by
      simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Complex.normSq_apply, hre, him]
    ring
  rw [Complex.sq_norm, hnormSq]
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  linear_combination p ^ 2 * htrig

/-- Single-factor exponential bound:
`‖(1 - p) + p e^{i φ}‖^2 ≤ exp(-2 p (1 - p) (1 - cos φ))`. -/
lemma bernoulli_cf_norm_sq_le_exp (p φ : ℝ) :
    ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.exp (-2 * p * (1 - p) * (1 - Real.cos φ)) := by
  rw [bernoulli_cf_norm_sq_eq]
  have h := Real.add_one_le_exp (-2 * p * (1 - p) * (1 - Real.cos φ))
  linarith

/-- **Lemma 3.1 (Poisson-Binomial Product Modulus Bound):**
For any finite family `p : ι → ℝ` over `s : Finset ι` and any `φ : ℝ`,
`∏_{i ∈ s} ‖(1 - p_i) + p_i e^{i φ}‖^2 ≤ exp(-2 * (∑_{i ∈ s} p_i (1 - p_i)) * (1 - cos φ))`. -/
theorem poisson_binomial_cf_prod_le_exp {ι : Type*} (s : Finset ι) (p : ι → ℝ) (φ : ℝ) :
    (∏ i ∈ s, ‖(1 - (p i : ℂ)) + (p i : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.exp (-2 * (∑ i ∈ s, p i * (1 - p i)) * (1 - Real.cos φ)) := by
  classical
  have hprod :
      (∏ i ∈ s, ‖(1 - (p i : ℂ)) + (p i : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2) ≤
        ∏ i ∈ s, Real.exp (-2 * p i * (1 - p i) * (1 - Real.cos φ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (bernoulli_cf_norm_sq_le_exp (p a) φ) ih
        (Finset.prod_nonneg (fun _ _ => sq_nonneg _))
        (le_of_lt (Real.exp_pos _))
  calc ∏ i ∈ s, ‖(1 - (p i : ℂ)) + (p i : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2
      ≤ ∏ i ∈ s, Real.exp (-2 * p i * (1 - p i) * (1 - Real.cos φ)) := hprod
    _ = Real.exp (∑ i ∈ s, -2 * p i * (1 - p i) * (1 - Real.cos φ)) := by
          rw [Real.exp_sum]
    _ = Real.exp (-2 * (∑ i ∈ s, p i * (1 - p i)) * (1 - Real.cos φ)) := by
          congr 1
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring

/-- Equivalent characteristic-function form of Lemma 3.1:
`‖∏_{i ∈ s} ((1 - p_i) + p_i e^{i φ})‖^2 ≤ exp(-2 * (∑_{i ∈ s} p_i (1 - p_i)) * (1 - cos φ))`. -/
theorem poisson_binomial_cf_norm_sq_le_exp {ι : Type*} (s : Finset ι) (p : ι → ℝ) (φ : ℝ) :
    ‖∏ i ∈ s, ((1 - (p i : ℂ)) + (p i : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2 ≤
      Real.exp (-2 * (∑ i ∈ s, p i * (1 - p i)) * (1 - Real.cos φ)) := by
  rw [norm_prod, ← Finset.prod_pow]
  exact poisson_binomial_cf_prod_le_exp s p φ

end PoissonBinomial

end RandomRegular
