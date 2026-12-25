module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

/-!
# Bivariate Conditional CLT Exact Core (`DegSeqVizing.BivariateCLT`, Lemma C)

Formalizes the exact analytic, Fourier, and moment engines of **Lemma C** (Paper 12,
Section 8) over Mathlib's `Complex`, `Real`, `Finset`, and `intervalIntegral`:

1. **Step 1 (Exact Finite Fourier Inversion on `[-π, π]`):**
   - `integral_exp_int_mul_I`: exact orthogonality `∫_{-π}^π e^{i k θ} dθ = 2π · 1_{k = 0}` for `k : ℤ`.
   - `finite_fourier_inversion`: for ANY finite set `Ω`, integer-valued `S : α → ℤ`, and `F : α → ℂ`,
     `∑_{ω ∈ Ω} F(ω) · 1_{S(ω) = 0} = (2π)⁻¹ ∫_{-π}^π (∑_{ω ∈ Ω} F(ω) e^{i θ S(ω)}) dθ`.

2. **Step 0 (Orthogonalization & Exact Binomial Moments):**
   - `orthogonalized_moments_zero`: for `V₂ = Z² - σ² - β₂ Z` (`β₂ = μ₃/σ²`) and
     `V₃ = Z³ - μ₃ - β₃ Z` (`β₃ = μ₄/σ²`), proves `E[V₂] = 0`, `E[V₃] = 0`, `E[V₂ Z] = 0`, `E[V₃ Z] = 0`.
   - `sum_V_eq_centered_moments_on_zero_sum`: on `{∑ Z_v = 0}`,
     `∑ V_{2,v} = S₂ - n σ²` and `∑ V_{3,v} = S₃ - n μ₃` identically.
   - `binomial_exact_moments`: exact closed-form `Bin(m, p)` moments (`∑ prob = 1`, `E[X] = m p`,
     `Var(X) = m p (1 - p)`, `μ₃ = σ²(1 - 2p)`, `μ₄ = 3 σ⁴ + σ²(1 - 6 p (1 - p))`,
     and exact orthogonalized variance `v₂ = μ₄ - σ⁴ - μ₃²/σ² = 2 σ⁴ (1 - 1/m)`).

3. **Steps 4–5 (Characteristic-Function Domination & Triangle Bounds):**
   - `binomial_cf_norm_le_exp`: `‖(1 - p + p e^{i θ})^m‖ ≤ exp(-2 σ² θ² / π²)` for `|θ| ≤ π`.
   - `lemmaC_step4_cf_triangle_bound`: for `E[W] = 0`, `E[W Z] = 0`,
     `‖ψ(u', θ)‖ ≤ ‖E[e^{i θ Z}]‖ + (1/2) |u'| θ² E[|W| Z²] + (1/2) u'² E[W²]`.
   - `lemmaC_step5_cf_outer_bound`:
     `‖ψ(u', θ)‖ ≤ ‖E[e^{i θ Z}]‖ + |u'| E[|W|]`.
-/

@[expose] public section

namespace DegSeqVizing

open Finset

/-! ### 1. Step 1: Exact Finite Fourier Inversion via `intervalIntegral` -/

section FourierInversion

/-- Exact orthogonality of `θ ↦ exp(i k θ)` on `[-π, π]` for every integer `k : ℤ`. -/
theorem integral_exp_int_mul_I (k : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hk, ↓reduceIte]
    have hki : ((k : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ => Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I) / ((k : ℂ) * Complex.I)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => ((k : ℂ) * (x : ℂ)) * Complex.I) ((k : ℂ) * Complex.I) θ := by
        have hm := (h1.const_mul (k : ℂ)).mul_const Complex.I
        convert hm using 1; ring
      have h3 := (h2.cexp).div_const ((k : ℂ) * Complex.I)
      convert h3 using 1
      field_simp [hki]
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I))
        MeasureTheory.volume (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    -- Show `exp(i k π) = exp(-i k π)` for all `k : ℤ`
    have hper : Complex.exp (((k : ℂ) * (Real.pi : ℂ)) * Complex.I) =
        Complex.exp (((k : ℂ) * ((-Real.pi : ℝ) : ℂ)) * Complex.I) := by
      have h1 : ((k : ℂ) * (Real.pi : ℂ)) * Complex.I = ((k * Real.pi : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : ((k : ℂ) * ((-Real.pi : ℝ) : ℂ)) * Complex.I = ((-(k * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
      have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi k
      have hsin_neg : Real.sin (-((k : ℝ) * Real.pi)) = 0 := by rw [Real.sin_neg, hsin, neg_zero]
      have hcos_neg : Real.cos (-((k : ℝ) * Real.pi)) = Real.cos ((k : ℝ) * Real.pi) := Real.cos_neg _
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          hsin, hsin_neg, hcos_neg]
    rw [hper, sub_self]

/-- **Lemma C Step 1 (Exact Finite Fourier Inversion):**
For ANY finite set `Ω`, integer-valued `S : α → ℤ`, and `F : α → ℂ`,
`∑_{ω ∈ Ω} F(ω) · 1_{S(ω) = 0} = (2π)⁻¹ ∫_{-π}^π (∑_{ω ∈ Ω} F(ω) e^{i θ S(ω)}) dθ`. -/
theorem finite_fourier_inversion {α : Type*} (Ω : Finset α) (S : α → ℤ) (F : α → ℂ) :
    (∑ ω ∈ Ω, if S ω = 0 then F ω else 0) =
      ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (-Real.pi)..Real.pi,
          (∑ ω ∈ Ω, F ω * Complex.exp (((S ω : ℂ) * (θ : ℂ)) * Complex.I)) := by
  classical
  have hint : ∀ ω ∈ Ω, IntervalIntegrable
      (fun θ : ℝ => F ω * Complex.exp (((S ω : ℂ) * (θ : ℂ)) * Complex.I))
      MeasureTheory.volume (-Real.pi) Real.pi := by
    intro ω _
    apply Continuous.intervalIntegrable
    fun_prop
  have hsum_int : ∀ (s : Finset α),
      (∀ ω ∈ s, IntervalIntegrable
        (fun θ : ℝ => F ω * Complex.exp (((S ω : ℂ) * (θ : ℂ)) * Complex.I))
        MeasureTheory.volume (-Real.pi) Real.pi) →
      (∫ θ in (-Real.pi)..Real.pi, ∑ ω ∈ s, F ω * Complex.exp (((S ω : ℂ) * (θ : ℂ)) * Complex.I)) =
      ∑ ω ∈ s, ∫ θ in (-Real.pi)..Real.pi, F ω * Complex.exp (((S ω : ℂ) * (θ : ℂ)) * Complex.I) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      have ha_int := hs a (Finset.mem_insert_self a s)
      have hs_int : ∀ ω ∈ s, IntervalIntegrable
          (fun θ : ℝ => F ω * Complex.exp (((S ω : ℂ) * (θ : ℂ)) * Complex.I))
          MeasureTheory.volume (-Real.pi) Real.pi :=
        fun ω hω => hs ω (Finset.mem_insert_of_mem hω)
      have hsum_int_s : IntervalIntegrable
          (fun θ : ℝ => ∑ ω ∈ s, F ω * Complex.exp (((S ω : ℂ) * (θ : ℂ)) * Complex.I))
          MeasureTheory.volume (-Real.pi) Real.pi := by
        apply Continuous.intervalIntegrable; fun_prop
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add ha_int hsum_int_s, ih hs_int]
  rw [hsum_int Ω hint, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I (S ω)]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt (mul_pos two_pos Real.pi_pos)
    exact_mod_cast this
  split_ifs with h0
  · field_simp [h2pi]
  · simp

end FourierInversion

/-! ### 2. Step 0: Orthogonalization & Exact Binomial Moments -/

section OrthogonalizationAndBinomial

/-- **Lemma C Step 0 (Exact Orthogonalization):**
For ANY finite probability distribution with mean-zero `Z`, variance `σ² > 0`, and moments
`μ₃, μ₄`, setting `β₂ = μ₃ / σ²`, `β₃ = μ₄ / σ²`, `V₂ = Z² - σ² - β₂ Z`, and
`V₃ = Z³ - μ₃ - β₃ Z` gives `E[V₂] = E[V₃] = E[V₂ Z] = E[V₃ Z] = 0` identically. -/
theorem orthogonalized_moments_zero {α : Type*} (Ω : Finset α) (prob Z : α → ℝ)
    (hsum1 : ∑ ω ∈ Ω, prob ω = 1)
    (hmean0 : ∑ ω ∈ Ω, prob ω * Z ω = 0)
    (hvar_pos : 0 < ∑ ω ∈ Ω, prob ω * (Z ω) ^ 2) :
    let σ2 : ℝ := ∑ ω ∈ Ω, prob ω * (Z ω) ^ 2
    let μ3 : ℝ := ∑ ω ∈ Ω, prob ω * (Z ω) ^ 3
    let μ4 : ℝ := ∑ ω ∈ Ω, prob ω * (Z ω) ^ 4
    let β2 : ℝ := μ3 / σ2
    let β3 : ℝ := μ4 / σ2
    let V2 : α → ℝ := fun ω => (Z ω) ^ 2 - σ2 - β2 * Z ω
    let V3 : α → ℝ := fun ω => (Z ω) ^ 3 - μ3 - β3 * Z ω
    (∑ ω ∈ Ω, prob ω * V2 ω = 0) ∧
    (∑ ω ∈ Ω, prob ω * V3 ω = 0) ∧
    (∑ ω ∈ Ω, prob ω * (V2 ω * Z ω) = 0) ∧
    (∑ ω ∈ Ω, prob ω * (V3 ω * Z ω) = 0) := by
  intro σ2 μ3 μ4 β2 β3 V2 V3
  have hσ2 : σ2 ≠ 0 := ne_of_gt hvar_pos
  have h1 : ∑ ω ∈ Ω, prob ω * V2 ω = 0 := by
    have h : ∑ ω ∈ Ω, prob ω * V2 ω =
        (∑ ω ∈ Ω, prob ω * (Z ω) ^ 2) - σ2 * (∑ ω ∈ Ω, prob ω) - β2 * (∑ ω ∈ Ω, prob ω * Z ω) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro ω _; dsimp only [V2]; ring
    rw [h, hsum1, hmean0]; change σ2 - σ2 * 1 - β2 * 0 = 0; ring
  have h2 : ∑ ω ∈ Ω, prob ω * V3 ω = 0 := by
    have h : ∑ ω ∈ Ω, prob ω * V3 ω =
        (∑ ω ∈ Ω, prob ω * (Z ω) ^ 3) - μ3 * (∑ ω ∈ Ω, prob ω) - β3 * (∑ ω ∈ Ω, prob ω * Z ω) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro ω _; dsimp only [V3]; ring
    rw [h, hsum1, hmean0]; change μ3 - μ3 * 1 - β3 * 0 = 0; ring
  have h3 : ∑ ω ∈ Ω, prob ω * (V2 ω * Z ω) = 0 := by
    have h : ∑ ω ∈ Ω, prob ω * (V2 ω * Z ω) =
        (∑ ω ∈ Ω, prob ω * (Z ω) ^ 3) - σ2 * (∑ ω ∈ Ω, prob ω * Z ω) -
          β2 * (∑ ω ∈ Ω, prob ω * (Z ω) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro ω _; dsimp only [V2]; ring
    rw [h, hmean0]
    change μ3 - σ2 * 0 - (μ3 / σ2) * σ2 = 0
    rw [div_mul_cancel₀ _ hσ2]; ring
  have h4 : ∑ ω ∈ Ω, prob ω * (V3 ω * Z ω) = 0 := by
    have h : ∑ ω ∈ Ω, prob ω * (V3 ω * Z ω) =
        (∑ ω ∈ Ω, prob ω * (Z ω) ^ 4) - μ3 * (∑ ω ∈ Ω, prob ω * Z ω) -
          β3 * (∑ ω ∈ Ω, prob ω * (Z ω) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro ω _; dsimp only [V3]; ring
    rw [h, hmean0]
    change μ4 - μ3 * 0 - (μ4 / σ2) * σ2 = 0
    rw [div_mul_cancel₀ _ hσ2]; ring
  exact ⟨h1, h2, h3, h4⟩

/-- **Lemma C Step 0 (Zero-Sum Conditioning Identity):**
Whenever `∑_{v ∈ s} Z_v = 0`, the orthogonalized sums equal `(S₂ - |s| σ², S₃ - |s| μ₃)` identically. -/
theorem sum_V_eq_centered_moments_on_zero_sum {ι : Type*} (s : Finset ι)
    (Z : ι → ℝ) (σ2 μ3 β2 β3 : ℝ) (hzero : ∑ v ∈ s, Z v = 0) :
    (∑ v ∈ s, ((Z v) ^ 2 - σ2 - β2 * Z v)) = (∑ v ∈ s, (Z v) ^ 2) - (s.card : ℝ) * σ2 ∧
    (∑ v ∈ s, ((Z v) ^ 3 - μ3 - β3 * Z v)) = (∑ v ∈ s, (Z v) ^ 3) - (s.card : ℝ) * μ3 := by
  constructor
  · calc ∑ v ∈ s, ((Z v) ^ 2 - σ2 - β2 * Z v)
        = (∑ v ∈ s, (Z v) ^ 2) - (∑ _v ∈ s, σ2) - β2 * (∑ v ∈ s, Z v) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ = (∑ v ∈ s, (Z v) ^ 2) - (s.card : ℝ) * σ2 := by
          rw [hzero, Finset.sum_const, nsmul_eq_mul]; ring
  · calc ∑ v ∈ s, ((Z v) ^ 3 - μ3 - β3 * Z v)
        = (∑ v ∈ s, (Z v) ^ 3) - (∑ _v ∈ s, μ3) - β3 * (∑ v ∈ s, Z v) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ = (∑ v ∈ s, (Z v) ^ 3) - (s.card : ℝ) * μ3 := by
          rw [hzero, Finset.sum_const, nsmul_eq_mul]; ring

/-- Binomial probability mass `P(Bin(m, p) = k) = C(m, k) p^k (1 - p)^{m - k}`. -/
def binomPMF (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)

lemma sum_binomPMF (m : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (m + 1), binomPMF m p k = 1 := by
  have h := add_pow p (1 - p) m
  have hp1 : p + (1 - p) = 1 := by ring
  rw [hp1, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl; intro k _
  unfold binomPMF; ring

/-- Exact `r`-th falling factorial moment of `Bin(m, p)`:
`∑_{k=0}^m binomPMF m p k * (descFactorial k r) = (descFactorial m r) * p^r`. -/
lemma binom_falling_moment (m r : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (m + 1), binomPMF m p k * (Nat.descFactorial k r : ℝ) =
      (Nat.descFactorial m r : ℝ) * p ^ r := by
  induction r generalizing m with
  | zero =>
    simp [sum_binomPMF]
  | succ r ih =>
    cases m with
    | zero =>
      simp [binomPMF]
    | succ m =>
      -- Shift `k = j + 1` via `Finset.sum_range_succ'`
      rw [Finset.sum_range_succ']
      have h0 : Nat.descFactorial 0 (r + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.zero_lt_succ r)
      simp only [h0, Nat.cast_zero, mul_zero, add_zero]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          binomPMF (m + 1) p (j + 1) * (Nat.descFactorial (j + 1) (r + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * p * (binomPMF m p j * (Nat.descFactorial j r : ℝ)) := by
        intro j _
        unfold binomPMF
        have hch : (j + 1) * Nat.choose (m + 1) (j + 1) = (m + 1) * Nat.choose m j := by
          have := Nat.add_one_mul_choose_eq m j
          linarith
        have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by exact_mod_cast hch
        have hdf : Nat.descFactorial (j + 1) (r + 1) = (j + 1) * Nat.descFactorial j r :=
          Nat.succ_descFactorial_succ j r
        have hdfR : (Nat.descFactorial (j + 1) (r + 1) : ℝ) =
            ((j + 1 : ℕ) : ℝ) * (Nat.descFactorial j r : ℝ) := by exact_mod_cast hdf
        rw [hdfR, Nat.succ_sub_succ, pow_succ]
        linear_combination p ^ j * p * (1 - p) ^ (m - j) * (Nat.descFactorial j r : ℝ) * hchR
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih m]
      have hdf_m : (Nat.descFactorial (m + 1) (r + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.descFactorial m r : ℝ) := by
        exact_mod_cast Nat.succ_descFactorial_succ m r
      rw [hdf_m, pow_succ]
      ring

/-- **Exact Binomial(`m, p`) Moments & Orthogonalized Variance `v₂ = 2 σ⁴ (1 - 1 / m)`:**
Proves all central moments up to order 4 for `X ~ Bin(m, p)` and the exact Lemma C identity
`v₂ = μ₄ - σ⁴ - μ₃² / σ² = 2 σ⁴ (1 - 1 / m)`. -/
theorem binomial_exact_moments (m : ℕ) (p : ℝ) (hm : 0 < m) (hp0 : 0 < p) (hp1 : p < 1) :
    let μ : ℝ := (m : ℝ) * p
    let σ2 : ℝ := (m : ℝ) * p * (1 - p)
    let μ3 : ℝ := σ2 * (1 - 2 * p)
    let μ4 : ℝ := 3 * σ2 ^ 2 + σ2 * (1 - 6 * p * (1 - p))
    (∑ k ∈ Finset.range (m + 1), binomPMF m p k = 1) ∧
    (∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) = 0) ∧
    (∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) ^ 2 = σ2) ∧
    (∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) ^ 3 = μ3) ∧
    (∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) ^ 4 = μ4) ∧
    (μ4 - σ2 ^ 2 - μ3 ^ 2 / σ2 = 2 * σ2 ^ 2 * (1 - 1 / (m : ℝ))) := by
  intro μ σ2 μ3 μ4
  have hf0 := sum_binomPMF m p
  have hf1 := binom_falling_moment m 1 p
  have hf2 := binom_falling_moment m 2 p
  have hf3 := binom_falling_moment m 3 p
  have hf4 := binom_falling_moment m 4 p
  -- Express `descFactorial k r` as polynomials in `k`
  have hd1 : ∀ k : ℕ, (Nat.descFactorial k 1 : ℝ) = (k : ℝ) := fun k => by simp
  have hd2 : ∀ k : ℕ, (Nat.descFactorial k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    intro k
    rcases k with _ | j
    · simp [Nat.descFactorial]
    · rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul]
      have hsub : j + 1 - 1 = j := by omega
      rw [hsub]; push_cast; ring
  have hd3 : ∀ k : ℕ, (Nat.descFactorial k 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    intro k
    rcases k with _ | _ | l
    · simp [Nat.descFactorial]
    · simp [Nat.descFactorial]
    · rw [Nat.descFactorial_succ, Nat.cast_mul, hd2]
      have hsub : l + 2 - 2 = l := by omega
      rw [hsub]; push_cast; ring
  have hd4 : ∀ k : ℕ, (Nat.descFactorial k 4 : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
    intro k
    rcases k with _ | _ | _ | q
    · simp [Nat.descFactorial]
    · simp [Nat.descFactorial]
    · simp [Nat.descFactorial]
    · rw [Nat.descFactorial_succ, Nat.cast_mul, hd3]
      have hsub : q + 3 - 3 = q := by omega
      rw [hsub]; push_cast; ring
  simp_rw [hd1] at hf1
  simp_rw [hd2] at hf2
  simp_rw [hd3] at hf3
  simp_rw [hd4] at hf4
  -- Raw moments `E[X^r]` from falling moments
  set E1 := ∑ k ∈ Finset.range (m + 1), binomPMF m p k * (k : ℝ)
  set E2 := ∑ k ∈ Finset.range (m + 1), binomPMF m p k * (k : ℝ) ^ 2
  set E3 := ∑ k ∈ Finset.range (m + 1), binomPMF m p k * (k : ℝ) ^ 3
  set E4 := ∑ k ∈ Finset.range (m + 1), binomPMF m p k * (k : ℝ) ^ 4
  have hE1 : E1 = (m : ℝ) * p := by simpa [E1] using hf1
  have hE2 : E2 = (m : ℝ) * ((m : ℝ) - 1) * p ^ 2 + E1 := by
    have h : E2 - E1 = ∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) * ((k : ℝ) - 1)) := by
      dsimp only [E2, E1]; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    linarith [hf2]
  have hE3 : E3 = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * p ^ 3 + 3 * E2 - 2 * E1 := by
    have h : E3 - 3 * E2 + 2 * E1 =
        ∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
      dsimp only [E3, E2, E1]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    linarith [hf3]
  have hE4 : E4 = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * p ^ 4 +
      6 * E3 - 11 * E2 + 6 * E1 := by
    have h : E4 - 6 * E3 + 11 * E2 - 6 * E1 =
        ∑ k ∈ Finset.range (m + 1), binomPMF m p k *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3)) := by
      dsimp only [E4, E3, E2, E1]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    linarith [hf4]
  have hc1 : ∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) = 0 := by
    have h : ∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) = E1 - μ * ∑ k ∈ Finset.range (m + 1), binomPMF m p k := by
      dsimp only [E1]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [h, hf0, hE1]; dsimp only [μ]; ring
  have hc2 : ∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) ^ 2 = σ2 := by
    have h : ∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) ^ 2 =
        E2 - 2 * μ * E1 + μ ^ 2 * ∑ k ∈ Finset.range (m + 1), binomPMF m p k := by
      dsimp only [E2, E1]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [h, hf0, hE2, hE1]; dsimp only [μ, σ2]; ring
  have hc3 : ∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) ^ 3 = μ3 := by
    have h : ∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) ^ 3 =
        E3 - 3 * μ * E2 + 3 * μ ^ 2 * E1 - μ ^ 3 * ∑ k ∈ Finset.range (m + 1), binomPMF m p k := by
      dsimp only [E3, E2, E1]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [h, hf0, hE3, hE2, hE1]; dsimp only [μ, σ2, μ3]; ring
  have hc4 : ∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) ^ 4 = μ4 := by
    have h : ∑ k ∈ Finset.range (m + 1), binomPMF m p k * ((k : ℝ) - μ) ^ 4 =
        E4 - 4 * μ * E3 + 6 * μ ^ 2 * E2 - 4 * μ ^ 3 * E1 +
          μ ^ 4 * ∑ k ∈ Finset.range (m + 1), binomPMF m p k := by
      dsimp only [E4, E3, E2, E1]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [h, hf0, hE4, hE3, hE2, hE1]; dsimp only [μ, σ2, μ4]; ring
  have hv2 : μ4 - σ2 ^ 2 - μ3 ^ 2 / σ2 = 2 * σ2 ^ 2 * (1 - 1 / (m : ℝ)) := by
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
    have hσ2 : σ2 ≠ 0 := ne_of_gt (mul_pos (mul_pos (Nat.cast_pos.mpr hm) hp0) (by linarith))
    dsimp only [μ4, μ3, σ2] at hσ2 ⊢
    field_simp [hmR, hσ2]
    ring
  exact ⟨hf0, hc1, hc2, hc3, hc4, hv2⟩

end OrthogonalizationAndBinomial

/-! ### 3. Steps 4 & 5: Characteristic-Function Domination & Triangle Bounds -/

section CFDomination

/-- Exact single-Bernoulli CF modulus-squared identity:
`‖(1 - p) + p e^{i θ}‖² = 1 - 2 p (1 - p) (1 - cos θ)`. -/
lemma bernoulli_cf_norm_sq (p θ : ℝ) :
    ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      1 - 2 * p * (1 - p) * (1 - Real.cos θ) := by
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (θ : ℂ)
  have hnormSq :
      Complex.normSq ((1 - (p : ℂ)) + (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ((1 - p) + p * Real.cos θ) ^ 2 + (p * Real.sin θ) ^ 2 := by
    rw [hexp]
    have hre : ((1 - (p : ℂ)) + (p : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).re =
        (1 - p) + p * Real.cos θ := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have him : ((1 - (p : ℂ)) + (p : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).im =
        p * Real.sin θ := by
      simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [Complex.normSq_apply, hre, him]; ring
  rw [Complex.sq_norm, hnormSq]
  linear_combination p ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Jordan-type cosine bound on `[-π, π]`: `2 θ² / π² ≤ 1 - cos θ`. -/
lemma two_mul_sq_div_pi_sq_le_one_sub_cos {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    2 * θ ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx0 : 0 ≤ |θ| / 2 := div_nonneg (abs_nonneg θ) (by norm_num)
  have hx1 : |θ| / 2 ≤ Real.pi / 2 := by linarith
  have hjordan : 2 / Real.pi * (|θ| / 2) ≤ Real.sin (|θ| / 2) :=
    Real.mul_le_sin hx0 hx1
  have hsq : (2 / Real.pi * (|θ| / 2)) ^ 2 ≤ (Real.sin (|θ| / 2)) ^ 2 := by
    nlinarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpi.le) hx0]
  have hhalf : 1 - Real.cos θ = 2 * (Real.sin (|θ| / 2)) ^ 2 := by
    have hcos_abs : Real.cos θ = Real.cos |θ| := (Real.cos_abs θ).symm
    have hdouble : Real.cos |θ| = 1 - 2 * (Real.sin (|θ| / 2)) ^ 2 := by
      have h := Real.cos_two_mul' (|θ| / 2)
      have h2 : 2 * (|θ| / 2) = |θ| := by ring
      rw [h2] at h
      have hsc := Real.cos_sq_add_sin_sq (|θ| / 2)
      linarith
    linarith
  rw [hhalf]
  have habs_sq : |θ| ^ 2 = θ ^ 2 := sq_abs θ
  have hlhs : 2 * (2 / Real.pi * (|θ| / 2)) ^ 2 = 2 * θ ^ 2 / Real.pi ^ 2 := by
    rw [← habs_sq]; field_simp [ne_of_gt hpi]
  linarith

/-- **Lemma C Step 4 (Binomial Characteristic-Function Domination on `[-π, π]`):**
For `m : ℕ`, `p ∈ [0, 1]`, `|θ| ≤ π`, and `σ² = m p (1 - p)`:
`‖((1 - p) + p e^{i θ})^m‖ ≤ exp(-2 σ² θ² / π²)`. -/
theorem binomial_cf_norm_le_exp (m : ℕ) {p θ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : |θ| ≤ Real.pi) :
    let σ2 : ℝ := (m : ℝ) * p * (1 - p)
    ‖((1 - (p : ℂ)) + (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m‖ ≤
      Real.exp (-2 * σ2 * θ ^ 2 / Real.pi ^ 2) := by
  intro σ2
  set z : ℂ := (1 - (p : ℂ)) + (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have h1 : ‖z‖ ^ 2 ≤ Real.exp (-2 * p * (1 - p) * (1 - Real.cos θ)) := by
    rw [bernoulli_cf_norm_sq]
    linarith [Real.add_one_le_exp (-2 * p * (1 - p) * (1 - Real.cos θ))]
  have h2 : ‖z‖ ≤ Real.exp (-p * (1 - p) * (1 - Real.cos θ)) := by
    have hexp_sq : (Real.exp (-p * (1 - p) * (1 - Real.cos θ))) ^ 2 =
        Real.exp (-2 * p * (1 - p) * (1 - Real.cos θ)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hnn : 0 ≤ Real.exp (-p * (1 - p) * (1 - Real.cos θ)) := (Real.exp_pos _).le
    nlinarith [norm_nonneg z]
  have h3 : ‖z ^ m‖ ≤ Real.exp (-σ2 * (1 - Real.cos θ)) := by
    rw [norm_pow]
    calc ‖z‖ ^ m
        ≤ (Real.exp (-p * (1 - p) * (1 - Real.cos θ))) ^ m :=
          pow_le_pow_left₀ (norm_nonneg z) h2 m
      _ = Real.exp ((m : ℝ) * (-p * (1 - p) * (1 - Real.cos θ))) :=
          (Real.exp_natCast_mul m (-p * (1 - p) * (1 - Real.cos θ))).symm
      _ = Real.exp (-σ2 * (1 - Real.cos θ)) := by dsimp only [σ2]; congr 1; ring
  have h4 : -σ2 * (1 - Real.cos θ) ≤ -2 * σ2 * θ ^ 2 / Real.pi ^ 2 := by
    have hσ2_nn : 0 ≤ σ2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hp0) (by linarith)
    have hc := two_mul_sq_div_pi_sq_le_one_sub_cos hθ
    have hmul := mul_le_mul_of_nonneg_left hc hσ2_nn
    have hrew1 : σ2 * (2 * θ ^ 2 / Real.pi ^ 2) = 2 * σ2 * θ ^ 2 / Real.pi ^ 2 := by ring
    have hrew2 : -2 * σ2 * θ ^ 2 / Real.pi ^ 2 = -(2 * σ2 * θ ^ 2 / Real.pi ^ 2) := by ring
    linarith
  exact h3.trans (Real.exp_le_exp.mpr h4)

/-- Elementary complex Taylor bound `‖e^{i x} - 1‖ ≤ |x|` for all `x : ℝ`. -/
lemma norm_cexp_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  -- `‖e^{ix} - 1‖^2 = 2 (1 - cos x) = 4 sin^2(x/2) ≤ 4 (x/2)^2 = x^2`
  have hsq : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 ≤ x ^ 2 := by
    have h1 : Complex.normSq (Complex.exp ((x : ℂ) * Complex.I) - 1) =
        (Real.cos x - 1) ^ 2 + (Real.sin x) ^ 2 := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
      ring
    rw [Complex.sq_norm, h1]
    have h2 : (Real.cos x - 1) ^ 2 + (Real.sin x) ^ 2 = 4 * (Real.sin (x / 2)) ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq x
      have hdouble : Real.cos x = 1 - 2 * (Real.sin (x / 2)) ^ 2 := by
        have h := Real.cos_two_mul' (x / 2)
        have h2x : 2 * (x / 2) = x := by ring
        rw [h2x] at h
        linarith [Real.cos_sq_add_sin_sq (x / 2)]
      nlinarith
    rw [h2]
    have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    have hsq_sin : (Real.sin (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg _) hsin
      rw [← sq, ← sq, sq_abs, sq_abs] at this
      exact this
    linarith
  have h_abs : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [norm_nonneg (Complex.exp ((x : ℂ) * Complex.I) - 1), abs_nonneg x]

/-- Elementary complex second-order Taylor bound `‖e^{i x} - 1 - i x‖ ≤ x² / 2` for all `x : ℝ`. -/
lemma norm_cexp_I_sub_one_sub_I_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ x ^ 2 / 2 := by
  -- Use `e^{ix} - 1 - ix = i * ∫_0^x (e^{it} - 1) dt` and `‖e^{it} - 1‖ ≤ |t|`
  let g : ℝ → ℂ := fun t => Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I) (g t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using h1.mul_const Complex.I
    have h3 := (h2.cexp.sub (hasDerivAt_const t (1 : ℂ))).sub h2
    convert h3 using 1
    dsimp only [g]; ring
  have hint : IntervalIntegrable g MeasureTheory.volume 0 x := by
    apply Continuous.intervalIntegrable; dsimp only [g]; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, sub_zero] at hftc
  rw [← hftc]
  have hnorm_g : ∀ t : ℝ, ‖g t‖ ≤ |t| := by
    intro t
    dsimp only [g]
    rw [norm_mul, Complex.norm_I, one_mul]
    exact norm_cexp_I_sub_one_le t
  have hint_id : ∀ a b : ℝ, (∫ t in a..b, t) = b ^ 2 / 2 - a ^ 2 / 2 := by
    intro a b
    have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      intro t _
      have h := ((hasDerivAt_id' t).fun_pow 2).div_const (2 : ℝ)
      convert h using 1; ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable a b)
  by_cases hx : 0 ≤ x
  · calc ‖∫ t in (0 : ℝ)..x, g t‖
        ≤ ∫ t in (0 : ℝ)..x, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm hx
      _ ≤ ∫ t in (0 : ℝ)..x, t := by
          apply intervalIntegral.integral_mono_on hx
          · exact hint.norm
          · exact continuous_id.intervalIntegrable 0 x
          · intro t ht; simpa [abs_of_nonneg ht.1] using hnorm_g t
      _ = x ^ 2 / 2 := by
          rw [hint_id]; ring
  · push Not at hx
    rw [intervalIntegral.integral_symm, norm_neg]
    calc ‖∫ t in x..(0 : ℝ), g t‖
        ≤ ∫ t in x..(0 : ℝ), ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm hx.le
      _ ≤ ∫ t in x..(0 : ℝ), (-t) := by
          apply intervalIntegral.integral_mono_on hx.le
          · exact hint.symm.norm
          · exact continuous_neg.intervalIntegrable x 0
          · intro t ht; simpa [abs_of_nonpos ht.2] using hnorm_g t
      _ = x ^ 2 / 2 := by
          rw [intervalIntegral.integral_neg, hint_id]; ring

/-- **Lemma C Step 4 (Characteristic-Function Triangle Bound):**
For any finite probability distribution `(Ω, prob)` (`prob ≥ 0`), random variables `Z, W : Ω → ℝ`
with `E[W] = 0` and `E[W Z] = 0`, and any `u', θ : ℝ`:
`‖E[e^{i (u' W + θ Z)}]‖ ≤ ‖E[e^{i θ Z}]‖ + (1/2) |u'| θ² E[|W| Z²] + (1/2) u'² E[W²]`. -/
theorem lemmaC_step4_cf_triangle_bound {α : Type*} (Ω : Finset α) (prob Z W : α → ℝ)
    (hprob : ∀ ω ∈ Ω, 0 ≤ prob ω)
    (hEW : ∑ ω ∈ Ω, prob ω * W ω = 0)
    (hEWZ : ∑ ω ∈ Ω, prob ω * (W ω * Z ω) = 0)
    (u' θ : ℝ) :
    ‖∑ ω ∈ Ω, (prob ω : ℂ) * Complex.exp (((u' * W ω + θ * Z ω : ℝ) : ℂ) * Complex.I)‖ ≤
      ‖∑ ω ∈ Ω, (prob ω : ℂ) * Complex.exp (((θ * Z ω : ℝ) : ℂ) * Complex.I)‖ +
        (1 / 2 : ℝ) * |u'| * θ ^ 2 * (∑ ω ∈ Ω, prob ω * |W ω| * (Z ω) ^ 2) +
        (1 / 2 : ℝ) * u' ^ 2 * (∑ ω ∈ Ω, prob ω * (W ω) ^ 2) := by
  let eZ : α → ℂ := fun ω => Complex.exp (((θ * Z ω : ℝ) : ℂ) * Complex.I)
  let eW : α → ℂ := fun ω => Complex.exp (((u' * W ω : ℝ) : ℂ) * Complex.I)
  let r : α → ℂ := fun ω => eW ω - 1 - ((u' * W ω : ℝ) : ℂ) * Complex.I
  have hdecomp :
      (∑ ω ∈ Ω, (prob ω : ℂ) * Complex.exp (((u' * W ω + θ * Z ω : ℝ) : ℂ) * Complex.I)) =
      (∑ ω ∈ Ω, (prob ω : ℂ) * eZ ω) +
      ((u' : ℂ) * Complex.I) * (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ) * (eZ ω - 1 - ((θ * Z ω : ℝ) : ℂ) * Complex.I)) +
      (∑ ω ∈ Ω, (prob ω : ℂ) * r ω * eZ ω) := by
    have h0a : (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ)) = 0 := by
      have : (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ)) = ((∑ ω ∈ Ω, prob ω * W ω : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, hEW, Complex.ofReal_zero]
    have h0b : (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ) * (((θ * Z ω : ℝ) : ℂ) * Complex.I)) = 0 := by
      have : (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ) * (((θ * Z ω : ℝ) : ℂ) * Complex.I)) =
          ((θ : ℂ) * Complex.I) * ((∑ ω ∈ Ω, prob ω * (W ω * Z ω) : ℝ) : ℂ) := by
        push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
      rw [this, hEWZ, Complex.ofReal_zero, mul_zero]
    have hmid :
        (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ) * (eZ ω - 1 - ((θ * Z ω : ℝ) : ℂ) * Complex.I)) =
        (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ) * eZ ω) := by
      have hsplit :
          (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ) * (eZ ω - 1 - ((θ * Z ω : ℝ) : ℂ) * Complex.I)) =
          (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ) * eZ ω) -
          (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ)) -
          (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ) * (((θ * Z ω : ℝ) : ℂ) * Complex.I)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro ω _; ring
      rw [hsplit, h0a, h0b]; ring
    rw [hmid, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ω _
    have hexp_add : Complex.exp (((u' * W ω + θ * Z ω : ℝ) : ℂ) * Complex.I) = eW ω * eZ ω := by
      dsimp only [eW, eZ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_add]
    dsimp only [r]; push_cast; ring
  rw [hdecomp]
  -- Apply triangle inequality
  have htri :
      ‖(∑ ω ∈ Ω, (prob ω : ℂ) * eZ ω) +
        ((u' : ℂ) * Complex.I) * (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ) * (eZ ω - 1 - ((θ * Z ω : ℝ) : ℂ) * Complex.I)) +
        (∑ ω ∈ Ω, (prob ω : ℂ) * r ω * eZ ω)‖ ≤
      ‖∑ ω ∈ Ω, (prob ω : ℂ) * eZ ω‖ +
      ‖((u' : ℂ) * Complex.I) * (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ) * (eZ ω - 1 - ((θ * Z ω : ℝ) : ℂ) * Complex.I))‖ +
      ‖∑ ω ∈ Ω, (prob ω : ℂ) * r ω * eZ ω‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hterm2 :
      ‖((u' : ℂ) * Complex.I) * (∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ) * (eZ ω - 1 - ((θ * Z ω : ℝ) : ℂ) * Complex.I))‖ ≤
      (1 / 2 : ℝ) * |u'| * θ ^ 2 * (∑ ω ∈ Ω, prob ω * |W ω| * (Z ω) ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    calc |u'| * ‖∑ ω ∈ Ω, (prob ω : ℂ) * (W ω : ℂ) * (eZ ω - 1 - ((θ * Z ω : ℝ) : ℂ) * Complex.I)‖
        ≤ |u'| * ∑ ω ∈ Ω, ‖(prob ω : ℂ) * (W ω : ℂ) * (eZ ω - 1 - ((θ * Z ω : ℝ) : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg u')
      _ ≤ |u'| * ∑ ω ∈ Ω, prob ω * |W ω| * ((θ * Z ω) ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg u')
          apply Finset.sum_le_sum; intro ω hω
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg (hprob ω hω)]
          exact mul_le_mul_of_nonneg_left (norm_cexp_I_sub_one_sub_I_le (θ * Z ω))
            (mul_nonneg (hprob ω hω) (abs_nonneg _))
      _ = (1 / 2 : ℝ) * |u'| * θ ^ 2 * (∑ ω ∈ Ω, prob ω * |W ω| * (Z ω) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω _; ring
  have hterm3 :
      ‖∑ ω ∈ Ω, (prob ω : ℂ) * r ω * eZ ω‖ ≤
      (1 / 2 : ℝ) * u' ^ 2 * (∑ ω ∈ Ω, prob ω * (W ω) ^ 2) := by
    calc ‖∑ ω ∈ Ω, (prob ω : ℂ) * r ω * eZ ω‖
        ≤ ∑ ω ∈ Ω, ‖(prob ω : ℂ) * r ω * eZ ω‖ := norm_sum_le _ _
      _ ≤ ∑ ω ∈ Ω, prob ω * ((u' * W ω) ^ 2 / 2) := by
          apply Finset.sum_le_sum; intro ω hω
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hprob ω hω)]
          have heZ_norm : ‖eZ ω‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ * Z ω)
          rw [heZ_norm, mul_one]
          exact mul_le_mul_of_nonneg_left (norm_cexp_I_sub_one_sub_I_le (u' * W ω)) (hprob ω hω)
      _ = (1 / 2 : ℝ) * u' ^ 2 * (∑ ω ∈ Ω, prob ω * (W ω) ^ 2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω _; ring
  linarith

/-- **Lemma C Step 5 (Outer-Region Characteristic-Function Triangle Bound):**
For any `prob ≥ 0` and any `u', θ : ℝ`:
`‖E[e^{i (u' W + θ Z)}]‖ ≤ ‖E[e^{i θ Z}]‖ + |u'| E[|W|]`. -/
theorem lemmaC_step5_cf_outer_bound {α : Type*} (Ω : Finset α) (prob Z W : α → ℝ)
    (hprob : ∀ ω ∈ Ω, 0 ≤ prob ω) (u' θ : ℝ) :
    ‖∑ ω ∈ Ω, (prob ω : ℂ) * Complex.exp (((u' * W ω + θ * Z ω : ℝ) : ℂ) * Complex.I)‖ ≤
      ‖∑ ω ∈ Ω, (prob ω : ℂ) * Complex.exp (((θ * Z ω : ℝ) : ℂ) * Complex.I)‖ +
        |u'| * (∑ ω ∈ Ω, prob ω * |W ω|) := by
  let eZ : α → ℂ := fun ω => Complex.exp (((θ * Z ω : ℝ) : ℂ) * Complex.I)
  let eW : α → ℂ := fun ω => Complex.exp (((u' * W ω : ℝ) : ℂ) * Complex.I)
  have hdecomp :
      (∑ ω ∈ Ω, (prob ω : ℂ) * Complex.exp (((u' * W ω + θ * Z ω : ℝ) : ℂ) * Complex.I)) =
      (∑ ω ∈ Ω, (prob ω : ℂ) * eZ ω) + (∑ ω ∈ Ω, (prob ω : ℂ) * (eW ω - 1) * eZ ω) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ω _
    have hexp_add : Complex.exp (((u' * W ω + θ * Z ω : ℝ) : ℂ) * Complex.I) = eW ω * eZ ω := by
      dsimp only [eW, eZ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_add]; ring
  rw [hdecomp]
  have htri := norm_add_le (∑ ω ∈ Ω, (prob ω : ℂ) * eZ ω)
    (∑ ω ∈ Ω, (prob ω : ℂ) * (eW ω - 1) * eZ ω)
  have hterm2 :
      ‖∑ ω ∈ Ω, (prob ω : ℂ) * (eW ω - 1) * eZ ω‖ ≤ |u'| * (∑ ω ∈ Ω, prob ω * |W ω|) := by
    calc ‖∑ ω ∈ Ω, (prob ω : ℂ) * (eW ω - 1) * eZ ω‖
        ≤ ∑ ω ∈ Ω, ‖(prob ω : ℂ) * (eW ω - 1) * eZ ω‖ := norm_sum_le _ _
      _ ≤ ∑ ω ∈ Ω, prob ω * |u' * W ω| := by
          apply Finset.sum_le_sum; intro ω hω
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hprob ω hω)]
          have heZ_norm : ‖eZ ω‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ * Z ω)
          rw [heZ_norm, mul_one]
          exact mul_le_mul_of_nonneg_left (norm_cexp_I_sub_one_le (u' * W ω)) (hprob ω hω)
      _ = |u'| * (∑ ω ∈ Ω, prob ω * |W ω|) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω _
          rw [abs_mul]; ring
  linarith

end CFDomination

end DegSeqVizing
