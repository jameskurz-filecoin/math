module

public import ChiGnpE2E.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-!
# Tilted Log-Concave Profile Law & Uniform 1D Fourier Local CLT (`ChiGnpE2E.TiltedLocalCLT`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Milestone 2B of the end-to-end Lean 4.37.0 formalization of Paper 13 (*Sharp Concentration of the
Chromatic Number of Random Graphs up to the Lottery Onset `p = 2 / ln n`*):

1. **General Finite-Support Discrete Fourier Inversion & Uniform 1D Local CLT:**
   - Exact discrete Fourier inversion `sumProb_eq_fourier_integral` for `S_k = X_1 + ⋯ + X_k`
     under any finite-support PMF `w` on `{0, ..., M}`.
   - Elementary Abel summation-by-parts high-frequency bound (`unimodal_charFn_norm_le`) and
     two-window symmetrized intermediate-frequency decay (`symmetrized_charFn_norm_le`).
   - Completely explicit, non-asymptotic Uniform 1D Local CLT (`uniform_lclt_upper` and
     `uniform_lclt_lower`) yielding `c_lo / (√k * σ_0) ≤ P(S_k = m) ≤ C_hi / (√k * σ_0)`.
2. **Tilted Poisson–Gaussian Profile Distribution `tiltedWeight ν q a`:**
   - Exact coloring-count bridge on native `SimpleGraph (Fin n)`:
     * `gnpExp_truncatedColoringCount_eq_tilted`
     * `gnpExp_card_coloring_eq_tilted`
     * `gnpExp_sum_withClassCount_eq_tilted` (exact formula for `N_a`!)
     * `gnpExp_zeroClassCount_eq_tilted` (exact formula for `m_a(σ) = 0` in Theorem 1.3(2)!)
   - Existence of mean-matched tilt `ν > 0` (`exists_tiltedMean_eq`) via `intermediate_value_Icc`.
   - Exact discrete log-concavity, two-sided telescoping ratio bounds around the mode `a_0`,
     partition-function `Θ(q(a_0) / √q)`, variance `Θ(1 / q)`, third-moment `O(q^{-3/2})`,
     and two-window mass bounds — immediately discharging all hypotheses of `uniform_lclt_upper`
     and `uniform_lclt_lower` for BOTH untruncated (`M = n`), truncated (`M = α_+`), and
     single-atom-deleted (`deleteAtomPMF`) tilted laws!
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology MeasureTheory
open scoped Classical

/-! ### Part 1: Finite-Support PMFs, Characteristic Functions, and Exact Fourier Inversion -/

/-- Exact `k`-fold convolution probability `P(X_1 + ⋯ + X_k = m)` for a weight function
`w : ℕ → ℝ` on `{0, ..., M}`. -/
noncomputable def sumProb (M k : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (M + 1))).filter
      (fun α => ∑ c : Fin k, (α c : ℕ) = m),
    ∏ c : Fin k, w (α c : ℕ)

/-- Characteristic function `φ(θ) = ∑_{a=0}^M w(a) * exp(i * θ * a)` of a finite-support PMF. -/
noncomputable def charFn (M : ℕ) (w : ℕ → ℝ) (θ : ℝ) : ℂ :=
  ∑ a ∈ Finset.range (M + 1), (w a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ))

/-- Mean of a finite-support PMF `w` on `{0, ..., M}`. -/
def finMean (M : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (M + 1), (a : ℝ) * w a

/-- Variance of a finite-support PMF `w` on `{0, ..., M}`. -/
def finVariance (M : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - finMean M w) ^ 2 * w a

/-- Third central absolute moment `E[|X - μ|^3]` of `w` on `{0, ..., M}`. -/
def finThirdMoment (M : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (M + 1), |(a : ℝ) - finMean M w| ^ 3 * w a

theorem charFn_continuous (M : ℕ) (w : ℕ → ℝ) : Continuous (charFn M w) := by
  unfold charFn
  fun_prop

theorem charFn_norm_le_one {M : ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ a ≤ M, 0 ≤ w a) (hw_sum : ∑ a ∈ Finset.range (M + 1), w a = 1) (θ : ℝ) :
    ‖charFn M w θ‖ ≤ 1 := by
  unfold charFn
  calc
    ‖∑ a ∈ Finset.range (M + 1), (w a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ))‖
        ≤ ∑ a ∈ Finset.range (M + 1), ‖(w a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ))‖ :=
          norm_sum_le _ _
    _ = ∑ a ∈ Finset.range (M + 1), w a := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hw_nn a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))]
          have hnorm_exp : ‖Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ))‖ = 1 := by
            have hrew : Complex.I * (θ : ℂ) * (a : ℂ) = (((θ * (a : ℝ)) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [hrew, Complex.norm_exp_ofReal_mul_I]
          rw [hnorm_exp, mul_one]
    _ = 1 := hw_sum

/-- Fourier orthogonality on `[-π, π]`:
`∫ θ in (-π)..π, exp (I * θ * d) = if d = 0 then 2 * π else 0` for every integer `d : ℤ`. -/
theorem integral_cexp_I_mul_int (d : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (θ : ℂ) * (d : ℂ))
      = if d = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · simp only [hd, ↓reduceIte]
    have hcd : (Complex.I * (d : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hd)
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (θ : ℂ) * (d : ℂ)) / (Complex.I * (d : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (θ : ℂ) * (d : ℂ))) θ := by
      intro θ _
      have hin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (d : ℂ)) (Complex.I * (d : ℂ)) θ := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.const_mul Complex.I).mul_const (d : ℂ)
        simpa [mul_one] using h2
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (d : ℂ)))
          (Complex.exp (Complex.I * (θ : ℂ) * (d : ℂ)) * (Complex.I * (d : ℂ))) θ :=
        hin.cexp
      convert hexp.div_const (Complex.I * (d : ℂ)) using 1
      field_simp [hcd]
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (d : ℂ)))
        volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (d : ℂ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have hper : Complex.exp (Complex.I * (Real.pi : ℂ) * (d : ℂ))
        = Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ) * (d : ℂ)) := by
      have hdiff : Complex.I * (Real.pi : ℂ) * (d : ℂ)
          = Complex.I * ((-Real.pi : ℝ) : ℂ) * (d : ℂ) + (d : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-- **Exact Discrete Fourier Inversion Formula:**
For any weight function `w : ℕ → ℝ` and `M, k, m : ℕ`,
`(sumProb M k w m : ℂ) = (1 / (2 * π)) * ∫ θ in (-π)..π, (charFn M w θ)^k * exp(-I * θ * m)`. -/
theorem sumProb_eq_fourier_integral (M k : ℕ) (w : ℕ → ℝ) (m : ℕ) :
    (sumProb M k w m : ℂ)
      = (1 / ((2 * Real.pi : ℝ) : ℂ))
          * ∫ θ in (-Real.pi)..Real.pi,
              (charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ)) := by
  have hexpand : ∀ θ : ℝ,
      (charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ))
        = ∑ α : Fin k → Fin (M + 1),
            (∏ c : Fin k, (w (α c : ℕ) : ℂ))
              * Complex.exp (Complex.I * (θ : ℂ)
                  * ((((∑ c : Fin k, (α c : ℕ)) : ℤ) - (m : ℤ) : ℤ) : ℂ)) := by
    intro θ
    have hpow :
        (charFn M w θ) ^ k
          = ∑ α : Fin k → Fin (M + 1),
              (∏ c : Fin k, (w (α c : ℕ) : ℂ))
                * Complex.exp (Complex.I * (θ : ℂ) * ((∑ c : Fin k, (α c : ℕ) : ℕ) : ℂ)) := by
      unfold charFn
      rw [← Fin.sum_univ_eq_sum_range (fun a => (w a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ)))]
      have hprod := Fintype.prod_sum
        (fun (_ : Fin k) (a : Fin (M + 1)) =>
          (w (a : ℕ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((a : ℕ) : ℂ)))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
      rw [hprod]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 2
      rw [Nat.cast_sum, Finset.mul_sum]
    rw [hpow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hint_sum : ∀ S : Finset (Fin k → Fin (M + 1)),
      ∫ θ in (-Real.pi)..Real.pi,
          ∑ α ∈ S,
            (∏ c : Fin k, (w (α c : ℕ) : ℂ))
              * Complex.exp (Complex.I * (θ : ℂ)
                  * ((((∑ c : Fin k, (α c : ℕ)) : ℤ) - (m : ℤ) : ℤ) : ℂ))
        = ∑ α ∈ S,
            ∫ θ in (-Real.pi)..Real.pi,
              (∏ c : Fin k, (w (α c : ℕ) : ℂ))
                * Complex.exp (Complex.I * (θ : ℂ)
                    * ((((∑ c : Fin k, (α c : ℕ)) : ℤ) - (m : ℤ) : ℤ) : ℂ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert α S hα ih =>
      simp_rw [Finset.sum_insert hα]
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ : ℝ =>
          (∏ c : Fin k, (w (α c : ℕ) : ℂ))
            * Complex.exp (Complex.I * (θ : ℂ)
                * ((((∑ c : Fin k, (α c : ℕ)) : ℤ) - (m : ℤ) : ℤ) : ℂ))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ =>
          ∑ β ∈ S, (∏ c : Fin k, (w (β c : ℕ) : ℂ))
            * Complex.exp (Complex.I * (θ : ℂ)
                * ((((∑ c : Fin k, (β c : ℕ)) : ℤ) - (m : ℤ) : ℤ) : ℂ))).intervalIntegrable _ _),
        ih]
  simp_rw [hexpand]
  rw [hint_sum Finset.univ]
  have hterm : ∀ α : Fin k → Fin (M + 1),
      ∫ θ in (-Real.pi)..Real.pi,
          (∏ c : Fin k, (w (α c : ℕ) : ℂ))
            * Complex.exp (Complex.I * (θ : ℂ)
                * ((((∑ c : Fin k, (α c : ℕ)) : ℤ) - (m : ℤ) : ℤ) : ℂ))
        = (∏ c : Fin k, (w (α c : ℕ) : ℂ))
            * (if ∑ c : Fin k, (α c : ℕ) = m then ((2 * Real.pi : ℝ) : ℂ) else 0) := by
    intro α
    rw [intervalIntegral.integral_const_mul, integral_cexp_I_mul_int]
    congr 1
    by_cases h : ∑ c : Fin k, (α c : ℕ) = m
    · have hz : ((∑ c : Fin k, (α c : ℕ) : ℤ) - (m : ℤ)) = 0 :=
        sub_eq_zero.mpr (by exact_mod_cast h)
      simp [h, hz]
    · have hz : ((∑ c : Fin k, (α c : ℕ) : ℤ) - (m : ℤ)) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast h)
      simp [h, hz]
  simp_rw [hterm]
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Finset.mul_sum]
  unfold sumProb
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases h : ∑ c : Fin k, (α c : ℕ) = m
  · simp only [h, ↓reduceIte]
    field_simp [h2pi_ne]
  · simp [h]

/-- **Real-Part Fourier Inversion Identity:**
`sumProb M k w m = (1 / (2 * π)) * ∫ θ in (-π)..π, ((charFn M w θ)^k * exp(-I * θ * m)).re`. -/
theorem sumProb_eq_re_fourier_integral (M k : ℕ) (w : ℕ → ℝ) (m : ℕ) :
    sumProb M k w m
      = (1 / (2 * Real.pi))
          * ∫ θ in (-Real.pi)..Real.pi,
              ((charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ))).re := by
  have h := congrArg Complex.re (sumProb_eq_fourier_integral M k w m)
  rw [Complex.ofReal_re] at h
  have hint : IntervalIntegrable
      (fun θ : ℝ => (charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ)))
      volume (-Real.pi) Real.pi := by
    have hc : Continuous (fun θ : ℝ => (charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ))) :=
      ((charFn_continuous M w).pow k).mul (by fun_prop)
    exact hc.intervalIntegrable _ _
  have hre_int :
      (∫ θ in (-Real.pi)..Real.pi,
          (charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ))).re
        = ∫ θ in (-Real.pi)..Real.pi,
            ((charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ))).re := by
    simpa using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  have hscalar : (1 / ((2 * Real.pi : ℝ) : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hscalar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_int] at h
  exact h

/-- **Uniform Fourier Norm Upper Bound:**
For every `M, k, m : ℕ` and weight `w : ℕ → ℝ`,
`sumProb M k w m ≤ (1 / (2 * π)) * ∫ θ in (-π)..π, ‖charFn M w θ‖ ^ k`. -/
theorem sumProb_le_fourier_norm_integral (M k : ℕ) (w : ℕ → ℝ) (m : ℕ) :
    sumProb M k w m
      ≤ (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, ‖charFn M w θ‖ ^ k := by
  rw [sumProb_eq_re_fourier_integral]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint1 : IntervalIntegrable
      (fun θ : ℝ => ((charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ))).re)
      volume (-Real.pi) Real.pi := by
    have hc : Continuous (fun θ : ℝ =>
        ((charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ))).re) :=
      Complex.continuous_re.comp (((charFn_continuous M w).pow k).mul (by fun_prop))
    exact hc.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ => ‖charFn M w θ‖ ^ k) volume (-Real.pi) Real.pi :=
    (((charFn_continuous M w).norm).pow k).intervalIntegrable _ _
  refine intervalIntegral.integral_mono_on hpi hint1 hint2 fun θ _ => ?_
  have hre_le := Complex.re_le_norm ((charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ)))
  rw [norm_mul, norm_pow] at hre_le
  have hnorm_exp : ‖Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ))‖ = 1 := by
    have hrew : -Complex.I * (θ : ℂ) * (m : ℂ) = (((-(θ * (m : ℝ))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm_exp, mul_one] at hre_le
  exact hre_le

/-! ### Part 2: Elementary Fourier Frequency Bounds (High, Intermediate, Low) -/

/-- Complex norm identity `‖1 - exp(I * θ)‖ = 2 * |sin(θ / 2)|`. -/
theorem norm_one_sub_cexp_I (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ = 2 * |Real.sin (θ / 2)| := by
  have hre : ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))).re = 1 - Real.cos θ := by
    rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
  have him : ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))).im = -Real.sin θ := by
    rw [Complex.sub_im, Complex.one_im, mul_comm, Complex.exp_ofReal_mul_I_im]; ring
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      nlinarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      exact h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcos, hsin, mul_pow, sq_abs]
    nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))),
    abs_nonneg (Real.sin (θ / 2)),
    sq_nonneg (‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ - 2 * |Real.sin (θ / 2)|)]

private lemma abel_summation_by_parts_charFn (w : ℕ → ℝ) (θ : ℝ) :
    ∀ N : ℕ,
      ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)))
        * (∑ a ∈ Finset.range (N + 1), (w a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ)))
      = (w 0 : ℂ)
        + (∑ a ∈ Finset.range N,
            (((w (a + 1) - w a : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((a + 1 : ℕ) : ℂ))))
        - (w N : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((N + 1 : ℕ) : ℂ)) := by
  intro N
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    have hexp2 : Complex.exp (Complex.I * (θ : ℂ))
          * Complex.exp (Complex.I * (θ : ℂ) * ((N : ℂ) + 1))
        = Complex.exp (Complex.I * (θ : ℂ) * ((N : ℂ) + 1 + 1)) := by
      rw [← Complex.exp_add]; congr 1; ring
    push_cast
    calc
      (w 0 : ℂ)
          + ∑ a ∈ Finset.range N,
              ((w (a + 1) : ℂ) - (w a : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) * ((a : ℂ) + 1))
          - (w N : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((N : ℂ) + 1))
          + (1 - Complex.exp (Complex.I * (θ : ℂ)))
              * ((w (N + 1) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((N : ℂ) + 1)))
        = (w 0 : ℂ)
            + ∑ a ∈ Finset.range N,
                ((w (a + 1) : ℂ) - (w a : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) * ((a : ℂ) + 1))
            + ((w (N + 1) : ℂ) - (w N : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) * ((N : ℂ) + 1))
            - (w (N + 1) : ℂ) * (Complex.exp (Complex.I * (θ : ℂ))
                * Complex.exp (Complex.I * (θ : ℂ) * ((N : ℂ) + 1))) := by ring
      _ = (w 0 : ℂ)
            + (∑ a ∈ Finset.range N,
                ((w (a + 1) : ℂ) - (w a : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) * ((a : ℂ) + 1))
              + ((w (N + 1) : ℂ) - (w N : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) * ((N : ℂ) + 1)))
            - (w (N + 1) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((N : ℂ) + 1 + 1)) := by
          rw [hexp2]; ring

/-- Jordan's inequality in absolute-value form: `2 / π * |u| ≤ |sin u|` for `|u| ≤ π / 2`. -/
theorem two_div_pi_mul_abs_le_abs_sin {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    2 / Real.pi * |u| ≤ |Real.sin u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h] at hu ⊢
    have h1 := Real.mul_le_sin h hu
    have hnn : 0 ≤ Real.sin u := le_trans (by positivity) h1
    rwa [abs_of_nonneg hnn]
  · have hnu : 0 ≤ -u := by linarith
    rw [abs_of_nonpos h] at hu ⊢
    have h1 := Real.mul_le_sin hnu hu
    rw [Real.sin_neg] at h1
    have hnp : Real.sin u ≤ 0 := by
      have : 0 ≤ 2 / Real.pi * (-u) := by positivity
      linarith
    rw [abs_of_nonpos hnp]
    exact h1

/-- **High-Frequency Unimodal Characteristic Function Bound (Abel Summation by Parts + Jordan):**
If `w : ℕ → ℝ` is non-negative and unimodal on `{0, ..., M}` with mode `a₀ ≤ M`, then for every
`θ ∈ [-π, π] \ {0}`, `‖charFn M w θ‖ ≤ Real.pi * w a₀ / |θ|`. -/
theorem unimodal_charFn_norm_le (M a₀ : ℕ) (w : ℕ → ℝ) (θ : ℝ)
    (ha₀ : a₀ ≤ M) (hw_nn : ∀ a ≤ M, 0 ≤ w a)
    (hinc : ∀ a < a₀, w a ≤ w (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → w (a + 1) ≤ w a)
    (hθ0 : θ ≠ 0) (hθpi : |θ| ≤ Real.pi) :
    ‖charFn M w θ‖ ≤ Real.pi * w a₀ / |θ| := by
  have habel := abel_summation_by_parts_charFn w θ M
  have hnorm_eq := congrArg norm habel
  rw [norm_mul, norm_one_sub_cexp_I] at hnorm_eq
  have htv : w 0 + (∑ a ∈ Finset.range M, |w (a + 1) - w a|) + w M = 2 * w a₀ := by
    have hsplit : Finset.range M = Finset.range a₀ ∪ Finset.Ico a₀ M := by
      ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range a₀) (Finset.Ico a₀ M) := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hs1 : ∑ a ∈ Finset.range a₀, |w (a + 1) - w a| = w a₀ - w 0 := by
      have hcongr : ∑ a ∈ Finset.range a₀, |w (a + 1) - w a|
          = ∑ a ∈ Finset.range a₀, (w (a + 1) - w a) :=
        Finset.sum_congr rfl fun a ha => abs_of_nonneg (sub_nonneg.mpr (hinc a (Finset.mem_range.mp ha)))
      rw [hcongr, Finset.sum_range_sub]
    have hs2 : ∑ a ∈ Finset.Ico a₀ M, |w (a + 1) - w a| = w a₀ - w M := by
      have hcongr : ∑ a ∈ Finset.Ico a₀ M, |w (a + 1) - w a|
          = ∑ a ∈ Finset.Ico a₀ M, (w a - w (a + 1)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hdec a (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp ha).2))]
      rw [hcongr]
      have hshift : ∑ a ∈ Finset.Ico a₀ M, (w a - w (a + 1))
          = ∑ j ∈ Finset.range (M - a₀), (w (a₀ + j) - w (a₀ + (j + 1))) := by
        refine Finset.sum_nbij (fun a => a - a₀) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Ico] at ha; simp only [Finset.mem_range]; omega
        · intro a₁ h1 a₂ h2 heq
          dsimp only at heq
          have h1' := Finset.mem_Ico.mp (Finset.mem_coe.mp h1)
          have h2' := Finset.mem_Ico.mp (Finset.mem_coe.mp h2)
          omega
        · intro j hj
          have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
          exact ⟨a₀ + j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Nat.le_add_right a₀ j, by omega⟩),
            Nat.add_sub_cancel_left a₀ j⟩
        · intro a ha; simp only [Finset.mem_Ico] at ha
          have h1 : a₀ + (a - a₀) = a := by omega
          have h2 : a₀ + (a - a₀ + 1) = a + 1 := by omega
          rw [h1, h2]
      rw [hshift, Finset.sum_range_sub' (fun j => w (a₀ + j)) (M - a₀), Nat.add_zero,
        Nat.add_sub_of_le ha₀]
    linarith
  have hnorm_exp : ∀ k : ℕ, ‖Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))‖ = 1 := fun k => by
    have hrew : Complex.I * (θ : ℂ) * (k : ℂ) = (((θ * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  have hrhs_le :
      ‖(w 0 : ℂ)
          + (∑ a ∈ Finset.range M,
              (((w (a + 1) - w a : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((a + 1 : ℕ) : ℂ))))
          - (w M : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((M + 1 : ℕ) : ℂ))‖
        ≤ 2 * w a₀ := by
    have h1 := norm_sub_le
      ((w 0 : ℂ) + ∑ a ∈ Finset.range M,
          (((w (a + 1) - w a : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((a + 1 : ℕ) : ℂ))))
      ((w M : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((M + 1 : ℕ) : ℂ)))
    have h2 := norm_add_le (w 0 : ℂ)
      (∑ a ∈ Finset.range M,
          (((w (a + 1) - w a : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((a + 1 : ℕ) : ℂ))))
    have h3 : ‖∑ a ∈ Finset.range M,
          (((w (a + 1) - w a : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((a + 1 : ℕ) : ℂ)))‖
        ≤ ∑ a ∈ Finset.range M, |w (a + 1) - w a| := by
      refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp, mul_one]
    have h0 : ‖(w 0 : ℂ)‖ = w 0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn 0 (Nat.zero_le M))]
    have hM : ‖(w M : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((M + 1 : ℕ) : ℂ))‖ = w M := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn M le_rfl),
        hnorm_exp, mul_one]
    linarith
  have hjordan : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    have hhalf_le : |θ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hsin_ge := two_div_pi_mul_abs_le_abs_sin hhalf_le
    have hrew : 2 / Real.pi * |θ / 2| = |θ| / Real.pi := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    linarith
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ0
  have hsin_pos : 0 < |Real.sin (θ / 2)| := lt_of_lt_of_le (div_pos hθ_pos Real.pi_pos) hjordan
  have hmain : 2 * (|θ| / Real.pi) * ‖charFn M w θ‖ ≤ 2 * w a₀ := by
    have hmul := mul_le_mul_of_nonneg_right hjordan (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (charFn M w θ)))
    change 2 * |Real.sin (θ / 2)| * ‖charFn M w θ‖ = _ at hnorm_eq
    linarith
  rw [le_div_iff₀ hθ_pos]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hmul_pi := mul_le_mul_of_nonneg_right hmain hpi_pos.le
  have hcan : 2 * (|θ| / Real.pi) * ‖charFn M w θ‖ * Real.pi = 2 * |θ| * ‖charFn M w θ‖ := by
    field_simp [ne_of_gt hpi_pos]
  nlinarith

/-- **Symmetrized Intermediate-Frequency Exponential Decay:**
If `W₁, W₂ ⊆ range (M + 1)` have masses `≥ c_W` and separation `L / 2 ≤ b - a ≤ 2 * L` (`L > 0`),
then for all `|θ| ≤ 3 / (2 * L)`,
`‖charFn M w θ‖ ≤ Real.exp (-(c_W ^ 2 / 64) * θ ^ 2 * L ^ 2)`. -/
theorem symmetrized_charFn_norm_le {M : ℕ} {w : ℕ → ℝ} {W₁ W₂ : Finset ℕ} {L c_W : ℝ}
    (hL : 0 < L) (hcW : 0 ≤ c_W)
    (hw_nn : ∀ a ≤ M, 0 ≤ w a) (hw_sum : ∑ a ∈ Finset.range (M + 1), w a = 1)
    (hW₁_sub : W₁ ⊆ Finset.range (M + 1)) (hW₂_sub : W₂ ⊆ Finset.range (M + 1))
    (hW₁_mass : c_W ≤ ∑ a ∈ W₁, w a) (hW₂_mass : c_W ≤ ∑ b ∈ W₂, w b)
    (hsep : ∀ a ∈ W₁, ∀ b ∈ W₂, L / 2 ≤ (b : ℝ) - (a : ℝ) ∧ (b : ℝ) - (a : ℝ) ≤ 2 * L)
    {θ : ℝ} (hθ : |θ| ≤ 3 / (2 * L)) :
    ‖charFn M w θ‖ ≤ Real.exp (-(c_W ^ 2 / 64) * θ ^ 2 * L ^ 2) := by
  -- Exact symmetrization identity:
  -- `‖φ(θ)‖^2 = 1 - 2 * ∑_{a, b} w(a) * w(b) * sin^2(θ * (b - a) / 2)`.
  have hnorm_sq :
      ‖charFn M w θ‖ ^ 2
        = 1 - 2 * ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
            w a * w b * Real.sin (θ * ((b : ℝ) - (a : ℝ)) / 2) ^ 2 := by
    have hre : (charFn M w θ).re = ∑ a ∈ Finset.range (M + 1), w a * Real.cos (θ * (a : ℝ)) := by
      unfold charFn
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hrew : Complex.I * (θ : ℂ) * (a : ℂ) = (((θ * (a : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    have him : (charFn M w θ).im = ∑ a ∈ Finset.range (M + 1), w a * Real.sin (θ * (a : ℝ)) := by
      unfold charFn
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hrew : Complex.I * (θ : ℂ) * (a : ℂ) = (((θ * (a : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_add_distrib]
    have hsum1 :
        ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), w a * w b = 1 := by
      rw [← Finset.sum_mul_sum, hw_sum, one_mul]
    rw [← hsum1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcos_sub := Real.cos_sub (θ * (b : ℝ)) (θ * (a : ℝ))
    have hcos_half : Real.cos (θ * (b : ℝ) - θ * (a : ℝ))
        = 1 - 2 * Real.sin (θ * ((b : ℝ) - (a : ℝ)) / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ * ((b : ℝ) - (a : ℝ)) / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ * ((b : ℝ) - (a : ℝ)) / 2)
      rw [show 2 * (θ * ((b : ℝ) - (a : ℝ)) / 2) = θ * (b : ℝ) - θ * (a : ℝ) by ring] at h
      nlinarith
    calc
      w a * Real.cos (θ * (a : ℝ)) * (w b * Real.cos (θ * (b : ℝ)))
          + w a * Real.sin (θ * (a : ℝ)) * (w b * Real.sin (θ * (b : ℝ)))
        = w a * w b * (Real.cos (θ * (b : ℝ)) * Real.cos (θ * (a : ℝ))
            + Real.sin (θ * (b : ℝ)) * Real.sin (θ * (a : ℝ))) := by ring
      _ = w a * w b * Real.cos (θ * (b : ℝ) - θ * (a : ℝ)) := by rw [← hcos_sub]
      _ = w a * w b * (1 - 2 * Real.sin (θ * ((b : ℝ) - (a : ℝ)) / 2) ^ 2) := by rw [hcos_half]
      _ = w a * w b - 2 * (w a * w b * Real.sin (θ * ((b : ℝ) - (a : ℝ)) / 2) ^ 2) := by ring
  -- Drop to `a ∈ W₁, b ∈ W₂`:
  have hsum_ge :
      ∑ a ∈ W₁, ∑ b ∈ W₂, w a * w b * Real.sin (θ * ((b : ℝ) - (a : ℝ)) / 2) ^ 2
        ≤ ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
            w a * w b * Real.sin (θ * ((b : ℝ) - (a : ℝ)) / 2) ^ 2 := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hW₁_sub fun a ha _ =>
      Finset.sum_nonneg fun b hb => mul_nonneg (mul_nonneg (hw_nn a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
        (hw_nn b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)))) (sq_nonneg _))
    refine Finset.sum_le_sum fun a ha => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hW₂_sub fun b hb _ =>
      mul_nonneg (mul_nonneg (hw_nn a (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hW₁_sub ha))))
        (hw_nn b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)))) (sq_nonneg _)
  -- On `a ∈ W₁, b ∈ W₂`, `|θ * (b - a) / 2| ≤ 3 / 2 < π / 2`, so `|sin(u)| ≥ (2/π) * |u| ≥ |u| / 2`!
  have hsin_lb : ∀ a ∈ W₁, ∀ b ∈ W₂,
      (θ * L / 8) ^ 2 ≤ Real.sin (θ * ((b : ℝ) - (a : ℝ)) / 2) ^ 2 := by
    intro a ha b hb
    set u := θ * ((b : ℝ) - (a : ℝ)) / 2
    have hba := hsep a ha b hb
    have hu_le : |u| ≤ Real.pi / 2 := by
      have habs : |u| = |θ| * ((b : ℝ) - (a : ℝ)) / 2 := by
        dsimp only [u]
        rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (b : ℝ) - (a : ℝ)),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |θ| * ((b : ℝ) - (a : ℝ)) / 2 ≤ (3 / (2 * L)) * (2 * L) / 2 := by
        have hmul := mul_le_mul hθ hba.2 (by linarith) (by positivity)
        linarith
      have hcan : (3 / (2 * L)) * (2 * L) / 2 = 3 / 2 := by field_simp [ne_of_gt hL]
      linarith [Real.pi_gt_three]
    have hjordan := two_div_pi_mul_abs_le_abs_sin hu_le
    have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
      linarith [Real.pi_lt_four]
    have hu_ge : |θ| * L / 4 ≤ |u| := by
      have habs : |u| = |θ| * ((b : ℝ) - (a : ℝ)) / 2 := by
        dsimp only [u]
        rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (b : ℝ) - (a : ℝ)),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs]
      nlinarith [abs_nonneg θ]
    have hsin_ge : |θ| * L / 8 ≤ |Real.sin u| := by nlinarith [abs_nonneg u]
    have hsq := pow_le_pow_left₀ (by positivity) hsin_ge 2
    rw [sq_abs] at hsq
    have hlhs : (|θ| * L / 8) ^ 2 = (θ * L / 8) ^ 2 := by
      rw [div_pow, mul_pow, sq_abs]; ring
    linarith
  have hW_lb : c_W ^ 2 * (θ * L / 8) ^ 2
      ≤ ∑ a ∈ W₁, ∑ b ∈ W₂, w a * w b * Real.sin (θ * ((b : ℝ) - (a : ℝ)) / 2) ^ 2 := by
    calc
      c_W ^ 2 * (θ * L / 8) ^ 2
          = (c_W * c_W) * (θ * L / 8) ^ 2 := by ring
      _ ≤ ((∑ a ∈ W₁, w a) * (∑ b ∈ W₂, w b)) * (θ * L / 8) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hW₁_mass hW₂_mass hcW (Finset.sum_nonneg fun a ha =>
              hw_nn a (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hW₁_sub ha))))) (sq_nonneg _)
      _ = ∑ a ∈ W₁, ∑ b ∈ W₂, w a * w b * (θ * L / 8) ^ 2 := by
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
      _ ≤ ∑ a ∈ W₁, ∑ b ∈ W₂, w a * w b * Real.sin (θ * ((b : ℝ) - (a : ℝ)) / 2) ^ 2 := by
            refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
            exact mul_le_mul_of_nonneg_left (hsin_lb a ha b hb)
              (mul_nonneg (hw_nn a (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hW₁_sub ha))))
                (hw_nn b (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hW₂_sub hb)))))
  have hsq_le : ‖charFn M w θ‖ ^ 2 ≤ (Real.exp (-(c_W ^ 2 / 64) * θ ^ 2 * L ^ 2)) ^ 2 := by
    have h1 : ‖charFn M w θ‖ ^ 2 ≤ 1 - (c_W ^ 2 / 32) * θ ^ 2 * L ^ 2 := by
      have hrew : 2 * (c_W ^ 2 * (θ * L / 8) ^ 2) = (c_W ^ 2 / 32) * θ ^ 2 * L ^ 2 := by ring
      linarith
    have h2 : 1 - (c_W ^ 2 / 32) * θ ^ 2 * L ^ 2 ≤ Real.exp (-(c_W ^ 2 / 32) * θ ^ 2 * L ^ 2) := by
      linarith [Real.add_one_le_exp (-(c_W ^ 2 / 32) * θ ^ 2 * L ^ 2)]
    have h3 : Real.exp (-(c_W ^ 2 / 32) * θ ^ 2 * L ^ 2)
        = (Real.exp (-(c_W ^ 2 / 64) * θ ^ 2 * L ^ 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    linarith
  nlinarith [norm_nonneg (charFn M w θ), Real.exp_pos (-(c_W ^ 2 / 64) * θ ^ 2 * L ^ 2),
    sq_nonneg (‖charFn M w θ‖ - Real.exp (-(c_W ^ 2 / 64) * θ ^ 2 * L ^ 2))]

/-! ### Part 3: Elementary Gaussian-Tail Integrals & General Uniform 1D Local CLT -/

/-- Elementary exponential integral on `[a, b]`:
`∫ θ in a..b, exp (-r * θ) = (exp (-r * a) - exp (-r * b)) / r` for `r ≠ 0`. -/
theorem integral_exp_neg_mul {r : ℝ} (hr : r ≠ 0) (a b : ℝ) :
    ∫ θ in a..b, Real.exp (-r * θ) = (Real.exp (-r * a) - Real.exp (-r * b)) / r := by
  let F : ℝ → ℝ := fun θ => -Real.exp (-r * θ) / r
  have hderiv : ∀ θ ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-r * θ)) θ := by
    intro θ _
    have hin : HasDerivAt (fun t : ℝ => -r * t) (-r) θ := by
      simpa using (hasDerivAt_id θ).const_mul (-r)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-r * t)) (Real.exp (-r * θ) * (-r)) θ :=
      hin.exp
    convert (hexp.neg).div_const r using 1
    field_simp [hr]
  have hint : IntervalIntegrable (fun θ : ℝ => Real.exp (-r * θ)) volume a b :=
    (by fun_prop : Continuous fun θ : ℝ => Real.exp (-r * θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

/-- **AM–GM Gaussian Integral Upper Bound (Zero Special-Function Integration Needed!):**
For any `B > 0` and `R ≥ 0`, `∫ θ in (-R)..R, exp (-B * θ^2) ≤ 3 / √B`. -/
theorem integral_exp_neg_mul_sq_le {B R : ℝ} (hB : 0 < B) (hR : 0 ≤ R) :
    ∫ θ in (-R)..R, Real.exp (-B * θ ^ 2) ≤ 3 / Real.sqrt B := by
  have hcG : Continuous (fun θ : ℝ => Real.exp (-B * θ ^ 2)) := by fun_prop
  have hsplit :
      ∫ θ in (-R)..R, Real.exp (-B * θ ^ 2)
        = (∫ θ in (-R)..0, Real.exp (-B * θ ^ 2)) + ∫ θ in (0 : ℝ)..R, Real.exp (-B * θ ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcG.intervalIntegrable (-R) 0 (μ := volume)) (hcG.intervalIntegrable 0 R (μ := volume))).symm
  have hsym : ∫ θ in (-R)..0, Real.exp (-B * θ ^ 2) = ∫ θ in (0 : ℝ)..R, Real.exp (-B * θ ^ 2) := by
    have h := intervalIntegral.integral_comp_neg (f := fun θ : ℝ => Real.exp (-B * θ ^ 2)) (a := -R) (b := 0)
    simpa [neg_sq] using h
  rw [hsplit, hsym]
  have hpos_int : ∫ θ in (0 : ℝ)..R, Real.exp (-B * θ ^ 2)
      ≤ Real.exp 1 / (2 * Real.sqrt B) := by
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) R,
        Real.exp (-B * θ ^ 2) ≤ Real.exp 1 * Real.exp (-(2 * Real.sqrt B) * θ) := by
      intro θ _
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (Real.sqrt B * θ - 1) ^ 2 := sq_nonneg _
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
      nlinarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hR
      ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-B * θ ^ 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ => Real.exp 1 * Real.exp (-(2 * Real.sqrt B) * θ)).intervalIntegrable _ _)
      hpt
    rw [intervalIntegral.integral_const_mul,
      integral_exp_neg_mul (by positivity : 2 * Real.sqrt B ≠ 0) 0 R] at hmono
    have hexp_nn : 0 ≤ Real.exp (-(2 * Real.sqrt B) * R) := (Real.exp_pos _).le
    have h1 : (Real.exp (-(2 * Real.sqrt B) * 0) - Real.exp (-(2 * Real.sqrt B) * R)) / (2 * Real.sqrt B)
        ≤ 1 / (2 * Real.sqrt B) := by
      rw [mul_zero, Real.exp_zero]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc
      ∫ θ in (0 : ℝ)..R, Real.exp (-B * θ ^ 2)
          ≤ Real.exp 1 * ((Real.exp (-(2 * Real.sqrt B) * 0) - Real.exp (-(2 * Real.sqrt B) * R))
              / (2 * Real.sqrt B)) := hmono
      _ ≤ Real.exp 1 * (1 / (2 * Real.sqrt B)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
      _ = Real.exp 1 / (2 * Real.sqrt B) := by ring
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  calc
    (∫ θ in (0 : ℝ)..R, Real.exp (-B * θ ^ 2)) + ∫ θ in (0 : ℝ)..R, Real.exp (-B * θ ^ 2)
        ≤ Real.exp 1 / (2 * Real.sqrt B) + Real.exp 1 / (2 * Real.sqrt B) := by linarith
    _ = Real.exp 1 / Real.sqrt B := by ring
    _ ≤ 3 / Real.sqrt B := div_le_div_of_nonneg_right he3.le hsqrt_pos.le

/-- **Elementary Gaussian Tail Integral Bound:**
For any `B > 0`, `A > 0`, and `R ≥ A / √B`,
`∫ θ in (A / √B)..R, exp (-B * θ^2) ≤ exp (-A^2) / (A * √B)`. -/
theorem integral_exp_neg_mul_sq_tail_le {B A R : ℝ} (hB : 0 < B) (hA : 0 < A) (hR : A / Real.sqrt B ≤ R) :
    ∫ θ in (A / Real.sqrt B)..R, Real.exp (-B * θ ^ 2)
      ≤ Real.exp (-A ^ 2) / (A * Real.sqrt B) := by
  have hsqrt_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hpt : ∀ θ ∈ Set.Icc (A / Real.sqrt B) R,
      Real.exp (-B * θ ^ 2) ≤ Real.exp (-(A * Real.sqrt B) * θ) := by
    intro θ hθ
    refine Real.exp_le_exp.mpr ?_
    have hθ_ge : A / Real.sqrt B ≤ θ := hθ.1
    have hθ_nn : 0 ≤ θ := le_trans (by positivity) hθ_ge
    have hmul : A ≤ Real.sqrt B * θ := by
      have := mul_le_mul_of_nonneg_left hθ_ge hsqrt_pos.le
      rwa [mul_div_cancel₀ _ (ne_of_gt hsqrt_pos)] at this
    have hsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB.le
    nlinarith
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hR
    ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-B * θ ^ 2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-(A * Real.sqrt B) * θ)).intervalIntegrable _ _)
    hpt
  rw [integral_exp_neg_mul (by positivity : A * Real.sqrt B ≠ 0)] at hmono
  have hcan : -(A * Real.sqrt B) * (A / Real.sqrt B) = -A ^ 2 := by
    field_simp [ne_of_gt hsqrt_pos]
  rw [hcan] at hmono
  have hexp_nn : 0 ≤ Real.exp (-(A * Real.sqrt B) * R) := (Real.exp_pos _).le
  exact le_trans hmono (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- **General Uniform 1D Local CLT Upper Bound (Completely Explicit & Non-Asymptotic):**
If `‖charFn M w θ‖ ≤ exp (-c_mid * θ^2 * σ₀^2)` for `|θ| ≤ θ_hi` (with `0 < θ_hi ≤ π`) and
`‖charFn M w θ‖ ≤ 3 / 4` for `θ_hi ≤ |θ| ≤ π`, then for ALL `k ≥ 1` and ALL `m : ℕ`:
`sumProb M k w m ≤ 3 / (2 * π * √(c_mid * k) * σ₀) + (3 / 4) ^ k`. -/
theorem uniform_lclt_upper {M k : ℕ} {w : ℕ → ℝ} {σ₀ θ_hi c_mid : ℝ}
    (hk : 1 ≤ k) (hσ₀ : 0 < σ₀) (hθ_pos : 0 < θ_hi) (hθ_le : θ_hi ≤ Real.pi) (hcm : 0 < c_mid)
    (hmid : ∀ θ : ℝ, |θ| ≤ θ_hi → ‖charFn M w θ‖ ≤ Real.exp (-c_mid * θ ^ 2 * σ₀ ^ 2))
    (hhi : ∀ θ : ℝ, θ_hi ≤ |θ| → |θ| ≤ Real.pi → ‖charFn M w θ‖ ≤ 3 / 4)
    (m : ℕ) :
    sumProb M k w m
      ≤ 3 / (2 * Real.pi * Real.sqrt (c_mid * (k : ℝ)) * σ₀) + (3 / 4 : ℝ) ^ k := by
  have hle := sumProb_le_fourier_norm_integral M k w m
  have hc : Continuous (fun θ : ℝ => ‖charFn M w θ‖ ^ k) := ((charFn_continuous M w).norm).pow k
  have hsplit :
      ∫ θ in (-Real.pi)..Real.pi, ‖charFn M w θ‖ ^ k
        = (∫ θ in (-Real.pi)..(-θ_hi), ‖charFn M w θ‖ ^ k)
          + (∫ θ in (-θ_hi)..θ_hi, ‖charFn M w θ‖ ^ k)
          + ∫ θ in θ_hi..Real.pi, ‖charFn M w θ‖ ^ k := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-Real.pi) (-θ_hi) (μ := volume)) (hc.intervalIntegrable (-θ_hi) θ_hi (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-Real.pi) θ_hi (μ := volume)) (hc.intervalIntegrable θ_hi Real.pi (μ := volume))
    linarith
  have hhi_left : ∫ θ in (-Real.pi)..(-θ_hi), ‖charFn M w θ‖ ^ k ≤ (Real.pi - θ_hi) * (3 / 4 : ℝ) ^ k := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -Real.pi ≤ -θ_hi)
      (hc.intervalIntegrable _ _) (intervalIntegrable_const (c := (3 / 4 : ℝ) ^ k)) fun θ hθ => by
        have habs1 : θ_hi ≤ |θ| := by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]
        have habs2 : |θ| ≤ Real.pi := by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1]
        exact pow_le_pow_left₀ (norm_nonneg _) (hhi θ habs1 habs2) k
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    convert hmono using 1; ring
  have hhi_right : ∫ θ in θ_hi..Real.pi, ‖charFn M w θ‖ ^ k ≤ (Real.pi - θ_hi) * (3 / 4 : ℝ) ^ k := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hθ_le
      (hc.intervalIntegrable _ _) (intervalIntegrable_const (c := (3 / 4 : ℝ) ^ k)) fun θ hθ => by
        have habs1 : θ_hi ≤ |θ| := by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.1
        have habs2 : |θ| ≤ Real.pi := by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.2
        exact pow_le_pow_left₀ (norm_nonneg _) (hhi θ habs1 habs2) k
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  have hmid_int :
      ∫ θ in (-θ_hi)..θ_hi, ‖charFn M w θ‖ ^ k ≤ 3 / (Real.sqrt (c_mid * (k : ℝ)) * σ₀) := by
    set B := c_mid * (k : ℝ) * σ₀ ^ 2
    have hB_pos : 0 < B := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      positivity
    have hpt : ∀ θ ∈ Set.Icc (-θ_hi) θ_hi, ‖charFn M w θ‖ ^ k ≤ Real.exp (-B * θ ^ 2) := by
      intro θ hθ
      have habs : |θ| ≤ θ_hi := abs_le.mpr hθ
      calc
        ‖charFn M w θ‖ ^ k ≤ (Real.exp (-c_mid * θ ^ 2 * σ₀ ^ 2)) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) (hmid θ habs) k
        _ = Real.exp (-B * θ ^ 2) := by
          rw [← Real.exp_natCast_mul]; congr 1; dsimp only [B]; ring
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (hc.intervalIntegrable (-θ_hi) θ_hi (μ := volume))
      ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-B * θ ^ 2)).intervalIntegrable (-θ_hi) θ_hi (μ := volume))
      hpt
    have hgauss := integral_exp_neg_mul_sq_le hB_pos hθ_pos.le
    have hsqrtB : Real.sqrt B = Real.sqrt (c_mid * (k : ℝ)) * σ₀ := by
      dsimp only [B]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ₀.le]
    rw [hsqrtB] at hgauss
    exact le_trans hmono hgauss
  have hhi_sum : (Real.pi - θ_hi) * (3 / 4 : ℝ) ^ k + (Real.pi - θ_hi) * (3 / 4 : ℝ) ^ k
      ≤ (2 * Real.pi) * (3 / 4 : ℝ) ^ k := by
    have hpow_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ k := by positivity
    nlinarith
  have htot :
      ∫ θ in (-Real.pi)..Real.pi, ‖charFn M w θ‖ ^ k
        ≤ 3 / (Real.sqrt (c_mid * (k : ℝ)) * σ₀) + (2 * Real.pi) * (3 / 4 : ℝ) ^ k := by
    linarith
  calc
    sumProb M k w m
        ≤ (1 / (2 * Real.pi)) * (3 / (Real.sqrt (c_mid * (k : ℝ)) * σ₀) + (2 * Real.pi) * (3 / 4 : ℝ) ^ k) :=
          le_trans hle (mul_le_mul_of_nonneg_left htot (by positivity))
    _ = 3 / (2 * Real.pi * Real.sqrt (c_mid * (k : ℝ)) * σ₀) + (3 / 4 : ℝ) ^ k := by
          field_simp [ne_of_gt Real.pi_pos]

/-- Centered characteristic function quadratic Taylor bound:
`‖charFn M w θ * exp (-I * θ * μ) - (1 - θ^2 * σ^2 / 2)‖ ≤ |θ|^3 * ρ₃ / 3`. -/
theorem centered_charFn_taylor_le {M : ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ a ≤ M, 0 ≤ w a) (hw_sum : ∑ a ∈ Finset.range (M + 1), w a = 1) (θ : ℝ) :
    ‖charFn M w θ * Complex.exp (-Complex.I * (θ : ℂ) * (finMean M w : ℂ))
        - ((1 - θ ^ 2 * finVariance M w / 2 : ℝ) : ℂ)‖
      ≤ |θ| ^ 3 * finThirdMoment M w / 3 := by
  set μ := finMean M w
  have hcentered :
      charFn M w θ * Complex.exp (-Complex.I * (θ : ℂ) * (μ : ℂ))
        = ∑ a ∈ Finset.range (M + 1),
            (w a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ)) := by
    unfold charFn
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hpoly :
      ((1 - θ ^ 2 * finVariance M w / 2 : ℝ) : ℂ)
        = ∑ a ∈ Finset.range (M + 1),
            (w a : ℂ) * (1 + Complex.I * (θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ)
              - ((θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ)) ^ 2 / 2) := by
    have hmean0 : ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - μ) * w a = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, mul_one]
      change finMean M w - μ = 0
      ring
    simp_rw [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ a ∈ Finset.range (M + 1), (w a : ℂ) = 1 := by exact_mod_cast hw_sum
    have hs2 : ∑ a ∈ Finset.range (M + 1),
        (w a : ℂ) * (Complex.I * (θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ)) = 0 := by
      have hfac : ∑ a ∈ Finset.range (M + 1),
            (w a : ℂ) * (Complex.I * (θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ))
          = (Complex.I * (θ : ℂ)) * (((∑ a ∈ Finset.range (M + 1), ((a : ℝ) - μ) * w a) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by push_cast; ring
      rw [hfac, hmean0, Complex.ofReal_zero, mul_zero]
    have hs3 : ∑ a ∈ Finset.range (M + 1),
        (w a : ℂ) * (((θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ)) ^ 2 / 2)
        = ((θ ^ 2 * finVariance M w / 2 : ℝ) : ℂ) := by
      unfold finVariance
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [μ]; ring
    rw [hs1, hs2, hs3, add_zero]
    push_cast; ring
  rw [hcentered, hpoly, ← Finset.sum_sub_distrib]
  calc
    ‖∑ a ∈ Finset.range (M + 1),
        ((w a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ))
          - (w a : ℂ) * (1 + Complex.I * (θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ)
              - ((θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ)) ^ 2 / 2))‖
      ≤ ∑ a ∈ Finset.range (M + 1),
          ‖(w a : ℂ) * (Complex.exp (Complex.I * (θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ))
              - (1 + Complex.I * (θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ)
                  - ((θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ)) ^ 2 / 2))‖ := by
        refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
        rw [← mul_sub]
    _ ≤ ∑ a ∈ Finset.range (M + 1), w a * (|θ * ((a : ℝ) - μ)| ^ 3 / 3) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hwa : 0 ≤ w a := hw_nn a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwa]
        refine mul_le_mul_of_nonneg_left ?_ hwa
        have h1 := norm_cexp_I_mul_sub_quad_le (θ * ((a : ℝ) - μ))
        have harg1 : Complex.I * (θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ)
            = Complex.I * ((θ * ((a : ℝ) - μ) : ℝ) : ℂ) := by push_cast; ring
        have harg2 : ((θ : ℂ) * (((a : ℝ) - μ : ℝ) : ℂ)) ^ 2
            = ((θ * ((a : ℝ) - μ) : ℝ) : ℂ) ^ 2 := by push_cast; ring
        rwa [harg1, harg2]
    _ = |θ| ^ 3 * finThirdMoment M w / 3 := by
        unfold finThirdMoment
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul, mul_pow]
        dsimp only [μ]; ring

/-- Elementary real exponential quadratic remainder: for `0 ≤ u`, `0 ≤ exp (-u) - (1 - u) ≤ u^2 / 2`. -/
theorem abs_one_sub_sub_exp_neg_le {u : ℝ} (hu : 0 ≤ u) :
    |(1 - u) - Real.exp (-u)| ≤ u ^ 2 / 2 := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    let f : ℝ → ℝ := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)
    have hmono : MonotoneOn f (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) (fun t ht => ?_)
      rw [interior_Icc] at ht
      have hd : HasDerivAt f (Real.exp (-t) - (1 - t)) t := by
        have ha : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
          have h1' : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
          have h2' : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
            convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
          exact h1'.add h2'
        have hb : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        convert ha.sub hb using 1; ring
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-t)]
    have h0 := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at h0; dsimp only [f] at h0; linarith
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- **General Uniform 1D Local CLT Lower Bound (Completely Explicit & Non-Asymptotic):**
Under the same `hmid` and `hhi` bounds plus `finVariance M w ≤ C_v * σ₀^2` and
`finThirdMoment M w ≤ C_3 * σ₀^3`, for any `A > 0` satisfying `1 / √C_v ≤ A`, any `k ≥ 1` with
`A / (√k * σ₀) ≤ θ_hi`, and any `m : ℕ`:
`sumProb M k w m ≥ (1 / (2π)) * (2 * e^{-1/2} / (√C_v * √k * σ₀) - 2 * A / (√k * σ₀) * err_low - 2 * exp(-c_mid * A^2) / (c_mid * A * √k * σ₀) - 2π * (3/4)^k)`,
where `err_low = A^3 * C_3 / (3 * √k) + A^4 * C_v^2 / (8 * k) + A * |m - k * μ| / (√k * σ₀)`. -/
theorem uniform_lclt_lower {M k : ℕ} {w : ℕ → ℝ} {σ₀ θ_hi c_mid C_v C_3 A : ℝ}
    (hk : 1 ≤ k) (hσ₀ : 0 < σ₀) (hθ_le : θ_hi ≤ Real.pi)
    (hcm : 0 < c_mid) (hCv : 0 < C_v) (hA : 0 < A) (hA_ge : 1 / Real.sqrt C_v ≤ A)
    (hA_le : A / (Real.sqrt k * σ₀) ≤ θ_hi)
    (hw_nn : ∀ a ≤ M, 0 ≤ w a) (hw_sum : ∑ a ∈ Finset.range (M + 1), w a = 1)
    (hvar : finVariance M w ≤ C_v * σ₀ ^ 2)
    (h3rd : finThirdMoment M w ≤ C_3 * σ₀ ^ 3)
    (hmid : ∀ θ : ℝ, |θ| ≤ θ_hi → ‖charFn M w θ‖ ≤ Real.exp (-c_mid * θ ^ 2 * σ₀ ^ 2))
    (hhi : ∀ θ : ℝ, θ_hi ≤ |θ| → |θ| ≤ Real.pi → ‖charFn M w θ‖ ≤ 3 / 4)
    (m : ℕ) :
    let δ := A / (Real.sqrt k * σ₀)
    let err_low := A ^ 3 * C_3 / (3 * Real.sqrt k) + A ^ 4 * C_v ^ 2 / (8 * (k : ℝ))
      + A * |(m : ℝ) - (k : ℝ) * finMean M w| / (Real.sqrt k * σ₀)
    (1 / (2 * Real.pi)) *
      (2 * Real.exp (-(1 : ℝ) / 2) / (Real.sqrt C_v * Real.sqrt k * σ₀)
        - 2 * δ * err_low
        - 2 * Real.exp (-c_mid * A ^ 2) / (c_mid * A * Real.sqrt k * σ₀)
        - 2 * Real.pi * (3 / 4 : ℝ) ^ k)
      ≤ sumProb M k w m := by
  intro δ err_low
  rw [sumProb_eq_re_fourier_integral]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_pi : δ ≤ Real.pi := le_trans hA_le hθ_le
  set f : ℝ → ℝ := fun θ => ((charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ))).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp (((charFn_continuous M w).pow k).mul (by fun_prop))
  have hnorm_cont : Continuous (fun θ : ℝ => ‖charFn M w θ‖ ^ k) := ((charFn_continuous M w).norm).pow k
  -- Split `∫_{-π}^π f = ∫_{-δ}^δ f + ∫_{-θ_hi}^{-δ} f + ∫_{δ}^{θ_hi} f + ∫_{-π}^{-θ_hi} f + ∫_{θ_hi}^π f`
  have hsplit :
      ∫ θ in (-Real.pi)..Real.pi, f θ
        = (∫ θ in (-δ)..δ, f θ)
          + (∫ θ in (-θ_hi)..(-δ), f θ) + (∫ θ in δ..θ_hi, f θ)
          + (∫ θ in (-Real.pi)..(-θ_hi), f θ) + (∫ θ in θ_hi..Real.pi, f θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-Real.pi) (-θ_hi) (μ := volume)) (hf_cont.intervalIntegrable (-θ_hi) (-δ) (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-Real.pi) (-δ) (μ := volume)) (hf_cont.intervalIntegrable (-δ) δ (μ := volume))
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-Real.pi) δ (μ := volume)) (hf_cont.intervalIntegrable δ θ_hi (μ := volume))
    have h4 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-Real.pi) θ_hi (μ := volume)) (hf_cont.intervalIntegrable θ_hi Real.pi (μ := volume))
    linarith
  -- Pointwise lower bound `f θ ≥ -‖charFn M w θ‖^k` everywhere:
  have hf_ge_neg_norm : ∀ θ : ℝ, -(‖charFn M w θ‖ ^ k) ≤ f θ := by
    intro θ
    have hre := Complex.abs_re_le_norm ((charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ)))
    rw [norm_mul, norm_pow] at hre
    have hnorm_exp : ‖Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ))‖ = 1 := by
      have hrew : -Complex.I * (θ : ℂ) * (m : ℂ) = (((-(θ * (m : ℝ))) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm_exp, mul_one] at hre
    exact neg_le_of_abs_le hre
  -- High-frequency tail lower bound: `≥ -2π * (3/4)^k`
  have hhi_lb :
      -2 * Real.pi * (3 / 4 : ℝ) ^ k
        ≤ (∫ θ in (-Real.pi)..(-θ_hi), f θ) + (∫ θ in θ_hi..Real.pi, f θ) := by
    have hL : -(Real.pi - θ_hi) * (3 / 4 : ℝ) ^ k ≤ ∫ θ in (-Real.pi)..(-θ_hi), f θ := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -Real.pi ≤ -θ_hi)
        (intervalIntegrable_const (c := -(3 / 4 : ℝ) ^ k)) (hf_cont.intervalIntegrable _ _) fun θ hθ => by
          have habs1 : θ_hi ≤ |θ| := by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]
          have habs2 : |θ| ≤ Real.pi := by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1]
          have hpow := pow_le_pow_left₀ (norm_nonneg _) (hhi θ habs1 habs2) k
          linarith [hf_ge_neg_norm θ]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hrew : (-θ_hi - -Real.pi) * -(3 / 4 : ℝ) ^ k = -(Real.pi - θ_hi) * (3 / 4 : ℝ) ^ k := by ring
      linarith
    have hR : -(Real.pi - θ_hi) * (3 / 4 : ℝ) ^ k ≤ ∫ θ in θ_hi..Real.pi, f θ := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hθ_le
        (intervalIntegrable_const (c := -(3 / 4 : ℝ) ^ k)) (hf_cont.intervalIntegrable _ _) fun θ hθ => by
          have habs1 : θ_hi ≤ |θ| := by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.1
          have habs2 : |θ| ≤ Real.pi := by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.2
          have hpow := pow_le_pow_left₀ (norm_nonneg _) (hhi θ habs1 habs2) k
          linarith [hf_ge_neg_norm θ]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hrew : (Real.pi - θ_hi) * -(3 / 4 : ℝ) ^ k = -(Real.pi - θ_hi) * (3 / 4 : ℝ) ^ k := by ring
      linarith
    have hpow_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ k := by positivity
    have hθ_nn : 0 ≤ θ_hi := le_trans hδ_pos.le hA_le
    nlinarith
  -- Intermediate-frequency tail lower bound: `≥ -2 * exp(-c_mid * A^2) / (c_mid * A * √k * σ₀)`
  have hmid_lb :
      -(2 * Real.exp (-c_mid * A ^ 2) / (c_mid * A * Real.sqrt k * σ₀))
        ≤ (∫ θ in (-θ_hi)..(-δ), f θ) + (∫ θ in δ..θ_hi, f θ) := by
    set B := c_mid * (k : ℝ) * σ₀ ^ 2
    have hB_pos : 0 < B := by positivity
    have hsqrtB : Real.sqrt B = Real.sqrt c_mid * Real.sqrt k * σ₀ := by
      dsimp only [B]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hcm.le, Real.sqrt_sq hσ₀.le]
    have hA_tilde : A * Real.sqrt c_mid / Real.sqrt B = δ := by
      rw [hsqrtB]; dsimp only [δ]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hcm), ne_of_gt hsk_pos, ne_of_gt hσ₀]
    have htail := integral_exp_neg_mul_sq_tail_le (R := θ_hi) hB_pos
      (by positivity : 0 < A * Real.sqrt c_mid) (by rw [hA_tilde]; exact hA_le)
    rw [hA_tilde, hsqrtB, mul_pow, Real.sq_sqrt hcm.le] at htail
    have htail_eq :
        Real.exp (-(A ^ 2 * c_mid)) / (A * Real.sqrt c_mid * (Real.sqrt c_mid * Real.sqrt k * σ₀))
          = Real.exp (-c_mid * A ^ 2) / (c_mid * A * Real.sqrt k * σ₀) := by
      have hsq : Real.sqrt c_mid * Real.sqrt c_mid = c_mid := Real.mul_self_sqrt hcm.le
      have hden : A * Real.sqrt c_mid * (Real.sqrt c_mid * Real.sqrt k * σ₀)
          = c_mid * A * Real.sqrt k * σ₀ := by
        calc
          A * Real.sqrt c_mid * (Real.sqrt c_mid * Real.sqrt k * σ₀)
              = (Real.sqrt c_mid * Real.sqrt c_mid) * A * Real.sqrt k * σ₀ := by ring
          _ = c_mid * A * Real.sqrt k * σ₀ := by rw [hsq]
      rw [hden]; congr 2; ring
    rw [htail_eq] at htail
    have hR : -(Real.exp (-c_mid * A ^ 2) / (c_mid * A * Real.sqrt k * σ₀))
        ≤ ∫ θ in δ..θ_hi, f θ := by
      have hpt : ∀ θ ∈ Set.Icc δ θ_hi, -Real.exp (-B * θ ^ 2) ≤ f θ := by
        intro θ hθ
        have habs : |θ| ≤ θ_hi := by rw [abs_of_nonneg (le_trans hδ_pos.le hθ.1)]; exact hθ.2
        have hpow : ‖charFn M w θ‖ ^ k ≤ Real.exp (-B * θ ^ 2) := by
          calc
            ‖charFn M w θ‖ ^ k ≤ (Real.exp (-c_mid * θ ^ 2 * σ₀ ^ 2)) ^ k :=
              pow_le_pow_left₀ (norm_nonneg _) (hmid θ habs) k
            _ = Real.exp (-B * θ ^ 2) := by
              rw [← Real.exp_natCast_mul]; congr 1; dsimp only [B]; ring
        linarith [hf_ge_neg_norm θ]
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hA_le
        ((by fun_prop : Continuous fun θ : ℝ => -Real.exp (-B * θ ^ 2)).intervalIntegrable _ _)
        (hf_cont.intervalIntegrable _ _) hpt
      rw [intervalIntegral.integral_neg] at hmono
      linarith
    have hL : -(Real.exp (-c_mid * A ^ 2) / (c_mid * A * Real.sqrt k * σ₀))
        ≤ ∫ θ in (-θ_hi)..(-δ), f θ := by
      have hpt : ∀ θ ∈ Set.Icc (-θ_hi) (-δ), -Real.exp (-B * θ ^ 2) ≤ f θ := by
        intro θ hθ
        have habs : |θ| ≤ θ_hi := by
          rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1]
        have hpow : ‖charFn M w θ‖ ^ k ≤ Real.exp (-B * θ ^ 2) := by
          calc
            ‖charFn M w θ‖ ^ k ≤ (Real.exp (-c_mid * θ ^ 2 * σ₀ ^ 2)) ^ k :=
              pow_le_pow_left₀ (norm_nonneg _) (hmid θ habs) k
            _ = Real.exp (-B * θ ^ 2) := by
              rw [← Real.exp_natCast_mul]; congr 1; dsimp only [B]; ring
        linarith [hf_ge_neg_norm θ]
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -θ_hi ≤ -δ)
        ((by fun_prop : Continuous fun θ : ℝ => -Real.exp (-B * θ ^ 2)).intervalIntegrable _ _)
        (hf_cont.intervalIntegrable _ _) hpt
      rw [intervalIntegral.integral_neg] at hmono
      have hsym : ∫ θ in (-θ_hi)..(-δ), Real.exp (-B * θ ^ 2)
          = ∫ θ in δ..θ_hi, Real.exp (-B * θ ^ 2) := by
        have h := intervalIntegral.integral_comp_neg
          (f := fun θ : ℝ => Real.exp (-B * θ ^ 2)) (a := -θ_hi) (b := -δ)
        simpa [neg_sq] using h
      rw [hsym] at hmono
      linarith
    have hrew : -(2 * Real.exp (-c_mid * A ^ 2) / (c_mid * A * Real.sqrt k * σ₀))
        = -(Real.exp (-c_mid * A ^ 2) / (c_mid * A * Real.sqrt k * σ₀))
          + -(Real.exp (-c_mid * A ^ 2) / (c_mid * A * Real.sqrt k * σ₀)) := by ring
    linarith
  -- Low-frequency main integral lower bound:
  have hlow_lb :
      2 * Real.exp (-(1 : ℝ) / 2) / (Real.sqrt C_v * Real.sqrt k * σ₀) - 2 * δ * err_low
        ≤ ∫ θ in (-δ)..δ, f θ := by
    have hpt : ∀ θ ∈ Set.Icc (-δ) δ,
        Real.exp (-(k : ℝ) * θ ^ 2 * (C_v * σ₀ ^ 2) / 2) - err_low ≤ f θ := by
      intro θ hθ
      have hθ_abs : |θ| ≤ δ := abs_le.mpr hθ
      set μ := finMean M w
      set ψ : ℂ := charFn M w θ * Complex.exp (-Complex.I * (θ : ℂ) * (μ : ℂ))
      set g_re : ℝ := Real.exp (-θ ^ 2 * finVariance M w / 2)
      have hψ_norm : ‖ψ‖ ≤ 1 := by
        dsimp only [ψ]
        rw [norm_mul]
        have he : ‖Complex.exp (-Complex.I * (θ : ℂ) * (μ : ℂ))‖ = 1 := by
          have hrew : -Complex.I * (θ : ℂ) * (μ : ℂ) = (((-(θ * μ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        rw [he, mul_one]
        exact charFn_norm_le_one hw_nn hw_sum θ
      have hvar_nn : 0 ≤ finVariance M w :=
        Finset.sum_nonneg fun a ha => mul_nonneg (sq_nonneg _)
          (hw_nn a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
      have hg_le1 : ‖(g_re : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg θ])
      have hdiff1 : ‖ψ - (g_re : ℂ)‖
          ≤ |θ| ^ 3 * finThirdMoment M w / 3 + (θ ^ 2 * finVariance M w / 2) ^ 2 / 2 := by
        have htri := norm_sub_le (ψ - ((1 - θ ^ 2 * finVariance M w / 2 : ℝ) : ℂ))
          ((g_re : ℂ) - ((1 - θ ^ 2 * finVariance M w / 2 : ℝ) : ℂ))
        have hrew : (ψ - ((1 - θ ^ 2 * finVariance M w / 2 : ℝ) : ℂ))
            - ((g_re : ℂ) - ((1 - θ ^ 2 * finVariance M w / 2 : ℝ) : ℂ)) = ψ - (g_re : ℂ) := by ring
        rw [hrew] at htri
        have ht1 := centered_charFn_taylor_le hw_nn hw_sum θ
        have ht2 : ‖(g_re : ℂ) - ((1 - θ ^ 2 * finVariance M w / 2 : ℝ) : ℂ)‖
            ≤ (θ ^ 2 * finVariance M w / 2) ^ 2 / 2 := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          have hu : 0 ≤ θ ^ 2 * finVariance M w / 2 := by positivity
          have := abs_one_sub_sub_exp_neg_le hu
          simpa [g_re, neg_div, neg_mul] using this
        linarith
      have hpow_diff : ‖ψ ^ k - ((g_re : ℂ) ^ k)‖
          ≤ (k : ℝ) * (|θ| ^ 3 * finThirdMoment M w / 3 + (θ ^ 2 * finVariance M w / 2) ^ 2 / 2) := by
        have hp := norm_pow_sub_pow_le ψ (g_re : ℂ) k
        have hmax : max ‖ψ‖ ‖(g_re : ℂ)‖ ≤ 1 := max_le hψ_norm hg_le1
        have hmax_pow : (max ‖ψ‖ ‖(g_re : ℂ)‖) ^ (k - 1) ≤ 1 :=
          pow_le_one₀ (le_trans (norm_nonneg _) (le_max_left _ _)) hmax
        have h1 : (k : ℝ) * (max ‖ψ‖ ‖(g_re : ℂ)‖) ^ (k - 1) ≤ (k : ℝ) := by nlinarith
        exact le_trans hp (le_trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hdiff1 hk_pos.le))
      -- Factor `charFn^k * exp(-I θ m) = ψ^k * exp(-I θ (m - k μ))`
      have hfactor :
          (charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ))
            = ψ ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (((m : ℝ) - (k : ℝ) * μ : ℝ) : ℂ)) := by
        dsimp only [ψ]
        rw [mul_pow, ← Complex.exp_natCast_mul, mul_assoc (charFn M w θ ^ k), ← Complex.exp_add]
        congr 2; push_cast; ring
      -- Bound `‖ψ^k * e^{-I θ Δ} - g_re^k‖ ≤ ‖ψ^k - g_re^k‖ + ‖e^{-I θ Δ} - 1‖`
      set Δ : ℝ := (m : ℝ) - (k : ℝ) * μ
      have hrot_diff : ‖Complex.exp (-Complex.I * (θ : ℂ) * (Δ : ℂ)) - 1‖ ≤ |θ| * |Δ| := by
        have hrew : -Complex.I * (θ : ℂ) * (Δ : ℂ) = Complex.I * (((-(θ * Δ)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hrew, norm_sub_rev, norm_one_sub_cexp_I]
        have hsin : |Real.sin (-(θ * Δ) / 2)| ≤ |-(θ * Δ) / 2| := Real.abs_sin_le_abs
        rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
        linarith
      have htot_diff :
          ‖(charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ)) - ((g_re ^ k : ℝ) : ℂ)‖
            ≤ (k : ℝ) * (|θ| ^ 3 * finThirdMoment M w / 3 + (θ ^ 2 * finVariance M w / 2) ^ 2 / 2)
              + |θ| * |Δ| := by
        rw [hfactor, Complex.ofReal_pow]
        have hsplit_c :
            ψ ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (Δ : ℂ)) - (g_re : ℂ) ^ k
              = (ψ ^ k - (g_re : ℂ) ^ k) * Complex.exp (-Complex.I * (θ : ℂ) * (Δ : ℂ))
                + (g_re : ℂ) ^ k * (Complex.exp (-Complex.I * (θ : ℂ) * (Δ : ℂ)) - 1) := by ring
        rw [hsplit_c]
        have htri := norm_add_le
          ((ψ ^ k - (g_re : ℂ) ^ k) * Complex.exp (-Complex.I * (θ : ℂ) * (Δ : ℂ)))
          ((g_re : ℂ) ^ k * (Complex.exp (-Complex.I * (θ : ℂ) * (Δ : ℂ)) - 1))
        rw [norm_mul, norm_mul, norm_pow] at htri
        have he1 : ‖Complex.exp (-Complex.I * (θ : ℂ) * (Δ : ℂ))‖ = 1 := by
          have hrew : -Complex.I * (θ : ℂ) * (Δ : ℂ) = (((-(θ * Δ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        have hg_pow : ‖(g_re : ℂ)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hg_le1
        rw [he1, mul_one] at htri
        have h2 : ‖(g_re : ℂ)‖ ^ k * ‖Complex.exp (-Complex.I * (θ : ℂ) * (Δ : ℂ)) - 1‖
            ≤ |θ| * |Δ| :=
          le_trans (mul_le_of_le_one_left (norm_nonneg _) hg_pow) hrot_diff
        linarith
      -- Bound RHS of `htot_diff` by `err_low`:
      have herr_bound :
          (k : ℝ) * (|θ| ^ 3 * finThirdMoment M w / 3 + (θ ^ 2 * finVariance M w / 2) ^ 2 / 2)
            + |θ| * |Δ| ≤ err_low := by
        have h3rd_nn : 0 ≤ finThirdMoment M w :=
          Finset.sum_nonneg fun a ha => mul_nonneg (pow_nonneg (abs_nonneg _) 3)
            (hw_nn a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
        have hterm1 : (k : ℝ) * (|θ| ^ 3 * finThirdMoment M w / 3) ≤ A ^ 3 * C_3 / (3 * Real.sqrt k) := by
          have hθ3 : |θ| ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hθ_abs 3
          have h1 := mul_le_mul hθ3 h3rd h3rd_nn (pow_nonneg hδ_pos.le 3)
          have h2 : (k : ℝ) * (|θ| ^ 3 * finThirdMoment M w / 3)
              ≤ (k : ℝ) * (δ ^ 3 * (C_3 * σ₀ ^ 3) / 3) := by
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by norm_num)) hk_pos.le
          have hsimp : (k : ℝ) * (δ ^ 3 * (C_3 * σ₀ ^ 3) / 3) = A ^ 3 * C_3 / (3 * Real.sqrt k) := by
            dsimp only [δ]
            have hsk_sq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
            have hsk3 : (Real.sqrt k * σ₀) ^ 3 = (k : ℝ) * Real.sqrt k * σ₀ ^ 3 := by
              calc
                (Real.sqrt k * σ₀) ^ 3 = Real.sqrt k ^ 2 * Real.sqrt k * σ₀ ^ 3 := by ring
                _ = (k : ℝ) * Real.sqrt k * σ₀ ^ 3 := by rw [hsk_sq]
            rw [div_pow, hsk3]
            field_simp [ne_of_gt hk_pos, ne_of_gt hsk_pos, ne_of_gt hσ₀]
          linarith
        have hterm2 : (k : ℝ) * ((θ ^ 2 * finVariance M w / 2) ^ 2 / 2) ≤ A ^ 4 * C_v ^ 2 / (8 * (k : ℝ)) := by
          have hθ2 : θ ^ 2 ≤ δ ^ 2 := by
            rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg _) hθ_abs 2
          have hprod : θ ^ 2 * finVariance M w ≤ δ ^ 2 * (C_v * σ₀ ^ 2) :=
            mul_le_mul hθ2 hvar hvar_nn (sq_nonneg δ)
          have hsq := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 2)) 2
          have h2 : (k : ℝ) * ((θ ^ 2 * finVariance M w / 2) ^ 2 / 2)
              ≤ (k : ℝ) * ((δ ^ 2 * (C_v * σ₀ ^ 2) / 2) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by norm_num)) hk_pos.le
          have hsimp : (k : ℝ) * ((δ ^ 2 * (C_v * σ₀ ^ 2) / 2) ^ 2 / 2) = A ^ 4 * C_v ^ 2 / (8 * (k : ℝ)) := by
            dsimp only [δ]
            have hsk_sq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
            have hden : (Real.sqrt k * σ₀) ^ 2 = (k : ℝ) * σ₀ ^ 2 := by rw [mul_pow, hsk_sq]
            rw [div_pow, div_pow, hden]
            field_simp [ne_of_gt hk_pos, ne_of_gt hσ₀]
            ring
          linarith
        have hterm3 : |θ| * |Δ| ≤ A * |Δ| / (Real.sqrt k * σ₀) := by
          calc
            |θ| * |Δ| ≤ δ * |Δ| := mul_le_mul_of_nonneg_right hθ_abs (abs_nonneg _)
            _ = A * |Δ| / (Real.sqrt k * σ₀) := by dsimp only [δ]; ring
        dsimp only [err_low, Δ] at hterm3 ⊢
        linarith
      -- Finally, `g_re ^ k ≥ exp(-k * θ^2 * (C_v * σ₀^2) / 2)`:
      have hg_ge : Real.exp (-(k : ℝ) * θ ^ 2 * (C_v * σ₀ ^ 2) / 2) ≤ g_re ^ k := by
        dsimp only [g_re]
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (k : ℝ) * (θ ^ 2 * finVariance M w / 2) ≤ (k : ℝ) * (θ ^ 2 * (C_v * σ₀ ^ 2) / 2) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hvar (sq_nonneg θ)) (by norm_num)) hk_pos.le
        linarith
      have hre_diff :
          |f θ - g_re ^ k|
            ≤ ‖(charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ)) - ((g_re ^ k : ℝ) : ℂ)‖ := by
        have hre_eq : ((charFn M w θ) ^ k * Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ))
            - ((g_re ^ k : ℝ) : ℂ)).re = f θ - g_re ^ k := by
          rw [Complex.sub_re, Complex.ofReal_re]
        rw [← hre_eq]
        exact Complex.abs_re_le_norm _
      have hre_lb := neg_le_of_abs_le hre_diff
      linarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -δ ≤ δ)
      ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-(k : ℝ) * θ ^ 2 * (C_v * σ₀ ^ 2) / 2) - err_low).intervalIntegrable _ _)
      (hf_cont.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-(k : ℝ) * θ ^ 2 * (C_v * σ₀ ^ 2) / 2)).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    -- Lower bound the Gaussian integral by restricting to `[-δ₀, δ₀]` where `δ₀ = 1 / (√C_v * √k * σ₀) ≤ δ`:
    set δ₀ := 1 / (Real.sqrt C_v * Real.sqrt k * σ₀)
    have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
    have hδ₀_le_δ : δ₀ ≤ δ := by
      dsimp only [δ₀, δ]
      have h1 := div_le_div_of_nonneg_right hA_ge (by positivity : (0 : ℝ) ≤ Real.sqrt k * σ₀)
      have hrew : (1 / Real.sqrt C_v) / (Real.sqrt k * σ₀) = 1 / (Real.sqrt C_v * Real.sqrt k * σ₀) := by ring
      linarith
    have hgauss_lb :
        2 * Real.exp (-(1 : ℝ) / 2) / (Real.sqrt C_v * Real.sqrt k * σ₀)
          ≤ ∫ θ in (-δ)..δ, Real.exp (-(k : ℝ) * θ ^ 2 * (C_v * σ₀ ^ 2) / 2) := by
      have hcG : Continuous (fun θ : ℝ => Real.exp (-(k : ℝ) * θ ^ 2 * (C_v * σ₀ ^ 2) / 2)) := by fun_prop
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        (hcG.intervalIntegrable (-δ) (-δ₀) (μ := volume)) (hcG.intervalIntegrable (-δ₀) δ₀ (μ := volume))
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hcG.intervalIntegrable (-δ) δ₀ (μ := volume)) (hcG.intervalIntegrable δ₀ δ (μ := volume))
      have hnn1 : 0 ≤ ∫ θ in (-δ)..(-δ₀), Real.exp (-(k : ℝ) * θ ^ 2 * (C_v * σ₀ ^ 2) / 2) :=
        intervalIntegral.integral_nonneg (by linarith) fun θ _ => (Real.exp_pos _).le
      have hnn2 : 0 ≤ ∫ θ in δ₀..δ, Real.exp (-(k : ℝ) * θ ^ 2 * (C_v * σ₀ ^ 2) / 2) :=
        intervalIntegral.integral_nonneg hδ₀_le_δ fun θ _ => (Real.exp_pos _).le
      have hcore :
          2 * δ₀ * Real.exp (-(1 : ℝ) / 2)
            ≤ ∫ θ in (-δ₀)..δ₀, Real.exp (-(k : ℝ) * θ ^ 2 * (C_v * σ₀ ^ 2) / 2) := by
        have hpt0 : ∀ θ ∈ Set.Icc (-δ₀) δ₀,
            Real.exp (-(1 : ℝ) / 2) ≤ Real.exp (-(k : ℝ) * θ ^ 2 * (C_v * σ₀ ^ 2) / 2) := by
          intro θ hθ
          refine Real.exp_le_exp.mpr ?_
          have hθ2 : θ ^ 2 ≤ δ₀ ^ 2 := by
            rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hθ) 2
          have hδ₀_sq : (k : ℝ) * δ₀ ^ 2 * (C_v * σ₀ ^ 2) = 1 := by
            dsimp only [δ₀]
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hCv.le, Real.sq_sqrt hk_pos.le]
            field_simp [ne_of_gt hCv, ne_of_gt hk_pos, ne_of_gt hσ₀]
          have hmul : (k : ℝ) * θ ^ 2 * (C_v * σ₀ ^ 2) ≤ 1 := by
            calc
              (k : ℝ) * θ ^ 2 * (C_v * σ₀ ^ 2)
                  ≤ (k : ℝ) * δ₀ ^ 2 * (C_v * σ₀ ^ 2) := by
                    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ2 hk_pos.le) (by positivity)
              _ = 1 := hδ₀_sq
          linarith
        have hm0 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -δ₀ ≤ δ₀)
          (intervalIntegrable_const (c := Real.exp (-(1 : ℝ) / 2))) (hcG.intervalIntegrable _ _) hpt0
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm0
        have hrew0 : (δ₀ - -δ₀) * Real.exp (-(1 : ℝ) / 2) = 2 * δ₀ * Real.exp (-(1 : ℝ) / 2) := by ring
        linarith
      have hrew : 2 * δ₀ * Real.exp (-(1 : ℝ) / 2)
          = 2 * Real.exp (-(1 : ℝ) / 2) / (Real.sqrt C_v * Real.sqrt k * σ₀) := by
        dsimp only [δ₀]; ring
      linarith
    have hsub_eq : (δ - -δ) * err_low = 2 * δ * err_low := by ring
    linarith
  linarith

/-! ### Part 4: Tilted Poisson–Gaussian Profile Law & Native `SimpleGraph (Fin n)` Bridge -/

/-- Unnormalized tilted Poisson–Gaussian profile weight `q(a) = (ν^a / a!) * exp(-q * C(a, 2))`. -/
noncomputable def tiltedWeight (ν q : ℝ) (a : ℕ) : ℝ :=
  ν ^ a / (a.factorial : ℝ) * Real.exp (-q * ((a.choose 2 : ℕ) : ℝ))

/-- Truncated partition function `Z_{ν, ≤ M} = ∑_{a=0}^M q(a)`. -/
noncomputable def tiltedZ (M : ℕ) (ν q : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (M + 1), tiltedWeight ν q a

/-- Truncated tilted probability mass function on `{0, ..., M}`. -/
noncomputable def tiltedPMF (M : ℕ) (ν q : ℝ) (a : ℕ) : ℝ :=
  if a ≤ M then tiltedWeight ν q a / tiltedZ M ν q else 0

/-- Single-atom-deleted PMF `w^{(-aStar)}(a) = 1_{a ≠ aStar} * w(a) / (1 - w(aStar))`
(used for `m_{a_*}(σ) = 0` in Theorem 1.3(2)). -/
noncomputable def deleteAtomPMF (w : ℕ → ℝ) (aStar : ℕ) (a : ℕ) : ℝ :=
  if a = aStar then 0 else w a / (1 - w aStar)

theorem tiltedWeight_pos {ν : ℝ} (hν : 0 < ν) (q : ℝ) (a : ℕ) :
    0 < tiltedWeight ν q a := by
  unfold tiltedWeight
  have hfac : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  positivity

theorem tiltedZ_pos (M : ℕ) {ν : ℝ} (hν : 0 < ν) (q : ℝ) :
    0 < tiltedZ M ν q :=
  Finset.sum_pos (fun a _ => tiltedWeight_pos hν q a) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩

theorem tiltedPMF_nonneg (M : ℕ) {ν : ℝ} (hν : 0 < ν) (q : ℝ) (a : ℕ) :
    0 ≤ tiltedPMF M ν q a := by
  unfold tiltedPMF
  split_ifs
  · exact div_nonneg (tiltedWeight_pos hν q a).le (tiltedZ_pos M hν q).le
  · exact le_rfl

theorem tiltedPMF_sum_eq_one (M : ℕ) {ν : ℝ} (hν : 0 < ν) (q : ℝ) :
    ∑ a ∈ Finset.range (M + 1), tiltedPMF M ν q a = 1 := by
  have hcongr : ∑ a ∈ Finset.range (M + 1), tiltedPMF M ν q a
      = (∑ a ∈ Finset.range (M + 1), tiltedWeight ν q a) / tiltedZ M ν q := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hle : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp [tiltedPMF, hle]
  rw [hcongr]
  exact div_self (ne_of_gt (tiltedZ_pos M hν q))

theorem tiltedWeight_eq_one_sub_p {ν p : ℝ} (hp1 : p < 1) (a : ℕ) :
    tiltedWeight ν (-Real.log (1 - p)) a = ν ^ a / (a.factorial : ℝ) * (1 - p) ^ (a.choose 2) := by
  unfold tiltedWeight
  congr 1
  have h1p : 0 < 1 - p := by linarith
  rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1p]

/-- **General Profile-Weighted Tilted-Law Identity:**
For any function `g : (Fin k → ℕ) → ℝ` of the color-class-size profile `c ↦ |σ⁻¹(c)|`,
`∑_{σ ∈ boundedColorings n k M} g (fun c => |σ⁻¹(c)|) * (1 - p)^{∑ C(|σ⁻¹(c)|, 2)}
  = (n! / ν^n) * Z_{ν, ≤ M}^k * ∑_{α : Fin k → Fin (M+1), ∑ α = n} g (fun c => α c) * ∏ c, p(α c)`. -/
theorem sum_boundedColorings_profile_eq_tilted {n k M : ℕ} {p ν : ℝ}
    (hp1 : p < 1) (hν : 0 < ν) (g : (Fin k → ℕ) → ℝ) :
    let q := -Real.log (1 - p)
    ∑ σ ∈ boundedColorings n k M,
        g (fun c => (colorClassFinset σ c).card)
          * (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
      = (n.factorial : ℝ) / ν ^ n * (tiltedZ M ν q) ^ k
          * ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (M + 1))).filter
                (fun α => ∑ c : Fin k, (α c : ℕ) = n),
              g (fun c => (α c : ℕ)) * ∏ c : Fin k, tiltedPMF M ν q (α c : ℕ) := by
  intro q
  let P := (Finset.univ : Finset (Fin k → Fin (M + 1))).filter
    (fun α => ∑ c : Fin k, (α c : ℕ) = n)
  have hbi :
      boundedColorings n k M
        = P.biUnion (fun α => (Finset.univ : Finset (Fin n → Fin k)).filter
            (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ))) := by
    ext σ
    simp only [boundedColorings, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, P]
    constructor
    · intro hbdd
      refine ⟨fun c => ⟨(colorClassFinset σ c).card, Nat.lt_succ_of_le (hbdd c)⟩, ?_, fun c => rfl⟩
      have hdisj :
          (Finset.univ : Finset (Fin k)).biUnion (fun c => colorClassFinset σ c) = Finset.univ := by
        ext v; simp [colorClassFinset]
      have hcard := congrArg Finset.card hdisj
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
      · exact hcard
      · intro c₁ _ c₂ _ hne
        change Disjoint (colorClassFinset σ c₁) (colorClassFinset σ c₂)
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
    · rintro ⟨α, _, hprof⟩ c
      rw [hprof c]; exact Nat.lt_succ_iff.mp (α c).isLt
  rw [hbi, Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hconst :
        ∑ σ ∈ (Finset.univ : Finset (Fin n → Fin k)).filter
            (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ)),
            g (fun c => (colorClassFinset σ c).card)
              * (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
          = ∑ _σ ∈ (Finset.univ : Finset (Fin n → Fin k)).filter
              (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ)),
              g (fun c => (α c : ℕ)) * (1 - p) ^ (∑ c : Fin k, (α c : ℕ).choose 2) := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hprof_pt : ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ) :=
        (Finset.mem_filter.mp hσ).2
      simp only [hprof_pt]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hsum : ∑ c : Fin k, (α c : ℕ) = n := (Finset.mem_filter.mp hα).2
    have hmult :
        (((Finset.univ : Finset (Fin n → Fin k)).filter
            (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ))).card : ℝ)
          * ∏ c : Fin k, ((α c : ℕ).factorial : ℝ)
        = (n.factorial : ℝ) := by
      exact_mod_cast card_maps_with_profile_mul_prod_factorial (fun c => (α c : ℕ)) hsum
    have hprod_pos : (0 : ℝ) < ∏ c : Fin k, ((α c : ℕ).factorial : ℝ) :=
      Finset.prod_pos fun c _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hcard_eq :
        (((Finset.univ : Finset (Fin n → Fin k)).filter
            (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ))).card : ℝ)
          = (n.factorial : ℝ) / ∏ c : Fin k, ((α c : ℕ).factorial : ℝ) :=
      eq_div_of_mul_eq (ne_of_gt hprod_pos) hmult
    have hZ_pos : 0 < tiltedZ M ν q := tiltedZ_pos M hν q
    have hpmf_prod :
        ∏ c : Fin k, tiltedPMF M ν q (α c : ℕ)
          = (ν ^ n / (∏ c : Fin k, ((α c : ℕ).factorial : ℝ))
              * (1 - p) ^ (∑ c : Fin k, (α c : ℕ).choose 2)) / (tiltedZ M ν q) ^ k := by
      have h1 : ∏ c : Fin k, tiltedPMF M ν q (α c : ℕ)
          = (∏ c : Fin k, tiltedWeight ν q (α c : ℕ)) / (tiltedZ M ν q) ^ k := by
        have hcongr : ∏ c : Fin k, tiltedPMF M ν q (α c : ℕ)
            = ∏ c : Fin k, (tiltedWeight ν q (α c : ℕ) / tiltedZ M ν q) :=
          Finset.prod_congr rfl fun c _ => by simp [tiltedPMF, Nat.lt_succ_iff.mp (α c).isLt]
        rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1]
      congr 1
      have h2 : ∏ c : Fin k, tiltedWeight ν q (α c : ℕ)
          = ∏ c : Fin k, (ν ^ (α c : ℕ) / ((α c : ℕ).factorial : ℝ) * (1 - p) ^ ((α c : ℕ).choose 2)) :=
        Finset.prod_congr rfl fun c _ => tiltedWeight_eq_one_sub_p hp1 (α c : ℕ)
      rw [h2, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum, hsum]
    rw [hcard_eq, hpmf_prod]
    field_simp [ne_of_gt (pow_pos hν n), ne_of_gt hprod_pos, ne_of_gt (pow_pos hZ_pos k)]
  · intro α₁ _ α₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro σ h1 h2
    apply hne; funext c
    exact Fin.ext (((Finset.mem_filter.mp h1).2 c).symm.trans ((Finset.mem_filter.mp h2).2 c))

/-- **Exact Tilted-Law Representation of `E[Y_{≤ M}(k)]` on Native `SimpleGraph (Fin n)`:**
For any `n, k, M : ℕ`, `p < 1`, `q = -log (1 - p)`, and `ν > 0`:
`E_{G(n,p)}[Y_{≤ M}(k)] = (n! / ν^n) * Z_{ν, ≤ M}^k * P(S_k = n)`. -/
theorem gnpExp_truncatedColoringCount_eq_tilted {n k M : ℕ} {p ν : ℝ}
    (hp1 : p < 1) (hν : 0 < ν) :
    let q := -Real.log (1 - p)
    gnpExp n p (fun G => (truncatedColoringCount G k M : ℝ))
      = (n.factorial : ℝ) / ν ^ n * (tiltedZ M ν q) ^ k * sumProb M k (tiltedPMF M ν q) n := by
  intro q
  unfold truncatedColoringCount
  rw [gnpExp_coloringSubsetCount]
  have h := sum_boundedColorings_profile_eq_tilted (n := n) (k := k) (M := M) hp1 hν (fun _ => (1 : ℝ))
  simp only [one_mul] at h
  simpa [sumProb] using h

/-- **Exact Tilted-Law Representation of Untruncated `E[Y_all(k)]` on `SimpleGraph (Fin n)`:**
Setting `M = n` recovers all proper `k`-colorings `SimpleGraph.Coloring (Fin k)`. -/
theorem gnpExp_card_coloring_eq_tilted {n k : ℕ} {p ν : ℝ}
    (hp1 : p < 1) (hν : 0 < ν) :
    let q := -Real.log (1 - p)
    gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      = (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k * sumProb n k (tiltedPMF n ν q) n := by
  intro q
  have htrunc : ∀ G : SimpleGraph (Fin n),
      (Fintype.card (G.Coloring (Fin k)) : ℝ) = (truncatedColoringCount G k n : ℝ) := by
    intro G
    rw [card_coloring_eq_sum_proper, truncatedColoringCount, coloringSubsetCount_eq_sum_indicator]
    have hbdd : boundedColorings n k n = Finset.univ := by
      ext σ; simp only [boundedColorings, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro c
      calc (colorClassFinset σ c).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    rw [hbdd]
  have heq : gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      = gnpExp n p (fun G => (truncatedColoringCount G k n : ℝ)) := by
    unfold gnpExp; exact Finset.sum_congr rfl fun G _ => by dsimp only; rw [htrunc G]
  rw [heq]
  exact gnpExp_truncatedColoringCount_eq_tilted hp1 hν

/-- **Exact Tilted-Law Formula for Expected Number of Size-`a` Color Classes:**
For `1 ≤ a ≤ M`, `a ≤ n`, `1 ≤ k`, `p < 1`, `q = -log (1 - p)`, `ν > 0`:
`∑_{|S|=a} E[withClassCount (boundedColorings n k M) S]
  = k * (n! / ν^n) * Z_{ν, ≤ M}^k * p(a) * P(S_{k-1} = n - a)`. -/
theorem gnpExp_sum_withClassCount_eq_tilted {n k M a : ℕ} {p ν : ℝ}
    (hp1 : p < 1) (hν : 0 < ν) (_hk : 1 ≤ k) (ha1 : 1 ≤ a) (haM : a ≤ M) (han : a ≤ n) :
    let q := -Real.log (1 - p)
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        gnpExp n p (fun G => (withClassCount (boundedColorings n k M) S G : ℝ))
      = (k : ℝ) * ((n.factorial : ℝ) / ν ^ n) * (tiltedZ M ν q) ^ k
          * tiltedPMF M ν q a * sumProb M (k - 1) (tiltedPMF M ν q) (n - a) := by
  intro q
  have hpointwise : ∀ G : SimpleGraph (Fin n),
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          (withClassCount (boundedColorings n k M) S G : ℝ)
        = ∑ σ ∈ boundedColorings n k M,
            if isProperMap G σ then (classCountOfSize σ a : ℝ) else 0 := by
    intro G
    have hnat :
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            withClassCount (boundedColorings n k M) S G
          = ∑ σ ∈ (boundedColorings n k M).filter (isProperMap G), classCountOfSize σ a := by
      simp_rw [withClassCount, Finset.card_eq_sum_ones]
      trans (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          ∑ σ ∈ (boundedColorings n k M).filter (isProperMap G),
            if ∃ c : Fin k, colorClassFinset σ c = S then 1 else 0)
      · refine Finset.sum_congr rfl fun S _ => ?_
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hp : isProperMap G σ <;> by_cases he : ∃ c : Fin k, colorClassFinset σ c = S <;>
          simp [hp, he]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        unfold classCountOfSize
        symm
        refine Finset.card_bij (fun c _ => colorClassFinset σ c) ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_filter] at hc ⊢
          rw [Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, hc.2⟩, c, rfl⟩
        · intro c₁ hc₁ c₂ hc₂ heq
          have hcard₁ : (colorClassFinset σ c₁).card = a := (Finset.mem_filter.mp hc₁).2
          have hne : (colorClassFinset σ c₁).Nonempty := Finset.card_pos.mp (by omega)
          rcases hne with ⟨v, hv⟩
          have hv2 : v ∈ colorClassFinset σ c₂ := heq ▸ hv
          exact ((Finset.mem_filter.mp hv).2).symm.trans (Finset.mem_filter.mp hv2).2
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          rcases hS.2 with ⟨c, rfl⟩
          exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hS.1.2⟩, rfl⟩
    have hcast : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          (withClassCount (boundedColorings n k M) S G : ℝ))
        = ∑ σ ∈ (boundedColorings n k M).filter (isProperMap G), (classCountOfSize σ a : ℝ) := by
      exact_mod_cast hnat
    rw [hcast, Finset.sum_filter]
  have hexp :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          gnpExp n p (fun G => (withClassCount (boundedColorings n k M) S G : ℝ))
        = ∑ σ ∈ boundedColorings n k M,
            (classCountOfSize σ a : ℝ)
              * (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
    calc
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          gnpExp n p (fun G => (withClassCount (boundedColorings n k M) S G : ℝ))
        = gnpExp n p (fun G => ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            (withClassCount (boundedColorings n k M) S G : ℝ)) := by
          unfold gnpExp
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun G _ => ?_
          rw [Finset.mul_sum]
      _ = gnpExp n p (fun G => ∑ σ ∈ boundedColorings n k M,
            if isProperMap G σ then (classCountOfSize σ a : ℝ) else 0) := by
          unfold gnpExp; exact Finset.sum_congr rfl fun G _ => by dsimp only; rw [hpointwise G]
      _ = ∑ σ ∈ boundedColorings n k M,
            (classCountOfSize σ a : ℝ) * gnpProb n p (fun G => isProperMap G σ) := by
          unfold gnpExp
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [gnpProb_eq_exp_indicator]
          unfold gnpExp
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun G _ => ?_
          by_cases hp : isProperMap G σ <;> simp [hp]; ring
      _ = ∑ σ ∈ boundedColorings n k M,
            (classCountOfSize σ a : ℝ)
              * (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
          refine Finset.sum_congr rfl fun σ _ => by rw [gnpProb_isProperMap]
  rw [hexp]
  have hprof_eq :
      ∑ σ ∈ boundedColorings n k M,
          (classCountOfSize σ a : ℝ) * (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
        = (n.factorial : ℝ) / ν ^ n * (tiltedZ M ν q) ^ k
            * ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (M + 1))).filter
                  (fun α => ∑ c : Fin k, (α c : ℕ) = n),
                (((Finset.univ : Finset (Fin k)).filter (fun c => (α c : ℕ) = a)).card : ℝ)
                  * ∏ c : Fin k, tiltedPMF M ν q (α c : ℕ) :=
    sum_boundedColorings_profile_eq_tilted hp1 hν
      (fun prof => (((Finset.univ : Finset (Fin k)).filter (fun c => prof c = a)).card : ℝ))
  rw [hprof_eq]
  have hinner :
      ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (M + 1))).filter (fun α => ∑ c : Fin k, (α c : ℕ) = n),
          (((Finset.univ : Finset (Fin k)).filter (fun c => (α c : ℕ) = a)).card : ℝ)
            * ∏ c : Fin k, tiltedPMF M ν q (α c : ℕ)
        = (k : ℝ) * tiltedPMF M ν q a * sumProb M (k - 1) (tiltedPMF M ν q) (n - a) := by
    have hswap :
        ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (M + 1))).filter (fun α => ∑ c : Fin k, (α c : ℕ) = n),
            (((Finset.univ : Finset (Fin k)).filter (fun c => (α c : ℕ) = a)).card : ℝ)
              * ∏ j : Fin k, tiltedPMF M ν q (α j : ℕ)
          = ∑ c : Fin k,
              ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (M + 1))).filter
                  (fun α => ∑ j : Fin k, (α j : ℕ) = n ∧ (α c : ℕ) = a),
                ∏ j : Fin k, tiltedPMF M ν q (α j : ℕ) := by
      trans (∑ α ∈ (Finset.univ : Finset (Fin k → Fin (M + 1))).filter (fun α => ∑ j : Fin k, (α j : ℕ) = n),
          ∑ c : Fin k, if (α c : ℕ) = a then ∏ j : Fin k, tiltedPMF M ν q (α j : ℕ) else 0)
      · refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases h1 : ∑ j : Fin k, (α j : ℕ) = n <;> by_cases h2 : (α c : ℕ) = a <;> simp [h1, h2]
    rw [hswap]
    have hcoord : ∀ c : Fin k,
        ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (M + 1))).filter
            (fun α => ∑ j : Fin k, (α j : ℕ) = n ∧ (α c : ℕ) = a),
          ∏ j : Fin k, tiltedPMF M ν q (α j : ℕ)
        = tiltedPMF M ν q a * sumProb M (k - 1) (tiltedPMF M ν q) (n - a) := by
      intro c
      have hcard_er : Fintype.card {j : Fin k // j ≠ c} = k - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      let e : Fin (k - 1) ≃ {j : Fin k // j ≠ c} :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_er])
      unfold sumProb
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun α => fun i : Fin (k - 1) => α (e i).1) ?_ ?_ ?_ ?_
      · intro α hα
        rw [Finset.mem_filter] at hα ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsum_split : ∑ j : Fin k, (α j : ℕ) = (α c : ℕ) + ∑ j : {j : Fin k // j ≠ c}, (α j.1 : ℕ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
          congr 1
          exact Finset.sum_subtype (Finset.univ.erase c) (p := fun j => j ≠ c)
            (fun j => by simp) (fun j => (α j : ℕ))
        have hsum_e : ∑ i : Fin (k - 1), (α (e i).1 : ℕ) = ∑ j : {j : Fin k // j ≠ c}, (α j.1 : ℕ) :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        rw [hsum_e]
        omega
      · intro α₁ h₁ α₂ h₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        funext j
        by_cases hj : j = c
        · subst hj; exact Fin.ext (h1.2.trans h2.2.symm)
        · have hi := congrFun heq (e.symm ⟨j, hj⟩)
          simpa using hi
      · intro β hβ
        have hβ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hβ)).2
        let α : Fin k → Fin (M + 1) := fun j =>
          if hj : j = c then ⟨a, Nat.lt_succ_of_le haM⟩ else β (e.symm ⟨j, hj⟩)
        refine ⟨α, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp [α]⟩), ?_⟩
        · have hsum_split : ∑ j : Fin k, (α j : ℕ) = (α c : ℕ) + ∑ j : {j : Fin k // j ≠ c}, (α j.1 : ℕ) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
            congr 1
            exact Finset.sum_subtype (Finset.univ.erase c) (p := fun j => j ≠ c)
              (fun j => by simp) (fun j => (α j : ℕ))
          have hsum_e : ∑ j : {j : Fin k // j ≠ c}, (α j.1 : ℕ) = ∑ i : Fin (k - 1), (β i : ℕ) := by
            refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
            simp [α, (e i).2]
          rw [hsum_split, hsum_e, hβ']
          simp [α]; omega
        · funext i; simp [α, (e i).2]
      · intro α hα
        have hα' := (Finset.mem_filter.mp hα).2
        have hprod_split :
            ∏ j : Fin k, tiltedPMF M ν q (α j : ℕ)
              = tiltedPMF M ν q (α c : ℕ) * ∏ j : {j : Fin k // j ≠ c}, tiltedPMF M ν q (α j.1 : ℕ) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
          congr 1
          exact Finset.prod_subtype (Finset.univ.erase c) (p := fun j => j ≠ c)
            (fun j => by simp) (fun j => tiltedPMF M ν q (α j : ℕ))
        have hprod_e :
            ∏ i : Fin (k - 1), tiltedPMF M ν q (α (e i).1 : ℕ)
              = ∏ j : {j : Fin k // j ≠ c}, tiltedPMF M ν q (α j.1 : ℕ) :=
          Fintype.prod_equiv e _ _ (fun _ => rfl)
        rw [hprod_split, hα'.2, ← hprod_e]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hinner]
  ring

/-- **Exact Tilted-Law Formula for Zero-Multiplicity Colorings (`m_{aStar}(σ) = 0`, Theorem 1.3(2)):**
For `aStar ≤ M`, `p < 1`, `ν > 0`, `q = -log (1 - p)`, and `tiltedPMF M ν q aStar < 1`:
`E[Z_{m_{aStar}=0, ≤ M}] = (n! / ν^n) * Z_{ν, ≤ M}^k * (1 - p(aStar))^k * sumProb M k (deleteAtomPMF (tiltedPMF M ν q) aStar) n`. -/
theorem gnpExp_zeroClassCount_eq_tilted {n k M aStar : ℕ} {p ν : ℝ}
    (hp1 : p < 1) (hν : 0 < ν) (hplt1 : tiltedPMF M ν (-Real.log (1 - p)) aStar < 1) :
    let q := -Real.log (1 - p)
    gnpExp n p (fun G =>
        (coloringSubsetCount ((boundedColorings n k M).filter (fun σ => classCountOfSize σ aStar = 0)) G : ℝ))
      = (n.factorial : ℝ) / ν ^ n * (tiltedZ M ν q) ^ k
          * (1 - tiltedPMF M ν q aStar) ^ k
          * sumProb M k (deleteAtomPMF (tiltedPMF M ν q) aStar) n := by
  intro q
  rw [gnpExp_coloringSubsetCount, Finset.sum_filter]
  have hrew :
      ∑ σ ∈ boundedColorings n k M,
          (if classCountOfSize σ aStar = 0 then (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) else 0)
        = ∑ σ ∈ boundedColorings n k M,
            (if ∀ c : Fin k, (colorClassFinset σ c).card ≠ aStar then (1 : ℝ) else 0)
              * (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : classCountOfSize σ aStar = 0 ↔ ∀ c : Fin k, (colorClassFinset σ c).card ≠ aStar := by
      unfold classCountOfSize
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      simp
    by_cases h : classCountOfSize σ aStar = 0
    · have h2 := hiff.mp h
      simp [h, h2]
    · have h2 : ¬ ∀ c : Fin k, (colorClassFinset σ c).card ≠ aStar := mt hiff.mpr h
      simp [h, h2]
  rw [hrew, sum_boundedColorings_profile_eq_tilted hp1 hν
    (fun prof => if ∀ c : Fin k, prof c ≠ aStar then (1 : ℝ) else 0)]
  unfold sumProb
  have h1m_pos : 0 < 1 - tiltedPMF M ν q aStar := by linarith
  have hinner :
      ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (M + 1))).filter (fun α => ∑ c : Fin k, (α c : ℕ) = n),
          (if ∀ c : Fin k, (α c : ℕ) ≠ aStar then (1 : ℝ) else 0) * ∏ c : Fin k, tiltedPMF M ν q (α c : ℕ)
        = (1 - tiltedPMF M ν q aStar) ^ k
            * ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (M + 1))).filter (fun α => ∑ c : Fin k, (α c : ℕ) = n),
                ∏ c : Fin k, deleteAtomPMF (tiltedPMF M ν q) aStar (α c : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hall : ∀ c : Fin k, (α c : ℕ) ≠ aStar
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h), one_mul]
      have hprod : ∏ c : Fin k, deleteAtomPMF (tiltedPMF M ν q) aStar (α c : ℕ)
          = (∏ c : Fin k, tiltedPMF M ν q (α c : ℕ)) / (1 - tiltedPMF M ν q aStar) ^ k := by
        have hc : ∏ c : Fin k, deleteAtomPMF (tiltedPMF M ν q) aStar (α c : ℕ)
            = ∏ c : Fin k, (tiltedPMF M ν q (α c : ℕ) / (1 - tiltedPMF M ν q aStar)) :=
          Finset.prod_congr rfl fun c _ => by simp [deleteAtomPMF, hall c]
        rw [hc, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod]
      field_simp [ne_of_gt (pow_pos h1m_pos k)]
    · simp only [hall, ↓reduceIte, zero_mul]
      push Not at hall
      rcases hall with ⟨c₀, hc₀⟩
      have hzero : ∏ c : Fin k, deleteAtomPMF (tiltedPMF M ν q) aStar (α c : ℕ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c₀) (by simp [deleteAtomPMF, hc₀])
      rw [hzero, mul_zero]
  rw [hinner]
  ring

/-! ### Part 5: Tilt Existence, Log-Concavity, Mode Bounds, & Moment/Fourier Estimates -/

/-- **Existence of Mean-Matched Tilt `ν > 0`:**
For every `M ≥ 1`, `q : ℝ`, and `0 < s < M`, there exists `ν > 0` with
`finMean M (tiltedPMF M ν q) = s`. -/
theorem exists_tiltedMean_eq {M : ℕ} (hM : 1 ≤ M) (q : ℝ) {s : ℝ}
    (hs0 : 0 < s) (hsM : s < (M : ℝ)) :
    ∃ ν : ℝ, 0 < ν ∧ finMean M (tiltedPMF M ν q) = s := by
  let f : ℝ → ℝ := fun ν => finMean M (tiltedPMF M ν q)
  have hf_eq : ∀ ν : ℝ, 0 < ν →
      f ν = (∑ a ∈ Finset.range (M + 1), (a : ℝ) * tiltedWeight ν q a) / tiltedZ M ν q := by
    intro ν _
    dsimp only [f]
    unfold finMean
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hle : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp [tiltedPMF, hle, mul_div_assoc]
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    have hnum : Continuous (fun ν : ℝ => ∑ a ∈ Finset.range (M + 1), (a : ℝ) * tiltedWeight ν q a) := by
      unfold tiltedWeight; fun_prop
    have hden : Continuous (fun ν : ℝ => tiltedZ M ν q) := by
      unfold tiltedZ tiltedWeight; fun_prop
    have hq : ContinuousOn (fun ν : ℝ =>
        (∑ a ∈ Finset.range (M + 1), (a : ℝ) * tiltedWeight ν q a) / tiltedZ M ν q) (Set.Ioi 0) :=
      hnum.continuousOn.div hden.continuousOn fun ν hν => ne_of_gt (tiltedZ_pos M hν q)
    exact hq.congr fun ν hν => hf_eq ν hν
  have hsmall : ∃ ν₁ : ℝ, 0 < ν₁ ∧ f ν₁ ≤ s := by
    let C := ∑ a ∈ Finset.Icc 1 M, (a : ℝ) * ((1 : ℝ) / (a.factorial : ℝ) * Real.exp (-q * ((a.choose 2 : ℕ) : ℝ)))
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun a _ => by positivity
    let ν₁ := min (1 : ℝ) (s / (C + 1))
    have hν₁_pos : 0 < ν₁ := lt_min zero_lt_one (div_pos hs0 (by linarith))
    have hν₁_le1 : ν₁ ≤ 1 := min_le_left _ _
    have hν₁_le : ν₁ ≤ s / (C + 1) := min_le_right _ _
    refine ⟨ν₁, hν₁_pos, ?_⟩
    rw [hf_eq ν₁ hν₁_pos]
    have hZ_ge1 : 1 ≤ tiltedZ M ν₁ q := by
      unfold tiltedZ
      have h0 : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ M)
      have hterm0 : tiltedWeight ν₁ q 0 = 1 := by simp [tiltedWeight]
      rw [← hterm0]
      exact Finset.single_le_sum (fun a _ => (tiltedWeight_pos hν₁_pos q a).le) h0
    have hnum_le : ∑ a ∈ Finset.range (M + 1), (a : ℝ) * tiltedWeight ν₁ q a ≤ ν₁ * C := by
      have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_add]
      dsimp only [C]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hpow_le : ν₁ ^ a ≤ ν₁ := by
        simpa using pow_le_pow_of_le_one hν₁_pos.le hν₁_le1 ha1
      unfold tiltedWeight
      have hrest_nn : 0 ≤ (a : ℝ) * ((1 : ℝ) / (a.factorial : ℝ) * Real.exp (-q * ((a.choose 2 : ℕ) : ℝ))) := by
        positivity
      have hrew1 : (a : ℝ) * (ν₁ ^ a / (a.factorial : ℝ) * Real.exp (-q * ((a.choose 2 : ℕ) : ℝ)))
          = ν₁ ^ a * ((a : ℝ) * ((1 : ℝ) / (a.factorial : ℝ) * Real.exp (-q * ((a.choose 2 : ℕ) : ℝ)))) := by ring
      rw [hrew1]
      exact mul_le_mul_of_nonneg_right hpow_le hrest_nn
    have hprod_le : ν₁ * C ≤ s := by
      calc
        ν₁ * C ≤ (s / (C + 1)) * C := mul_le_mul_of_nonneg_right hν₁_le hC_nn
        _ ≤ (s / (C + 1)) * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = s := div_mul_cancel₀ s (by linarith)
    exact le_trans (div_le_self (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Nat.cast_nonneg a) (tiltedWeight_pos hν₁_pos q a).le) hZ_ge1) (le_trans hnum_le hprod_le)
  have hlarge : ∃ ν₂ : ℝ, 0 < ν₂ ∧ s ≤ f ν₂ := by
    let cM := (1 : ℝ) / (M.factorial : ℝ) * Real.exp (-q * ((M.choose 2 : ℕ) : ℝ))
    have hcM_pos : 0 < cM := by
      dsimp only [cM]
      have hfac : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
      positivity
    let D := ∑ a ∈ Finset.range M, ((M : ℝ) - (a : ℝ))
      * ((1 : ℝ) / (a.factorial : ℝ) * Real.exp (-q * ((a.choose 2 : ℕ) : ℝ)))
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun a ha => by
      have haM : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_of_lt (Finset.mem_range.mp ha))
      have : 0 ≤ (M : ℝ) - (a : ℝ) := by linarith
      positivity
    let ν₂ := max (1 : ℝ) ((D + 1) / (cM * ((M : ℝ) - s)))
    have hMs_pos : 0 < (M : ℝ) - s := by linarith
    have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hν₂_ge1 : 1 ≤ ν₂ := le_max_left _ _
    have hν₂_ge : (D + 1) / (cM * ((M : ℝ) - s)) ≤ ν₂ := le_max_right _ _
    refine ⟨ν₂, hν₂_pos, ?_⟩
    rw [hf_eq ν₂ hν₂_pos]
    have hdiff : (M : ℝ) - (∑ a ∈ Finset.range (M + 1), (a : ℝ) * tiltedWeight ν₂ q a) / tiltedZ M ν₂ q
        = (∑ a ∈ Finset.range M, ((M : ℝ) - (a : ℝ)) * tiltedWeight ν₂ q a) / tiltedZ M ν₂ q := by
      have hZ_ne : tiltedZ M ν₂ q ≠ 0 := ne_of_gt (tiltedZ_pos M hν₂_pos q)
      rw [eq_div_iff hZ_ne, sub_mul, div_mul_cancel₀ _ hZ_ne]
      unfold tiltedZ
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
      simp only [sub_self, add_zero]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hnum_le : ∑ a ∈ Finset.range M, ((M : ℝ) - (a : ℝ)) * tiltedWeight ν₂ q a ≤ ν₂ ^ (M - 1) * D := by
      dsimp only [D]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha_le : a ≤ M - 1 := by have := Finset.mem_range.mp ha; omega
      have hpow_le : ν₂ ^ a ≤ ν₂ ^ (M - 1) := pow_le_pow_right₀ hν₂_ge1 ha_le
      have haMr : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_of_lt (Finset.mem_range.mp ha))
      have hcoeff_nn : 0 ≤ ((M : ℝ) - (a : ℝ)) * ((1 : ℝ) / (a.factorial : ℝ) * Real.exp (-q * ((a.choose 2 : ℕ) : ℝ))) := by
        have : 0 ≤ (M : ℝ) - (a : ℝ) := by linarith
        positivity
      unfold tiltedWeight
      have hrew : ((M : ℝ) - (a : ℝ)) * (ν₂ ^ a / (a.factorial : ℝ) * Real.exp (-q * ((a.choose 2 : ℕ) : ℝ)))
          = ν₂ ^ a * (((M : ℝ) - (a : ℝ)) * ((1 : ℝ) / (a.factorial : ℝ) * Real.exp (-q * ((a.choose 2 : ℕ) : ℝ)))) := by
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hpow_le hcoeff_nn
    have hZ_ge : ν₂ ^ M * cM ≤ tiltedZ M ν₂ q := by
      unfold tiltedZ
      have hM_mem : M ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_self M)
      have htermM : tiltedWeight ν₂ q M = ν₂ ^ M * cM := by unfold tiltedWeight; dsimp only [cM]; ring
      rw [← htermM]
      exact Finset.single_le_sum (fun a _ => (tiltedWeight_pos hν₂_pos q a).le) hM_mem
    have hdiv_le : (∑ a ∈ Finset.range M, ((M : ℝ) - (a : ℝ)) * tiltedWeight ν₂ q a) / tiltedZ M ν₂ q
        ≤ (M : ℝ) - s := by
      have h1 : (∑ a ∈ Finset.range M, ((M : ℝ) - (a : ℝ)) * tiltedWeight ν₂ q a) / tiltedZ M ν₂ q
          ≤ (ν₂ ^ (M - 1) * D) / (ν₂ ^ M * cM) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hZ_ge
      have hpow_split : ν₂ ^ M = ν₂ ^ (M - 1) * ν₂ := by
        rw [← pow_succ, Nat.sub_add_cancel hM]
      have h2 : (ν₂ ^ (M - 1) * D) / (ν₂ ^ M * cM) = D / (ν₂ * cM) := by
        rw [hpow_split]; field_simp [ne_of_gt (pow_pos hν₂_pos (M - 1)), ne_of_gt hν₂_pos, ne_of_gt hcM_pos]
      have h3 : D / (ν₂ * cM) ≤ (M : ℝ) - s := by
        rw [div_le_iff₀ (mul_pos hν₂_pos hcM_pos)]
        have hmul := (div_le_iff₀ (mul_pos hcM_pos hMs_pos)).mp hν₂_ge
        nlinarith
      linarith
    linarith
  rcases hsmall with ⟨ν₁, hν₁_pos, hν₁_le⟩
  rcases hlarge with ⟨ν₂, hν₂_pos, hν₂_ge⟩
  by_cases hord : ν₁ ≤ ν₂
  · have hsub : Set.Icc ν₁ ν₂ ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hν₁_pos hx.1
    have himg := intermediate_value_Icc hord (hf_cont.mono hsub)
    rcases himg ⟨hν₁_le, hν₂_ge⟩ with ⟨ν, hν_mem, hν_eq⟩
    exact ⟨ν, lt_of_lt_of_le hν₁_pos hν_mem.1, hν_eq⟩
  · push Not at hord
    have hsub : Set.Icc ν₂ ν₁ ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hν₂_pos hx.1
    have himg := intermediate_value_Icc' hord.le (hf_cont.mono hsub)
    rcases himg ⟨hν₁_le, hν₂_ge⟩ with ⟨ν, hν_mem, hν_eq⟩
    exact ⟨ν, lt_of_lt_of_le hν₂_pos hν_mem.1, hν_eq⟩

/-- Exact log of `tiltedWeight ν q a`. -/
theorem log_tiltedWeight {ν : ℝ} (hν : 0 < ν) (q : ℝ) (a : ℕ) :
    Real.log (tiltedWeight ν q a)
      = (a : ℝ) * Real.log ν - Real.log (a.factorial : ℝ) - q * ((a.choose 2 : ℕ) : ℝ) := by
  unfold tiltedWeight
  have hfac : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (ne_of_gt hfac),
    Real.log_pow, Real.log_exp]
  ring

/-- Exact stepwise log-ratio of `tiltedWeight`:
`log q(a + 1) - log q(a) = log ν - log (a + 1) - q * a`. -/
theorem log_tiltedWeight_step {ν : ℝ} (hν : 0 < ν) (q : ℝ) (a : ℕ) :
    Real.log (tiltedWeight ν q (a + 1)) - Real.log (tiltedWeight ν q a)
      = Real.log ν - Real.log ((a + 1 : ℕ) : ℝ) - q * (a : ℝ) := by
  rw [log_tiltedWeight hν q (a + 1), log_tiltedWeight hν q a]
  have hfac_succ : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ a
  have hlog_fac : Real.log ((a + 1).factorial : ℝ)
      = Real.log ((a + 1 : ℕ) : ℝ) + Real.log (a.factorial : ℝ) := by
    rw [hfac_succ, Real.log_mul (by positivity) (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos a)))]
  have hch_succ : (((a + 1).choose 2 : ℕ) : ℝ) = ((a.choose 2 : ℕ) : ℝ) + (a : ℝ) := by
    rw [choose_two_cast, choose_two_cast]; push_cast; ring
  rw [hlog_fac, hch_succ]; push_cast; ring

/-- **Exact Discrete Log-Concavity of `tiltedWeight`:**
For `ν > 0`, `q ≥ 0`, and `a ≥ 1`,
`log q(a + 1) - 2 log q(a) + log q(a - 1) = -(q + log (1 + 1 / a))`. -/
theorem tiltedWeight_discrete_log_concave {ν : ℝ} (hν : 0 < ν) (q : ℝ) {a : ℕ} (ha : 1 ≤ a) :
    Real.log (tiltedWeight ν q (a + 1)) - 2 * Real.log (tiltedWeight ν q a)
        + Real.log (tiltedWeight ν q (a - 1))
      = -(q + Real.log (1 + 1 / (a : ℝ))) := by
  have h1 := log_tiltedWeight_step hν q a
  have h2 := log_tiltedWeight_step hν q (a - 1)
  have hsub : a - 1 + 1 = a := Nat.sub_add_cancel ha
  rw [hsub] at h2
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  have hlog_rat : Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ) = Real.log (1 + 1 / (a : ℝ)) := by
    rw [← Real.log_div (by positivity) (ne_of_gt ha_pos)]
    congr 1; push_cast; field_simp [ne_of_gt ha_pos]
  rw [hcast] at h2
  linarith

/-- **Existence of a Unimodal Mode `a₀ ≤ M` for `tiltedWeight ν q` on `{0, ..., M}`.** -/
theorem exists_tiltedMode (M : ℕ) {ν q : ℝ} (hν : 0 < ν) (hq : 0 ≤ q) :
    ∃ a₀ ≤ M,
      (∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
      ∧ (∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a) := by
  let d : ℕ → ℝ := fun a => Real.log (tiltedWeight ν q (a + 1)) - Real.log (tiltedWeight ν q a)
  have hd_anti : Antitone d := by
    refine antitone_nat_of_succ_le fun a => ?_
    dsimp only [d]
    have hlc := tiltedWeight_discrete_log_concave hν q (a := a + 1) (by omega)
    rw [Nat.add_sub_cancel] at hlc
    have hlog_pos : 0 < Real.log (1 + 1 / ((a + 1 : ℕ) : ℝ)) := by
      have hpos : (0 : ℝ) < 1 / ((a + 1 : ℕ) : ℝ) := by positivity
      exact Real.log_pos (by linarith)
    linarith
  have hdec_iff : ∀ a : ℕ, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1) ↔ 0 ≤ d a := fun a => by
    dsimp only [d]
    rw [sub_nonneg, Real.log_le_log_iff (tiltedWeight_pos hν q a) (tiltedWeight_pos hν q (a + 1))]
  have hinc_iff : ∀ a : ℕ, tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a ↔ d a ≤ 0 := fun a => by
    dsimp only [d]
    rw [sub_nonpos, Real.log_le_log_iff (tiltedWeight_pos hν q (a + 1)) (tiltedWeight_pos hν q a)]
  by_cases hneg : ∃ a < M, d a < 0
  · let a₀ := Nat.find hneg
    have ha₀_spec : a₀ < M ∧ d a₀ < 0 := Nat.find_spec hneg
    refine ⟨a₀, le_of_lt ha₀_spec.1, fun a ha => ?_, fun a hge _ => ?_⟩
    · have hnot : ¬ (a < M ∧ d a < 0) := Nat.find_min hneg ha
      have hge0 : 0 ≤ d a := by
        by_contra hlt; push Not at hlt
        exact hnot ⟨lt_trans ha ha₀_spec.1, hlt⟩
      exact (hdec_iff a).mpr hge0
    · exact (hinc_iff a).mpr (le_trans (hd_anti hge) ha₀_spec.2.le)
  · push Not at hneg
    refine ⟨M, le_rfl, fun a ha => (hdec_iff a).mpr (hneg a ha), fun a hge hlt => (by omega)⟩

/-- **Two-Sided Telescoping Upper Tail Bound (`a₀ + u`):**
If `q(a₀ + 1) ≤ q(a₀)`, then `q(a₀ + u) ≤ q(a₀) * exp (-q / 2 * u * (u - 1))`. -/
theorem tiltedWeight_add_le {ν q : ℝ} (hν : 0 < ν) (_hq : 0 ≤ q) (a₀ : ℕ)
    (hmode : tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀) (u : ℕ) :
    tiltedWeight ν q (a₀ + u)
      ≤ tiltedWeight ν q a₀ * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
  have hstep : ∀ j : ℕ,
      Real.log (tiltedWeight ν q (a₀ + j + 1)) - Real.log (tiltedWeight ν q (a₀ + j))
        ≤ -(j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.add_zero, Nat.cast_zero, neg_zero, zero_mul]
      linarith [Real.log_le_log (tiltedWeight_pos hν q (a₀ + 1)) hmode]
    | succ j ih =>
      have hlc := tiltedWeight_discrete_log_concave hν q (a := a₀ + j + 1) (by omega)
      have hsub : a₀ + j + 1 - 1 = a₀ + j := by omega
      rw [hsub] at hlc
      have hlog_nn : 0 ≤ Real.log (1 + 1 / ((a₀ + j + 1 : ℕ) : ℝ)) := by
        have hpos : (0 : ℝ) < 1 / ((a₀ + j + 1 : ℕ) : ℝ) := by positivity
        exact Real.log_nonneg (by linarith)
      have h1 : a₀ + (j + 1) + 1 = a₀ + j + 1 + 1 := by omega
      have h2 : a₀ + (j + 1) = a₀ + j + 1 := by omega
      rw [h1, h2]; push_cast; linarith
  have hlog : Real.log (tiltedWeight ν q (a₀ + u))
      ≤ Real.log (tiltedWeight ν q a₀) + (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
    induction u with
    | zero => simp
    | succ u ih =>
      have hs := hstep u
      have hadd : a₀ + (u + 1) = a₀ + u + 1 := by omega
      rw [hadd]; push_cast; linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (tiltedWeight_pos hν q (a₀ + u)), Real.exp_add,
    Real.exp_log (tiltedWeight_pos hν q a₀)] at hexp
  exact hexp

/-- **Two-Sided Telescoping Lower Tail Bound (`a₀ - u`):**
If `q(a₀ - 1) ≤ q(a₀)`, then for `u ≤ a₀`, `q(a₀ - u) ≤ q(a₀) * exp (-q / 2 * u * (u - 1))`. -/
theorem tiltedWeight_sub_le {ν q : ℝ} (hν : 0 < ν) (_hq : 0 ≤ q) (a₀ : ℕ)
    (hmode : 1 ≤ a₀ → tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀) (u : ℕ) (hu : u ≤ a₀) :
    tiltedWeight ν q (a₀ - u)
      ≤ tiltedWeight ν q a₀ * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
  have hstep : ∀ j : ℕ, j + 1 ≤ a₀ →
      Real.log (tiltedWeight ν q (a₀ - (j + 1))) - Real.log (tiltedWeight ν q (a₀ - j))
        ≤ -(j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      intro h1
      simp only [Nat.zero_add, Nat.sub_zero, Nat.cast_zero, neg_zero, zero_mul]
      linarith [Real.log_le_log (tiltedWeight_pos hν q (a₀ - 1)) (hmode h1)]
    | succ j ih =>
      intro hj
      have hlc := tiltedWeight_discrete_log_concave hν q (a := a₀ - (j + 1)) (by omega)
      have h1 : a₀ - (j + 1) + 1 = a₀ - j := by omega
      have h2 : a₀ - (j + 1) - 1 = a₀ - (j + 1 + 1) := by omega
      rw [h1, h2] at hlc
      have hlog_nn : 0 ≤ Real.log (1 + 1 / ((a₀ - (j + 1) : ℕ) : ℝ)) := by
        have hnn : (0 : ℝ) ≤ 1 / ((a₀ - (j + 1) : ℕ) : ℝ) := by positivity
        exact Real.log_nonneg (by linarith)
      have ih' := ih (by omega)
      push_cast; linarith
  have hlog : Real.log (tiltedWeight ν q (a₀ - u))
      ≤ Real.log (tiltedWeight ν q a₀) + (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
    induction u with
    | zero => simp
    | succ u ih =>
      have hs := hstep u hu
      have ih' := ih (by omega)
      push_cast; linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (tiltedWeight_pos hν q (a₀ - u)), Real.exp_add,
    Real.exp_log (tiltedWeight_pos hν q a₀)] at hexp
  exact hexp

/-- **Exact Elementary Right-Side Lower Bound (`a₀ + u`) from Mode Condition:**
If `1 ≤ a₀` and `q(a₀ - 1) ≤ q(a₀)`, then for EVERY `u : ℕ`:
`q(a₀) * exp (-(q + 1 / a₀) * u * (u + 1) / 2) ≤ q(a₀ + u)`. -/
theorem tiltedWeight_add_ge {ν q : ℝ} (hν : 0 < ν) {a₀ : ℕ} (ha₀ : 1 ≤ a₀)
    (hmode : tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀) (u : ℕ) :
    tiltedWeight ν q a₀ * Real.exp (-(q + 1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2)
      ≤ tiltedWeight ν q (a₀ + u) := by
  have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by positivity
  have hbase : 0 ≤ Real.log ν - Real.log (a₀ : ℝ) - q * ((a₀ : ℝ) - 1) := by
    have h1 := log_tiltedWeight_step hν q (a₀ - 1)
    rw [Nat.sub_add_cancel ha₀, Nat.cast_sub ha₀, Nat.cast_one] at h1
    have hle := Real.log_le_log (tiltedWeight_pos hν q (a₀ - 1)) hmode
    linarith
  have hstep : ∀ j : ℕ,
      -(q + 1 / (a₀ : ℝ)) * ((j : ℝ) + 1)
        ≤ Real.log (tiltedWeight ν q (a₀ + j + 1)) - Real.log (tiltedWeight ν q (a₀ + j)) := by
    intro j
    rw [log_tiltedWeight_step hν q (a₀ + j)]
    have hlog_ratio : Real.log ((a₀ + j + 1 : ℕ) : ℝ) - Real.log (a₀ : ℝ) ≤ ((j : ℝ) + 1) / (a₀ : ℝ) := by
      rw [← Real.log_div (by positivity) (ne_of_gt ha₀_pos)]
      have hrew : ((a₀ + j + 1 : ℕ) : ℝ) / (a₀ : ℝ) = 1 + ((j : ℝ) + 1) / (a₀ : ℝ) := by
        push_cast; field_simp [ne_of_gt ha₀_pos]; ring
      rw [hrew]
      have hpos : (0 : ℝ) < ((j : ℝ) + 1) / (a₀ : ℝ) := by positivity
      exact log_one_add_le (by linarith)
    push_cast at hlog_ratio ⊢
    have hmul : (q + 1 / (a₀ : ℝ)) * ((j : ℝ) + 1) = q * ((j : ℝ) + 1) + ((j : ℝ) + 1) / (a₀ : ℝ) := by
      ring
    linarith
  have hlog :
      Real.log (tiltedWeight ν q a₀) + (-(q + 1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2)
        ≤ Real.log (tiltedWeight ν q (a₀ + u)) := by
    induction u with
    | zero => simp
    | succ u ih =>
      have hs := hstep u
      have hadd : a₀ + (u + 1) = a₀ + u + 1 := by omega
      rw [hadd]; push_cast; linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (tiltedWeight_pos hν q (a₀ + u)), Real.exp_add,
    Real.exp_log (tiltedWeight_pos hν q a₀)] at hexp
  exact hexp

/-- **Gaussian Series Bounds (0th, 1st, 2nd, 3rd Moments of `exp (-q / 2 * u * (u - 1))`):**
For `0 < q ≤ 1 / 100` and `σ₀ = 1 / √q`:
`∑ u^k * exp (-q/2 * u*(u-1)) ≤ C_k * σ₀^{k+1}` for `k = 0, 1, 2, 3`. -/
theorem gaussian_tail_moment_sums_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 100) (N : ℕ) :
    let σ₀ := 1 / Real.sqrt q
    (∑ u ∈ Finset.range N, Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) ≤ 6 * σ₀
    ∧ (∑ u ∈ Finset.range N, (u : ℝ) * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) ≤ 20 * σ₀ ^ 2
    ∧ (∑ u ∈ Finset.range N, (u : ℝ) ^ 2 * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) ≤ 80 * σ₀ ^ 3
    ∧ (∑ u ∈ Finset.range N, (u : ℝ) ^ 3 * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) ≤ 400 * σ₀ ^ 4 := by
  intro σ₀
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge10 : 10 ≤ σ₀ := by
    dsimp only [σ₀]
    rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 10 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hbase : ∀ u : ℕ, Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))
      ≤ Real.exp 1 * Real.exp (-(u : ℝ) / σ₀) := by
    intro u
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    set x := (u : ℝ) / σ₀
    have hq_eq : q = 1 / σ₀ ^ 2 := by
      dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq0.le, one_div_one_div]
    have hrew : -q / 2 * (u : ℝ) * ((u : ℝ) - 1) = -x ^ 2 / 2 + x / (2 * σ₀) := by
      dsimp only [x]; rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]; ring
    rw [hrew]
    have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have h1 : x / (2 * σ₀) ≤ x / 20 := div_le_div_of_nonneg_left hx_nn (by norm_num) (by linarith)
    have hux : -(u : ℝ) / σ₀ = -x := by dsimp only [x]; ring
    rw [hux]
    nlinarith [sq_nonneg (x - 1.05)]
  have hgeom : ∀ t : ℝ, 0 < t →
      ∑ u ∈ Finset.range N, Real.exp (-t * (u : ℝ)) ≤ 1 / t + 1 := by
    intro t ht
    set r := Real.exp (-t)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsum_eq : ∑ u ∈ Finset.range N, Real.exp (-t * (u : ℝ)) = ∑ u ∈ Finset.range N, r ^ u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hsum_eq, geom_sum_eq (ne_of_lt hr_lt1)]
    have h1mr : 0 < 1 - r := by linarith
    have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr_lt1)
    have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
      field_simp [hr1, ne_of_gt h1mr]; ring
    rw [hrew]
    have hle1 : (1 - r ^ N) / (1 - r) ≤ 1 / (1 - r) :=
      div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) h1mr.le
    have hden : t / (1 + t) ≤ 1 - r := by
      have hexp := Real.add_one_le_exp t
      have h1t_pos : 0 < 1 + t := by linarith
      have hinv : r ≤ 1 / (1 + t) := by
        dsimp only [r]; rw [Real.exp_neg, one_div]; exact inv_anti₀ h1t_pos (by linarith)
      have h1 : 1 - 1 / (1 + t) = t / (1 + t) := by field_simp [ne_of_gt h1t_pos]; ring
      linarith
    have hinv_le : 1 / (1 - r) ≤ 1 / (t / (1 + t)) :=
      div_le_div_of_nonneg_left zero_le_one (div_pos ht (by linarith)) hden
    have hsimp : 1 / (t / (1 + t)) = 1 / t + 1 := by field_simp [ne_of_gt ht]
    linarith
  have he3 : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hgeom1 : ∑ u ∈ Finset.range N, Real.exp (-(1 / σ₀) * (u : ℝ)) ≤ 1.1 * σ₀ := by
    have h := hgeom (1 / σ₀) (by positivity)
    have h1 : 1 / (1 / σ₀) = σ₀ := one_div_one_div σ₀
    linarith
  have hgeom2 : ∑ u ∈ Finset.range N, Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) ≤ 2.1 * σ₀ := by
    have h := hgeom (1 / (2 * σ₀)) (by positivity)
    have h1 : 1 / (1 / (2 * σ₀)) = 2 * σ₀ := one_div_one_div (2 * σ₀)
    linarith
  have hy1 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp y := fun y _ => by linarith [Real.add_one_le_exp y]
  have hy2 : ∀ y : ℝ, 0 ≤ y → y ^ 2 ≤ 2 * Real.exp y := fun y hy => by
    have h := Real.sum_le_exp_of_nonneg hy 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hy3 : ∀ y : ℝ, 0 ≤ y → y ^ 3 ≤ 6 * Real.exp y := fun y hy => by
    have h := Real.sum_le_exp_of_nonneg hy 4
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith [sq_nonneg y]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      ∑ u ∈ Finset.range N, Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))
          ≤ ∑ u ∈ Finset.range N, Real.exp 1 * Real.exp (-(1 / σ₀) * (u : ℝ)) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have h := hbase u
            have harg : -(u : ℝ) / σ₀ = -(1 / σ₀) * (u : ℝ) := by ring
            rwa [harg] at h
      _ = Real.exp 1 * ∑ u ∈ Finset.range N, Real.exp (-(1 / σ₀) * (u : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ 3 * (1.1 * σ₀) := mul_le_mul he3 hgeom1 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by norm_num)
      _ ≤ 6 * σ₀ := by linarith
  · calc
      ∑ u ∈ Finset.range N, (u : ℝ) * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))
          ≤ ∑ u ∈ Finset.range N, (2 * Real.exp 1 * σ₀) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hb := hbase u
            have h1 := hy1 ((u : ℝ) / (2 * σ₀)) (by positivity)
            have hexp_split : Real.exp (-(u : ℝ) / σ₀)
                = Real.exp (-((u : ℝ) / (2 * σ₀))) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hu_exp : (u : ℝ) * Real.exp (-((u : ℝ) / (2 * σ₀))) ≤ 2 * σ₀ := by
              have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-((u : ℝ) / (2 * σ₀)))).le
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
              have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 2 * σ₀)
              have hcan : 2 * σ₀ * ((u : ℝ) / (2 * σ₀) * Real.exp (-((u : ℝ) / (2 * σ₀))))
                  = (u : ℝ) * Real.exp (-((u : ℝ) / (2 * σ₀))) := by field_simp [ne_of_gt hσ₀_pos]
              linarith
            calc
              (u : ℝ) * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))
                  ≤ (u : ℝ) * (Real.exp 1 * Real.exp (-(u : ℝ) / σ₀)) :=
                    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg u)
              _ = Real.exp 1 * ((u : ℝ) * Real.exp (-((u : ℝ) / (2 * σ₀)))) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by
                    rw [hexp_split]; ring
              _ ≤ Real.exp 1 * (2 * σ₀) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_exp (Real.exp_pos 1).le) (Real.exp_pos _).le
              _ = (2 * Real.exp 1 * σ₀) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by ring
      _ = (2 * Real.exp 1 * σ₀) * ∑ u ∈ Finset.range N, Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by
            rw [← Finset.mul_sum]
      _ ≤ (6 * σ₀) * (2.1 * σ₀) :=
            mul_le_mul (by nlinarith) hgeom2 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
      _ ≤ 20 * σ₀ ^ 2 := by nlinarith
  · calc
      ∑ u ∈ Finset.range N, (u : ℝ) ^ 2 * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))
          ≤ ∑ u ∈ Finset.range N, (8 * Real.exp 1 * σ₀ ^ 2) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hb := hbase u
            have h2 := hy2 ((u : ℝ) / (2 * σ₀)) (by positivity)
            have hexp_split : Real.exp (-(u : ℝ) / σ₀)
                = Real.exp (-((u : ℝ) / (2 * σ₀))) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hu_exp : (u : ℝ) ^ 2 * Real.exp (-((u : ℝ) / (2 * σ₀))) ≤ 8 * σ₀ ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-((u : ℝ) / (2 * σ₀)))).le
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
              have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 4 * σ₀ ^ 2)
              have hcan : 4 * σ₀ ^ 2 * (((u : ℝ) / (2 * σ₀)) ^ 2 * Real.exp (-((u : ℝ) / (2 * σ₀))))
                  = (u : ℝ) ^ 2 * Real.exp (-((u : ℝ) / (2 * σ₀))) := by
                field_simp [ne_of_gt hσ₀_pos]; ring
              linarith
            calc
              (u : ℝ) ^ 2 * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))
                  ≤ (u : ℝ) ^ 2 * (Real.exp 1 * Real.exp (-(u : ℝ) / σ₀)) :=
                    mul_le_mul_of_nonneg_left hb (sq_nonneg _)
              _ = Real.exp 1 * ((u : ℝ) ^ 2 * Real.exp (-((u : ℝ) / (2 * σ₀)))) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by
                    rw [hexp_split]; ring
              _ ≤ Real.exp 1 * (8 * σ₀ ^ 2) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_exp (Real.exp_pos 1).le) (Real.exp_pos _).le
              _ = (8 * Real.exp 1 * σ₀ ^ 2) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by ring
      _ = (8 * Real.exp 1 * σ₀ ^ 2) * ∑ u ∈ Finset.range N, Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by
            rw [← Finset.mul_sum]
      _ ≤ (24 * σ₀ ^ 2) * (2.1 * σ₀) :=
            mul_le_mul (by nlinarith [sq_nonneg σ₀]) hgeom2
              (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
      _ ≤ 80 * σ₀ ^ 3 := by nlinarith [sq_nonneg σ₀]
  · calc
      ∑ u ∈ Finset.range N, (u : ℝ) ^ 3 * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))
          ≤ ∑ u ∈ Finset.range N, (48 * Real.exp 1 * σ₀ ^ 3) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hb := hbase u
            have h3 := hy3 ((u : ℝ) / (2 * σ₀)) (by positivity)
            have hexp_split : Real.exp (-(u : ℝ) / σ₀)
                = Real.exp (-((u : ℝ) / (2 * σ₀))) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hu_exp : (u : ℝ) ^ 3 * Real.exp (-((u : ℝ) / (2 * σ₀))) ≤ 48 * σ₀ ^ 3 := by
              have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-((u : ℝ) / (2 * σ₀)))).le
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
              have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 8 * σ₀ ^ 3)
              have hcan : 8 * σ₀ ^ 3 * (((u : ℝ) / (2 * σ₀)) ^ 3 * Real.exp (-((u : ℝ) / (2 * σ₀))))
                  = (u : ℝ) ^ 3 * Real.exp (-((u : ℝ) / (2 * σ₀))) := by
                field_simp [ne_of_gt hσ₀_pos]; ring
              linarith
            calc
              (u : ℝ) ^ 3 * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))
                  ≤ (u : ℝ) ^ 3 * (Real.exp 1 * Real.exp (-(u : ℝ) / σ₀)) :=
                    mul_le_mul_of_nonneg_left hb (by positivity)
              _ = Real.exp 1 * ((u : ℝ) ^ 3 * Real.exp (-((u : ℝ) / (2 * σ₀)))) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by
                    rw [hexp_split]; ring
              _ ≤ Real.exp 1 * (48 * σ₀ ^ 3) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_exp (Real.exp_pos 1).le) (Real.exp_pos _).le
              _ = (48 * Real.exp 1 * σ₀ ^ 3) * Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by ring
      _ = (48 * Real.exp 1 * σ₀ ^ 3) * ∑ u ∈ Finset.range N, Real.exp (-(1 / (2 * σ₀)) * (u : ℝ)) := by
            rw [← Finset.mul_sum]
      _ ≤ (144 * σ₀ ^ 3) * (2.1 * σ₀) :=
            mul_le_mul (by nlinarith [pow_nonneg hσ₀_pos.le 3]) hgeom2
              (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
      _ ≤ 400 * σ₀ ^ 4 := by nlinarith [pow_nonneg hσ₀_pos.le 3]

/-- **Tilted-Law Partition Function, Peak PMF, and Moments Package:**
Explicit non-asymptotic bounds on `tiltedZ`, peak probability `w a₀`, mean–mode gap, variance,
and 3rd central moment for `tiltedPMF M ν q`. -/
theorem tiltedPMF_moments_and_peak {M a₀ : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt q⌋₊ + 1 ≤ M) :
    let σ₀ := 1 / Real.sqrt q
    let w := tiltedPMF M ν q
    (1 / 6) * σ₀ * tiltedWeight ν q a₀ ≤ tiltedZ M ν q
    ∧ tiltedZ M ν q ≤ 12 * σ₀ * tiltedWeight ν q a₀
    ∧ 1 / (12 * σ₀) ≤ w a₀ ∧ w a₀ ≤ 6 / σ₀
    ∧ |finMean M w - (a₀ : ℝ)| ≤ 240 * σ₀
    ∧ finVariance M w ≤ 960 * σ₀ ^ 2
    ∧ finThirdMoment M w ≤ (2 : ℝ) * 10 ^ 8 * σ₀ ^ 3 := by
  intro σ₀ w
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hq_le100 : q ≤ 1 / 100 := by linarith
  have hq_eq : q = 1 / σ₀ ^ 2 := by
    dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq0.le, one_div_one_div]
  have ha₀_pos : 1 ≤ a₀ := by
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by nlinarith
    exact_mod_cast this
  have hmode_left : tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀ := by
    have h := hinc (a₀ - 1) (by omega); rwa [Nat.sub_add_cancel ha₀_pos] at h
  have hmode_right : tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀ :=
    hdec a₀ le_rfl (by omega)
  have hqa₀_pos : 0 < tiltedWeight ν q a₀ := tiltedWeight_pos hν q a₀
  have hZ_pos : 0 < tiltedZ M ν q := tiltedZ_pos M hν q
  have hZ_lo : (1 / 6) * σ₀ * tiltedWeight ν q a₀ ≤ tiltedZ M ν q := by
    have ha₀_hi' : a₀ + ⌊σ₀⌋₊ + 1 ≤ M := ha₀_hi
    let U := Finset.range (⌊σ₀⌋₊ + 1)
    have hsub : U.image (fun u => a₀ + u) ⊆ Finset.range (M + 1) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rw [Finset.mem_range] at hu ⊢; omega
    have hterm : ∀ u ∈ U, (1 / 6 : ℝ) * tiltedWeight ν q a₀ ≤ tiltedWeight ν q (a₀ + u) := by
      intro u hu
      have hu_le : (u : ℝ) ≤ σ₀ := by
        have : u ≤ ⌊σ₀⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        exact le_trans (Nat.cast_le.mpr this) (Nat.floor_le hσ₀_pos.le)
      have hge := tiltedWeight_add_ge hν ha₀_pos hmode_left u
      have hexp_ge : (1 / 6 : ℝ) ≤ Real.exp (-(q + 1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2) := by
        have h1a : 1 / (a₀ : ℝ) ≤ q / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h100 : 100 / q ≤ (a₀ : ℝ) := by
            have : 100 / q = 100 * σ₀ ^ 2 := by rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]
            rw [this]; exact ha₀_lo
          have := mul_le_mul_of_nonneg_left h100 hq0.le
          rw [mul_div_cancel₀ _ (ne_of_gt hq0)] at this; linarith
        have harg : (q + 1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2 ≤ 1 := by
          have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
          have hu1 : (u : ℝ) * ((u : ℝ) + 1) ≤ σ₀ * (σ₀ + 1) := by nlinarith
          have h1 : q * (u : ℝ) * ((u : ℝ) + 1) ≤ q * σ₀ * (σ₀ + 1) := by
            have := mul_le_mul_of_nonneg_left hu1 hq0.le; linarith
          have h2 : (1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) ≤ (q / 100) * σ₀ * (σ₀ + 1) := by
            have hu0 : 0 ≤ (u : ℝ) * ((u : ℝ) + 1) := by positivity
            calc
              (1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1)
                  = (1 / (a₀ : ℝ)) * ((u : ℝ) * ((u : ℝ) + 1)) := by ring
              _ ≤ (q / 100) * (σ₀ * (σ₀ + 1)) := mul_le_mul h1a hu1 hu0 (by positivity)
              _ = (q / 100) * σ₀ * (σ₀ + 1) := by ring
          have hqσ1 : q * σ₀ * (σ₀ + 1) = 1 + 1 / σ₀ := by
            rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]
          have hinv100 : 1 / σ₀ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hσ₀_ge100
          nlinarith
        have h6 : (1 / 6 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        exact le_trans h6 (Real.exp_le_exp.mpr (by linarith))
      exact le_trans (by nlinarith) hge
    have hsum_ge : (U.card : ℝ) * ((1 / 6) * tiltedWeight ν q a₀) ≤ tiltedZ M ν q := by
      calc
        (U.card : ℝ) * ((1 / 6) * tiltedWeight ν q a₀)
            = ∑ _u ∈ U, ((1 / 6) * tiltedWeight ν q a₀) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ U, tiltedWeight ν q (a₀ + u) := Finset.sum_le_sum hterm
        _ = ∑ x ∈ U.image (fun u => a₀ + u), tiltedWeight ν q x := by
              rw [Finset.sum_image fun u₁ _ u₂ _ h => by omega]
        _ ≤ tiltedZ M ν q := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => (tiltedWeight_pos hν q x).le
    have hcard_ge : σ₀ ≤ (U.card : ℝ) := by
      dsimp only [U]; rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one σ₀).le
    nlinarith
  have hsplit_sum : ∀ k : ℕ,
      ∑ a ∈ Finset.range (M + 1), |(a : ℝ) - (a₀ : ℝ)| ^ k * tiltedWeight ν q a
        ≤ tiltedWeight ν q a₀ *
            ((∑ u ∈ Finset.range (M - a₀ + 1), (u : ℝ) ^ k * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)))
              + ∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) ^ k * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) := by
    intro k
    have hpart : Finset.range (M + 1) = Finset.range a₀ ∪ Finset.Icc a₀ M := by
      ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range a₀) (Finset.Icc a₀ M) := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [hpart, Finset.sum_union hdisj, mul_add]
    have hright :
        ∑ a ∈ Finset.Icc a₀ M, |(a : ℝ) - (a₀ : ℝ)| ^ k * tiltedWeight ν q a
          ≤ tiltedWeight ν q a₀ * ∑ u ∈ Finset.range (M - a₀ + 1),
              (u : ℝ) ^ k * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
      have hbij :
          ∑ a ∈ Finset.Icc a₀ M, |(a : ℝ) - (a₀ : ℝ)| ^ k * tiltedWeight ν q a
            = ∑ u ∈ Finset.range (M - a₀ + 1), (u : ℝ) ^ k * tiltedWeight ν q (a₀ + u) := by
        refine Finset.sum_nbij (fun a => a - a₀) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Icc] at ha; simp only [Finset.mem_range]; omega
        · intro a₁ h1 a₂ h2 heq
          dsimp only at heq
          have h1' := Finset.mem_Icc.mp (Finset.mem_coe.mp h1)
          have h2' := Finset.mem_Icc.mp (Finset.mem_coe.mp h2)
          omega
        · intro u hu
          have hu' := Finset.mem_range.mp (Finset.mem_coe.mp hu)
          exact ⟨a₀ + u, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.le_add_right a₀ u, by omega⟩),
            Nat.add_sub_cancel_left a₀ u⟩
        · intro a ha
          have ha' := Finset.mem_Icc.mp ha
          have hsub_add : a₀ + (a - a₀) = a := Nat.add_sub_of_le ha'.1
          have habs : |(a : ℝ) - (a₀ : ℝ)| = ((a - a₀ : ℕ) : ℝ) := by
            rw [Nat.cast_sub ha'.1, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ha'.1))]
          rw [hsub_add, habs]
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hle := tiltedWeight_add_le hν hq0.le a₀ hmode_right u
      have := mul_le_mul_of_nonneg_left hle (pow_nonneg (Nat.cast_nonneg u) k)
      linarith
    have hleft :
        ∑ a ∈ Finset.range a₀, |(a : ℝ) - (a₀ : ℝ)| ^ k * tiltedWeight ν q a
          ≤ tiltedWeight ν q a₀ * ∑ u ∈ Finset.range (a₀ + 1),
              (u : ℝ) ^ k * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
      have hbij :
          ∑ a ∈ Finset.range a₀, |(a : ℝ) - (a₀ : ℝ)| ^ k * tiltedWeight ν q a
            = ∑ u ∈ Finset.Icc 1 a₀, (u : ℝ) ^ k * tiltedWeight ν q (a₀ - u) := by
        refine Finset.sum_nbij (fun a => a₀ - a) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_range] at ha; simp only [Finset.mem_Icc]; omega
        · intro a₁ h1 a₂ h2 heq
          dsimp only at heq
          have h1' := Finset.mem_range.mp (Finset.mem_coe.mp h1)
          have h2' := Finset.mem_range.mp (Finset.mem_coe.mp h2)
          omega
        · intro u hu
          have hu' := Finset.mem_Icc.mp (Finset.mem_coe.mp hu)
          exact ⟨a₀ - u, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro a ha
          have ha' := Finset.mem_range.mp ha
          have hsub_sub : a₀ - (a₀ - a) = a := by omega
          have habs : |(a : ℝ) - (a₀ : ℝ)| = ((a₀ - a : ℕ) : ℝ) := by
            rw [Nat.cast_sub (le_of_lt ha'), abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt ha')))]
          rw [hsub_sub, habs]
      rw [hbij]
      have hsub_set : Finset.Icc 1 a₀ ⊆ Finset.range (a₀ + 1) := by
        intro u hu; simp only [Finset.mem_Icc] at hu; simp only [Finset.mem_range]; omega
      calc
        ∑ u ∈ Finset.Icc 1 a₀, (u : ℝ) ^ k * tiltedWeight ν q (a₀ - u)
            ≤ ∑ u ∈ Finset.Icc 1 a₀,
                tiltedWeight ν q a₀ * ((u : ℝ) ^ k * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hle := tiltedWeight_sub_le hν hq0.le a₀ (fun _ => hmode_left) u (Finset.mem_Icc.mp hu).2
              have := mul_le_mul_of_nonneg_left hle (pow_nonneg (Nat.cast_nonneg u) k)
              linarith
        _ ≤ ∑ u ∈ Finset.range (a₀ + 1),
              tiltedWeight ν q a₀ * ((u : ℝ) ^ k * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun u _ _ => by positivity
        _ = tiltedWeight ν q a₀ * ∑ u ∈ Finset.range (a₀ + 1),
              (u : ℝ) ^ k * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by rw [Finset.mul_sum]
    linarith
  have hmR := gaussian_tail_moment_sums_le hq0 hq_le100 (M - a₀ + 1)
  have hmL := gaussian_tail_moment_sums_le hq0 hq_le100 (a₀ + 1)
  have hZ_hi : tiltedZ M ν q ≤ 12 * σ₀ * tiltedWeight ν q a₀ := by
    have h0 := hsplit_sum 0
    simp only [pow_zero, one_mul] at h0
    have h1 := hmR.1; have h2 := hmL.1
    change tiltedZ M ν q ≤ _
    unfold tiltedZ; nlinarith
  have hwa₀_eq : w a₀ = tiltedWeight ν q a₀ / tiltedZ M ν q := by simp [w, tiltedPMF, ha₀_le]
  have hwa₀_lo : 1 / (12 * σ₀) ≤ w a₀ := by
    rw [hwa₀_eq, div_le_div_iff₀ (by positivity) hZ_pos]; linarith
  have hwa₀_hi : w a₀ ≤ 6 / σ₀ := by
    rw [hwa₀_eq, div_le_div_iff₀ hZ_pos hσ₀_pos]; linarith
  have hmean_gap : |finMean M w - (a₀ : ℝ)| ≤ 240 * σ₀ := by
    have hrew : finMean M w - (a₀ : ℝ) = ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - (a₀ : ℝ)) * w a := by
      unfold finMean; dsimp only [w]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, tiltedPMF_sum_eq_one M hν q, mul_one]
    rw [hrew]
    calc
      |∑ a ∈ Finset.range (M + 1), ((a : ℝ) - (a₀ : ℝ)) * w a|
          ≤ ∑ a ∈ Finset.range (M + 1), |((a : ℝ) - (a₀ : ℝ)) * w a| := Finset.abs_sum_le_sum_abs _ _
      _ = (∑ a ∈ Finset.range (M + 1), |(a : ℝ) - (a₀ : ℝ)| ^ 1 * tiltedWeight ν q a) / tiltedZ M ν q := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun a ha => ?_
            have hle : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [abs_mul, abs_of_nonneg (tiltedPMF_nonneg M hν q a), pow_one]
            rw [show tiltedPMF M ν q a = tiltedWeight ν q a / tiltedZ M ν q by simp [tiltedPMF, hle], mul_div_assoc]
      _ ≤ (tiltedWeight ν q a₀ * (40 * σ₀ ^ 2)) / ((1 / 6) * σ₀ * tiltedWeight ν q a₀) := by
            have h1 := hsplit_sum 1
            have hnum : ∑ a ∈ Finset.range (M + 1), |(a : ℝ) - (a₀ : ℝ)| ^ 1 * tiltedWeight ν q a
                ≤ tiltedWeight ν q a₀ * (40 * σ₀ ^ 2) := by
              have hr := hmR.2.1; have hl := hmL.2.1; simp only [pow_one] at h1 ⊢; nlinarith
            exact div_le_div₀ (by positivity) hnum (by positivity) hZ_lo
      _ = 240 * σ₀ := by field_simp [ne_of_gt hqa₀_pos, ne_of_gt hσ₀_pos]; ring
  have hvar_hi : finVariance M w ≤ 960 * σ₀ ^ 2 := by
    have hvar_le : finVariance M w ≤ ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - (a₀ : ℝ)) ^ 2 * w a := by
      unfold finVariance
      have hident :
          ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - (a₀ : ℝ)) ^ 2 * w a
            = (∑ a ∈ Finset.range (M + 1), ((a : ℝ) - finMean M w) ^ 2 * w a)
              + (finMean M w - (a₀ : ℝ)) ^ 2 := by
        have hmean0 : ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - finMean M w) * w a = 0 := by
          dsimp only [w]
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, tiltedPMF_sum_eq_one M hν q, mul_one]
          change finMean M (tiltedPMF M ν q) - finMean M (tiltedPMF M ν q) = 0; ring
        calc
          ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - (a₀ : ℝ)) ^ 2 * w a
              = ∑ a ∈ Finset.range (M + 1),
                  (((a : ℝ) - finMean M w) ^ 2 * w a
                    + 2 * (finMean M w - (a₀ : ℝ)) * (((a : ℝ) - finMean M w) * w a)
                    + (finMean M w - (a₀ : ℝ)) ^ 2 * w a) :=
                Finset.sum_congr rfl fun a _ => by ring
          _ = (∑ a ∈ Finset.range (M + 1), ((a : ℝ) - finMean M w) ^ 2 * w a)
                + 2 * (finMean M w - (a₀ : ℝ)) * (∑ a ∈ Finset.range (M + 1), ((a : ℝ) - finMean M w) * w a)
                + (finMean M w - (a₀ : ℝ)) ^ 2 * ∑ a ∈ Finset.range (M + 1), w a := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (∑ a ∈ Finset.range (M + 1), ((a : ℝ) - finMean M w) ^ 2 * w a)
                + (finMean M w - (a₀ : ℝ)) ^ 2 := by
                rw [hmean0, tiltedPMF_sum_eq_one M hν q]; ring
      linarith [sq_nonneg (finMean M w - (a₀ : ℝ))]
    calc
      finVariance M w ≤ ∑ a ∈ Finset.range (M + 1), |(a : ℝ) - (a₀ : ℝ)| ^ 2 * w a := by
        simpa [sq_abs] using hvar_le
      _ = (∑ a ∈ Finset.range (M + 1), |(a : ℝ) - (a₀ : ℝ)| ^ 2 * tiltedWeight ν q a) / tiltedZ M ν q := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hle : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [show w a = tiltedWeight ν q a / tiltedZ M ν q by simp [w, tiltedPMF, hle], mul_div_assoc]
      _ ≤ (tiltedWeight ν q a₀ * (160 * σ₀ ^ 3)) / ((1 / 6) * σ₀ * tiltedWeight ν q a₀) := by
        have h2 := hsplit_sum 2
        have hnum : ∑ a ∈ Finset.range (M + 1), |(a : ℝ) - (a₀ : ℝ)| ^ 2 * tiltedWeight ν q a
            ≤ tiltedWeight ν q a₀ * (160 * σ₀ ^ 3) := by
          have hr := hmR.2.2.1; have hl := hmL.2.2.1; nlinarith
        exact div_le_div₀ (by positivity) hnum (by positivity) hZ_lo
      _ = 960 * σ₀ ^ 2 := by field_simp [ne_of_gt hqa₀_pos, ne_of_gt hσ₀_pos]; ring
  have h3rd_hi : finThirdMoment M w ≤ (2 : ℝ) * 10 ^ 8 * σ₀ ^ 3 := by
    have h3_bound : ∀ a ∈ Finset.range (M + 1),
        |(a : ℝ) - finMean M w| ^ 3 ≤ 4 * |(a : ℝ) - (a₀ : ℝ)| ^ 3 + 4 * |finMean M w - (a₀ : ℝ)| ^ 3 := by
      intro a _
      have htri : |(a : ℝ) - finMean M w| ≤ |(a : ℝ) - (a₀ : ℝ)| + |finMean M w - (a₀ : ℝ)| := by
        have := abs_sub_le (a : ℝ) (a₀ : ℝ) (finMean M w)
        rwa [abs_sub_comm (a₀ : ℝ) (finMean M w)] at this
      set x := |(a : ℝ) - (a₀ : ℝ)|
      set y := |finMean M w - (a₀ : ℝ)|
      have hpow := pow_le_pow_left₀ (abs_nonneg _) htri 3
      have hxy : (x + y) ^ 3 ≤ 4 * x ^ 3 + 4 * y ^ 3 := by
        have hx : 0 ≤ x := abs_nonneg _; have hy : 0 ≤ y := abs_nonneg _
        nlinarith [sq_nonneg (x - y), mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]
      linarith
    have hE3 : ∑ a ∈ Finset.range (M + 1), |(a : ℝ) - (a₀ : ℝ)| ^ 3 * w a ≤ 4800 * σ₀ ^ 3 := by
      calc
        ∑ a ∈ Finset.range (M + 1), |(a : ℝ) - (a₀ : ℝ)| ^ 3 * w a
            = (∑ a ∈ Finset.range (M + 1), |(a : ℝ) - (a₀ : ℝ)| ^ 3 * tiltedWeight ν q a) / tiltedZ M ν q := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun a ha => ?_
              have hle : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              rw [show w a = tiltedWeight ν q a / tiltedZ M ν q by simp [w, tiltedPMF, hle], mul_div_assoc]
        _ ≤ (tiltedWeight ν q a₀ * (800 * σ₀ ^ 4)) / ((1 / 6) * σ₀ * tiltedWeight ν q a₀) := by
              have h3 := hsplit_sum 3
              have hnum : ∑ a ∈ Finset.range (M + 1), |(a : ℝ) - (a₀ : ℝ)| ^ 3 * tiltedWeight ν q a
                  ≤ tiltedWeight ν q a₀ * (800 * σ₀ ^ 4) := by
                have hr := hmR.2.2.2; have hl := hmL.2.2.2; nlinarith
              exact div_le_div₀ (by positivity) hnum (by positivity) hZ_lo
        _ = 4800 * σ₀ ^ 3 := by field_simp [ne_of_gt hqa₀_pos, ne_of_gt hσ₀_pos]; ring
    have hgap3 : |finMean M w - (a₀ : ℝ)| ^ 3 ≤ (240 * σ₀) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hmean_gap 3
    calc
      finThirdMoment M w
          ≤ ∑ a ∈ Finset.range (M + 1),
              (4 * |(a : ℝ) - (a₀ : ℝ)| ^ 3 + 4 * |finMean M w - (a₀ : ℝ)| ^ 3) * w a := by
            unfold finThirdMoment
            exact Finset.sum_le_sum fun a ha =>
              mul_le_mul_of_nonneg_right (h3_bound a ha) (tiltedPMF_nonneg M hν q a)
      _ = 4 * (∑ a ∈ Finset.range (M + 1), |(a : ℝ) - (a₀ : ℝ)| ^ 3 * w a)
            + 4 * |finMean M w - (a₀ : ℝ)| ^ 3 * ∑ a ∈ Finset.range (M + 1), w a := by
            simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ ≤ 4 * (4800 * σ₀ ^ 3) + 4 * (240 * σ₀) ^ 3 * 1 := by
            rw [tiltedPMF_sum_eq_one M hν q]; linarith
      _ ≤ (2 : ℝ) * 10 ^ 8 * σ₀ ^ 3 := by
            have hpow_nn : 0 ≤ σ₀ ^ 3 := by positivity
            nlinarith
  exact ⟨hZ_lo, hZ_hi, hwa₀_lo, hwa₀_hi, hmean_gap, hvar_hi, h3rd_hi⟩

/-- Pointwise core-window lower bound: for `a₀ ≤ x ≤ a₀ + ⌊σ₀ / 20⌋₊`,
`tiltedPMF M ν q x ≥ 1 / (72 * σ₀)`. Shared by both `tiltedPMF` and `deleteAtomPMF`. -/
theorem tiltedPMF_point_lower_core {M a₀ : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt q⌋₊ + 1 ≤ M)
    {x : ℕ} (hx1 : a₀ ≤ x) (hx2 : x ≤ a₀ + ⌊1 / Real.sqrt q / 20⌋₊) :
    1 / (72 * (1 / Real.sqrt q)) ≤ tiltedPMF M ν q x := by
  set σ₀ := 1 / Real.sqrt q
  have hmp := tiltedPMF_moments_and_peak hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi
  have hZ_hi : tiltedZ M ν q ≤ 12 * σ₀ * tiltedWeight ν q a₀ := hmp.2.1
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hq_eq : q = 1 / σ₀ ^ 2 := by
    dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq0.le, one_div_one_div]
  have ha₀_pos : 1 ≤ a₀ := by
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by nlinarith
    exact_mod_cast this
  have hmode_left : tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀ := by
    have h := hinc (a₀ - 1) (by omega); rwa [Nat.sub_add_cancel ha₀_pos] at h
  have hqa₀_pos : 0 < tiltedWeight ν q a₀ := tiltedWeight_pos hν q a₀
  have hZ_pos : 0 < tiltedZ M ν q := tiltedZ_pos M hν q
  have hxM : x ≤ M := by
    have hfl : ⌊σ₀ / 20⌋₊ ≤ ⌊σ₀⌋₊ := Nat.floor_mono (by linarith); omega
  simp only [tiltedPMF, hxM, ↓reduceIte]
  set u := x - a₀
  have hx_eq : x = a₀ + u := by omega
  have hu_le : (u : ℝ) ≤ σ₀ := by
    have : u ≤ ⌊σ₀ / 20⌋₊ := by omega
    exact le_trans (Nat.cast_le.mpr this) (le_trans (Nat.floor_le (by positivity)) (by linarith))
  have hge := tiltedWeight_add_ge hν ha₀_pos hmode_left u
  rw [← hx_eq] at hge
  have hexp_ge : (1 / 6 : ℝ) ≤ Real.exp (-(q + 1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2) := by
    have h1a : 1 / (a₀ : ℝ) ≤ q / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h100 : 100 / q ≤ (a₀ : ℝ) := by
        have : 100 / q = 100 * σ₀ ^ 2 := by rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]
        rw [this]; exact ha₀_lo
      have := mul_le_mul_of_nonneg_left h100 hq0.le
      rw [mul_div_cancel₀ _ (ne_of_gt hq0)] at this; linarith
    have hqσ1 : q * σ₀ * (σ₀ + 1) = 1 + 1 / σ₀ := by
      rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]
    have hinv100 : 1 / σ₀ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hσ₀_ge100
    have harg : (q + 1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2 ≤ 1 := by
      have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
      have hu1 : (u : ℝ) * ((u : ℝ) + 1) ≤ σ₀ * (σ₀ + 1) := by nlinarith
      have h1 : q * (u : ℝ) * ((u : ℝ) + 1) ≤ q * σ₀ * (σ₀ + 1) := by
        have := mul_le_mul_of_nonneg_left hu1 hq0.le; linarith
      have h2 : (1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) ≤ (q / 100) * σ₀ * (σ₀ + 1) := by
        have hu0 : 0 ≤ (u : ℝ) * ((u : ℝ) + 1) := by positivity
        calc
          (1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1)
              = (1 / (a₀ : ℝ)) * ((u : ℝ) * ((u : ℝ) + 1)) := by ring
          _ ≤ (q / 100) * (σ₀ * (σ₀ + 1)) := mul_le_mul h1a hu1 hu0 (by positivity)
          _ = (q / 100) * σ₀ * (σ₀ + 1) := by ring
      nlinarith
    have h6 : (1 / 6 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    exact le_trans h6 (Real.exp_le_exp.mpr (by linarith))
  have hnum_le : (1 / 6) * tiltedWeight ν q a₀ ≤ tiltedWeight ν q x := by nlinarith
  calc
    1 / (72 * σ₀) = ((1 / 6) * tiltedWeight ν q a₀) / (12 * σ₀ * tiltedWeight ν q a₀) := by
      field_simp [ne_of_gt hqa₀_pos, ne_of_gt hσ₀_pos]; ring
    _ ≤ tiltedWeight ν q x / tiltedZ M ν q :=
      div_le_div₀ (tiltedWeight_pos hν q x).le hnum_le hZ_pos hZ_hi

/-- **Tilted-Law Characteristic Function Decay Package:**
High-frequency bound `≤ 3 / 5` on `45 / σ₀ ≤ |θ| ≤ π` and intermediate-frequency Gaussian bound
`≤ exp (-10^{-14} * θ^2 * σ₀^2)` on `|θ| ≤ 45 / σ₀`. -/
theorem tiltedPMF_charFn_bounds {M a₀ : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt q⌋₊ + 1 ≤ M) :
    let σ₀ := 1 / Real.sqrt q
    let w := tiltedPMF M ν q
    (∀ θ : ℝ, 45 / σ₀ ≤ |θ| → |θ| ≤ Real.pi → ‖charFn M w θ‖ ≤ 3 / 5)
    ∧ (∀ θ : ℝ, |θ| ≤ 45 / σ₀ → ‖charFn M w θ‖ ≤ Real.exp (-(1 / (10 : ℝ) ^ 14) * θ ^ 2 * σ₀ ^ 2)) := by
  intro σ₀ w
  have ha₀_hi' : a₀ + ⌊σ₀⌋₊ + 1 ≤ M := ha₀_hi
  have hmp := tiltedPMF_moments_and_peak hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi
  have hwa₀_hi : w a₀ ≤ 6 / σ₀ := hmp.2.2.2.1
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hZ_pos : 0 < tiltedZ M ν q := tiltedZ_pos M hν q
  constructor
  · intro θ hθ1 hθpi
    have hθ0 : θ ≠ 0 := by
      intro hz; subst hz; simp at hθ1; linarith [div_pos (by norm_num : (0 : ℝ) < 45) hσ₀_pos]
    have hinc_w : ∀ a < a₀, w a ≤ w (a + 1) := fun a ha => by
      have h1 : a ≤ M := by omega
      have h2 : a + 1 ≤ M := by omega
      simp only [w, tiltedPMF, h1, h2, ↓reduceIte]
      exact div_le_div_of_nonneg_right (hinc a ha) hZ_pos.le
    have hdec_w : ∀ a, a₀ ≤ a → a < M → w (a + 1) ≤ w a := fun a hge hlt => by
      have h1 : a ≤ M := by omega
      have h2 : a + 1 ≤ M := by omega
      simp only [w, tiltedPMF, h1, h2, ↓reduceIte]
      exact div_le_div_of_nonneg_right (hdec a hge hlt) hZ_pos.le
    have hu := unimodal_charFn_norm_le M a₀ w θ ha₀_le (fun a _ => tiltedPMF_nonneg M hν q a)
      hinc_w hdec_w hθ0 hθpi
    calc
      ‖charFn M w θ‖ ≤ Real.pi * w a₀ / |θ| := hu
      _ ≤ 4 * (6 / σ₀) / (45 / σ₀) := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul Real.pi_lt_four.le hwa₀_hi (tiltedPMF_nonneg M hν q a₀) (by norm_num))
              (by positivity) hθ1
      _ = 24 / 45 := by field_simp [ne_of_gt hσ₀_pos]; norm_num
      _ ≤ 3 / 5 := by norm_num
  · intro θ hθ
    let L := σ₀ / 40
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    let W₁ := Finset.Icc a₀ (a₀ + ⌊σ₀ / 100⌋₊)
    let W₂ := Finset.Icc (a₀ + ⌊σ₀ / 30⌋₊) (a₀ + ⌊σ₀ / 20⌋₊)
    have hW₁_sub : W₁ ⊆ Finset.range (M + 1) := by
      intro x hx; simp only [W₁, Finset.mem_Icc] at hx; rw [Finset.mem_range]
      have hfl : ⌊σ₀ / 100⌋₊ ≤ ⌊σ₀⌋₊ := Nat.floor_mono (by linarith); omega
    have hW₂_sub : W₂ ⊆ Finset.range (M + 1) := by
      intro x hx; simp only [W₂, Finset.mem_Icc] at hx; rw [Finset.mem_range]
      have hfl : ⌊σ₀ / 20⌋₊ ≤ ⌊σ₀⌋₊ := Nat.floor_mono (by linarith); omega
    have hsep : ∀ a ∈ W₁, ∀ b ∈ W₂, L / 2 ≤ (b : ℝ) - (a : ℝ) ∧ (b : ℝ) - (a : ℝ) ≤ 2 * L := by
      intro a ha b hb
      simp only [W₁, W₂, Finset.mem_Icc] at ha hb
      have ha_lo' : (a₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
      have ha_hi' : (a : ℝ) ≤ (a₀ : ℝ) + σ₀ / 100 := by
        have h1 : (a : ℝ) ≤ (a₀ : ℝ) + (⌊σ₀ / 100⌋₊ : ℝ) := by exact_mod_cast ha.2
        linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ σ₀ / 100)]
      have hb_lo' : (a₀ : ℝ) + σ₀ / 30 - 1 ≤ (b : ℝ) := by
        have h1 : (a₀ : ℝ) + (⌊σ₀ / 30⌋₊ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.1
        linarith [Nat.lt_floor_add_one (σ₀ / 30)]
      have hb_hi' : (b : ℝ) ≤ (a₀ : ℝ) + σ₀ / 20 := by
        have h1 : (b : ℝ) ≤ (a₀ : ℝ) + (⌊σ₀ / 20⌋₊ : ℝ) := by exact_mod_cast hb.2
        linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ σ₀ / 20)]
      dsimp only [L]; constructor <;> linarith
    have hW₁_mass : (1 / 10000 : ℝ) ≤ ∑ a ∈ W₁, w a := by
      have hcard : σ₀ / 100 ≤ (W₁.card : ℝ) := by
        dsimp only [W₁]; rw [Nat.card_Icc]
        have hsub : a₀ + ⌊σ₀ / 100⌋₊ + 1 - a₀ = ⌊σ₀ / 100⌋₊ + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
      have hsum : (W₁.card : ℝ) * (1 / (72 * σ₀)) ≤ ∑ a ∈ W₁, w a := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun a ha => ?_
        simp only [W₁, Finset.mem_Icc] at ha
        have hfl : ⌊σ₀ / 100⌋₊ ≤ ⌊σ₀ / 20⌋₊ := Nat.floor_mono (by linarith)
        have ha2 : a ≤ a₀ + ⌊1 / Real.sqrt q / 20⌋₊ := by
          have : a ≤ a₀ + ⌊σ₀ / 20⌋₊ := by omega
          exact this
        exact tiltedPMF_point_lower_core hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi ha.1 ha2
      have h1 : (σ₀ / 100) * (1 / (72 * σ₀)) = 1 / 7200 := by field_simp [ne_of_gt hσ₀_pos]; ring
      have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ 1 / (72 * σ₀))
      linarith
    have hW₂_mass : (1 / 10000 : ℝ) ≤ ∑ b ∈ W₂, w b := by
      have hcard : σ₀ / 100 ≤ (W₂.card : ℝ) := by
        dsimp only [W₂]; rw [Nat.card_Icc]
        have hfl : ⌊σ₀ / 30⌋₊ ≤ ⌊σ₀ / 20⌋₊ := Nat.floor_mono (by linarith)
        have hsub : a₀ + ⌊σ₀ / 20⌋₊ + 1 - (a₀ + ⌊σ₀ / 30⌋₊) = ⌊σ₀ / 20⌋₊ + 1 - ⌊σ₀ / 30⌋₊ := by omega
        rw [hsub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have h1 := Nat.lt_floor_add_one (σ₀ / 20)
        have h2 := Nat.floor_le (by positivity : (0 : ℝ) ≤ σ₀ / 30)
        linarith
      have hsum : (W₂.card : ℝ) * (1 / (72 * σ₀)) ≤ ∑ b ∈ W₂, w b := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun b hb => ?_
        simp only [W₂, Finset.mem_Icc] at hb
        have hb2 : b ≤ a₀ + ⌊1 / Real.sqrt q / 20⌋₊ := hb.2
        exact tiltedPMF_point_lower_core hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi (by omega) hb2
      have h1 : (σ₀ / 100) * (1 / (72 * σ₀)) = 1 / 7200 := by field_simp [ne_of_gt hσ₀_pos]; ring
      have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ 1 / (72 * σ₀))
      linarith
    have hθL : |θ| ≤ 3 / (2 * L) := by
      have hrew : 3 / (2 * L) = 60 / σ₀ := by dsimp only [L]; field_simp [ne_of_gt hσ₀_pos]; ring
      rw [hrew]
      exact le_trans hθ (div_le_div_of_nonneg_right (by norm_num) hσ₀_pos.le)
    have hsym := symmetrized_charFn_norm_le hL_pos (by norm_num : (0 : ℝ) ≤ 1 / 10000)
      (fun a _ => tiltedPMF_nonneg M hν q a) (tiltedPMF_sum_eq_one M hν q)
      hW₁_sub hW₂_sub hW₁_mass hW₂_mass hsep hθL
    refine le_trans hsym (Real.exp_le_exp.mpr ?_)
    dsimp only [L]
    have hsq_nn : 0 ≤ θ ^ 2 * σ₀ ^ 2 := by positivity
    nlinarith

/-- **Master Tilted-Law Package:**
Partition function, peak PMF, mean-mode gap, variance, 3rd moment, and high/intermediate-frequency
characteristic function bounds for `tiltedPMF M ν q`. -/
theorem tiltedPMF_master_lclt_hypotheses {M a₀ : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt q⌋₊ + 1 ≤ M) :
    let σ₀ := 1 / Real.sqrt q
    let w := tiltedPMF M ν q
    (1 / 6) * σ₀ * tiltedWeight ν q a₀ ≤ tiltedZ M ν q
    ∧ tiltedZ M ν q ≤ 12 * σ₀ * tiltedWeight ν q a₀
    ∧ 1 / (12 * σ₀) ≤ w a₀ ∧ w a₀ ≤ 6 / σ₀
    ∧ |finMean M w - (a₀ : ℝ)| ≤ 240 * σ₀
    ∧ finVariance M w ≤ 960 * σ₀ ^ 2
    ∧ finThirdMoment M w ≤ (2 : ℝ) * 10 ^ 8 * σ₀ ^ 3
    ∧ (∀ θ : ℝ, 45 / σ₀ ≤ |θ| → |θ| ≤ Real.pi → ‖charFn M w θ‖ ≤ 3 / 5)
    ∧ (∀ θ : ℝ, |θ| ≤ 45 / σ₀ → ‖charFn M w θ‖ ≤ Real.exp (-(1 / (10 : ℝ) ^ 14) * θ ^ 2 * σ₀ ^ 2)) := by
  have h1 := tiltedPMF_moments_and_peak hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi
  have h2 := tiltedPMF_charFn_bounds hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2, h2.1, h2.2⟩

/-- **Characteristic Function High-Frequency Bound for `deleteAtomPMF` (Theorem 1.3(2)).** -/
theorem deleteAtomPMF_charFn_high_le {M aStar : ℕ} {w : ℕ → ℝ} {θ : ℝ}
    (hwas_nn : 0 ≤ w aStar) (hwas_le : w aStar ≤ 1 / 20)
    (hhi : ‖charFn M w θ‖ ≤ 3 / 5) :
    ‖charFn M (deleteAtomPMF w aStar) θ‖ ≤ 3 / 4 := by
  have h1m_pos : 0 < 1 - w aStar := by linarith
  have hsplit :
      charFn M (deleteAtomPMF w aStar) θ
        = ((1 / (1 - w aStar) : ℝ) : ℂ)
            * (charFn M w θ
                - if aStar ≤ M then (w aStar : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (aStar : ℂ)) else 0) := by
    unfold charFn
    by_cases haM : aStar ≤ M
    · have hmem : aStar ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le haM)
      simp only [haM, ↓reduceIte]
      have hsub :
          ∑ a ∈ Finset.range (M + 1), (w a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ))
              - (w aStar : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (aStar : ℂ))
            = ∑ a ∈ Finset.range (M + 1),
                if a = aStar then (0 : ℂ) else (w a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ)) := by
        rw [← Finset.add_sum_erase _ _ hmem, add_sub_cancel_left]
        rw [← Finset.add_sum_erase _ _ hmem]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_erase.mp ha).1]
      rw [hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = aStar
      · simp [deleteAtomPMF, h]
      · simp only [deleteAtomPMF, h, ↓reduceIte]; push_cast; ring
    · simp only [haM, ↓reduceIte, sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ aStar := by have := Finset.mem_range.mp ha; omega
      simp only [deleteAtomPMF, hne, ↓reduceIte]; push_cast; ring
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr h1m_pos)]
  have hnorm_sub :
      ‖charFn M w θ
          - if aStar ≤ M then (w aStar : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (aStar : ℂ)) else 0‖
        ≤ 3 / 5 + w aStar := by
    refine le_trans (norm_sub_le _ _) ?_
    have h2 : ‖if aStar ≤ M then (w aStar : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (aStar : ℂ)) else 0‖
        ≤ w aStar := by
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwas_nn]
        have he : ‖Complex.exp (Complex.I * (θ : ℂ) * (aStar : ℂ))‖ = 1 := by
          have hrew : Complex.I * (θ : ℂ) * (aStar : ℂ) = (((θ * (aStar : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        rw [he, mul_one]
      · simp [hwas_nn]
    linarith
  calc
    1 / (1 - w aStar) * ‖charFn M w θ
        - if aStar ≤ M then (w aStar : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (aStar : ℂ)) else 0‖
      ≤ 1 / (1 - w aStar) * (3 / 5 + w aStar) :=
        mul_le_mul_of_nonneg_left hnorm_sub (one_div_pos.mpr h1m_pos).le
    _ ≤ 3 / 4 := by
        rw [one_div_mul_eq_div, div_le_iff₀ h1m_pos]; linarith

/-- **Characteristic Function Intermediate-Frequency Bound for `deleteAtomPMF` (Theorem 1.3(2)):**
When `aStar > a₀ + ⌊σ₀ / 20⌋₊` (a tail class size), deleting `aStar` does not touch the two
core windows `W₁, W₂`, so `deleteAtomPMF (tiltedPMF M ν q) aStar` satisfies the EXACT same
intermediate-frequency exponential decay! -/
theorem deleteAtomPMF_tilted_charFn_mid_le {M a₀ aStar : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ M) (haStar_le : aStar ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt q⌋₊ + 1 ≤ M)
    (haStar_far : a₀ + ⌊1 / Real.sqrt q / 20⌋₊ < aStar)
    (hwas_le : tiltedPMF M ν q aStar ≤ 1 / 20)
    {θ : ℝ} (hθ : |θ| ≤ 45 / (1 / Real.sqrt q)) :
    ‖charFn M (deleteAtomPMF (tiltedPMF M ν q) aStar) θ‖
      ≤ Real.exp (-(1 / (10 : ℝ) ^ 14) * θ ^ 2 * (1 / Real.sqrt q) ^ 2) := by
  set σ₀ := 1 / Real.sqrt q
  set w := tiltedPMF M ν q
  set w' := deleteAtomPMF w aStar
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have h1m_pos : 0 < 1 - w aStar := by linarith
  have hw'_nn : ∀ a ≤ M, 0 ≤ w' a := fun a _ => by
    dsimp only [w', deleteAtomPMF]; split_ifs
    · exact le_rfl
    · exact div_nonneg (tiltedPMF_nonneg M hν q a) h1m_pos.le
  have hw'_sum : ∑ a ∈ Finset.range (M + 1), w' a = 1 := by
    have hmem : aStar ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le haStar_le)
    have h1 : ∑ a ∈ Finset.range (M + 1), w' a
        = (∑ a ∈ (Finset.range (M + 1)).erase aStar, w a) / (1 - w aStar) := by
      rw [← Finset.add_sum_erase _ _ hmem]
      have hz : w' aStar = 0 := by simp [w', deleteAtomPMF]
      rw [hz, zero_add, Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha => by simp [w', deleteAtomPMF, (Finset.mem_erase.mp ha).1]
    have h2 : ∑ a ∈ (Finset.range (M + 1)).erase aStar, w a = 1 - w aStar := by
      have htot := tiltedPMF_sum_eq_one M hν q
      rw [← Finset.add_sum_erase _ _ hmem] at htot
      dsimp only [w]; linarith
    rw [h1, h2, div_self (ne_of_gt h1m_pos)]
  let L := σ₀ / 40
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  let W₁ := Finset.Icc a₀ (a₀ + ⌊σ₀ / 100⌋₊)
  let W₂ := Finset.Icc (a₀ + ⌊σ₀ / 30⌋₊) (a₀ + ⌊σ₀ / 20⌋₊)
  have hW₁_sub : W₁ ⊆ Finset.range (M + 1) := by
    intro x hx; simp only [W₁, Finset.mem_Icc] at hx; rw [Finset.mem_range]
    have hfl : ⌊σ₀ / 100⌋₊ ≤ ⌊σ₀⌋₊ := Nat.floor_mono (by linarith); omega
  have hW₂_sub : W₂ ⊆ Finset.range (M + 1) := by
    intro x hx; simp only [W₂, Finset.mem_Icc] at hx; rw [Finset.mem_range]
    have hfl : ⌊σ₀ / 20⌋₊ ≤ ⌊σ₀⌋₊ := Nat.floor_mono (by linarith); omega
  have hsep : ∀ a ∈ W₁, ∀ b ∈ W₂, L / 2 ≤ (b : ℝ) - (a : ℝ) ∧ (b : ℝ) - (a : ℝ) ≤ 2 * L := by
    intro a ha b hb
    simp only [W₁, W₂, Finset.mem_Icc] at ha hb
    have ha_lo' : (a₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    have ha_hi' : (a : ℝ) ≤ (a₀ : ℝ) + σ₀ / 100 := by
      have h1 : (a : ℝ) ≤ (a₀ : ℝ) + (⌊σ₀ / 100⌋₊ : ℝ) := by exact_mod_cast ha.2
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ σ₀ / 100)]
    have hb_lo' : (a₀ : ℝ) + σ₀ / 30 - 1 ≤ (b : ℝ) := by
      have h1 : (a₀ : ℝ) + (⌊σ₀ / 30⌋₊ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.1
      linarith [Nat.lt_floor_add_one (σ₀ / 30)]
    have hb_hi' : (b : ℝ) ≤ (a₀ : ℝ) + σ₀ / 20 := by
      have h1 : (b : ℝ) ≤ (a₀ : ℝ) + (⌊σ₀ / 20⌋₊ : ℝ) := by exact_mod_cast hb.2
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ σ₀ / 20)]
    dsimp only [L]; constructor <;> linarith
  have hpt_mass : ∀ x : ℕ, a₀ ≤ x → x ≤ a₀ + ⌊σ₀ / 20⌋₊ → 1 / (72 * σ₀) ≤ w' x := by
    intro x hx1 hx2
    have hne : x ≠ aStar := by omega
    have hw_le : w x ≤ w' x := by
      simp only [w', deleteAtomPMF, hne, ↓reduceIte]
      exact le_div_self (tiltedPMF_nonneg M hν q x) h1m_pos (by linarith [tiltedPMF_nonneg M hν q aStar])
    exact le_trans (tiltedPMF_point_lower_core hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi hx1 hx2) hw_le
  have hW₁_mass : (1 / 10000 : ℝ) ≤ ∑ a ∈ W₁, w' a := by
    have hcard : σ₀ / 100 ≤ (W₁.card : ℝ) := by
      dsimp only [W₁]; rw [Nat.card_Icc]
      have hsub : a₀ + ⌊σ₀ / 100⌋₊ + 1 - a₀ = ⌊σ₀ / 100⌋₊ + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
    have hsum : (W₁.card : ℝ) * (1 / (72 * σ₀)) ≤ ∑ a ∈ W₁, w' a := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun a ha => ?_
      simp only [W₁, Finset.mem_Icc] at ha
      have hfl : ⌊σ₀ / 100⌋₊ ≤ ⌊σ₀ / 20⌋₊ := Nat.floor_mono (by linarith)
      exact hpt_mass a ha.1 (by omega)
    have h1 : (σ₀ / 100) * (1 / (72 * σ₀)) = 1 / 7200 := by field_simp [ne_of_gt hσ₀_pos]; ring
    have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ 1 / (72 * σ₀))
    linarith
  have hW₂_mass : (1 / 10000 : ℝ) ≤ ∑ b ∈ W₂, w' b := by
    have hcard : σ₀ / 100 ≤ (W₂.card : ℝ) := by
      dsimp only [W₂]; rw [Nat.card_Icc]
      have hfl : ⌊σ₀ / 30⌋₊ ≤ ⌊σ₀ / 20⌋₊ := Nat.floor_mono (by linarith)
      have hsub : a₀ + ⌊σ₀ / 20⌋₊ + 1 - (a₀ + ⌊σ₀ / 30⌋₊) = ⌊σ₀ / 20⌋₊ + 1 - ⌊σ₀ / 30⌋₊ := by omega
      rw [hsub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have h1 := Nat.lt_floor_add_one (σ₀ / 20)
      have h2 := Nat.floor_le (by positivity : (0 : ℝ) ≤ σ₀ / 30)
      linarith
    have hsum : (W₂.card : ℝ) * (1 / (72 * σ₀)) ≤ ∑ b ∈ W₂, w' b := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun b hb => ?_
      simp only [W₂, Finset.mem_Icc] at hb
      exact hpt_mass b (by omega) hb.2
    have h1 : (σ₀ / 100) * (1 / (72 * σ₀)) = 1 / 7200 := by field_simp [ne_of_gt hσ₀_pos]; ring
    have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ 1 / (72 * σ₀))
    linarith
  have hθL : |θ| ≤ 3 / (2 * L) := by
    have hrew : 3 / (2 * L) = 60 / σ₀ := by dsimp only [L]; field_simp [ne_of_gt hσ₀_pos]; ring
    rw [hrew]
    exact le_trans hθ (div_le_div_of_nonneg_right (by norm_num) hσ₀_pos.le)
  have hsym := symmetrized_charFn_norm_le hL_pos (by norm_num : (0 : ℝ) ≤ 1 / 10000)
    hw'_nn hw'_sum hW₁_sub hW₂_sub hW₁_mass hW₂_mass hsep hθL
  refine le_trans hsym (Real.exp_le_exp.mpr ?_)
  dsimp only [L]
  have hsq_nn : 0 ≤ θ ^ 2 * σ₀ ^ 2 := by positivity
  nlinarith

/-! ### Part 6: Ready-to-Use Local CLT Corollaries for `tiltedPMF` and `deleteAtomPMF` -/

/-- **Ready-to-Use Uniform Upper LCLT for `tiltedPMF`:**
For ALL `k ≥ 1` and ALL `m : ℕ`:
`sumProb M k (tiltedPMF M ν q) m ≤ 10 ^ 7 / (√k * σ₀) + (3 / 4) ^ k`. -/
theorem tiltedPMF_lclt_upper {M k a₀ : ℕ} {ν q : ℝ}
    (hk : 1 ≤ k) (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt q⌋₊ + 1 ≤ M)
    (m : ℕ) :
    sumProb M k (tiltedPMF M ν q) m
      ≤ (10 : ℝ) ^ 7 / (Real.sqrt k * (1 / Real.sqrt q)) + (3 / 4 : ℝ) ^ k := by
  set σ₀ := 1 / Real.sqrt q
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hθ_le : 45 / σ₀ ≤ Real.pi := by
    have h1 : 45 / σ₀ ≤ 45 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hσ₀_ge100
    linarith [Real.pi_gt_three]
  have hcf := tiltedPMF_charFn_bounds hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi
  have hu := uniform_lclt_upper (σ₀ := σ₀) (θ_hi := 45 / σ₀) (c_mid := 1 / (10 : ℝ) ^ 14)
    hk hσ₀_pos (by positivity) hθ_le (by positivity) hcf.2
    (fun θ h1 h2 => le_trans (hcf.1 θ h1 h2) (by norm_num)) m
  refine le_trans hu (add_le_add ?_ le_rfl)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsq_split : Real.sqrt (1 / (10 : ℝ) ^ 14 * (k : ℝ)) = Real.sqrt (1 / (10 : ℝ) ^ 14) * Real.sqrt k :=
    Real.sqrt_mul (by positivity) (k : ℝ)
  have hsq_c : (1 / (10 : ℝ) ^ 7) ≤ Real.sqrt (1 / (10 : ℝ) ^ 14) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    norm_num
  have hden_ge : 2 * Real.pi * Real.sqrt (1 / (10 : ℝ) ^ 14 * (k : ℝ)) * σ₀
      ≥ 3 / (10 : ℝ) ^ 7 * (Real.sqrt k * σ₀) := by
    rw [hsq_split]
    have hpi : 3 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    have h1 : 3 * (1 / (10 : ℝ) ^ 7) ≤ (2 * Real.pi) * Real.sqrt (1 / (10 : ℝ) ^ 14) :=
      mul_le_mul hpi hsq_c (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos hsk_pos hσ₀_pos).le
    linarith
  have hden_pos : 0 < 3 / (10 : ℝ) ^ 7 * (Real.sqrt k * σ₀) := by positivity
  calc
    3 / (2 * Real.pi * Real.sqrt (1 / (10 : ℝ) ^ 14 * (k : ℝ)) * σ₀)
        ≤ 3 / (3 / (10 : ℝ) ^ 7 * (Real.sqrt k * σ₀)) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge
    _ = (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀) := by
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hk_pos), ne_of_gt hσ₀_pos]

/-- **Ready-to-Use Uniform Lower LCLT for `tiltedPMF`:**
Whenever `k ≥ 10 ^ 94`, `√k * σ₀ * (3 / 4)^k ≤ 1 / 1600`, and
`|m - k * μ| ≤ 10^{-21} * √k * σ₀`, we have:
`1 / (1000 * √k * σ₀) ≤ sumProb M k (tiltedPMF M ν q) m`. -/
theorem tiltedPMF_lclt_lower {M k a₀ : ℕ} {ν q : ℝ}
    (hk : (10 : ℕ) ^ 94 ≤ k) (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt q⌋₊ + 1 ≤ M)
    (hhigh : Real.sqrt k * (1 / Real.sqrt q) * (3 / 4 : ℝ) ^ k ≤ 1 / 1600)
    {m : ℕ}
    (hshift : |(m : ℝ) - (k : ℝ) * finMean M (tiltedPMF M ν q)|
      ≤ (1 / (10 : ℝ) ^ 21) * Real.sqrt k * (1 / Real.sqrt q)) :
    1 / (1000 * Real.sqrt k * (1 / Real.sqrt q)) ≤ sumProb M k (tiltedPMF M ν q) m := by
  set σ₀ := 1 / Real.sqrt q
  set w := tiltedPMF M ν q
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk
  have hk_real : (10 : ℝ) ^ 94 ≤ (k : ℝ) := by exact_mod_cast hk
  have hsk_ge : (10 : ℝ) ^ 47 ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    calc ((10 : ℝ) ^ 47) ^ 2 = (10 : ℝ) ^ 94 := by norm_num
      _ ≤ (k : ℝ) := hk_real
  have hsk_pos : 0 < Real.sqrt k := lt_of_lt_of_le (by positivity) hsk_ge
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hθ_le : 45 / σ₀ ≤ Real.pi := by
    have h1 : 45 / σ₀ ≤ 45 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hσ₀_ge100
    linarith [Real.pi_gt_three]
  have hm := tiltedPMF_master_lclt_hypotheses hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi
  have hA_ge : 1 / Real.sqrt 960 ≤ (10 : ℝ) ^ 9 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 960 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h2 : 1 / Real.sqrt 960 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 9 by norm_num]
  have hA_le : (10 : ℝ) ^ 9 / (Real.sqrt k * σ₀) ≤ 45 / σ₀ := by
    rw [div_le_div_iff₀ (by positivity) hσ₀_pos]
    have : (10 : ℝ) ^ 9 ≤ 45 * Real.sqrt k := by linarith
    nlinarith
  have hlb := uniform_lclt_lower (σ₀ := σ₀) (θ_hi := 45 / σ₀) (c_mid := 1 / (10 : ℝ) ^ 14)
    (C_v := 960) (C_3 := (2 : ℝ) * 10 ^ 8) (A := (10 : ℝ) ^ 9)
    hk1 hσ₀_pos hθ_le (by positivity) (by norm_num) (by positivity) hA_ge hA_le
    (fun a _ => tiltedPMF_nonneg M hν q a) (tiltedPMF_sum_eq_one M hν q)
    hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.2
    (fun θ h1 h2 => le_trans (hm.2.2.2.2.2.2.2.1 θ h1 h2) (by norm_num)) m
  dsimp only at hlb
  refine le_trans ?_ hlb
  have hS_pos : 0 < Real.sqrt k * σ₀ := mul_pos hsk_pos hσ₀_pos
  have hmain : 1 / 32 / (Real.sqrt k * σ₀)
      ≤ 2 * Real.exp (-(1 : ℝ) / 2) / (Real.sqrt 960 * Real.sqrt k * σ₀) := by
    have he : (1 / 2 : ℝ) ≤ Real.exp (-(1 : ℝ) / 2) := by
      rw [neg_div, Real.exp_neg]
      have hsq : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
        have h1 : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_natCast_mul]; norm_num
        have h2 : Real.exp ((1 : ℝ) / 2) ^ 2 ≤ 2 ^ 2 := by
          rw [h1]; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
      have hsq' : Real.exp (2⁻¹ : ℝ) ≤ 2 := by simpa [one_div] using hsq
      rw [one_div]; exact inv_anti₀ (Real.exp_pos _) hsq'
    have hsq960 : Real.sqrt 960 ≤ 32 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcoef : 1 * Real.sqrt 960 ≤ 32 * (2 * Real.exp (-(1 : ℝ) / 2)) := by linarith
    have := mul_le_mul_of_nonneg_right hcoef hS_pos.le
    linarith
  have herr_low_le :
      2 * ((10 : ℝ) ^ 9 / (Real.sqrt k * σ₀)) *
          (((10 : ℝ) ^ 9) ^ 3 * ((2 : ℝ) * 10 ^ 8) / (3 * Real.sqrt k)
            + ((10 : ℝ) ^ 9) ^ 4 * 960 ^ 2 / (8 * (k : ℝ))
            + (10 : ℝ) ^ 9 * |(m : ℝ) - (k : ℝ) * finMean M w| / (Real.sqrt k * σ₀))
        ≤ (1 / 100) / (Real.sqrt k * σ₀) := by
    have ht1 : ((10 : ℝ) ^ 9) ^ 3 * ((2 : ℝ) * 10 ^ 8) / (3 * Real.sqrt k) ≤ 1 / (10 : ℝ) ^ 12 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        ((10 : ℝ) ^ 9) ^ 3 * ((2 : ℝ) * 10 ^ 8) * (10 : ℝ) ^ 12 = 2 * (10 : ℝ) ^ 47 := by norm_num
        _ ≤ 3 * Real.sqrt k := by linarith
        _ = 1 * (3 * Real.sqrt k) := by ring
    have ht2 : ((10 : ℝ) ^ 9) ^ 4 * 960 ^ 2 / (8 * (k : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        ((10 : ℝ) ^ 9) ^ 4 * 960 ^ 2 * (10 : ℝ) ^ 12 ≤ 8 * (10 : ℝ) ^ 94 := by norm_num
        _ ≤ 8 * (k : ℝ) := by linarith
        _ = 1 * (8 * (k : ℝ)) := by ring
    have ht3 : (10 : ℝ) ^ 9 * |(m : ℝ) - (k : ℝ) * finMean M w| / (Real.sqrt k * σ₀)
        ≤ 1 / (10 : ℝ) ^ 12 := by
      rw [div_le_iff₀ hS_pos]
      have hmul := mul_le_mul_of_nonneg_left hshift (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 9)
      calc
        (10 : ℝ) ^ 9 * |(m : ℝ) - (k : ℝ) * finMean M w|
            ≤ (10 : ℝ) ^ 9 * ((1 / (10 : ℝ) ^ 21) * Real.sqrt k * σ₀) := hmul
        _ = 1 / (10 : ℝ) ^ 12 * (Real.sqrt k * σ₀) := by ring
    have hsum3 :
        ((10 : ℝ) ^ 9) ^ 3 * ((2 : ℝ) * 10 ^ 8) / (3 * Real.sqrt k)
          + ((10 : ℝ) ^ 9) ^ 4 * 960 ^ 2 / (8 * (k : ℝ))
          + (10 : ℝ) ^ 9 * |(m : ℝ) - (k : ℝ) * finMean M w| / (Real.sqrt k * σ₀)
        ≤ 3 / (10 : ℝ) ^ 12 := by linarith
    have hfac : 2 * ((10 : ℝ) ^ 9 / (Real.sqrt k * σ₀)) * (3 / (10 : ℝ) ^ 12)
        = (6 / 1000) / (Real.sqrt k * σ₀) := by ring
    have hle1 := mul_le_mul_of_nonneg_left hsum3 (by positivity : (0 : ℝ) ≤ 2 * ((10 : ℝ) ^ 9 / (Real.sqrt k * σ₀)))
    have h6 : (6 / 1000 : ℝ) ≤ 1 / 100 := by norm_num
    have hdiv : (6 / 1000 : ℝ) / (Real.sqrt k * σ₀) ≤ (1 / 100) / (Real.sqrt k * σ₀) :=
      div_le_div_of_nonneg_right h6 hS_pos.le
    linarith
  have hmid_tail :
      2 * Real.exp (-(1 / (10 : ℝ) ^ 14) * ((10 : ℝ) ^ 9) ^ 2)
          / (1 / (10 : ℝ) ^ 14 * (10 : ℝ) ^ 9 * Real.sqrt k * σ₀)
        ≤ (1 / 200) / (Real.sqrt k * σ₀) := by
    have hexp_arg : -(1 / (10 : ℝ) ^ 14) * ((10 : ℝ) ^ 9) ^ 2 = -10000 := by norm_num
    rw [hexp_arg]
    have hexp_le : Real.exp (-10000) ≤ 1 / (10 : ℝ) ^ 10 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      have h10000 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10000) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h10000
      linarith
    have hrew : 2 * Real.exp (-10000) / (1 / (10 : ℝ) ^ 14 * (10 : ℝ) ^ 9 * Real.sqrt k * σ₀)
        = (2 * (10 : ℝ) ^ 5 * Real.exp (-10000)) / (Real.sqrt k * σ₀) := by
      field_simp [ne_of_gt hsk_pos, ne_of_gt hσ₀_pos]
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ hS_pos.le
    calc
      2 * (10 : ℝ) ^ 5 * Real.exp (-10000) ≤ 2 * (10 : ℝ) ^ 5 * (1 / (10 : ℝ) ^ 10) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ 1 / 200 := by norm_num
  have hhi_tail : 2 * Real.pi * (3 / 4 : ℝ) ^ k ≤ (1 / 200) / (Real.sqrt k * σ₀) := by
    rw [le_div_iff₀ hS_pos]
    have hpi4 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hpow_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ k := by positivity
    calc
      2 * Real.pi * (3 / 4 : ℝ) ^ k * (Real.sqrt k * σ₀)
          = (2 * Real.pi) * (Real.sqrt k * σ₀ * (3 / 4 : ℝ) ^ k) := by ring
      _ ≤ 8 * (1 / 1600) := mul_le_mul hpi4 hhigh (by positivity) (by norm_num)
      _ = 1 / 200 := by norm_num
  have hcomb :
      (1 / 100) / (Real.sqrt k * σ₀)
        ≤ 2 * Real.exp (-(1 : ℝ) / 2) / (Real.sqrt 960 * Real.sqrt k * σ₀)
          - 2 * ((10 : ℝ) ^ 9 / (Real.sqrt k * σ₀)) *
              (((10 : ℝ) ^ 9) ^ 3 * ((2 : ℝ) * 10 ^ 8) / (3 * Real.sqrt k)
                + ((10 : ℝ) ^ 9) ^ 4 * 960 ^ 2 / (8 * (k : ℝ))
                + (10 : ℝ) ^ 9 * |(m : ℝ) - (k : ℝ) * finMean M w| / (Real.sqrt k * σ₀))
          - 2 * Real.exp (-(1 / (10 : ℝ) ^ 14) * ((10 : ℝ) ^ 9) ^ 2)
              / (1 / (10 : ℝ) ^ 14 * (10 : ℝ) ^ 9 * Real.sqrt k * σ₀)
          - 2 * Real.pi * (3 / 4 : ℝ) ^ k := by
    have hnum : (1 / 100 : ℝ) ≤ 1 / 32 - 1 / 100 - 1 / 200 - 1 / 200 := by norm_num
    have hdiv : (1 / 100 : ℝ) / (Real.sqrt k * σ₀)
        ≤ (1 / 32 - 1 / 100 - 1 / 200 - 1 / 200) / (Real.sqrt k * σ₀) :=
      div_le_div_of_nonneg_right hnum hS_pos.le
    have hsplit : (1 / 32 - 1 / 100 - 1 / 200 - 1 / 200) / (Real.sqrt k * σ₀)
        = (1 / 32) / (Real.sqrt k * σ₀) - (1 / 100) / (Real.sqrt k * σ₀)
          - (1 / 200) / (Real.sqrt k * σ₀) - (1 / 200) / (Real.sqrt k * σ₀) := by ring
    linarith
  have hpi8 : 2 * Real.pi ≤ 10 := by linarith [Real.pi_lt_four]
  calc
    1 / (1000 * Real.sqrt k * σ₀)
        = (1 / 10) * ((1 / 100) / (Real.sqrt k * σ₀)) := by ring
    _ ≤ (1 / (2 * Real.pi)) * ((1 / 100) / (Real.sqrt k * σ₀)) :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hpi8) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * _ :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- **Ready-to-Use Uniform Upper LCLT for `deleteAtomPMF` (Theorem 1.3(2)):**
For ALL `k ≥ 1` and ALL `m : ℕ`:
`sumProb M k (deleteAtomPMF (tiltedPMF M ν q) aStar) m ≤ 10 ^ 7 / (√k * σ₀) + (3 / 4) ^ k`. -/
theorem deleteAtomPMF_tilted_lclt_upper {M k a₀ aStar : ℕ} {ν q : ℝ}
    (hk : 1 ≤ k) (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ M) (haStar_le : aStar ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt q⌋₊ + 1 ≤ M)
    (haStar_far : a₀ + ⌊1 / Real.sqrt q / 20⌋₊ < aStar)
    (hwas_le : tiltedPMF M ν q aStar ≤ 1 / 20)
    (m : ℕ) :
    sumProb M k (deleteAtomPMF (tiltedPMF M ν q) aStar) m
      ≤ (10 : ℝ) ^ 7 / (Real.sqrt k * (1 / Real.sqrt q)) + (3 / 4 : ℝ) ^ k := by
  set σ₀ := 1 / Real.sqrt q
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hθ_le : 45 / σ₀ ≤ Real.pi := by
    have h1 : 45 / σ₀ ≤ 45 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hσ₀_ge100
    linarith [Real.pi_gt_three]
  have hcf := tiltedPMF_charFn_bounds hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi
  have hmid : ∀ θ : ℝ, |θ| ≤ 45 / σ₀ →
      ‖charFn M (deleteAtomPMF (tiltedPMF M ν q) aStar) θ‖
        ≤ Real.exp (-(1 / (10 : ℝ) ^ 14) * θ ^ 2 * σ₀ ^ 2) := fun θ hθ =>
    deleteAtomPMF_tilted_charFn_mid_le hν hq0 hq1 ha₀_le haStar_le hinc hdec
      ha₀_lo ha₀_hi haStar_far hwas_le hθ
  have hhi : ∀ θ : ℝ, 45 / σ₀ ≤ |θ| → |θ| ≤ Real.pi →
      ‖charFn M (deleteAtomPMF (tiltedPMF M ν q) aStar) θ‖ ≤ 3 / 4 := fun θ h1 h2 =>
    deleteAtomPMF_charFn_high_le (tiltedPMF_nonneg M hν q aStar) hwas_le (hcf.1 θ h1 h2)
  have hu := uniform_lclt_upper (σ₀ := σ₀) (θ_hi := 45 / σ₀) (c_mid := 1 / (10 : ℝ) ^ 14)
    hk hσ₀_pos (by positivity) hθ_le (by positivity) hmid hhi m
  refine le_trans hu (add_le_add ?_ le_rfl)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsq_split : Real.sqrt (1 / (10 : ℝ) ^ 14 * (k : ℝ)) = Real.sqrt (1 / (10 : ℝ) ^ 14) * Real.sqrt k :=
    Real.sqrt_mul (by positivity) (k : ℝ)
  have hsq_c : (1 / (10 : ℝ) ^ 7) ≤ Real.sqrt (1 / (10 : ℝ) ^ 14) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    norm_num
  have hden_ge : 2 * Real.pi * Real.sqrt (1 / (10 : ℝ) ^ 14 * (k : ℝ)) * σ₀
      ≥ 3 / (10 : ℝ) ^ 7 * (Real.sqrt k * σ₀) := by
    rw [hsq_split]
    have hpi : 3 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    have h1 : 3 * (1 / (10 : ℝ) ^ 7) ≤ (2 * Real.pi) * Real.sqrt (1 / (10 : ℝ) ^ 14) :=
      mul_le_mul hpi hsq_c (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos hsk_pos hσ₀_pos).le
    linarith
  have hden_pos : 0 < 3 / (10 : ℝ) ^ 7 * (Real.sqrt k * σ₀) := by positivity
  calc
    3 / (2 * Real.pi * Real.sqrt (1 / (10 : ℝ) ^ 14 * (k : ℝ)) * σ₀)
        ≤ 3 / (3 / (10 : ℝ) ^ 7 * (Real.sqrt k * σ₀)) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge
    _ = (10 : ℝ) ^ 7 / (Real.sqrt k * σ₀) := by
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hk_pos), ne_of_gt hσ₀_pos]

end ChiGnpE2E
