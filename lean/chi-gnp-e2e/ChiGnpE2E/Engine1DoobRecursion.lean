module

public import ChiGnpE2E.Engine1DoobDP
public import ChiGnpE2E.TiltedLocalCLT

/-!
# Engine 1: 1D Fourier Minor-Arc, 3rd-Order Major-Arc, and Backward Doob DP Recursion

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module closes the remaining analytic & inductive pillars of Engine 1
(Paper 13, Lemmas 3.4–3.5 & Theorem 3.6) on `n^{-2/3} (ln n)^2 ≤ p(n) ≤ n^{-0.14}`:

1. **Part 1 — Exact 1D Fourier Inversion, Stirling Peak Lower Bound, and Uniform Minor-Arc Decay**
   (`indepSumProb_eq_centered_fourier_integral`, `indepSumProb_le_subset_fourier_norm_integral`,
   `binomPMF_peak_lower_stirling`, `binomCharFn_norm_le`, `tilted_colCharFn_norm_le`,
   `engine1_minor_arc_decay`).
2. **Part 2 — Single-Column Tilted Moments, Variance Shift, and 3rd-Order Major-Arc Ratio**
   (pure `Complex.exp` telescoping, zero `Complex.log`, zero `u`-interpolation).
3. **Part 3 — Sequential Row-Exposure Bridge & Master Backward Doob DP Recursion**
   (`tableExp`, `perm_overlap_prod_eq_tableExp`, `engine1_doob_dp_bound`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

@[expose] public section

open Finset BigOperators Real Complex MeasureTheory

namespace ChiGnpE2E

/-! ### Part 1: Exact 1D Fourier Inversion, Stirling Peak Lower Bound, & Uniform Minor-Arc Decay -/

/-- Characteristic function of a distribution `p` supported on `{0, ..., b}`. -/
public noncomputable def colCharFn (b : ℕ) (p : ℕ → ℝ) (θ : ℝ) : ℂ :=
  ∑ r ∈ range (b + 1), (p r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (r : ℂ))

/-- Centered characteristic function of `p` shifted by `μ : ℝ`. -/
public noncomputable def colCharFnCent (b : ℕ) (p : ℕ → ℝ) (μ θ : ℝ) : ℂ :=
  ∑ r ∈ range (b + 1), (p r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (((r : ℝ) - μ : ℝ) : ℂ))

theorem colCharFn_continuous (b : ℕ) (p : ℕ → ℝ) : Continuous (colCharFn b p) := by
  unfold colCharFn; fun_prop

theorem colCharFnCent_continuous (b : ℕ) (p : ℕ → ℝ) (μ : ℝ) : Continuous (colCharFnCent b p μ) := by
  unfold colCharFnCent; fun_prop

theorem colCharFnCent_eq_mul (b : ℕ) (p : ℕ → ℝ) (μ θ : ℝ) :
    colCharFnCent b p μ θ = colCharFn b p θ * Complex.exp (-Complex.I * (θ : ℂ) * (μ : ℂ)) := by
  unfold colCharFnCent colCharFn
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_assoc (p r : ℂ), ← Complex.exp_add]
  congr 2; push_cast; ring

theorem norm_colCharFnCent_eq (b : ℕ) (p : ℕ → ℝ) (μ θ : ℝ) :
    ‖colCharFnCent b p μ θ‖ = ‖colCharFn b p θ‖ := by
  rw [colCharFnCent_eq_mul, norm_mul]
  have h1 : ‖Complex.exp (-Complex.I * (θ : ℂ) * (μ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (θ : ℂ) * (μ : ℂ) = ((-(θ * μ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  rw [h1, mul_one]

theorem colCharFn_norm_le_one {b : ℕ} {p : ℕ → ℝ}
    (hp_nn : ∀ r ∈ range (b + 1), 0 ≤ p r) (hp_sum : ∑ r ∈ range (b + 1), p r = 1) (θ : ℝ) :
    ‖colCharFn b p θ‖ ≤ 1 := by
  unfold colCharFn
  calc
    ‖∑ r ∈ range (b + 1), (p r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (r : ℂ))‖
        ≤ ∑ r ∈ range (b + 1), ‖(p r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (r : ℂ))‖ :=
          norm_sum_le _ _
    _ = ∑ r ∈ range (b + 1), p r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn r hr),
              show Complex.I * (θ : ℂ) * (r : ℂ) = (((θ * (r : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := hp_sum

/-- Product of finite sums equals sum over `Fintype.piFinset`. -/
private lemma prod_sum_piFinset_aux {k : ℕ} (t : Fin k → Finset ℕ) (f : Fin k → ℕ → ℂ) :
    ∏ j : Fin k, ∑ r ∈ t j, f j r = ∑ m ∈ Fintype.piFinset t, ∏ j : Fin k, f j (m j) := by
  have h1 : ∏ j : Fin k, ∑ r ∈ t j, f j r = ∏ j : Fin k, ∑ r : {x // x ∈ t j}, f j r.1 :=
    Finset.prod_congr rfl fun j _ => (Finset.sum_coe_sort (t j) (f j)).symm
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_bij (fun g _ j => (g j).1) ?_ ?_ ?_ ?_
  · intro g _; exact Fintype.mem_piFinset.mpr fun j => (g j).2
  · intro g₁ _ g₂ _ h
    funext j
    exact Subtype.ext (congrFun h j)
  · intro m hm
    refine ⟨fun j => ⟨m j, Fintype.mem_piFinset.mp hm j⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- Exact Discrete Fourier Inversion for a sum of independent non-identically distributed variables
supported on `{0, ..., b_j}`:
`P(∑_j X_j = a) = (1 / (2 π)) ∫_{-π}^{π} (∏_j φ_j(θ)) e^{-i θ a} dθ`. -/
public theorem indepSumProb_eq_fourier_integral {k : ℕ} (b : Fin k → ℕ) (p : Fin k → ℕ → ℝ) (a : ℕ) :
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = a)
    ((∑ m ∈ slice, ∏ j : Fin k, p j (m j) : ℝ) : ℂ)
      = (1 / ((2 * Real.pi : ℝ) : ℂ))
          * ∫ θ in (-Real.pi)..Real.pi,
              (∏ j : Fin k, colCharFn (b j) (p j) θ) * Complex.exp (-Complex.I * (θ : ℂ) * (a : ℂ)) := by
  intro box slice
  have hexpand : ∀ θ : ℝ,
      (∏ j : Fin k, colCharFn (b j) (p j) θ) * Complex.exp (-Complex.I * (θ : ℂ) * (a : ℂ))
        = ∑ m ∈ box,
            (∏ j : Fin k, (p j (m j) : ℂ))
              * Complex.exp (Complex.I * (θ : ℂ) * ((((∑ j : Fin k, m j : ℕ) : ℤ) - (a : ℤ) : ℤ) : ℂ)) := by
    intro θ
    have hprod : ∏ j : Fin k, colCharFn (b j) (p j) θ
        = ∑ m ∈ box, (∏ j : Fin k, (p j (m j) : ℂ))
            * Complex.exp (Complex.I * (θ : ℂ) * ((∑ j : Fin k, m j : ℕ) : ℂ)) := by
      unfold colCharFn
      rw [prod_sum_piFinset_aux]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum]
      congr 2; push_cast; rfl
    rw [hprod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hint_sum : ∀ S : Finset (Fin k → ℕ),
      ∫ θ in (-Real.pi)..Real.pi,
          ∑ m ∈ S, (∏ j : Fin k, (p j (m j) : ℂ))
            * Complex.exp (Complex.I * (θ : ℂ) * ((((∑ j : Fin k, m j : ℕ) : ℤ) - (a : ℤ) : ℤ) : ℂ))
        = ∑ m ∈ S, ∫ θ in (-Real.pi)..Real.pi,
            (∏ j : Fin k, (p j (m j) : ℂ))
              * Complex.exp (Complex.I * (θ : ℂ) * ((((∑ j : Fin k, m j : ℕ) : ℤ) - (a : ℤ) : ℤ) : ℂ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert m S hm ih =>
      simp_rw [Finset.sum_insert hm]
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ : ℝ =>
          (∏ j : Fin k, (p j (m j) : ℂ))
            * Complex.exp (Complex.I * (θ : ℂ) * ((((∑ j : Fin k, m j : ℕ) : ℤ) - (a : ℤ) : ℤ) : ℂ))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ =>
          ∑ m' ∈ S, (∏ j : Fin k, (p j (m' j) : ℂ))
            * Complex.exp (Complex.I * (θ : ℂ) * ((((∑ j : Fin k, m' j : ℕ) : ℤ) - (a : ℤ) : ℤ) : ℂ))).intervalIntegrable _ _),
        ih]
  simp_rw [hexpand]
  rw [hint_sum box]
  simp_rw [intervalIntegral.integral_const_mul, integral_cexp_I_mul_int]
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  rw [Finset.mul_sum]
  have hfilt : ∑ m ∈ box,
      (1 / ((2 * Real.pi : ℝ) : ℂ))
        * ((∏ j : Fin k, (p j (m j) : ℂ))
            * (if (((∑ j : Fin k, m j : ℕ) : ℤ) - (a : ℤ)) = 0 then (2 * (Real.pi : ℂ)) else 0))
      = ∑ m ∈ slice, ∏ j : Fin k, (p j (m j) : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hsum : ∑ j : Fin k, m j = a
    · have hif : (if (((∑ j : Fin k, m j : ℕ) : ℤ) - (a : ℤ)) = 0 then (2 * (Real.pi : ℂ)) else 0)
          = 2 * (Real.pi : ℂ) := by
        rw [hsum, sub_self]; simp
      rw [hif, Complex.ofReal_mul, Complex.ofReal_ofNat]
      simp only [hsum, ↓reduceIte]
      field_simp [h2pi_ne]
    · have hz : (((∑ j : Fin k, m j : ℕ) : ℤ) - (a : ℤ)) ≠ 0 := by omega
      simp only [hsum, hz, ↓reduceIte, mul_zero]
  rw [hfilt]
  push_cast; rfl

/-- Centered Fourier inversion when `∑ j, μ j = a`:
`P(∑_j X_j = a) = (1 / (2 π)) ∫_{-π}^{π} ∏_j φ_cent_j(θ) dθ`. -/
public theorem indepSumProb_eq_centered_fourier_integral {k : ℕ} (b : Fin k → ℕ)
    (p : Fin k → ℕ → ℝ) (μ : Fin k → ℝ) (a : ℕ) (hμ : ∑ j : Fin k, μ j = (a : ℝ)) :
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = a)
    ((∑ m ∈ slice, ∏ j : Fin k, p j (m j) : ℝ) : ℂ)
      = (1 / ((2 * Real.pi : ℝ) : ℂ))
          * ∫ θ in (-Real.pi)..Real.pi, ∏ j : Fin k, colCharFnCent (b j) (p j) (μ j) θ := by
  intro box slice
  rw [indepSumProb_eq_fourier_integral b p a]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hprod : ∏ j : Fin k, colCharFnCent (b j) (p j) (μ j) θ
      = (∏ j : Fin k, colCharFn (b j) (p j) θ)
          * Complex.exp (-Complex.I * (θ : ℂ) * (a : ℂ)) := by
    simp_rw [colCharFnCent_eq_mul, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    have hμC : ∑ j : Fin k, (μ j : ℂ) = (a : ℂ) := by exact_mod_cast hμ
    rw [hμC]
  exact hprod.symm

/-- Subset Fourier norm upper bound (used in Case B' with `J = J_≤`):
for any `J ⊆ univ`, `P(∑_j X_j = a) ≤ (1 / (2 π)) ∫_{-π}^{π} ∏_{j ∈ J} ‖φ_j(θ)‖ dθ`. -/
public theorem indepSumProb_le_subset_fourier_norm_integral {k : ℕ} (b : Fin k → ℕ)
    (p : Fin k → ℕ → ℝ) (a : ℕ) (J : Finset (Fin k))
    (hp_nn : ∀ j, ∀ r ∈ range (b j + 1), 0 ≤ p j r)
    (hp_sum : ∀ j, ∑ r ∈ range (b j + 1), p j r = 1) :
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = a)
    ∑ m ∈ slice, ∏ j : Fin k, p j (m j)
      ≤ (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, ∏ j ∈ J, ‖colCharFn (b j) (p j) θ‖ := by
  intro box slice
  have hnn : 0 ≤ ∑ m ∈ slice, ∏ j : Fin k, p j (m j) := by
    refine Finset.sum_nonneg fun m hm => Finset.prod_nonneg fun j _ => ?_
    exact hp_nn j (m j) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1 j)
  have hEq := indepSumProb_eq_fourier_integral b p a
  have hnorm : ∑ m ∈ slice, ∏ j : Fin k, p j (m j)
      = ‖((∑ m ∈ slice, ∏ j : Fin k, p j (m j) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [hnorm, hEq, norm_mul]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1norm : ‖(1 / ((2 * Real.pi : ℝ) : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi_pos, one_div]
  rw [h1norm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_le : ‖∫ θ in (-Real.pi)..Real.pi,
      (∏ j : Fin k, colCharFn (b j) (p j) θ) * Complex.exp (-Complex.I * (θ : ℂ) * (a : ℂ))‖
      ≤ ∫ θ in (-Real.pi)..Real.pi,
          ‖(∏ j : Fin k, colCharFn (b j) (p j) θ) * Complex.exp (-Complex.I * (θ : ℂ) * (a : ℂ))‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
  refine le_trans hint_le ?_
  refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) ?_ ?_ ?_
  · have hc : Continuous (fun θ : ℝ =>
        ‖(∏ j : Fin k, colCharFn (b j) (p j) θ) * Complex.exp (-Complex.I * (θ : ℂ) * (a : ℂ))‖) := by
      have h1 : Continuous (fun θ : ℝ => ∏ j : Fin k, colCharFn (b j) (p j) θ) := by
        unfold colCharFn; fun_prop
      fun_prop
    exact hc.intervalIntegrable _ _
  · have hc : Continuous (fun θ : ℝ => ∏ j ∈ J, ‖colCharFn (b j) (p j) θ‖) := by
      unfold colCharFn; fun_prop
    exact hc.intervalIntegrable _ _
  · intro θ _
    rw [norm_mul, norm_prod,
        show -Complex.I * (θ : ℂ) * (a : ℂ) = ((-(θ * (a : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsplit : ∏ j : Fin k, ‖colCharFn (b j) (p j) θ‖
        = (∏ j ∈ J, ‖colCharFn (b j) (p j) θ‖) * (∏ j ∈ Jᶜ, ‖colCharFn (b j) (p j) θ‖) := by
      rw [← Finset.prod_mul_prod_compl J]
    rw [hsplit]
    have hcompl_le1 : ∏ j ∈ Jᶜ, ‖colCharFn (b j) (p j) θ‖ ≤ 1 := by
      calc ∏ j ∈ Jᶜ, ‖colCharFn (b j) (p j) θ‖
          ≤ ∏ _j ∈ Jᶜ, (1 : ℝ) := by
            gcongr with j _
            exact colCharFn_norm_le_one (hp_nn j) (hp_sum j) θ
        _ = 1 := Finset.prod_const_one
    have hJ_nn : 0 ≤ ∏ j ∈ J, ‖colCharFn (b j) (p j) θ‖ :=
      Finset.prod_nonneg fun j _ => norm_nonneg _
    nlinarith only [hcompl_le1, hJ_nn]

/-- Exact Robbins/Stirling lower bound on the Binomial peak `binomPMF n (a / n) a`:
`binomPMF n (a / n) a ≥ (1 / √(2 π Σ)) * exp(-(1/(12 a) + 1/(12 (n - a))))`,
where `Σ = a * (1 - a / n)`. -/
public theorem binomPMF_peak_lower_stirling {n a : ℕ} (ha1 : 1 ≤ a) (han : a < n) :
    let x : ℝ := (a : ℝ) / (n : ℝ)
    let Svar : ℝ := (a : ℝ) * (1 - x)
    (1 / Real.sqrt (2 * Real.pi * Svar)) * Real.exp (-(1 / (12 * (a : ℝ)) + 1 / (12 * ((n - a : ℕ) : ℝ))))
      ≤ binomPMF n x a := by
  intro x Svar
  have hn1 : 1 ≤ n := by omega
  have hna1 : 1 ≤ n - a := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hna_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by positivity
  have h1x_eq : 1 - x = ((n - a : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [x]; rw [Nat.cast_sub han.le]; field_simp [hn_pos.ne']
  have hSvar_eq : Svar = (a : ℝ) * ((n - a : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [Svar]; rw [h1x_eq]; ring
  have hSvar_pos : 0 < Svar := by rw [hSvar_eq]; positivity
  -- Stirling lower bound on `n!` and Robbins upper bounds on `a!` and `(n - a)!`:
  have hst_n : Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) :=
    Stirling.le_factorial_stirling n
  have hrob_a : (a.factorial : ℝ) ≤ Real.sqrt (2 * Real.pi * (a : ℝ)) * ((a : ℝ) / Real.exp 1) ^ a * Real.exp (1 / (12 * (a : ℝ))) := by
    have h := factorial_le_robbins ha1
    linarith only [h, show Real.exp (1 / (12 * (a : ℝ))) * Real.sqrt (2 * Real.pi * (a : ℝ)) * ((a : ℝ) / Real.exp 1) ^ a
        = Real.sqrt (2 * Real.pi * (a : ℝ)) * ((a : ℝ) / Real.exp 1) ^ a * Real.exp (1 / (12 * (a : ℝ))) by ring]
  have hrob_na : ((n - a).factorial : ℝ)
      ≤ Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ)) * (((n - a : ℕ) : ℝ) / Real.exp 1) ^ (n - a)
          * Real.exp (1 / (12 * ((n - a : ℕ) : ℝ))) := by
    have h := factorial_le_robbins hna1
    linarith only [h, show Real.exp (1 / (12 * ((n - a : ℕ) : ℝ))) * Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ)) * (((n - a : ℕ) : ℝ) / Real.exp 1) ^ (n - a)
        = Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ)) * (((n - a : ℕ) : ℝ) / Real.exp 1) ^ (n - a) * Real.exp (1 / (12 * ((n - a : ℕ) : ℝ))) by ring]
  -- Express `binomPMF n x a` in terms of factorials:
  have hch_eq : (n.choose a : ℝ) = (n.factorial : ℝ) / ((a.factorial : ℝ) * ((n - a).factorial : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial han.le
    have hR : (n.choose a : ℝ) * (a.factorial : ℝ) * ((n - a).factorial : ℝ) = (n.factorial : ℝ) := by exact_mod_cast h
    have hden_ne : (a.factorial : ℝ) * ((n - a).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hden_ne]; linarith only [hR]
  have hpmf_eq : binomPMF n x a
      = ((n.factorial : ℝ) / ((n : ℝ) / Real.exp 1) ^ n)
          / (((a.factorial : ℝ) / ((a : ℝ) / Real.exp 1) ^ a)
              * (((n - a).factorial : ℝ) / (((n - a : ℕ) : ℝ) / Real.exp 1) ^ (n - a))) := by
    unfold binomPMF
    rw [hch_eq, h1x_eq]
    dsimp only [x]
    have hexp_split : (Real.exp 1) ^ n = (Real.exp 1) ^ a * (Real.exp 1) ^ (n - a) := by
      rw [← pow_add, Nat.add_sub_of_le han.le]
    have hn_split : (n : ℝ) ^ n = (n : ℝ) ^ a * (n : ℝ) ^ (n - a) := by
      rw [← pow_add, Nat.add_sub_of_le han.le]
    rw [div_pow, div_pow, div_pow, div_pow, div_pow, hexp_split, hn_split]
    have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((n - a).factorial : ℝ) ≠ 0 := by positivity
    have h3 : (n : ℝ) ^ a ≠ 0 := by positivity
    have h4 : (n : ℝ) ^ (n - a) ≠ 0 := by positivity
    have h5 : (a : ℝ) ^ a ≠ 0 := by positivity
    have h6 : ((n - a : ℕ) : ℝ) ^ (n - a) ≠ 0 := by positivity
    have h7 : (Real.exp 1) ^ a ≠ 0 := by positivity
    have h8 : (Real.exp 1) ^ (n - a) ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4, h5, h6, h7, h8]
  rw [hpmf_eq]
  have hnum_ge : Real.sqrt (2 * Real.pi * (n : ℝ)) ≤ (n.factorial : ℝ) / ((n : ℝ) / Real.exp 1) ^ n := by
    rw [le_div_iff₀ (by positivity)]; exact hst_n
  have hden_a : (a.factorial : ℝ) / ((a : ℝ) / Real.exp 1) ^ a
      ≤ Real.sqrt (2 * Real.pi * (a : ℝ)) * Real.exp (1 / (12 * (a : ℝ))) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hrob_a, show Real.sqrt (2 * Real.pi * (a : ℝ)) * Real.exp (1 / (12 * (a : ℝ))) * ((a : ℝ) / Real.exp 1) ^ a
        = Real.sqrt (2 * Real.pi * (a : ℝ)) * ((a : ℝ) / Real.exp 1) ^ a * Real.exp (1 / (12 * (a : ℝ))) by ring]
  have hden_na : ((n - a).factorial : ℝ) / (((n - a : ℕ) : ℝ) / Real.exp 1) ^ (n - a)
      ≤ Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ)) * Real.exp (1 / (12 * ((n - a : ℕ) : ℝ))) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hrob_na, show Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ)) * Real.exp (1 / (12 * ((n - a : ℕ) : ℝ)))
          * (((n - a : ℕ) : ℝ) / Real.exp 1) ^ (n - a)
        = Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ)) * (((n - a : ℕ) : ℝ) / Real.exp 1) ^ (n - a)
          * Real.exp (1 / (12 * ((n - a : ℕ) : ℝ))) by ring]
  have hden_prod : ((a.factorial : ℝ) / ((a : ℝ) / Real.exp 1) ^ a)
        * (((n - a).factorial : ℝ) / (((n - a : ℕ) : ℝ) / Real.exp 1) ^ (n - a))
      ≤ Real.sqrt (2 * Real.pi * (a : ℝ)) * Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ))
          * Real.exp (1 / (12 * (a : ℝ)) + 1 / (12 * ((n - a : ℕ) : ℝ))) := by
    have h1 := mul_le_mul hden_a hden_na (by positivity) (by positivity)
    rw [Real.exp_add]
    linarith only [h1, show Real.sqrt (2 * Real.pi * (a : ℝ)) * Real.exp (1 / (12 * (a : ℝ)))
          * (Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ)) * Real.exp (1 / (12 * ((n - a : ℕ) : ℝ))))
        = Real.sqrt (2 * Real.pi * (a : ℝ)) * Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ))
          * (Real.exp (1 / (12 * (a : ℝ))) * Real.exp (1 / (12 * ((n - a : ℕ) : ℝ)))) by ring]
  have hsqrt_id : Real.sqrt (2 * Real.pi * (n : ℝ))
      / (Real.sqrt (2 * Real.pi * (a : ℝ)) * Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ)))
      = 1 / Real.sqrt (2 * Real.pi * Svar) := by
    rw [hSvar_eq]
    have hsq : (Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.sqrt (2 * Real.pi * ((a : ℝ) * ((n - a : ℕ) : ℝ) / (n : ℝ)))) ^ 2
        = (Real.sqrt (2 * Real.pi * (a : ℝ)) * Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne']
    have hpos1 : 0 < Real.sqrt (2 * Real.pi * (a : ℝ)) * Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ)) := by positivity
    have hpos2 : 0 < Real.sqrt (2 * Real.pi * ((a : ℝ) * ((n - a : ℕ) : ℝ) / (n : ℝ))) := by positivity
    have heq_mul : Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.sqrt (2 * Real.pi * ((a : ℝ) * ((n - a : ℕ) : ℝ) / (n : ℝ)))
        = Real.sqrt (2 * Real.pi * (a : ℝ)) * Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ)) :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    rw [div_eq_div_iff hpos1.ne' hpos2.ne', one_mul]; exact heq_mul
  have hfrac : Real.sqrt (2 * Real.pi * (n : ℝ))
        / (Real.sqrt (2 * Real.pi * (a : ℝ)) * Real.sqrt (2 * Real.pi * ((n - a : ℕ) : ℝ))
            * Real.exp (1 / (12 * (a : ℝ)) + 1 / (12 * ((n - a : ℕ) : ℝ))))
      ≤ ((n.factorial : ℝ) / ((n : ℝ) / Real.exp 1) ^ n)
          / (((a.factorial : ℝ) / ((a : ℝ) / Real.exp 1) ^ a)
              * (((n - a).factorial : ℝ) / (((n - a : ℕ) : ℝ) / Real.exp 1) ^ (n - a))) :=
    div_le_div₀ (by positivity) hnum_ge (by positivity) hden_prod
  refine le_trans ?_ hfrac
  rw [Real.exp_neg, ← div_eq_mul_inv, ← hsqrt_id, div_div]

/-- Simple corollaries of `binomPMF_peak_lower_stirling` for Top Rows / Case A and Bottom Rows. -/
public theorem binomPMF_peak_lower_simple {n a : ℕ} (ha1 : 1 ≤ a) (han : a < n) :
    let x : ℝ := (a : ℝ) / (n : ℝ)
    let Svar : ℝ := (a : ℝ) * (1 - x)
    Real.exp (-(1 / 2 * Real.log (2 * Real.pi * (a : ℝ)) + 1)) ≤ binomPMF n x a
    ∧ (1 / (3 * Real.sqrt Svar)) ≤ binomPMF n x a := by
  intro x Svar
  have hst := binomPMF_peak_lower_stirling ha1 han
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have hna_ge1 : (1 : ℝ) ≤ ((n - a : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - a by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1x_le : 1 - x ≤ 1 := by
    dsimp only [x]
    have hnn : 0 ≤ (a : ℝ) / (n : ℝ) := by positivity
    linarith only [hnn]
  have h1x_pos : 0 < 1 - x := by
    dsimp only [x]; rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast han
  have hSvar_pos : 0 < Svar := mul_pos (by positivity) h1x_pos
  have hSvar_le_a : Svar ≤ (a : ℝ) := by dsimp only [Svar]; nlinarith only [h1x_le, ha_ge1]
  have herr_le : 1 / (12 * (a : ℝ)) + 1 / (12 * ((n - a : ℕ) : ℝ)) ≤ 1 / 6 := by
    have h1 : 1 / (12 * (a : ℝ)) ≤ 1 / 12 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha_ge1]
    have h2 : 1 / (12 * ((n - a : ℕ) : ℝ)) ≤ 1 / 12 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hna_ge1]
    linarith only [h1, h2]
  constructor
  · have hlog_eq : Real.exp (-(1 / 2 * Real.log (2 * Real.pi * (a : ℝ)) + 1))
        = (1 / Real.sqrt (2 * Real.pi * (a : ℝ))) * Real.exp (-1) := by
      rw [neg_add, Real.exp_add, Real.exp_neg]
      have hpos : 0 < 2 * Real.pi * (a : ℝ) := by positivity
      have hsq : Real.exp (1 / 2 * Real.log (2 * Real.pi * (a : ℝ))) = Real.sqrt (2 * Real.pi * (a : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]; ring_nf
      rw [hsq, one_div]
    rw [hlog_eq]
    have h1 : 1 / Real.sqrt (2 * Real.pi * (a : ℝ)) ≤ 1 / Real.sqrt (2 * Real.pi * Svar) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hSvar_le_a (by positivity)))
    have h2 : Real.exp (-1) ≤ Real.exp (-(1 / (12 * (a : ℝ)) + 1 / (12 * ((n - a : ℕ) : ℝ)))) :=
      Real.exp_le_exp.mpr (by linarith only [herr_le])
    exact le_trans (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)) hst
  · have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have he16 : Real.exp (1 / 6 : ℝ) ≤ 1.195 := by
      have h := abs_exp_sub_one_sub_le (u := 1 / 6) (by norm_num)
      have h2 := (abs_le.mp h).2; norm_num at h2; linarith only [h2]
    have hprod_le3 : Real.sqrt (2 * Real.pi) * Real.exp (1 / 6 : ℝ) ≤ 3 := by
      have hsq : (Real.sqrt (2 * Real.pi) * Real.exp (1 / 6 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h1 : Real.exp (1 / 6 : ℝ) ^ 2 ≤ 1.195 ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le he16 2
        nlinarith only [hpi, h1, Real.pi_pos]
      nlinarith only [hsq, Real.sqrt_nonneg (2 * Real.pi), Real.exp_pos (1 / 6 : ℝ)]
    have hsqrt_split : Real.sqrt (2 * Real.pi * Svar) = Real.sqrt (2 * Real.pi) * Real.sqrt Svar :=
      Real.sqrt_mul (by positivity) Svar
    have hstep1 : 1 / (3 * Real.sqrt Svar) ≤ (1 / Real.sqrt (2 * Real.pi * Svar)) * Real.exp (-(1 / 6 : ℝ)) := by
      rw [hsqrt_split, Real.exp_neg, ← div_eq_mul_inv, div_div,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
      have hmul := mul_le_mul_of_nonneg_right hprod_le3 (Real.sqrt_nonneg Svar)
      linarith only [hmul, show Real.sqrt (2 * Real.pi) * Real.sqrt Svar * Real.exp (1 / 6 : ℝ)
          = Real.sqrt (2 * Real.pi) * Real.exp (1 / 6 : ℝ) * Real.sqrt Svar by ring]
    have hstep2 : (1 / Real.sqrt (2 * Real.pi * Svar)) * Real.exp (-(1 / 6 : ℝ))
        ≤ (1 / Real.sqrt (2 * Real.pi * Svar)) * Real.exp (-(1 / (12 * (a : ℝ)) + 1 / (12 * ((n - a : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [herr_le])) (by positivity)
    exact le_trans (le_trans hstep1 hstep2) hst

/-- Exact Binomial characteristic function: `φ_{Bin(b, x)}(θ) = ((1 - x) + x e^{i θ})^b`. -/
public theorem binomCharFn_eq_pow (b : ℕ) (x θ : ℝ) :
    colCharFn b (binomPMF b x) θ = (((1 - x : ℝ) : ℂ) + (x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ b := by
  unfold colCharFn binomPMF
  rw [add_comm ((1 - x : ℝ) : ℂ), add_pow]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hexp : (Complex.exp (Complex.I * (θ : ℂ))) ^ r = Complex.exp (Complex.I * (θ : ℂ) * (r : ℂ)) := by
    rw [← Complex.exp_natCast_mul]; congr 1; ring
  rw [mul_pow, hexp]
  push_cast; ring

/-- Exact Binomial characteristic function norm bound for ALL `|θ| ≤ π`:
`‖φ_{Bin(b, x)}(θ)‖ ≤ exp(-(2 / π^2) * b * x * (1 - x) * θ^2)`. -/
public theorem binomCharFn_norm_le (b : ℕ) {x θ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hθ : |θ| ≤ Real.pi) :
    ‖colCharFn b (binomPMF b x) θ‖ ≤ Real.exp (-(2 / Real.pi ^ 2) * ((b : ℝ) * x * (1 - x)) * θ ^ 2) := by
  rw [binomCharFn_eq_pow, norm_pow]
  -- Compute `‖(1 - x) + x e^{i θ}‖^2 = 1 - 4 x (1 - x) sin^2(θ/2)`:
  set z : ℂ := ((1 - x : ℝ) : ℂ) + (x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hz_re : z.re = (1 - x) + x * Real.cos θ := by
    dsimp only [z]
    simp [Complex.add_re, Complex.mul_re, mul_comm (Complex.I) (θ : ℂ), Complex.exp_ofReal_mul_I_re]
  have hz_im : z.im = x * Real.sin θ := by
    dsimp only [z]
    simp [Complex.add_im, Complex.mul_im, mul_comm (Complex.I) (θ : ℂ), Complex.exp_ofReal_mul_I_im]
  have hnorm_sq : ‖z‖ ^ 2 = 1 - 4 * x * (1 - x) * Real.sin (θ / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h; nlinarith
    have hsc := Real.sin_sq_add_cos_sq θ
    calc (1 - x + x * Real.cos θ) * (1 - x + x * Real.cos θ) + x * Real.sin θ * (x * Real.sin θ)
        = (1 - x) ^ 2 + 2 * x * (1 - x) * Real.cos θ + x ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = (1 - x) ^ 2 + 2 * x * (1 - x) * (1 - 2 * Real.sin (θ / 2) ^ 2) + x ^ 2 * 1 := by rw [hsc, hcos]
      _ = 1 - 4 * x * (1 - x) * Real.sin (θ / 2) ^ 2 := by ring
  -- Jordan's inequality: `|sin(θ/2)| ≥ |θ| / π`:
  have hsin_ge : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    have h1 := two_div_pi_mul_abs_le_abs_sin (u := θ / 2) (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hθ])
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith only [h1, show 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi by ring]
  have hsin_sq : θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsin_ge 2
    rw [div_pow, sq_abs, sq_abs] at h1; exact h1
  have hnorm_sq_le : ‖z‖ ^ 2 ≤ Real.exp (-(4 / Real.pi ^ 2) * x * (1 - x) * θ ^ 2) := by
    have h1 : ‖z‖ ^ 2 ≤ 1 - 4 * x * (1 - x) * (θ ^ 2 / Real.pi ^ 2) := by
      rw [hnorm_sq]
      have hnn : 0 ≤ 4 * x * (1 - x) := by nlinarith only [hx0, hx1]
      have hmul := mul_le_mul_of_nonneg_left hsin_sq hnn
      linarith only [hmul]
    refine le_trans h1 ?_
    have he := Real.add_one_le_exp (-(4 / Real.pi ^ 2) * x * (1 - x) * θ ^ 2)
    linarith only [he, show 4 * x * (1 - x) * (θ ^ 2 / Real.pi ^ 2) = (4 / Real.pi ^ 2) * x * (1 - x) * θ ^ 2 by ring]
  have hnorm_le : ‖z‖ ≤ Real.exp (-(2 / Real.pi ^ 2) * x * (1 - x) * θ ^ 2) := by
    have hsq2 : (Real.exp (-(2 / Real.pi ^ 2) * x * (1 - x) * θ ^ 2)) ^ 2
        = Real.exp (-(4 / Real.pi ^ 2) * x * (1 - x) * θ ^ 2) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    nlinarith only [hnorm_sq_le, hsq2, norm_nonneg z, Real.exp_pos (-(2 / Real.pi ^ 2) * x * (1 - x) * θ ^ 2)]
  have hpow := pow_le_pow_left₀ (norm_nonneg z) hnorm_le b
  rw [← Real.exp_natCast_mul] at hpow
  refine le_trans hpow (le_of_eq (congrArg Real.exp (by ring)))

/-- Elementary 4th-order cosine upper bound: `cos u ≤ 1 - u^2 / 2 + u^4 / 24` for all `u ∈ ℝ`. -/
private theorem cos_le_one_sub_sq_add_pow4 (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  -- Reduce to `u ≥ 0` by evenness:
  suffices hpos : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    rcases le_total 0 u with hu | hu
    · exact hpos u hu
    · have := hpos (-u) (by linarith)
      rw [Real.cos_neg] at this
      linarith only [this, show (-u) ^ 2 = u ^ 2 by ring, show (-u) ^ 4 = u ^ 4 by ring]
  intro t ht
  -- Chain of 4 trivial `MonotoneOn` derivatives on `[0, ∞)`:
  have hsin_le : ∀ w : ℝ, 0 ≤ w → Real.sin w ≤ w := fun w hw => Real.sin_le hw
  have hcos_ge : ∀ w : ℝ, 0 ≤ w → 1 - w ^ 2 / 2 ≤ Real.cos w := fun w hw => by
    let f : ℝ → ℝ := fun s => Real.cos s - (1 - s ^ 2 / 2)
    have hdf : ∀ s : ℝ, HasDerivAt f (-Real.sin s + s) s := fun s => by
      have h1 := Real.hasDerivAt_cos s
      have h2 : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / 2) (-s) s := by
        convert ((hasDerivAt_pow 2 s).div_const 2).const_sub 1 using 1; ring
      convert h1.sub h2 using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun s => (hdf s).differentiableAt.continuousAt).continuousOn
      (fun s _ => (hdf s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Ici] at hs; rw [(hdf s).deriv]; linarith [hsin_le s hs.le])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
    dsimp only [f] at h0; norm_num at h0; linarith only [h0]
  have hsin_ge : ∀ w : ℝ, 0 ≤ w → w - w ^ 3 / 6 ≤ Real.sin w := fun w hw => by
    let f : ℝ → ℝ := fun s => Real.sin s - (s - s ^ 3 / 6)
    have hdf : ∀ s : ℝ, HasDerivAt f (Real.cos s - (1 - s ^ 2 / 2)) s := fun s => by
      have h1 := Real.hasDerivAt_sin s
      have h2 : HasDerivAt (fun r : ℝ => r - r ^ 3 / 6) (1 - s ^ 2 / 2) s := by
        convert (hasDerivAt_id s).fun_sub ((hasDerivAt_pow 3 s).div_const 6) using 1
        norm_num; ring
      exact h1.sub h2
    have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun s => (hdf s).differentiableAt.continuousAt).continuousOn
      (fun s _ => (hdf s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Ici] at hs; rw [(hdf s).deriv]; linarith [hcos_ge s hs.le])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
    dsimp only [f] at h0; norm_num at h0; linarith only [h0]
  let f : ℝ → ℝ := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s
  have hdf : ∀ s : ℝ, HasDerivAt f (Real.sin s - (s - s ^ 3 / 6)) s := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / 2 + r ^ 4 / 24) (-s + s ^ 3 / 6) s := by
      have ha : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / 2) (-s) s := by
        convert ((hasDerivAt_pow 2 s).div_const 2).const_sub 1 using 1; ring
      have hb : HasDerivAt (fun r : ℝ => r ^ 4 / 24) (s ^ 3 / 6) s := by
        convert (hasDerivAt_pow 4 s).div_const 24 using 1; ring
      exact ha.fun_add hb
    convert h1.sub (Real.hasDerivAt_cos s) using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun s => (hdf s).differentiableAt.continuousAt).continuousOn
    (fun s _ => (hdf s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [interior_Ici] at hs; rw [(hdf s).deriv]; linarith [hsin_ge s hs.le])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  dsimp only [f] at h0; norm_num at h0; linarith only [h0]

/-- Exact double-sum formula for `‖colCharFn b p θ‖^2`:
`‖φ(θ)‖^2 = ∑_{m, m'} p(m) p(m') cos(θ (m - m'))`. -/
theorem colCharFn_sq_norm_eq (b : ℕ) (p : ℕ → ℝ) (θ : ℝ) :
    ‖colCharFn b p θ‖ ^ 2
      = ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m' * Real.cos (θ * ((m : ℝ) - (m' : ℝ))) := by
  unfold colCharFn
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (∑ r ∈ range (b + 1), (p r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (r : ℂ))).re
      = ∑ r ∈ range (b + 1), p r * Real.cos (θ * (r : ℝ)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show Complex.I * (θ : ℂ) * (r : ℂ) = (((θ * (r : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring
  have him : (∑ r ∈ range (b + 1), (p r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (r : ℂ))).im
      = ∑ r ∈ range (b + 1), p r * Real.sin (θ * (r : ℝ)) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show Complex.I * (θ : ℂ) * (r : ℂ) = (((θ * (r : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
    ring
  rw [hre, him, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m' _ => ?_
  have hcos := Real.cos_sub (θ * (m : ℝ)) (θ * (m' : ℝ))
  rw [show θ * (m : ℝ) - θ * (m' : ℝ) = θ * ((m : ℝ) - (m' : ℝ)) by ring] at hcos
  rw [hcos]; ring

/-- **Single-Column Tilted Minor-Arc Decay (Paper 13 Lemma 3.4, Regimes M0/M1/M2):**
For a single column `b : ℕ`, `x_α ∈ [0, 1]`, tilted PMF `p` with pointwise likelihood ratio
`∈ [exp(-1/2), exp(1/2)]` relative to `Bin(b, x_α)`, `∑ |p - Bin| ≤ 1/20000`, and
`σ2 = b * x_α * (1 - x_α) ≤ 24 * ρ` (`ρ ≥ 1000`):
- On `|θ| ≤ 1 / (80 * √(12 * ρ))`: `‖colCharFn b p θ‖ ≤ exp(-(1 / 100000) * σ2 * θ^2)`.
- On `1 / (80 * √(12 * ρ)) ≤ |θ| ≤ π`: `‖colCharFn b p θ‖ ≤ exp(-(1 / (10^10 * ρ)) * σ2)`. -/
public theorem tilted_colCharFn_norm_le {b ρ : ℕ} {x_α θ : ℝ} {p : ℕ → ℝ}
    (hρ : 1000 ≤ ρ)
    (hx0 : 0 ≤ x_α) (hx1 : x_α ≤ 1)
    (hp_lo : ∀ m ∈ range (b + 1), Real.exp (-(1 / 2 : ℝ)) * binomPMF b x_α m ≤ p m)
    (hp_hi : ∀ m ∈ range (b + 1), p m ≤ Real.exp (1 / 2 : ℝ) * binomPMF b x_α m)
    (hp_sum : ∑ m ∈ range (b + 1), p m = 1)
    (hp_tv : ∑ m ∈ range (b + 1), |p m - binomPMF b x_α m| ≤ 1 / 20000)
    (hσ2_le : (b : ℝ) * x_α * (1 - x_α) ≤ 24 * (ρ : ℝ))
    (hθ_pi : |θ| ≤ Real.pi) :
    let σ2 : ℝ := (b : ℝ) * x_α * (1 - x_α)
    let δ0 : ℝ := 1 / (80 * Real.sqrt (12 * (ρ : ℝ)))
    (|θ| ≤ δ0 → ‖colCharFn b p θ‖ ≤ Real.exp (-(1 / 100000) * σ2 * θ ^ 2))
    ∧ (δ0 ≤ |θ| → ‖colCharFn b p θ‖ ≤ Real.exp (-(1 / ((10 ^ 10 : ℝ) * (ρ : ℝ))) * σ2)) := by
  intro σ2 δ0
  have hρ_ge : (1000 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ_ge]
  have hσ2_nn : 0 ≤ σ2 := by
    dsimp only [σ2]
    have h1x_nn : 0 ≤ 1 - x_α := by linarith
    positivity
  have hpmf_nn : ∀ m, 0 ≤ binomPMF b x_α m := fun m => by
    unfold binomPMF
    have h1x : 0 ≤ 1 - x_α := by linarith
    positivity
  have hp_nn : ∀ m ∈ range (b + 1), 0 ≤ p m := fun m hm =>
    le_trans (mul_nonneg (Real.exp_pos _).le (hpmf_nn m)) (hp_lo m hm)
  -- Degenerate case `σ2 = 0` (covers `b = 0`, `x_α = 0`, `x_α = 1`):
  by_cases hσ0 : σ2 = 0
  · rw [hσ0]; simp only [mul_zero, zero_mul, Real.exp_zero]
    exact ⟨fun _ => colCharFn_norm_le_one hp_nn hp_sum θ, fun _ => colCharFn_norm_le_one hp_nn hp_sum θ⟩
  have hσ2_pos : 0 < σ2 := lt_of_le_of_ne hσ2_nn (Ne.symm hσ0)
  have hb_ge1 : 1 ≤ b := by
    by_contra hb0
    have hb_eq : b = 0 := by omega
    subst hb_eq; dsimp only [σ2] at hσ2_pos; simp at hσ2_pos
  have hx_pos : 0 < x_α := by
    by_contra h; have : x_α = 0 := by linarith
    dsimp only [σ2] at hσ2_pos; rw [this] at hσ2_pos; simp at hσ2_pos
  have h1x_pos : 0 < 1 - x_α := by
    by_contra h; have : 1 - x_α = 0 := by linarith
    dsimp only [σ2] at hσ2_pos; rw [this] at hσ2_pos; simp at hσ2_pos
  -- Moment bounds for `p`: `μ_til`, `σ_til^2 ∈ [e^{-1/2} σ2, e^{1/2} σ2]`, and 4th moment:
  set μ_til : ℝ := ∑ m ∈ range (b + 1), p m * (m : ℝ)
  set σ2_til : ℝ := ∑ m ∈ range (b + 1), p m * ((m : ℝ) - μ_til) ^ 2
  have hμ_bin : ∑ m ∈ range (b + 1), binomPMF b x_α m * (m : ℝ) = x_α * (b : ℝ) := by
    have h1 := binom_falling_moment 1 b x_α
    simp only [fallingReal, pow_one, mul_one] at h1
    linarith only [h1, show (b : ℝ) * x_α = x_α * (b : ℝ) by ring]
  have hσ2_til_le : σ2_til ≤ Real.exp (1 / 2 : ℝ) * σ2 := by
    -- Variance minimizes `E_p[(m - c)^2]`, so `σ2_til ≤ E_p[(m - x_α b)^2] ≤ e^{1/2} E_Bin[(m - x_α b)^2] = e^{1/2} σ2`!
    have hmin : σ2_til ≤ ∑ m ∈ range (b + 1), p m * ((m : ℝ) - x_α * (b : ℝ)) ^ 2 := by
      have hid : ∑ m ∈ range (b + 1), p m * ((m : ℝ) - x_α * (b : ℝ)) ^ 2
          = σ2_til + (μ_til - x_α * (b : ℝ)) ^ 2 := by
        dsimp only [σ2_til]
        have h1 : ∀ m ∈ range (b + 1),
            p m * ((m : ℝ) - x_α * (b : ℝ)) ^ 2
              = p m * ((m : ℝ) - μ_til) ^ 2 + 2 * (μ_til - x_α * (b : ℝ)) * (p m * (m : ℝ))
                - 2 * (μ_til - x_α * (b : ℝ)) * μ_til * p m + (μ_til - x_α * (b : ℝ)) ^ 2 * p m :=
          fun m _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum]
        dsimp only [μ_til]; ring
      rw [hid]; linarith only [sq_nonneg (μ_til - x_α * (b : ℝ))]
    refine le_trans hmin ?_
    have h2 : ∑ m ∈ range (b + 1), p m * ((m : ℝ) - x_α * (b : ℝ)) ^ 2
        ≤ Real.exp (1 / 2 : ℝ) * ∑ m ∈ range (b + 1), binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have h3 := mul_le_mul_of_nonneg_right (hp_hi m hm) (sq_nonneg ((m : ℝ) - x_α * (b : ℝ)))
      linarith only [h3, show Real.exp (1 / 2 : ℝ) * binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 2
          = Real.exp (1 / 2 : ℝ) * (binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 2) by ring]
    rw [binom_central_pow_2] at h2; exact h2
  have hσ2_til_ge : Real.exp (-(1 / 2 : ℝ)) * σ2 ≤ σ2_til := by
    -- Symmetrically, `σ2 = E_Bin[(m - x_α b)^2] ≤ E_Bin[(m - μ_til)^2] ≤ e^{1/2} σ2_til`!
    have hmin : σ2 + (μ_til - x_α * (b : ℝ)) ^ 2 = ∑ m ∈ range (b + 1), binomPMF b x_α m * ((m : ℝ) - μ_til) ^ 2 := by
      have h1 : ∀ m ∈ range (b + 1),
          binomPMF b x_α m * ((m : ℝ) - μ_til) ^ 2
            = binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 2
              - 2 * (μ_til - x_α * (b : ℝ)) * (binomPMF b x_α m * (m : ℝ))
              + 2 * (μ_til - x_α * (b : ℝ)) * (x_α * (b : ℝ)) * binomPMF b x_α m
              + (μ_til - x_α * (b : ℝ)) ^ 2 * binomPMF b x_α m := fun m _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, binomPMF_sum_eq_one, hμ_bin, binom_central_pow_2]
      dsimp only [σ2]; ring
    have h2 : Real.exp (-(1 / 2 : ℝ)) * ∑ m ∈ range (b + 1), binomPMF b x_α m * ((m : ℝ) - μ_til) ^ 2 ≤ σ2_til := by
      dsimp only [σ2_til]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have h3 := mul_le_mul_of_nonneg_right (hp_lo m hm) (sq_nonneg ((m : ℝ) - μ_til))
      linarith only [h3, show Real.exp (-(1 / 2 : ℝ)) * (binomPMF b x_α m * ((m : ℝ) - μ_til) ^ 2)
          = Real.exp (-(1 / 2 : ℝ)) * binomPMF b x_α m * ((m : ℝ) - μ_til) ^ 2 by ring]
    rw [← hmin] at h2
    have hsq_nn : 0 ≤ (μ_til - x_α * (b : ℝ)) ^ 2 := sq_nonneg _
    nlinarith only [h2, hsq_nn, Real.exp_pos (-(1 / 2 : ℝ))]
  -- Also record `(μ_til - x_α b)^2 ≤ e * σ2` and `σ2 / 2 ≤ σ2_til ≤ 2 * σ2`:
  have he_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := abs_exp_sub_one_sub_le (u := 1 / 2) (by norm_num)
    have h2 := (abs_le.mp h).2; norm_num at h2; linarith only [h2]
  have he_nhalf_ge : 1 / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith only [he_half_le]
  have hσ2_til_hi2 : σ2_til ≤ 2 * σ2 := le_trans hσ2_til_le (by nlinarith only [he_half_le, hσ2_nn])
  have hσ2_til_lo2 : σ2 / 2 ≤ σ2_til := le_trans (by nlinarith only [he_nhalf_ge, hσ2_nn]) hσ2_til_ge
  have hμ_diff_sq : (μ_til - x_α * (b : ℝ)) ^ 2 ≤ 4 * σ2 := by
    have hmin : σ2 + (μ_til - x_α * (b : ℝ)) ^ 2 = ∑ m ∈ range (b + 1), binomPMF b x_α m * ((m : ℝ) - μ_til) ^ 2 := by
      have h1 : ∀ m ∈ range (b + 1),
          binomPMF b x_α m * ((m : ℝ) - μ_til) ^ 2
            = binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 2
              - 2 * (μ_til - x_α * (b : ℝ)) * (binomPMF b x_α m * (m : ℝ))
              + 2 * (μ_til - x_α * (b : ℝ)) * (x_α * (b : ℝ)) * binomPMF b x_α m
              + (μ_til - x_α * (b : ℝ)) ^ 2 * binomPMF b x_α m := fun m _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, binomPMF_sum_eq_one, hμ_bin, binom_central_pow_2]
      dsimp only [σ2]; ring
    have h2 : ∑ m ∈ range (b + 1), binomPMF b x_α m * ((m : ℝ) - μ_til) ^ 2 ≤ Real.exp (1 / 2 : ℝ) * σ2_til := by
      dsimp only [σ2_til]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hlo := hp_lo m hm
      have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos (1 / 2 : ℝ)).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      have h3 := mul_le_mul_of_nonneg_right hmul (sq_nonneg ((m : ℝ) - μ_til))
      linarith only [h3, show Real.exp (1 / 2 : ℝ) * p m * ((m : ℝ) - μ_til) ^ 2
          = Real.exp (1 / 2 : ℝ) * (p m * ((m : ℝ) - μ_til) ^ 2) by ring]
    rw [← hmin] at h2
    have h3 : Real.exp (1 / 2 : ℝ) * σ2_til ≤ 4 * σ2 := by nlinarith only [he_half_le, hσ2_til_hi2, hσ2_til_lo2, hσ2_nn]
    linarith only [h2, h3, hσ2_nn]
  -- Regime M0 (`σ2 < 1`): holds for ALL `|θ| ≤ π`!
  have hRegimeM0 : σ2 < 1 → ‖colCharFn b p θ‖ ≤ Real.exp (-(1 / 100000) * σ2 * θ ^ 2) := fun hσ_lt1 => by
    -- Rewrite `‖φ(θ)‖^2 = 1 - 2 ∑_{m, m'} p(m) p(m') sin^2(θ (m - m') / 2)`:
    have hsq_sin : ‖colCharFn b p θ‖ ^ 2
        = 1 - 2 * ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m' * Real.sin (θ * ((m : ℝ) - (m' : ℝ)) / 2) ^ 2 := by
      rw [colCharFn_sq_norm_eq]
      have hsum_pp : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m' = 1 := by
        rw [← Finset.sum_mul_sum, hp_sum, one_mul]
      have hcos_sin : ∀ m m' : ℕ, Real.cos (θ * ((m : ℝ) - (m' : ℝ)))
          = 1 - 2 * Real.sin (θ * ((m : ℝ) - (m' : ℝ)) / 2) ^ 2 := fun m m' => by
        have h := Real.cos_two_mul' (θ * ((m : ℝ) - (m' : ℝ)) / 2)
        have hsc := Real.sin_sq_add_cos_sq (θ * ((m : ℝ) - (m' : ℝ)) / 2)
        rw [show 2 * (θ * ((m : ℝ) - (m' : ℝ)) / 2) = θ * ((m : ℝ) - (m' : ℝ)) by ring] at h; nlinarith
      have hrew : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m' * Real.cos (θ * ((m : ℝ) - (m' : ℝ)))
          = (∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m')
            - 2 * ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m' * Real.sin (θ * ((m : ℝ) - (m' : ℝ)) / 2) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m' _ => by rw [hcos_sin m m']; ring
      rw [hrew, hsum_pp]
    -- Keep one adjacent pair `(m₀, m₀ + 1)` AND `(m₀ + 1, m₀)` with `m₀ = 0` if `x_α ≤ 1/2`, else `m₀ = b - 1`!
    have hadj_pair : ∀ m₀ : ℕ, m₀ + 1 ≤ b →
        2 * (p m₀ * p (m₀ + 1) * Real.sin (θ / 2) ^ 2)
          ≤ ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m' * Real.sin (θ * ((m : ℝ) - (m' : ℝ)) / 2) ^ 2 := by
      intro m₀ hm₀
      have hm₀_mem : m₀ ∈ range (b + 1) := Finset.mem_range.mpr (by omega)
      have hm1_mem : m₀ + 1 ∈ range (b + 1) := Finset.mem_range.mpr (by omega)
      have hterm_nn : ∀ m ∈ range (b + 1), ∀ m' ∈ range (b + 1),
          0 ≤ p m * p m' * Real.sin (θ * ((m : ℝ) - (m' : ℝ)) / 2) ^ 2 := fun m hm m' hm' =>
        mul_nonneg (mul_nonneg (hp_nn m hm) (hp_nn m' hm')) (sq_nonneg _)
      have h1 : (∑ m' ∈ range (b + 1), p m₀ * p m' * Real.sin (θ * ((m₀ : ℝ) - (m' : ℝ)) / 2) ^ 2)
          + (∑ m' ∈ range (b + 1), p (m₀ + 1) * p m' * Real.sin (θ * (((m₀ + 1 : ℕ) : ℝ) - (m' : ℝ)) / 2) ^ 2)
          ≤ ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m' * Real.sin (θ * ((m : ℝ) - (m' : ℝ)) / 2) ^ 2 := by
        have hpair : ({m₀, m₀ + 1} : Finset ℕ) ⊆ range (b + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun m hm _ =>
          Finset.sum_nonneg fun m' hm' => hterm_nn m hm m' hm')
        rw [Finset.sum_pair (by omega : m₀ ≠ m₀ + 1)] at hle; exact hle
      have ha : p m₀ * p (m₀ + 1) * Real.sin (θ / 2) ^ 2
          ≤ ∑ m' ∈ range (b + 1), p m₀ * p m' * Real.sin (θ * ((m₀ : ℝ) - (m' : ℝ)) / 2) ^ 2 := by
        have hsing := Finset.single_le_sum (fun m' hm' => hterm_nn m₀ hm₀_mem m' hm') hm1_mem
        have hsin_eq : Real.sin (θ * ((m₀ : ℝ) - ((m₀ + 1 : ℕ) : ℝ)) / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
          rw [Nat.cast_add, Nat.cast_one, show θ * ((m₀ : ℝ) - ((m₀ : ℝ) + 1)) / 2 = -(θ / 2) by ring, Real.sin_neg, neg_sq]
        rwa [hsin_eq] at hsing
      have hb : p m₀ * p (m₀ + 1) * Real.sin (θ / 2) ^ 2
          ≤ ∑ m' ∈ range (b + 1), p (m₀ + 1) * p m' * Real.sin (θ * (((m₀ + 1 : ℕ) : ℝ) - (m' : ℝ)) / 2) ^ 2 := by
        have hsing := Finset.single_le_sum (fun m' hm' => hterm_nn (m₀ + 1) hm1_mem m' hm') hm₀_mem
        have hsin_eq : Real.sin (θ * (((m₀ + 1 : ℕ) : ℝ) - (m₀ : ℝ)) / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
          rw [Nat.cast_add, Nat.cast_one, show θ * (((m₀ : ℝ) + 1) - (m₀ : ℝ)) / 2 = θ / 2 by ring]
        rw [hsin_eq, mul_comm (p (m₀ + 1)) (p m₀)] at hsing; exact hsing
      linarith only [h1, ha, hb]
    -- Show `∃ m₀, m₀ + 1 ≤ b ∧ p m₀ * p (m₀ + 1) ≥ exp(-9) * σ2`:
    have hex_adj : ∃ m₀ : ℕ, m₀ + 1 ≤ b ∧ Real.exp (-9) * σ2 ≤ p m₀ * p (m₀ + 1) := by
      have h1q_exp : ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 → Real.exp (-2 * q) ≤ 1 - q := fun q hq0 hq12 => by
        have h1 : 1 + 2 * q ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q)]
        have h2 : 1 ≤ (1 + 2 * q) * (1 - q) := by nlinarith only [hq0, hq12]
        have h3 : 1 ≤ Real.exp (2 * q) * (1 - q) := le_trans h2 (mul_le_mul_of_nonneg_right h1 (by linarith only [hq12]))
        have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-2 * q)).le
        rw [mul_one, ← mul_assoc, ← Real.exp_add, show -2 * q + 2 * q = 0 by ring, Real.exp_zero, one_mul] at h4
        exact h4
      rcases le_or_gt x_α (1 / 2 : ℝ) with hx12 | hx12
      · refine ⟨0, hb_ge1, ?_⟩
        have hp0 := hp_lo 0 (Finset.mem_range.mpr (by omega))
        have hp1 := hp_lo 1 (Finset.mem_range.mpr (by omega))
        have hprod_p : Real.exp (-1) * (binomPMF b x_α 0 * binomPMF b x_α 1) ≤ p 0 * p 1 := by
          have h1 := mul_le_mul hp0 hp1 (mul_nonneg (Real.exp_pos _).le (hpmf_nn 1)) (hp_nn 0 (Finset.mem_range.mpr (by omega)))
          have h2 : Real.exp (-(1 / 2 : ℝ)) * binomPMF b x_α 0 * (Real.exp (-(1 / 2 : ℝ)) * binomPMF b x_α 1)
              = (Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ))) * (binomPMF b x_α 0 * binomPMF b x_α 1) := by ring
          rw [← Real.exp_add] at h2; norm_num at h2; linarith only [h1, h2]
        have hbin01 : binomPMF b x_α 0 * binomPMF b x_α 1 = (b : ℝ) * x_α * (1 - x_α) ^ (2 * b - 1) := by
          unfold binomPMF; simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
            pow_zero, one_mul, pow_one, Nat.sub_zero]
          have hpow : (1 - x_α) ^ b * (1 - x_α) ^ (b - 1) = (1 - x_α) ^ (2 * b - 1) := by
            rw [← pow_add]; congr 1; omega
          calc (1 - x_α) ^ b * ((b : ℝ) * x_α * (1 - x_α) ^ (b - 1))
              = (b : ℝ) * x_α * ((1 - x_α) ^ b * (1 - x_α) ^ (b - 1)) := by ring
            _ = (b : ℝ) * x_α * (1 - x_α) ^ (2 * b - 1) := by rw [hpow]
        have hbx_le2 : (b : ℝ) * x_α < 2 := by dsimp only [σ2] at hσ_lt1; nlinarith only [hσ_lt1, hx12]
        have hpow_ge : Real.exp (-8) ≤ (1 - x_α) ^ (2 * b - 2) := by
          have h1 := pow_le_pow_left₀ (Real.exp_pos _).le (h1q_exp x_α hx0 hx12) (2 * b - 2)
          rw [← Real.exp_natCast_mul] at h1
          refine le_trans (Real.exp_le_exp.mpr ?_) h1
          have hcast : ((2 * b - 2 : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (show 2 * b - 2 ≤ 2 * b by omega)
          nlinarith only [hcast, hbx_le2, hx0]
        have hpow_split : (1 - x_α) ^ (2 * b - 1) = (1 - x_α) * (1 - x_α) ^ (2 * b - 2) := by
          have : 2 * b - 1 = (2 * b - 2) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [hbin01, hpow_split] at hprod_p
        have hstep : Real.exp (-9) * σ2 ≤ Real.exp (-1) * ((b : ℝ) * x_α * ((1 - x_α) * (1 - x_α) ^ (2 * b - 2))) := by
          have h1 := mul_le_mul_of_nonneg_left hpow_ge (show 0 ≤ Real.exp (-1) * σ2 by positivity)
          have h9 : Real.exp (-1) * σ2 * Real.exp (-8) = Real.exp (-9) * σ2 := by
            have : Real.exp (-1) * Real.exp (-8) = Real.exp (-9) := by rw [← Real.exp_add]; norm_num
            linarith only [congrArg (· * σ2) this, show Real.exp (-1) * σ2 * Real.exp (-8) = Real.exp (-1) * Real.exp (-8) * σ2 by ring]
          rw [h9] at h1
          dsimp only [σ2] at h1 ⊢
          linarith only [h1, show Real.exp (-1) * ((b : ℝ) * x_α * (1 - x_α)) * (1 - x_α) ^ (2 * b - 2)
              = Real.exp (-1) * ((b : ℝ) * x_α * ((1 - x_α) * (1 - x_α) ^ (2 * b - 2))) by ring]
        exact le_trans hstep hprod_p
      · refine ⟨b - 1, by omega, ?_⟩
        set q : ℝ := 1 - x_α
        have hq0 : 0 ≤ q := h1x_pos.le
        have hq12 : q ≤ 1 / 2 := by dsimp only [q]; linarith only [hx12]
        have hbm1_add : (b - 1) + 1 = b := by omega
        rw [hbm1_add]
        have hp0 := hp_lo (b - 1) (Finset.mem_range.mpr (by omega))
        have hp1 := hp_lo b (Finset.mem_range.mpr (by omega))
        have hprod_p : Real.exp (-1) * (binomPMF b x_α (b - 1) * binomPMF b x_α b) ≤ p (b - 1) * p b := by
          have h1 := mul_le_mul hp0 hp1 (mul_nonneg (Real.exp_pos _).le (hpmf_nn b))
            (hp_nn (b - 1) (Finset.mem_range.mpr (by omega)))
          have h2 : Real.exp (-(1 / 2 : ℝ)) * binomPMF b x_α (b - 1) * (Real.exp (-(1 / 2 : ℝ)) * binomPMF b x_α b)
              = (Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ))) * (binomPMF b x_α (b - 1) * binomPMF b x_α b) := by ring
          rw [← Real.exp_add] at h2; norm_num at h2; linarith only [h1, h2]
        have hbin_hi : binomPMF b x_α (b - 1) * binomPMF b x_α b = (b : ℝ) * q * (1 - q) ^ (2 * b - 1) := by
          unfold binomPMF
          have hch : b.choose (b - 1) = b := by
            rw [← Nat.choose_symm (by omega : b - 1 ≤ b), show b - (b - 1) = 1 by omega, Nat.choose_one_right]
          have hsub1 : b - (b - 1) = 1 := by omega
          rw [hch, hsub1, Nat.choose_self, Nat.sub_self, Nat.cast_one, pow_one, pow_zero, one_mul, mul_one]
          have h1q : 1 - q = x_α := by dsimp only [q]; ring
          rw [h1q]
          have hpow : x_α ^ (b - 1) * x_α ^ b = x_α ^ (2 * b - 1) := by rw [← pow_add]; congr 1; omega
          calc (b : ℝ) * x_α ^ (b - 1) * (1 - x_α) * x_α ^ b
              = (b : ℝ) * q * (x_α ^ (b - 1) * x_α ^ b) := by dsimp only [q]; ring
            _ = (b : ℝ) * q * x_α ^ (2 * b - 1) := by rw [hpow]
        have hbq_le2 : (b : ℝ) * q < 2 := by dsimp only [σ2, q] at hσ_lt1 ⊢; nlinarith only [hσ_lt1, hx12]
        have hpow_ge : Real.exp (-8) ≤ (1 - q) ^ (2 * b - 2) := by
          have h1 := pow_le_pow_left₀ (Real.exp_pos _).le (h1q_exp q hq0 hq12) (2 * b - 2)
          rw [← Real.exp_natCast_mul] at h1
          refine le_trans (Real.exp_le_exp.mpr ?_) h1
          have hcast : ((2 * b - 2 : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (show 2 * b - 2 ≤ 2 * b by omega)
          nlinarith only [hcast, hbq_le2, hq0]
        have hpow_split : (1 - q) ^ (2 * b - 1) = (1 - q) * (1 - q) ^ (2 * b - 2) := by
          have : 2 * b - 1 = (2 * b - 2) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [hbin_hi, hpow_split] at hprod_p
        have hstep : Real.exp (-9) * σ2 ≤ Real.exp (-1) * ((b : ℝ) * q * ((1 - q) * (1 - q) ^ (2 * b - 2))) := by
          have h1 := mul_le_mul_of_nonneg_left hpow_ge (show 0 ≤ Real.exp (-1) * σ2 by positivity)
          have h9 : Real.exp (-1) * σ2 * Real.exp (-8) = Real.exp (-9) * σ2 := by
            have : Real.exp (-1) * Real.exp (-8) = Real.exp (-9) := by rw [← Real.exp_add]; norm_num
            linarith only [congrArg (· * σ2) this, show Real.exp (-1) * σ2 * Real.exp (-8) = Real.exp (-1) * Real.exp (-8) * σ2 by ring]
          rw [h9] at h1
          have hσq : σ2 = (b : ℝ) * q * (1 - q) := by dsimp only [σ2, q]; ring
          rw [hσq] at h1
          linarith only [h1, show Real.exp (-1) * ((b : ℝ) * q * (1 - q)) * (1 - q) ^ (2 * b - 2)
              = Real.exp (-1) * ((b : ℝ) * q * ((1 - q) * (1 - q) ^ (2 * b - 2))) by ring]
        exact le_trans hstep hprod_p
    obtain ⟨m₀, hm₀, hp_adj⟩ := hex_adj
    have hsin_sq : θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      have h1 := two_div_pi_mul_abs_le_abs_sin (u := θ / 2) (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hθ_pi])
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      have h2 := pow_le_pow_left₀ (by positivity) (show |θ| / Real.pi ≤ |Real.sin (θ / 2)| by linarith only [h1, show 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi by ring]) 2
      rw [div_pow, sq_abs, sq_abs] at h2; exact h2
    have hsq_le : ‖colCharFn b p θ‖ ^ 2 ≤ 1 - 4 * Real.exp (-9) / Real.pi ^ 2 * σ2 * θ ^ 2 := by
      have h1 := hadj_pair m₀ hm₀
      have h2 := mul_le_mul hp_adj hsin_sq (by positivity) (mul_nonneg (hp_nn m₀ (Finset.mem_range.mpr (by omega)))
        (hp_nn (m₀ + 1) (Finset.mem_range.mpr (by omega))))
      linarith only [hsq_sin, h1, h2, show Real.exp (-9) * σ2 * (θ ^ 2 / Real.pi ^ 2)
          = Real.exp (-9) / Real.pi ^ 2 * σ2 * θ ^ 2 by ring,
        show 4 * Real.exp (-9) / Real.pi ^ 2 * σ2 * θ ^ 2
          = 2 * (2 * (Real.exp (-9) / Real.pi ^ 2 * σ2 * θ ^ 2)) by ring]
    -- `4 * exp(-9) / π^2 ≥ 2 / 100000` (since `exp(9) ≤ 8200`, `π^2 < 10`, `8200 * 10 = 82000 < 200000`)!
    have hcoef : (2 / 100000 : ℝ) ≤ 4 * Real.exp (-9) / Real.pi ^ 2 := by
      have he9 : Real.exp 9 ≤ 8200 := by
        have he1 : Real.exp 1 ≤ 2.7183 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h9]
        exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le he1 9) (by norm_num)
      have hpi2 : Real.pi ^ 2 ≤ 10 := by
        have hpi : Real.pi ≤ 3.15 := le_trans Real.pi_lt_d2.le (by norm_num)
        nlinarith only [hpi, Real.pi_pos]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [he9, hpi2, Real.exp_pos 9]
    have hsq_exp : ‖colCharFn b p θ‖ ^ 2 ≤ Real.exp (-(2 / 100000) * σ2 * θ ^ 2) := by
      have h1 : 1 - 4 * Real.exp (-9) / Real.pi ^ 2 * σ2 * θ ^ 2 ≤ 1 - (2 / 100000) * σ2 * θ ^ 2 := by
        have hnn : 0 ≤ σ2 * θ ^ 2 := by positivity
        nlinarith only [hcoef, hnn]
      exact le_trans (le_trans hsq_le h1) (by linarith only [Real.add_one_le_exp (-(2 / 100000) * σ2 * θ ^ 2)])
    have hsq_rhs : (Real.exp (-(1 / 100000) * σ2 * θ ^ 2)) ^ 2 = Real.exp (-(2 / 100000) * σ2 * θ ^ 2) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    nlinarith only [hsq_exp, hsq_rhs, norm_nonneg (colCharFn b p θ), Real.exp_pos (-(1 / 100000) * σ2 * θ ^ 2)]
  -- Regime M1 (`σ2 ≥ 1` and `σ2_til * θ^2 ≤ (1 / 20)^2`):
  have hRegimeM1 : 1 ≤ σ2 → σ2_til * θ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 →
      ‖colCharFn b p θ‖ ≤ Real.exp (-(1 / 8) * σ2 * θ ^ 2) := fun hσ_ge1 hsmall_θ => by
    -- 4th central moment of `p`: `E_p[(m - μ_til)^4] ≤ 1500 * σ2_til^2`!
    have hm4_le : ∑ m ∈ range (b + 1), p m * ((m : ℝ) - μ_til) ^ 4 ≤ 1500 * σ2_til ^ 2 := by
      have hpt : ∀ m : ℕ, ((m : ℝ) - μ_til) ^ 4 ≤ 8 * (((m : ℝ) - x_α * (b : ℝ)) ^ 4 + (μ_til - x_α * (b : ℝ)) ^ 4) := fun m => by
        set u := (m : ℝ) - x_α * (b : ℝ); set v := x_α * (b : ℝ) - μ_til
        have hrew : (m : ℝ) - μ_til = u + v := by dsimp only [u, v]; ring
        rw [hrew, show (μ_til - x_α * (b : ℝ)) ^ 4 = v ^ 4 by dsimp only [v]; ring]
        nlinarith only [sq_nonneg (u - v), sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u + v)]
      have hsum_le : ∑ m ∈ range (b + 1), p m * ((m : ℝ) - μ_til) ^ 4
          ≤ 8 * Real.exp (1 / 2 : ℝ) * (∑ m ∈ range (b + 1), binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 4)
            + 8 * (μ_til - x_α * (b : ℝ)) ^ 4 := by
        calc ∑ m ∈ range (b + 1), p m * ((m : ℝ) - μ_til) ^ 4
            ≤ ∑ m ∈ range (b + 1), p m * (8 * (((m : ℝ) - x_α * (b : ℝ)) ^ 4 + (μ_til - x_α * (b : ℝ)) ^ 4)) :=
              Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hpt m) (hp_nn m hm)
          _ = 8 * (∑ m ∈ range (b + 1), p m * ((m : ℝ) - x_α * (b : ℝ)) ^ 4)
                + 8 * (μ_til - x_α * (b : ℝ)) ^ 4 * (∑ m ∈ range (b + 1), p m) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => by ring
          _ ≤ 8 * (Real.exp (1 / 2 : ℝ) * ∑ m ∈ range (b + 1), binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 4)
                + 8 * (μ_til - x_α * (b : ℝ)) ^ 4 := by
              rw [hp_sum, mul_one]
              have hhi : ∑ m ∈ range (b + 1), p m * ((m : ℝ) - x_α * (b : ℝ)) ^ 4
                  ≤ Real.exp (1 / 2 : ℝ) * ∑ m ∈ range (b + 1), binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 4 := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun m hm => ?_
                have := mul_le_mul_of_nonneg_right (hp_hi m hm) (by positivity : 0 ≤ ((m : ℝ) - x_α * (b : ℝ)) ^ 4)
                linarith only [this, show Real.exp (1 / 2 : ℝ) * binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 4
                    = Real.exp (1 / 2 : ℝ) * (binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 4) by ring]
              linarith only [hhi]
          _ = 8 * Real.exp (1 / 2 : ℝ) * (∑ m ∈ range (b + 1), binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 4)
                + 8 * (μ_til - x_α * (b : ℝ)) ^ 4 := by ring
      have hbin4 := binom_central_pow_4_le b hx0 hx1
      have hμ4 : (μ_til - x_α * (b : ℝ)) ^ 4 ≤ 16 * σ2 ^ 2 := by
        have h1 := pow_le_pow_left₀ (sq_nonneg _) hμ_diff_sq 2
        linarith only [h1, show ((μ_til - x_α * (b : ℝ)) ^ 2) ^ 2 = (μ_til - x_α * (b : ℝ)) ^ 4 by ring,
          show (4 * σ2) ^ 2 = 16 * σ2 ^ 2 by ring]
      have hstep1 : 8 * Real.exp (1 / 2 : ℝ) * (3 * σ2 ^ 2 + σ2) ≤ 64 * σ2 ^ 2 := by
        have h1 : 3 * σ2 ^ 2 + σ2 ≤ 4 * σ2 ^ 2 := by nlinarith only [hσ_ge1]
        have h2 : 8 * Real.exp (1 / 2 : ℝ) ≤ 16 := by linarith only [he_half_le]
        have h3 := mul_le_mul h2 h1 (by positivity) (by norm_num)
        linarith only [h3]
      have hstep2 : 64 * σ2 ^ 2 + 8 * (16 * σ2 ^ 2) ≤ 1500 * σ2_til ^ 2 := by
        have hsq : σ2 ^ 2 / 4 ≤ σ2_til ^ 2 := by nlinarith only [hσ2_til_lo2, hσ2_nn]
        linarith only [hsq, sq_nonneg σ2]
      have hstep0 : 8 * Real.exp (1 / 2 : ℝ) * (∑ m ∈ range (b + 1), binomPMF b x_α m * ((m : ℝ) - x_α * (b : ℝ)) ^ 4)
          ≤ 8 * Real.exp (1 / 2 : ℝ) * (3 * σ2 ^ 2 + σ2) :=
        mul_le_mul_of_nonneg_left hbin4 (by positivity)
      linarith only [hsum_le, hstep0, hstep1, hμ4, hstep2]
    -- Apply `cos_le_one_sub_sq_add_pow4` inside `colCharFn_sq_norm_eq`!
    have hsq_le : ‖colCharFn b p θ‖ ^ 2 ≤ 1 - σ2_til * θ ^ 2 + 130 * σ2_til ^ 2 * θ ^ 4 := by
      rw [colCharFn_sq_norm_eq]
      have hpt : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m' * Real.cos (θ * ((m : ℝ) - (m' : ℝ)))
          ≤ ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m'
              * (1 - (θ * ((m : ℝ) - (m' : ℝ))) ^ 2 / 2 + (θ * ((m : ℝ) - (m' : ℝ))) ^ 4 / 24) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun m' hm' =>
          mul_le_mul_of_nonneg_left (cos_le_one_sub_sq_add_pow4 _) (mul_nonneg (hp_nn m hm) (hp_nn m' hm'))
      -- Exact expansion of `E[(W - W')^2] = 2 σ2_til` and `E[(W - W')^4] = 2 m4 + 6 σ2_til^2` (where `W = m - μ_til` has mean 0!):
      set W : ℕ → ℝ := fun m => (m : ℝ) - μ_til
      have hEW1 : ∑ m ∈ range (b + 1), p m * W m = 0 := by
        dsimp only [W]
        have h1 : ∀ m ∈ range (b + 1), p m * ((m : ℝ) - μ_til) = p m * (m : ℝ) - μ_til * p m := fun m _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]; dsimp only [μ_til]; ring
      have hEW2 : ∑ m ∈ range (b + 1), p m * (W m) ^ 2 = σ2_til := rfl
      set m4 : ℝ := ∑ m ∈ range (b + 1), p m * (W m) ^ 4
      have hexact : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m'
            * (1 - (θ * ((m : ℝ) - (m' : ℝ))) ^ 2 / 2 + (θ * ((m : ℝ) - (m' : ℝ))) ^ 4 / 24)
          = 1 - σ2_til * θ ^ 2 + (θ ^ 4 / 12) * (m4 + 3 * σ2_til ^ 2) := by
        have hdiff : ∀ m m' : ℕ, (m : ℝ) - (m' : ℝ) = W m - W m' := fun m m' => by dsimp only [W]; ring
        have hexp_term : ∀ m m' : ℕ,
            p m * p m' * (1 - (θ * ((m : ℝ) - (m' : ℝ))) ^ 2 / 2 + (θ * ((m : ℝ) - (m' : ℝ))) ^ 4 / 24)
            = (p m * p m')
              - (θ ^ 2 / 2) * (p m * (W m) ^ 2 * p m' - 2 * (p m * W m) * (p m' * W m') + p m * (p m' * (W m') ^ 2))
              + (θ ^ 4 / 24) * (p m * (W m) ^ 4 * p m' - 4 * (p m * (W m) ^ 3) * (p m' * W m')
                  + 6 * (p m * (W m) ^ 2) * (p m' * (W m') ^ 2) - 4 * (p m * W m) * (p m' * (W m') ^ 3)
                  + p m * (p m' * (W m') ^ 4)) := fun m m' => by rw [hdiff m m']; ring
        have hcongr : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m'
              * (1 - (θ * ((m : ℝ) - (m' : ℝ))) ^ 2 / 2 + (θ * ((m : ℝ) - (m' : ℝ))) ^ 4 / 24)
            = ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1),
              ((p m * p m')
                - (θ ^ 2 / 2) * (p m * (W m) ^ 2 * p m' - 2 * (p m * W m) * (p m' * W m') + p m * (p m' * (W m') ^ 2))
                + (θ ^ 4 / 24) * (p m * (W m) ^ 4 * p m' - 4 * (p m * (W m) ^ 3) * (p m' * W m')
                    + 6 * (p m * (W m) ^ 2) * (p m' * (W m') ^ 2) - 4 * (p m * W m) * (p m' * (W m') ^ 3)
                    + p m * (p m' * (W m') ^ 4))) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => hexp_term m m'
        have hsum_prod : ∀ f g : ℕ → ℝ,
            ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), f m * g m'
              = (∑ m ∈ range (b + 1), f m) * (∑ m' ∈ range (b + 1), g m') := fun f g =>
          (Finset.sum_mul_sum _ _ f g).symm
        rw [hcongr]
        have hm2_eq : ∑ m ∈ range (b + 1), p m * (W m) ^ 2 = σ2_til := hEW2
        have hm4_eq : ∑ m ∈ range (b + 1), p m * (W m) ^ 4 = m4 := rfl
        have hs1 : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * p m' = 1 := by rw [hsum_prod, hp_sum, one_mul]
        have hs2a : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * (W m) ^ 2 * p m' = σ2_til := by
          rw [hsum_prod (fun m => p m * (W m) ^ 2) p, hm2_eq, hp_sum, mul_one]
        have hs2b : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), 2 * (p m * W m) * (p m' * W m') = 0 := by
          rw [hsum_prod (fun m => 2 * (p m * W m)) (fun m' => p m' * W m'), hEW1, mul_zero]
        have hs2c : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * (p m' * (W m') ^ 2) = σ2_til := by
          rw [hsum_prod p (fun m' => p m' * (W m') ^ 2), hp_sum, hm2_eq, one_mul]
        have hs4a : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * (W m) ^ 4 * p m' = m4 := by
          rw [hsum_prod (fun m => p m * (W m) ^ 4) p, hm4_eq, hp_sum, mul_one]
        have hs4b : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), 4 * (p m * (W m) ^ 3) * (p m' * W m') = 0 := by
          rw [hsum_prod (fun m => 4 * (p m * (W m) ^ 3)) (fun m' => p m' * W m'), hEW1, mul_zero]
        have hs4c : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), 6 * (p m * (W m) ^ 2) * (p m' * (W m') ^ 2) = 6 * σ2_til ^ 2 := by
          rw [hsum_prod (fun m => 6 * (p m * (W m) ^ 2)) (fun m' => p m' * (W m') ^ 2), ← Finset.mul_sum, hm2_eq]; ring
        have hs4d : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), 4 * (p m * W m) * (p m' * (W m') ^ 3) = 0 := by
          rw [hsum_prod (fun m => 4 * (p m * W m)) (fun m' => p m' * (W m') ^ 3), ← Finset.mul_sum, hEW1, mul_zero, zero_mul]
        have hs4e : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1), p m * (p m' * (W m') ^ 4) = m4 := by
          rw [hsum_prod p (fun m' => p m' * (W m') ^ 4), hp_sum, hm4_eq, one_mul]
        have hpart2 : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1),
            (θ ^ 2 / 2) * (p m * (W m) ^ 2 * p m' - 2 * (p m * W m) * (p m' * W m') + p m * (p m' * (W m') ^ 2))
            = (θ ^ 2 / 2) * (2 * σ2_til) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [hs2a, hs2b, hs2c]; ring
        have hpart4 : ∑ m ∈ range (b + 1), ∑ m' ∈ range (b + 1),
            (θ ^ 4 / 24) * (p m * (W m) ^ 4 * p m' - 4 * (p m * (W m) ^ 3) * (p m' * W m')
              + 6 * (p m * (W m) ^ 2) * (p m' * (W m') ^ 2) - 4 * (p m * W m) * (p m' * (W m') ^ 3)
              + p m * (p m' * (W m') ^ 4))
            = (θ ^ 4 / 24) * (2 * m4 + 6 * σ2_til ^ 2) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [hs4a, hs4b, hs4c, hs4d, hs4e]; ring
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hs1, hpart2, hpart4]; ring
      rw [hexact] at hpt
      have h130 : (θ ^ 4 / 12) * (m4 + 3 * σ2_til ^ 2) ≤ 130 * σ2_til ^ 2 * θ ^ 4 := by
        have h1 : m4 + 3 * σ2_til ^ 2 ≤ 1503 * σ2_til ^ 2 := by dsimp only [m4, W]; linarith only [hm4_le]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ θ ^ 4 / 12 by positivity)
        have h3 : (θ ^ 4 / 12) * (1503 * σ2_til ^ 2) ≤ 130 * σ2_til ^ 2 * θ ^ 4 := by
          have : 0 ≤ σ2_til ^ 2 * θ ^ 4 := by positivity
          nlinarith only [this]
        exact le_trans h2 h3
      linarith only [hpt, h130]
    -- Since `σ2_til * θ^2 ≤ (1/20)^2 = 1/400`, `130 * (σ2_til * θ^2)^2 ≤ (130 / 400) * σ2_til * θ^2 ≤ (1/2) * σ2_til * θ^2`!
    have hquad : 130 * σ2_til ^ 2 * θ ^ 4 ≤ (1 / 2) * σ2_til * θ ^ 2 := by
      have hnn : 0 ≤ σ2_til * θ ^ 2 := by nlinarith only [hσ2_til_lo2, hσ2_nn, sq_nonneg θ]
      have h1 := mul_le_mul_of_nonneg_left hsmall_θ hnn
      have h2 : 130 * (σ2_til * θ ^ 2 * (σ2_til * θ ^ 2)) ≤ 130 * (σ2_til * θ ^ 2 * (1 / 20 : ℝ) ^ 2) := by linarith only [h1]
      nlinarith only [h2, hnn]
    have hsq_exp : ‖colCharFn b p θ‖ ^ 2 ≤ Real.exp (-(1 / 4) * σ2 * θ ^ 2) := by
      have h1 : ‖colCharFn b p θ‖ ^ 2 ≤ 1 - (1 / 2) * σ2_til * θ ^ 2 := by linarith only [hsq_le, hquad]
      have h2 : 1 - (1 / 2) * σ2_til * θ ^ 2 ≤ 1 - (1 / 4) * σ2 * θ ^ 2 := by
        nlinarith only [hσ2_til_lo2, sq_nonneg θ]
      exact le_trans (le_trans h1 h2) (by linarith only [Real.add_one_le_exp (-(1 / 4) * σ2 * θ ^ 2)])
    have hsq_rhs : (Real.exp (-(1 / 8) * σ2 * θ ^ 2)) ^ 2 = Real.exp (-(1 / 4) * σ2 * θ ^ 2) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    nlinarith only [hsq_exp, hsq_rhs, norm_nonneg (colCharFn b p θ), Real.exp_pos (-(1 / 8) * σ2 * θ ^ 2)]
  -- Regime M2 (`σ2 ≥ 1` and `σ2_til * θ^2 > (1 / 20)^2`):
  have hRegimeM2 : 1 ≤ σ2 → (1 / 20 : ℝ) ^ 2 < σ2_til * θ ^ 2 →
      ‖colCharFn b p θ‖ ≤ Real.exp (-(1 / ((10 ^ 10 : ℝ) * (ρ : ℝ))) * σ2) := fun _ hbig_θ => by
    -- Triangle inequality: `‖φ_p(θ)‖ ≤ ‖φ_Bin(θ)‖ + ∑ |p - Bin|`:
    have htri : ‖colCharFn b p θ‖ ≤ ‖colCharFn b (binomPMF b x_α) θ‖ + 1 / 20000 := by
      have hdiff : colCharFn b p θ - colCharFn b (binomPMF b x_α) θ
          = ∑ r ∈ range (b + 1), (((p r - binomPMF b x_α r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (r : ℂ))) := by
        unfold colCharFn; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by push_cast; ring
      have hdn : ‖colCharFn b p θ - colCharFn b (binomPMF b x_α) θ‖ ≤ 1 / 20000 := by
        rw [hdiff]
        calc ‖∑ r ∈ range (b + 1), (((p r - binomPMF b x_α r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (r : ℂ)))‖
            ≤ ∑ r ∈ range (b + 1), ‖(((p r - binomPMF b x_α r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (r : ℂ)))‖ :=
              norm_sum_le _ _
          _ = ∑ r ∈ range (b + 1), |p r - binomPMF b x_α r| := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  show Complex.I * (θ : ℂ) * (r : ℂ) = (((θ * (r : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
          _ ≤ 1 / 20000 := hp_tv
      linarith only [norm_sub_norm_le (colCharFn b p θ) (colCharFn b (binomPMF b x_α) θ), hdn]
    -- Exact Binomial modulus `‖φ_Bin(θ)‖ ≤ exp(-(2 / π^2) * σ2 * θ^2) ≤ exp(-1 / 4000) ≤ 1 - 1 / 8000`:
    have hbin_cf := binomCharFn_norm_le b hx0 hx1 hθ_pi
    have hσθ : (1 / 800 : ℝ) < σ2 * θ ^ 2 := by nlinarith only [hbig_θ, hσ2_til_hi2, sq_nonneg θ]
    have hpi2 : Real.pi ^ 2 ≤ 10 := by
      have hpi : Real.pi ≤ 3.15 := le_trans Real.pi_lt_d2.le (by norm_num)
      nlinarith only [hpi, Real.pi_pos]
    have harg : (1 / 4000 : ℝ) ≤ (2 / Real.pi ^ 2) * σ2 * θ ^ 2 := by
      have h1 : (2 / 10 : ℝ) ≤ 2 / Real.pi ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos Real.pi_pos) hpi2
      have h2 := mul_le_mul h1 hσθ.le (by norm_num) (by positivity)
      linarith only [h2, show (2 / Real.pi ^ 2) * (σ2 * θ ^ 2) = (2 / Real.pi ^ 2) * σ2 * θ ^ 2 by ring]
    have hexp_le : Real.exp (-(1 / 4000 : ℝ)) ≤ 1 - 1 / 8000 := by
      have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := -(1 / 4000 : ℝ)) (by norm_num))).2
      norm_num at h; linarith only [h]
    have hbin_num : ‖colCharFn b (binomPMF b x_α) θ‖ ≤ 1 - 1 / 8000 :=
      le_trans hbin_cf (le_trans (Real.exp_le_exp.mpr (by linarith only [harg])) hexp_le)
    have htotal : ‖colCharFn b p θ‖ ≤ 1 - 3 / 40000 := by linarith only [htri, hbin_num]
    have hstep1 : 1 - 3 / 40000 ≤ Real.exp (-(3 / 40000 : ℝ)) := by
      linarith only [Real.add_one_le_exp (-(3 / 40000 : ℝ))]
    have hstep2 : -(3 / 40000 : ℝ) ≤ -(1 / ((10 ^ 10 : ℝ) * (ρ : ℝ))) * σ2 := by
      have h1 : (1 / ((10 ^ 10 : ℝ) * (ρ : ℝ))) * σ2 ≤ 24 / (10 ^ 10 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hσ2_le (show 0 ≤ 1 / ((10 ^ 10 : ℝ) * (ρ : ℝ)) by positivity)
        have hsimp : (1 / ((10 ^ 10 : ℝ) * (ρ : ℝ))) * (24 * (ρ : ℝ)) = 24 / (10 ^ 10 : ℝ) := by
          field_simp [hρ_pos.ne']
        linarith only [hmul, hsimp]
      have h24 : 24 / (10 ^ 10 : ℝ) ≤ 3 / 40000 := by norm_num
      linarith only [h1, h24]
    exact le_trans htotal (le_trans hstep1 (Real.exp_le_exp.mpr hstep2))
  -- Assemble BOTH conclusions cleanly!
  constructor
  · -- Middle ring `|θ| ≤ δ0`: `σ2_til * θ^2 ≤ 48 ρ * δ0^2 = 48 / 76800 = 1/1600 ≤ 1/400 = (1/20)^2`!
    intro hθ_le
    rcases lt_or_ge σ2 1 with hσ_lt1 | hσ_ge1
    · exact hRegimeM0 hσ_lt1
    · have hsmall_θ : σ2_til * θ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
        have hθ2 : θ ^ 2 ≤ δ0 ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg θ) hθ_le 2
          rwa [sq_abs] at h1
        have hδ2 : δ0 ^ 2 = 1 / (76800 * (ρ : ℝ)) := by
          dsimp only [δ0]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        have hσ48 : σ2_til ≤ 48 * (ρ : ℝ) := by linarith only [hσ2_til_hi2, hσ2_le]
        have h1 := mul_le_mul hσ48 hθ2 (sq_nonneg θ) (by positivity)
        rw [hδ2] at h1
        have h2 : 48 * (ρ : ℝ) * (1 / (76800 * (ρ : ℝ))) = 1 / 1600 := by
          field_simp [hρ_pos.ne']; norm_num
        linarith only [h1, h2]
      have hM1 := hRegimeM1 hσ_ge1 hsmall_θ
      refine le_trans hM1 (Real.exp_le_exp.mpr ?_)
      have hnn : 0 ≤ σ2 * θ ^ 2 := by positivity
      nlinarith only [hnn]
  · -- Outer minor arc `δ0 ≤ |θ| ≤ π`:
    intro hθ_ge
    have hθ2_ge : 1 / (76800 * (ρ : ℝ)) ≤ θ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by dsimp only [δ0]; positivity) hθ_ge 2
      rw [sq_abs] at h1
      have hδ2 : δ0 ^ 2 = 1 / (76800 * (ρ : ℝ)) := by
        dsimp only [δ0]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rwa [hδ2] at h1
    have hconv : -(1 / 100000) * σ2 * θ ^ 2 ≤ -(1 / ((10 ^ 10 : ℝ) * (ρ : ℝ))) * σ2 := by
      have h1 := mul_le_mul_of_nonneg_left hθ2_ge (show 0 ≤ (1 / 100000) * σ2 by positivity)
      have h2 : (1 / ((10 ^ 10 : ℝ) * (ρ : ℝ))) * σ2 ≤ (1 / 100000) * σ2 * (1 / (76800 * (ρ : ℝ))) := by
        have h3 : (1 / ((10 ^ 10 : ℝ) * (ρ : ℝ))) ≤ (1 / 100000) * (1 / (76800 * (ρ : ℝ))) := by
          rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          norm_num; linarith only [hρ_pos]
        have h4 := mul_le_mul_of_nonneg_right h3 hσ2_nn
        linarith only [h4, show (1 / 100000) * (1 / (76800 * (ρ : ℝ))) * σ2 = (1 / 100000) * σ2 * (1 / (76800 * (ρ : ℝ))) by ring]
      linarith only [h1, h2]
    rcases lt_or_ge σ2 1 with hσ_lt1 | hσ_ge1
    · exact le_trans (hRegimeM0 hσ_lt1) (Real.exp_le_exp.mpr hconv)
    · rcases le_or_gt (σ2_til * θ ^ 2) ((1 / 20 : ℝ) ^ 2) with hsmall_θ | hbig_θ
      · have hM1 := hRegimeM1 hσ_ge1 hsmall_θ
        have hle : -(1 / 8) * σ2 * θ ^ 2 ≤ -(1 / 100000) * σ2 * θ ^ 2 := by
          have hnn : 0 ≤ σ2 * θ ^ 2 := by positivity
          nlinarith only [hnn]
        exact le_trans hM1 (Real.exp_le_exp.mpr (le_trans hle hconv))
      · exact hRegimeM2 hσ_ge1 hbig_θ

/-- **Product Minor-Arc Decay over a column subset `J` (`Paper 13 Lemma 3.4`):**
Assuming `∑_{j ∈ J} σ_j^2 ≥ Σ_i / 4`, for every `|θ| ≤ π`:
- Middle ring (`|θ| ≤ δ0`): `∏_{j ∈ J} ‖colCharFn (b j) (p j) θ‖ ≤ exp(-(1 / 400000) * Σ_i * θ^2)`.
- Outer minor arc (`δ0 ≤ |θ| ≤ π`): `∏_{j ∈ J} ‖colCharFn (b j) (p j) θ‖ ≤ exp(-(1 / (4 * 10^10 * ρ)) * Σ_i)`. -/
public theorem engine1_minor_arc_decay {k ρ : ℕ} {J : Finset (Fin k)}
    {b : Fin k → ℕ} {x_α : Fin k → ℝ} {p : Fin k → ℕ → ℝ} {Si θ : ℝ}
    (hρ : 1000 ≤ ρ)
    (hx0 : ∀ j ∈ J, 0 ≤ x_α j) (hx1 : ∀ j ∈ J, x_α j ≤ 1)
    (hp_lo : ∀ j ∈ J, ∀ m ∈ range (b j + 1), Real.exp (-(1 / 2 : ℝ)) * binomPMF (b j) (x_α j) m ≤ p j m)
    (hp_hi : ∀ j ∈ J, ∀ m ∈ range (b j + 1), p j m ≤ Real.exp (1 / 2 : ℝ) * binomPMF (b j) (x_α j) m)
    (hp_sum : ∀ j ∈ J, ∑ m ∈ range (b j + 1), p j m = 1)
    (hp_tv : ∀ j ∈ J, ∑ m ∈ range (b j + 1), |p j m - binomPMF (b j) (x_α j) m| ≤ 1 / 20000)
    (hσ2_le : ∀ j ∈ J, (b j : ℝ) * x_α j * (1 - x_α j) ≤ 24 * (ρ : ℝ))
    (hsum_σ2 : Si / 4 ≤ ∑ j ∈ J, (b j : ℝ) * x_α j * (1 - x_α j))
    (hθ_pi : |θ| ≤ Real.pi) :
    let δ0 : ℝ := 1 / (80 * Real.sqrt (12 * (ρ : ℝ)))
    (|θ| ≤ δ0 → ∏ j ∈ J, ‖colCharFn (b j) (p j) θ‖ ≤ Real.exp (-(1 / 400000) * Si * θ ^ 2))
    ∧ (δ0 ≤ |θ| → ∏ j ∈ J, ‖colCharFn (b j) (p j) θ‖ ≤ Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)) := by
  intro δ0
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by positivity
  constructor
  · intro hθ_le
    calc ∏ j ∈ J, ‖colCharFn (b j) (p j) θ‖
        ≤ ∏ j ∈ J, Real.exp (-(1 / 100000) * ((b j : ℝ) * x_α j * (1 - x_α j)) * θ ^ 2) := by
          gcongr with j hj
          exact (tilted_colCharFn_norm_le hρ (hx0 j hj) (hx1 j hj) (hp_lo j hj) (hp_hi j hj)
            (hp_sum j hj) (hp_tv j hj) (hσ2_le j hj) hθ_pi).1 hθ_le
      _ = Real.exp (∑ j ∈ J, -(1 / 100000) * ((b j : ℝ) * x_α j * (1 - x_α j)) * θ ^ 2) := by
          rw [Real.exp_sum]
      _ ≤ Real.exp (-(1 / 400000) * Si * θ ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hfact : ∑ j ∈ J, -(1 / 100000) * ((b j : ℝ) * x_α j * (1 - x_α j)) * θ ^ 2
              = -(1 / 100000) * θ ^ 2 * ∑ j ∈ J, (b j : ℝ) * x_α j * (1 - x_α j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hfact]
          nlinarith only [hsum_σ2, sq_nonneg θ]
  · intro hθ_ge
    calc ∏ j ∈ J, ‖colCharFn (b j) (p j) θ‖
        ≤ ∏ j ∈ J, Real.exp (-(1 / ((10 ^ 10 : ℝ) * (ρ : ℝ))) * ((b j : ℝ) * x_α j * (1 - x_α j))) := by
          gcongr with j hj
          exact (tilted_colCharFn_norm_le hρ (hx0 j hj) (hx1 j hj) (hp_lo j hj) (hp_hi j hj)
            (hp_sum j hj) (hp_tv j hj) (hσ2_le j hj) hθ_pi).2 hθ_ge
      _ = Real.exp (∑ j ∈ J, -(1 / ((10 ^ 10 : ℝ) * (ρ : ℝ))) * ((b j : ℝ) * x_α j * (1 - x_α j))) := by
          rw [Real.exp_sum]
      _ ≤ Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.mul_sum]
          have h1 := mul_le_mul_of_nonneg_left hsum_σ2 (show 0 ≤ 1 / ((10 ^ 10 : ℝ) * (ρ : ℝ)) by positivity)
          linarith only [h1, show 1 / ((10 ^ 10 : ℝ) * (ρ : ℝ)) * (Si / 4) = 1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ)) * Si by ring]

/-! ### Part 2: Zero-`Complex.log` 3rd-Order Major-Arc Cancellation & Case B' Peak Ratio -/

/-- **Zero-`Complex.log` Complex Product-to-Exponential Lemma:**
For any `s : Finset ι` and `z : ι → ℂ` with `∀ j ∈ s, ‖z j‖ ≤ 1 / 2`:
`‖(∏ j ∈ s, (1 + z j)) - exp(∑ j ∈ s, z j)‖ ≤ exp(∑ j ∈ s, ‖z j‖) * ∑ j ∈ s, ‖z j‖ ^ 2`. -/
public theorem complex_prod_one_add_sub_exp_sum_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) (hz : ∀ j ∈ s, ‖z j‖ ≤ 1 / 2) :
    ‖(∏ j ∈ s, (1 + z j)) - Complex.exp (∑ j ∈ s, z j)‖
      ≤ Real.exp (∑ j ∈ s, ‖z j‖) * ∑ j ∈ s, ‖z j‖ ^ 2 := by
  have h1z_sub_exp : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖(1 + w) - Complex.exp w‖ ≤ ‖w‖ ^ 2 := fun w hw => by
    have h := Complex.exp_bound (x := w) (n := 2) (by linarith only [hw] : ‖w‖ ≤ 1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_ofNat] at h
    norm_num at h
    rw [norm_sub_rev]
    have h34 : ‖w‖ ^ 2 * (3 / 4 : ℝ) ≤ ‖w‖ ^ 2 := by nlinarith only [sq_nonneg ‖w‖]
    linarith only [h, h34]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hza : ‖z a‖ ≤ 1 / 2 := hz a (Finset.mem_insert_self a s)
    have hzs : ∀ j ∈ s, ‖z j‖ ≤ 1 / 2 := fun j hj => hz j (Finset.mem_insert_of_mem hj)
    have ih' := ih hzs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
        Complex.exp_add, Real.exp_add]
    set P : ℂ := ∏ j ∈ s, (1 + z j)
    set E : ℂ := Complex.exp (∑ j ∈ s, z j)
    have hsplit : (1 + z a) * P - Complex.exp (z a) * E
        = (1 + z a) * (P - E) + ((1 + z a) - Complex.exp (z a)) * E := by ring
    rw [hsplit]
    have h1za : ‖1 + z a‖ ≤ Real.exp ‖z a‖ :=
      le_trans (norm_add_le 1 (z a)) (by rw [norm_one]; linarith only [Real.add_one_le_exp ‖z a‖])
    have hE_norm : ‖E‖ ≤ Real.exp (∑ j ∈ s, ‖z j‖) := by
      dsimp only [E]
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      rw [Complex.re_sum]
      exact Finset.sum_le_sum fun j _ => Complex.re_le_norm (z j)
    have ht1 : ‖(1 + z a) * (P - E)‖ ≤ Real.exp ‖z a‖ * Real.exp (∑ j ∈ s, ‖z j‖) * ∑ j ∈ s, ‖z j‖ ^ 2 := by
      rw [norm_mul]
      have h1 := mul_le_mul h1za ih' (norm_nonneg _) (Real.exp_pos _).le
      linarith only [h1, show Real.exp ‖z a‖ * (Real.exp (∑ j ∈ s, ‖z j‖) * ∑ j ∈ s, ‖z j‖ ^ 2)
          = Real.exp ‖z a‖ * Real.exp (∑ j ∈ s, ‖z j‖) * ∑ j ∈ s, ‖z j‖ ^ 2 by ring]
    have ht2 : ‖((1 + z a) - Complex.exp (z a)) * E‖ ≤ Real.exp ‖z a‖ * Real.exp (∑ j ∈ s, ‖z j‖) * ‖z a‖ ^ 2 := by
      rw [norm_mul]
      have h1 := mul_le_mul (h1z_sub_exp (z a) hza) hE_norm (norm_nonneg _) (sq_nonneg _)
      have he1 : 1 ≤ Real.exp ‖z a‖ := Real.one_le_exp (norm_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right he1 (show 0 ≤ Real.exp (∑ j ∈ s, ‖z j‖) * ‖z a‖ ^ 2 by positivity)
      linarith only [h1, h2, show ‖z a‖ ^ 2 * Real.exp (∑ j ∈ s, ‖z j‖) = 1 * (Real.exp (∑ j ∈ s, ‖z j‖) * ‖z a‖ ^ 2) by ring,
        show Real.exp ‖z a‖ * (Real.exp (∑ j ∈ s, ‖z j‖) * ‖z a‖ ^ 2) = Real.exp ‖z a‖ * Real.exp (∑ j ∈ s, ‖z j‖) * ‖z a‖ ^ 2 by ring]
    have htri := norm_add_le ((1 + z a) * (P - E)) (((1 + z a) - Complex.exp (z a)) * E)
    linarith only [htri, ht1, ht2,
      show Real.exp ‖z a‖ * Real.exp (∑ j ∈ s, ‖z j‖) * (‖z a‖ ^ 2 + ∑ j ∈ s, ‖z j‖ ^ 2)
        = Real.exp ‖z a‖ * Real.exp (∑ j ∈ s, ‖z j‖) * ∑ j ∈ s, ‖z j‖ ^ 2
          + Real.exp ‖z a‖ * Real.exp (∑ j ∈ s, ‖z j‖) * ‖z a‖ ^ 2 by ring]

/-- Elementary 2nd-order complex exponential remainder bound for all `u ∈ ℝ`:
`‖exp(I * u) - 1 - I * u‖ ≤ 2 * u^2`. -/
theorem cexp_I_taylor2_bound (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)‖ ≤ 2 * u ^ 2 := by
  have hnorm_Iu : ‖Complex.I * (u : ℂ)‖ = |u| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt |u| 1 with hu1 | hu1
  · have h := Complex.exp_bound (x := Complex.I * (u : ℂ)) (n := 2) (by rwa [hnorm_Iu]) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_ofNat] at h
    norm_num at h
    rw [show Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)
        = Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ)) by ring]
    nlinarith only [h, sq_nonneg u]
  · have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    -- `2 + |u| ≤ 2 |u|^2`? Wait: for `|u| > 1`, `2 + |u| ≤ 3 |u|^2` (at `|u| = 1.01`, `3.01 > 2.04`)!
    -- Even better: for `|u| ≥ 1`, `‖e^{i u} - 1‖ ≤ 2`, so `‖e^{i u} - 1 - i u‖ ≤ 2 + |u|`: wait for `|u| = 1.1`, `2 + 1.1 = 3.1 > 2 * 1.21 = 2.42`!
    -- Exact bound `‖e^{i u} - 1 - i u‖ ≤ u^2 / 2` holds by MVT! Let's prove `≤ u^2 / 2 ≤ 2 u^2` directly!
    --Wait: `e^{iu} - 1 - iu = (cos u - 1) + i (sin u - u)`: `|cos u - 1| ≤ u^2 / 2` and `|sin u - u| ≤ |u|^2`!
    -- Even simpler: `|cos u - 1| = 2 sin^2(u/2) ≤ u^2 / 2` and for `|u| > 1`:
    -- `|sin u - u| ≤ 1 + |u| ≤ 2 |u| ≤ 2 u^2`, wait: `√((u^2/2)^2 + (1 + |u|)^2) ≤ √(u^4/4 + 4 u^4)`? No, at `u = 1.1`: `√(0.36 + 4.41) = 2.18 ≤ 2.42`!
    -- Actually `|sin u - u| ≤ |u| + 1` and `|cos u - 1| ≤ 2`: `‖·‖^2 = (cos u - 1)^2 + (sin u - u)^2 = 2 - 2 cos u - 2 u sin u + u^2 ≤ 4 + 2 |u| + u^2`...
    -- Even better: `sin^2 + (1 - cos)^2 = 2(1 - cos) = 4 sin^2(u/2) ≤ u^2`, wait:
    -- `‖e^{iu} - 1 - iu‖^2 = (cos u - 1)^2 + (sin u - u)^2 = 4 sin^2(u/2) - 2 u sin u + u^2 ≤ u^2 + 2 |u| + u^2 = 2 u^2 + 2 |u| ≤ 4 u^2` for `|u| ≥ 1`!!
    -- BOOM!! `4 sin^2(u/2) - 2 u sin u + u^2 ≤ 2 u^2 + 2 |u| ≤ 4 u^2 = (2 u^2)^2`? Wait: `4 u^2 ≤ (2 u^2)^2 = 4 u^4` for `|u| ≥ 1`!!
    have hsq_norm : ‖Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)‖ ^ 2 ≤ (2 * u ^ 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)).re = Real.cos u - 1 := by
        simp [mul_comm Complex.I (u : ℂ), Complex.exp_ofReal_mul_I_re]
      have him : (Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)).im = Real.sin u - u := by
        simp [mul_comm Complex.I (u : ℂ), Complex.exp_ofReal_mul_I_im]
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq u
      have hcos_le : -1 ≤ Real.cos u := Real.neg_one_le_cos u
      have hsin_abs : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
      have husin : -2 * |u| ≤ 2 * u * Real.sin u := by
        have h1 : |2 * u * Real.sin u| ≤ 2 * |u| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith only [hsin_abs, abs_nonneg u]
        linarith only [(abs_le.mp h1).1]
      have hu2_ge1 : 1 ≤ u ^ 2 := by rw [← hsq]; nlinarith only [hu1]
      have h1 : (Real.cos u - 1) * (Real.cos u - 1) + (Real.sin u - u) * (Real.sin u - u)
          = 2 - 2 * Real.cos u - 2 * u * Real.sin u + u ^ 2 := by nlinarith only [hsc]
      rw [h1]
      have h2 : 2 - 2 * Real.cos u - 2 * u * Real.sin u + u ^ 2 ≤ 4 + 2 * |u| + u ^ 2 := by
        linarith only [hcos_le, husin]
      have h3 : |u| ≤ u ^ 2 := by rw [← hsq]; nlinarith only [hu1]
      --Wait: for `|u| = 1.1`, `4 + 2.2 + 1.21 = 7.41 > 4 * 1.21^2 = 5.85`! Use `2 - 2 cos u ≤ u^2` instead of `≤ 4`!
      have hcos2 : 2 - 2 * Real.cos u ≤ u ^ 2 := by
        have h := Real.cos_two_mul' (u / 2)
        have hsc2 := Real.sin_sq_add_cos_sq (u / 2)
        rw [show 2 * (u / 2) = u by ring] at h
        have hs : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
        have hs2 : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hs 2; rwa [sq_abs, sq_abs] at this
        nlinarith only [h, hsc2, hs2]
      nlinarith only [hcos2, husin, h3, hu2_ge1, sq_nonneg u]
    nlinarith only [hsq_norm, norm_nonneg (Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)), sq_nonneg u]

/-- 3rd-order complex exponential remainder `g3 θ z = e^{i θ z} - 1 - i θ z + (θ z)^2 / 2`. -/
public noncomputable def g3Rem (θ z : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ) * (z : ℂ)) - 1 - Complex.I * (θ : ℂ) * (z : ℂ)
    + (1 / 2 : ℂ) * ((θ : ℂ) * (z : ℂ)) ^ 2

/-- Elementary 3rd-order bound: `‖g3Rem θ z‖ ≤ 4 * |θ|^3 * |z|^3` for ALL `θ, z ∈ ℝ`. -/
theorem cexp_I_taylor3_bound (θ z : ℝ) :
    ‖g3Rem θ z‖ ≤ 4 * |θ| ^ 3 * |z| ^ 3 := by
  set u : ℝ := θ * z
  have hrew : g3Rem θ z = Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ) + (Complex.I * (u : ℂ)) ^ 2 / 2) := by
    unfold g3Rem; dsimp only [u]; push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf; rw [hI2]; ring
  rw [hrew]
  have hnorm_Iu : ‖Complex.I * (u : ℂ)‖ = |u| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hu3 : |u| ^ 3 = |θ| ^ 3 * |z| ^ 3 := by dsimp only [u]; rw [abs_mul, mul_pow]
  rw [show 4 * |θ| ^ 3 * |z| ^ 3 = 4 * |u| ^ 3 by rw [hu3]; ring]
  rcases le_or_gt |u| 1 with hu1 | hu1
  · have h := Complex.exp_bound (x := Complex.I * (u : ℂ)) (n := 3) (by rwa [hnorm_Iu]) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_ofNat] at h
    norm_num at h
    have hcoef : |u| ^ 3 * (2 / 9 : ℝ) ≤ 4 * |u| ^ 3 := by
      have : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
      linarith only [this]
    linarith only [h, hcoef]
  · have h2 := cexp_I_taylor2_bound u
    have hrew2 : Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ) + (Complex.I * (u : ℂ)) ^ 2 / 2)
        = (Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)) - (Complex.I * (u : ℂ)) ^ 2 / 2 := by ring
    rw [hrew2]
    have htri := norm_sub_le (Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)) ((Complex.I * (u : ℂ)) ^ 2 / 2)
    have hsq_norm : ‖(Complex.I * (u : ℂ)) ^ 2 / 2‖ = u ^ 2 / 2 := by
      rw [norm_div, norm_pow, hnorm_Iu, sq_abs, Complex.norm_ofNat]
    rw [hsq_norm] at htri
    have hu2_le : u ^ 2 ≤ |u| ^ 3 := by
      rw [← sq_abs u]; nlinarith only [hu1, sq_nonneg |u|]
    linarith only [htri, h2, hu2_le, sq_nonneg u]

/-- Lipschitz bound on `g3Rem θ`: `‖g3Rem θ (z - Δ) - g3Rem θ z‖ ≤ 4 * |θ|^3 * |Δ| * (z^2 + Δ^2)`. -/
theorem cexp_I_taylor3_lip (θ z Δ : ℝ) :
    ‖g3Rem θ (z - Δ) - g3Rem θ z‖ ≤ 4 * |θ| ^ 3 * |Δ| * (z ^ 2 + Δ ^ 2) := by
  let f : ℝ → ℂ := fun t => g3Rem θ (z - t * Δ)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f
      ((-Complex.I * (θ : ℂ) * (Δ : ℂ))
        * (Complex.exp (Complex.I * (θ : ℂ) * ((z - t * Δ : ℝ) : ℂ))
            - 1 - Complex.I * (θ : ℂ) * ((z - t * Δ : ℝ) : ℂ))) t := fun t => by
    dsimp only [f, g3Rem]
    have hlin : HasDerivAt (fun s : ℝ => ((z - s * Δ : ℝ) : ℂ)) (-(Δ : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => z - s * Δ) (-Δ) t := by
        simpa using ((hasDerivAt_id t).mul_const Δ).const_sub z
      simpa using h1.ofReal_comp
    have hmul : HasDerivAt (fun s : ℝ => Complex.I * (θ : ℂ) * ((z - s * Δ : ℝ) : ℂ))
        (Complex.I * (θ : ℂ) * (-(Δ : ℂ))) t := hlin.const_mul (Complex.I * (θ : ℂ))
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (θ : ℂ) * ((z - s * Δ : ℝ) : ℂ)))
        (Complex.exp (Complex.I * (θ : ℂ) * ((z - t * Δ : ℝ) : ℂ)) * (Complex.I * (θ : ℂ) * (-(Δ : ℂ)))) t :=
      hmul.cexp
    have hsq : HasDerivAt (fun s : ℝ => (1 / 2 : ℂ) * ((θ : ℂ) * ((z - s * Δ : ℝ) : ℂ)) ^ 2)
        ((1 / 2 : ℂ) * (2 * ((θ : ℂ) * ((z - t * Δ : ℝ) : ℂ)) * ((θ : ℂ) * (-(Δ : ℂ))))) t := by
      have h2 := (hlin.const_mul (θ : ℂ)).pow 2
      simpa [mul_assoc] using h2.const_mul (1 / 2 : ℂ)
    convert (((hexp.sub_const 1).sub hmul).add hsq) using 1
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf; rw [hI2]; ring
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(-Complex.I * (θ : ℂ) * (Δ : ℂ))
        * (Complex.exp (Complex.I * (θ : ℂ) * ((z - t * Δ : ℝ) : ℂ))
            - 1 - Complex.I * (θ : ℂ) * ((z - t * Δ : ℝ) : ℂ))‖
        ≤ 4 * |θ| ^ 3 * |Δ| * (z ^ 2 + Δ ^ 2) := fun t ht => by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 := cexp_I_taylor2_bound (θ * (z - t * Δ))
    have hrew : Complex.I * ((θ * (z - t * Δ) : ℝ) : ℂ) = Complex.I * (θ : ℂ) * ((z - t * Δ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hrew] at h2
    have hzt : (z - t * Δ) ^ 2 ≤ 2 * (z ^ 2 + Δ ^ 2) := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht.1, ht.2]
      have h1 : (z - t * Δ) ^ 2 ≤ 2 * z ^ 2 + 2 * (t * Δ) ^ 2 := by nlinarith only [sq_nonneg (z + t * Δ)]
      have h2' : (t * Δ) ^ 2 ≤ Δ ^ 2 := by
        have := mul_le_mul_of_nonneg_right ht2 (sq_nonneg Δ)
        linarith only [this, show (t * Δ) ^ 2 = t ^ 2 * Δ ^ 2 by ring]
      linarith only [h1, h2']
    have hmul_le : 2 * (θ * (z - t * Δ)) ^ 2 ≤ 4 * θ ^ 2 * (z ^ 2 + Δ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hzt (show 0 ≤ 2 * θ ^ 2 by positivity)
      linarith only [this, show 2 * (θ * (z - t * Δ)) ^ 2 = 2 * θ ^ 2 * (z - t * Δ) ^ 2 by ring]
    have hfinal := mul_le_mul_of_nonneg_left (le_trans h2 hmul_le) (mul_nonneg (abs_nonneg θ) (abs_nonneg Δ))
    have hθ3 : |θ| * |Δ| * (4 * θ ^ 2 * (z ^ 2 + Δ ^ 2)) = 4 * |θ| ^ 3 * |Δ| * (z ^ 2 + Δ ^ 2) := by
      rw [← sq_abs θ]; ring
    linarith only [hfinal, hθ3]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t => (-Complex.I * (θ : ℂ) * (Δ : ℂ))
        * (Complex.exp (Complex.I * (θ : ℂ) * ((z - t * Δ : ℝ) : ℂ))
            - 1 - Complex.I * (θ : ℂ) * ((z - t * Δ : ℝ) : ℂ)))
    (s := Set.Icc (0 : ℝ) 1) (C := 4 * |θ| ^ 3 * |Δ| * (z ^ 2 + Δ ^ 2))
    (fun t _ => (hf_deriv t).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [f, one_mul, zero_mul, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  exact hmvt

/-- Centered single-Bernoulli characteristic function `h(q, w) = (1 - q) e^{-i q w} + q e^{i (1 - q) w}`. -/
public noncomputable def bernCentCF (q w : ℝ) : ℂ :=
  ((1 - q : ℝ) : ℂ) * Complex.exp (-Complex.I * (w : ℂ) * (q : ℂ))
    + (q : ℂ) * Complex.exp (Complex.I * (w : ℂ) * ((1 - q : ℝ) : ℂ))

/-- Exact product identity `colCharFnCent b (binomPMF b q) (q * b) w = (bernCentCF q w)^b`. -/
public theorem binomCentCF_eq_pow (b : ℕ) (q w : ℝ) :
    colCharFnCent b (binomPMF b q) (q * (b : ℝ)) w = (bernCentCF q w) ^ b := by
  rw [colCharFnCent_eq_mul, binomCharFn_eq_pow]
  have hexp_b : Complex.exp (-Complex.I * (w : ℂ) * ((q * (b : ℝ) : ℝ) : ℂ))
      = (Complex.exp (-Complex.I * (w : ℂ) * (q : ℂ))) ^ b := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hexp_b, ← mul_pow]
  congr 1
  unfold bernCentCF
  rw [add_mul, mul_assoc (q : ℂ), ← Complex.exp_add]
  congr 1
  congr 2; push_cast; ring

/-- Exact 3rd-order Bernoulli remainder `bernRem3 q w = bernCentCF q w - (1 - q(1 - q) w^2 / 2)`. -/
public noncomputable def bernRem3 (q w : ℝ) : ℂ :=
  bernCentCF q w - (1 - (((1 / 2 : ℝ) * q * (1 - q) * w ^ 2 : ℝ) : ℂ))

theorem bernRem3_eq_g3 (q w : ℝ) :
    bernRem3 q w = ((1 - q : ℝ) : ℂ) * g3Rem w (-q) + (q : ℂ) * g3Rem w (1 - q) := by
  unfold bernRem3 bernCentCF g3Rem
  push_cast
  have h1 : Complex.I * (w : ℂ) * -(q : ℂ) = -Complex.I * (w : ℂ) * (q : ℂ) := by ring
  rw [h1]; ring

theorem norm_bernCentCF_sub_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : ℝ) :
    ‖bernCentCF q w - 1‖ ≤ 2 * q * (1 - q) * w ^ 2 := by
  have hrew : bernCentCF q w - 1
      = ((1 - q : ℝ) : ℂ) * (Complex.exp (Complex.I * ((-w * q : ℝ) : ℂ)) - 1 - Complex.I * ((-w * q : ℝ) : ℂ))
        + (q : ℂ) * (Complex.exp (Complex.I * ((w * (1 - q) : ℝ) : ℂ)) - 1 - Complex.I * ((w * (1 - q) : ℝ) : ℂ)) := by
    unfold bernCentCF; push_cast
    have h1 : Complex.I * (-(w : ℂ) * (q : ℂ)) = -Complex.I * (w : ℂ) * (q : ℂ) := by ring
    have h2 : Complex.I * ((w : ℂ) * (1 - (q : ℂ))) = Complex.I * (w : ℂ) * (1 - (q : ℂ)) := by ring
    rw [h1, h2]; ring
  rw [hrew]
  have h1 := cexp_I_taylor2_bound (-w * q)
  have h2 := cexp_I_taylor2_bound (w * (1 - q))
  have htri := norm_add_le
    (((1 - q : ℝ) : ℂ) * (Complex.exp (Complex.I * ((-w * q : ℝ) : ℂ)) - 1 - Complex.I * ((-w * q : ℝ) : ℂ)))
    ((q : ℂ) * (Complex.exp (Complex.I * ((w * (1 - q) : ℝ) : ℂ)) - 1 - Complex.I * ((w * (1 - q) : ℝ) : ℂ)))
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith only [hq1]), abs_of_nonneg hq0] at htri
  have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith only [hq1] : 0 ≤ 1 - q)
  have hm2 := mul_le_mul_of_nonneg_left h2 hq0
  linarith only [htri, hm1, hm2,
    show (1 - q) * (2 * (-w * q) ^ 2) + q * (2 * (w * (1 - q)) ^ 2) = 2 * q * (1 - q) * w ^ 2 by ring]

/-- 1D MVT bound for scaling `w ↦ r * w` of `bernRem3 q w` (Piece III of Lemma 3.5):
`‖bernRem3 q (r * θ) - bernRem3 q θ‖ ≤ 4 * q * (1 - q) * |r - 1| * (max 1 r)^2 * |θ|^3`. -/
theorem norm_bernRem3_scale_diff_le {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (θ : ℝ) :
    ‖bernRem3 q (r * θ) - bernRem3 q θ‖ ≤ 4 * q * (1 - q) * |r - 1| * (max 1 r) ^ 2 * |θ| ^ 3 := by
  let f : ℝ → ℂ := fun t => bernRem3 q ((1 + t * (r - 1)) * θ)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f
      (let w := (1 + t * (r - 1)) * θ
       (((r - 1) * θ : ℝ) : ℂ) * (q : ℂ) * ((1 - q : ℝ) : ℂ) * Complex.I
        * ((Complex.exp (Complex.I * ((w * (1 - q) : ℝ) : ℂ)) - 1 - Complex.I * ((w * (1 - q) : ℝ) : ℂ))
            - (Complex.exp (Complex.I * ((-w * q : ℝ) : ℂ)) - 1 - Complex.I * ((-w * q : ℝ) : ℂ)))) t := fun t => by
    dsimp only [f, bernRem3, bernCentCF]
    set w : ℝ := (1 + t * (r - 1)) * θ
    have hw : HasDerivAt (fun s : ℝ => (((1 + s * (r - 1)) * θ : ℝ) : ℂ)) ((((r - 1) * θ : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (1 + s * (r - 1)) * θ) ((r - 1) * θ) t := by
        simpa using (((hasDerivAt_id t).mul_const (r - 1)).const_add 1).mul_const θ
      exact h1.ofReal_comp
    have he1 : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (((1 + s * (r - 1)) * θ : ℝ) : ℂ) * (q : ℂ)))
        (Complex.exp (-Complex.I * (w : ℂ) * (q : ℂ)) * (-Complex.I * (((r - 1) * θ : ℝ) : ℂ) * (q : ℂ))) t := by
      have harg := (hw.const_mul (-Complex.I)).mul_const (q : ℂ)
      exact harg.cexp
    have he2 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (((1 + s * (r - 1)) * θ : ℝ) : ℂ) * ((1 - q : ℝ) : ℂ)))
        (Complex.exp (Complex.I * (w : ℂ) * ((1 - q : ℝ) : ℂ)) * (Complex.I * (((r - 1) * θ : ℝ) : ℂ) * ((1 - q : ℝ) : ℂ))) t := by
      have harg := (hw.const_mul Complex.I).mul_const ((1 - q : ℝ) : ℂ)
      exact harg.cexp
    have hquad : HasDerivAt (fun s : ℝ => (1 : ℂ) - (((1 / 2 : ℝ) * q * (1 - q) * ((1 + s * (r - 1)) * θ) ^ 2 : ℝ) : ℂ))
        (-((((1 / 2 : ℝ) * q * (1 - q) : ℝ) : ℂ) * (2 * (w : ℂ) * (((r - 1) * θ : ℝ) : ℂ)))) t := by
      have hsq := (hw.pow 2).const_mul (((1 / 2 : ℝ) * q * (1 - q) : ℝ) : ℂ)
      have hfun : (fun s : ℝ => (1 : ℂ) - (((1 / 2 : ℝ) * q * (1 - q) * ((1 + s * (r - 1)) * θ) ^ 2 : ℝ) : ℂ))
          = fun s : ℝ => (1 : ℂ) - (((1 / 2 : ℝ) * q * (1 - q) : ℝ) : ℂ) * (((1 + s * (r - 1)) * θ : ℝ) : ℂ) ^ 2 := by
        funext s; push_cast; ring
      rw [hfun]
      convert hsq.const_sub 1 using 1; ring
    have htot := ((he1.const_mul ((1 - q : ℝ) : ℂ)).add (he2.const_mul (q : ℂ))).sub hquad
    convert htot using 1
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    have ha : Complex.I * ((w : ℂ) * (1 - (q : ℂ))) = Complex.I * (w : ℂ) * (1 - (q : ℂ)) := by ring
    have hb : Complex.I * (-(w : ℂ) * (q : ℂ)) = -Complex.I * (w : ℂ) * (q : ℂ) := by ring
    rw [ha, hb]; ring_nf; rw [hI2]; ring
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖let w := (1 + t * (r - 1)) * θ
       (((r - 1) * θ : ℝ) : ℂ) * (q : ℂ) * ((1 - q : ℝ) : ℂ) * Complex.I
        * ((Complex.exp (Complex.I * ((w * (1 - q) : ℝ) : ℂ)) - 1 - Complex.I * ((w * (1 - q) : ℝ) : ℂ))
            - (Complex.exp (Complex.I * ((-w * q : ℝ) : ℂ)) - 1 - Complex.I * ((-w * q : ℝ) : ℂ)))‖
        ≤ 4 * q * (1 - q) * |r - 1| * (max 1 r) ^ 2 * |θ| ^ 3 := fun t ht => by
    dsimp only
    set w : ℝ := (1 + t * (r - 1)) * θ
    have h1q0 : 0 ≤ 1 - q := by linarith only [hq1]
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hq0, abs_of_nonneg h1q0]
    have htri := norm_sub_le
      (Complex.exp (Complex.I * ((w * (1 - q) : ℝ) : ℂ)) - 1 - Complex.I * ((w * (1 - q) : ℝ) : ℂ))
      (Complex.exp (Complex.I * ((-w * q : ℝ) : ℂ)) - 1 - Complex.I * ((-w * q : ℝ) : ℂ))
    have h1 := cexp_I_taylor2_bound (w * (1 - q))
    have h2 := cexp_I_taylor2_bound (-w * q)
    have hsum : 2 * (w * (1 - q)) ^ 2 + 2 * (-w * q) ^ 2 ≤ 4 * w ^ 2 := by
      have hq2 : (1 - q) ^ 2 + q ^ 2 ≤ 2 := by nlinarith only [hq0, hq1]
      have h := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 2 * w ^ 2 by positivity)
      linarith only [h, show 2 * (w * (1 - q)) ^ 2 + 2 * (-w * q) ^ 2 = 2 * w ^ 2 * ((1 - q) ^ 2 + q ^ 2) by ring]
    have hw_abs : |1 + t * (r - 1)| ≤ max 1 r := by
      have hlo : 0 ≤ 1 + t * (r - 1) := by nlinarith only [ht.1, ht.2, hr0]
      rw [abs_of_nonneg hlo]
      rcases le_or_gt 1 r with h1r | h1r
      · rw [max_eq_right h1r]; nlinarith only [ht.1, ht.2, h1r]
      · rw [max_eq_left h1r.le]; nlinarith only [ht.1, ht.2, h1r]
    have hw2 : w ^ 2 ≤ (max 1 r) ^ 2 * θ ^ 2 := by
      dsimp only [w]
      have h := pow_le_pow_left₀ (abs_nonneg _) hw_abs 2
      rw [sq_abs] at h
      have hm := mul_le_mul_of_nonneg_right h (sq_nonneg θ)
      linarith only [hm, show ((1 + t * (r - 1)) * θ) ^ 2 = (1 + t * (r - 1)) ^ 2 * θ ^ 2 by ring]
    have h4w2 : 4 * w ^ 2 ≤ 4 * ((max 1 r) ^ 2 * θ ^ 2) := by linarith only [hw2]
    have hmul := mul_le_mul_of_nonneg_left (le_trans htri (le_trans (add_le_add h1 h2) (le_trans hsum h4w2)))
      (show 0 ≤ |r - 1| * |θ| * q * (1 - q) by positivity)
    have hrew : |r - 1| * |θ| * q * (1 - q) * (4 * ((max 1 r) ^ 2 * θ ^ 2))
        = 4 * q * (1 - q) * |r - 1| * (max 1 r) ^ 2 * |θ| ^ 3 := by
      rw [← sq_abs θ]; ring
    linarith only [hmul, hrew]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (s := Set.Icc (0 : ℝ) 1)
    (C := 4 * q * (1 - q) * |r - 1| * (max 1 r) ^ 2 * |θ| ^ 3)
    (fun t _ => (hf_deriv t).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [f, one_mul, zero_mul, add_zero, add_sub_cancel, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  exact hmvt

/-- 1D MVT bound for probability shift `q₂ ↦ q₁` of `bernRem3 q θ` (Piece II of Lemma 3.5):
`‖bernRem3 q₁ θ - bernRem3 q₂ θ‖ ≤ 20 * |q₁ - q₂| * |θ|^3`. -/
theorem norm_bernRem3_prob_diff_le {q₁ q₂ : ℝ} (hq10 : 0 ≤ q₁) (hq11 : q₁ ≤ 1)
    (hq20 : 0 ≤ q₂) (hq21 : q₂ ≤ 1) (θ : ℝ) :
    ‖bernRem3 q₁ θ - bernRem3 q₂ θ‖ ≤ 20 * |q₁ - q₂| * |θ| ^ 3 := by
  let f : ℝ → ℂ := fun t => bernRem3 (q₂ + t * (q₁ - q₂)) θ
  have hf_deriv : ∀ t : ℝ, HasDerivAt f
      (let q := q₂ + t * (q₁ - q₂)
       ((q₁ - q₂ : ℝ) : ℂ)
        * (g3Rem θ (1 - q) - g3Rem θ (-q)
            - Complex.I * (θ : ℂ) * ((1 - q : ℝ) : ℂ) * (Complex.exp (Complex.I * ((-θ * q : ℝ) : ℂ)) - 1 - Complex.I * ((-θ * q : ℝ) : ℂ))
            - Complex.I * (θ : ℂ) * (q : ℂ) * (Complex.exp (Complex.I * ((θ * (1 - q) : ℝ) : ℂ)) - 1 - Complex.I * ((θ * (1 - q) : ℝ) : ℂ)))) t := fun t => by
    dsimp only [f, bernRem3, bernCentCF]
    set q : ℝ := q₂ + t * (q₁ - q₂)
    have hq : HasDerivAt (fun s : ℝ => ((q₂ + s * (q₁ - q₂) : ℝ) : ℂ)) ((q₁ - q₂ : ℝ) : ℂ) t := by
      have h1 : HasDerivAt (fun s : ℝ => q₂ + s * (q₁ - q₂)) (q₁ - q₂) t := by
        simpa using ((hasDerivAt_id t).mul_const (q₁ - q₂)).const_add q₂
      exact h1.ofReal_comp
    have h1q : HasDerivAt (fun s : ℝ => ((1 - (q₂ + s * (q₁ - q₂)) : ℝ) : ℂ)) (-((q₁ - q₂ : ℝ) : ℂ)) t := by
      have hfun : (fun s : ℝ => ((1 - (q₂ + s * (q₁ - q₂)) : ℝ) : ℂ)) = fun s : ℝ => (1 : ℂ) - ((q₂ + s * (q₁ - q₂) : ℝ) : ℂ) := by
        funext s; push_cast; ring
      rw [hfun]; exact hq.const_sub 1
    have he1 : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (θ : ℂ) * ((q₂ + s * (q₁ - q₂) : ℝ) : ℂ)))
        (Complex.exp (-Complex.I * (θ : ℂ) * (q : ℂ)) * (-Complex.I * (θ : ℂ) * ((q₁ - q₂ : ℝ) : ℂ))) t :=
      (hq.const_mul (-Complex.I * (θ : ℂ))).cexp
    have he2 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (θ : ℂ) * ((1 - (q₂ + s * (q₁ - q₂)) : ℝ) : ℂ)))
        (Complex.exp (Complex.I * (θ : ℂ) * ((1 - q : ℝ) : ℂ)) * (Complex.I * (θ : ℂ) * (-((q₁ - q₂ : ℝ) : ℂ)))) t :=
      (h1q.const_mul (Complex.I * (θ : ℂ))).cexp
    have hquad : HasDerivAt (fun s : ℝ => (1 : ℂ) - (((1 / 2 : ℝ) * (q₂ + s * (q₁ - q₂)) * (1 - (q₂ + s * (q₁ - q₂))) * θ ^ 2 : ℝ) : ℂ))
        (-((1 / 2 : ℂ) * (((q₁ - q₂ : ℝ) : ℂ) * ((1 - q : ℝ) : ℂ) + (q : ℂ) * (-((q₁ - q₂ : ℝ) : ℂ))) * (θ : ℂ) ^ 2)) t := by
      have hprod := ((hq.mul h1q).const_mul (1 / 2 : ℂ)).mul_const ((θ : ℂ) ^ 2)
      have hfun : (fun s : ℝ => (1 : ℂ) - (((1 / 2 : ℝ) * (q₂ + s * (q₁ - q₂)) * (1 - (q₂ + s * (q₁ - q₂))) * θ ^ 2 : ℝ) : ℂ))
          = fun s : ℝ => (1 : ℂ) - (1 / 2 : ℂ) * (((q₂ + s * (q₁ - q₂) : ℝ) : ℂ) * ((1 - (q₂ + s * (q₁ - q₂)) : ℝ) : ℂ)) * (θ : ℂ) ^ 2 := by
        funext s; push_cast; ring
      rw [hfun]; exact hprod.const_sub 1
    have htot := ((h1q.mul he1).add (hq.mul he2)).sub hquad
    have hq_def : (q₂ + t * (q₁ - q₂) : ℝ) = q := rfl
    simp only [hq_def] at htot
    convert htot using 1
    unfold g3Rem
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    have ha : Complex.I * ((θ : ℂ) * (1 - (q : ℂ))) = Complex.I * (θ : ℂ) * (1 - (q : ℂ)) := by ring
    have hb : Complex.I * (-(θ : ℂ) * (q : ℂ)) = -Complex.I * (θ : ℂ) * (q : ℂ) := by ring
    have hc : Complex.I * (θ : ℂ) * -(q : ℂ) = -Complex.I * (θ : ℂ) * (q : ℂ) := by ring
    rw [ha, hb, hc]; ring
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖let q := q₂ + t * (q₁ - q₂)
       ((q₁ - q₂ : ℝ) : ℂ)
        * (g3Rem θ (1 - q) - g3Rem θ (-q)
            - Complex.I * (θ : ℂ) * ((1 - q : ℝ) : ℂ) * (Complex.exp (Complex.I * ((-θ * q : ℝ) : ℂ)) - 1 - Complex.I * ((-θ * q : ℝ) : ℂ))
            - Complex.I * (θ : ℂ) * (q : ℂ) * (Complex.exp (Complex.I * ((θ * (1 - q) : ℝ) : ℂ)) - 1 - Complex.I * ((θ * (1 - q) : ℝ) : ℂ)))‖
        ≤ 20 * |q₁ - q₂| * |θ| ^ 3 := fun t ht => by
    dsimp only
    set q : ℝ := q₂ + t * (q₁ - q₂)
    have hq0 : 0 ≤ q := by dsimp only [q]; nlinarith only [ht.1, ht.2, hq10, hq20]
    have hq1 : q ≤ 1 := by dsimp only [q]; nlinarith only [ht.1, ht.2, hq11, hq21]
    have h1q0 : 0 ≤ 1 - q := by linarith only [hq1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hg1 : ‖g3Rem θ (1 - q)‖ ≤ 4 * |θ| ^ 3 := by
      have h := cexp_I_taylor3_bound θ (1 - q)
      have h1 : |1 - q| ^ 3 ≤ 1 := by
        rw [abs_of_nonneg h1q0]; exact pow_le_one₀ h1q0 (by linarith only [hq0])
      nlinarith only [h, h1, pow_nonneg (abs_nonneg θ) 3]
    have hg2 : ‖g3Rem θ (-q)‖ ≤ 4 * |θ| ^ 3 := by
      have h := cexp_I_taylor3_bound θ (-q)
      have h1 : |-q| ^ 3 ≤ 1 := by
        rw [abs_neg, abs_of_nonneg hq0]; exact pow_le_one₀ hq0 hq1
      nlinarith only [h, h1, pow_nonneg (abs_nonneg θ) 3]
    have ht1 : ‖Complex.I * (θ : ℂ) * ((1 - q : ℝ) : ℂ)
        * (Complex.exp (Complex.I * ((-θ * q : ℝ) : ℂ)) - 1 - Complex.I * ((-θ * q : ℝ) : ℂ))‖ ≤ 2 * |θ| ^ 3 := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1q0]
      have h := cexp_I_taylor2_bound (-θ * q)
      have h1 : (1 - q) * (2 * (-θ * q) ^ 2) ≤ 2 * θ ^ 2 := by
        have hq2 : (1 - q) * q ^ 2 ≤ 1 := by nlinarith only [hq0, hq1, sq_nonneg q]
        have hm := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 2 * θ ^ 2 by positivity)
        linarith only [hm, show (1 - q) * (2 * (-θ * q) ^ 2) = 2 * θ ^ 2 * ((1 - q) * q ^ 2) by ring]
      have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg θ) h1q0)
      have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg θ)
      have hθ3 : |θ| * (2 * θ ^ 2) = 2 * |θ| ^ 3 := by rw [← sq_abs θ]; ring
      linarith only [h2, h3, hθ3,
        show |θ| * (1 - q) * (2 * (-θ * q) ^ 2) = |θ| * ((1 - q) * (2 * (-θ * q) ^ 2)) by ring]
    have ht2 : ‖Complex.I * (θ : ℂ) * (q : ℂ)
        * (Complex.exp (Complex.I * ((θ * (1 - q) : ℝ) : ℂ)) - 1 - Complex.I * ((θ * (1 - q) : ℝ) : ℂ))‖ ≤ 2 * |θ| ^ 3 := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq0]
      have h := cexp_I_taylor2_bound (θ * (1 - q))
      have h1 : q * (2 * (θ * (1 - q)) ^ 2) ≤ 2 * θ ^ 2 := by
        have hq2 : q * (1 - q) ^ 2 ≤ 1 := by nlinarith only [hq0, hq1, sq_nonneg (1 - q)]
        have hm := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 2 * θ ^ 2 by positivity)
        linarith only [hm, show q * (2 * (θ * (1 - q)) ^ 2) = 2 * θ ^ 2 * (q * (1 - q) ^ 2) by ring]
      have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg θ) hq0)
      have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg θ)
      have hθ3 : |θ| * (2 * θ ^ 2) = 2 * |θ| ^ 3 := by rw [← sq_abs θ]; ring
      linarith only [h2, h3, hθ3,
        show |θ| * q * (2 * (θ * (1 - q)) ^ 2) = |θ| * (q * (2 * (θ * (1 - q)) ^ 2)) by ring]
    have htri : ‖g3Rem θ (1 - q) - g3Rem θ (-q)
            - Complex.I * (θ : ℂ) * ((1 - q : ℝ) : ℂ) * (Complex.exp (Complex.I * ((-θ * q : ℝ) : ℂ)) - 1 - Complex.I * ((-θ * q : ℝ) : ℂ))
            - Complex.I * (θ : ℂ) * (q : ℂ) * (Complex.exp (Complex.I * ((θ * (1 - q) : ℝ) : ℂ)) - 1 - Complex.I * ((θ * (1 - q) : ℝ) : ℂ))‖
        ≤ 12 * |θ| ^ 3 := by
      have h1 := norm_sub_le (g3Rem θ (1 - q) - g3Rem θ (-q)
        - Complex.I * (θ : ℂ) * ((1 - q : ℝ) : ℂ) * (Complex.exp (Complex.I * ((-θ * q : ℝ) : ℂ)) - 1 - Complex.I * ((-θ * q : ℝ) : ℂ)))
        (Complex.I * (θ : ℂ) * (q : ℂ) * (Complex.exp (Complex.I * ((θ * (1 - q) : ℝ) : ℂ)) - 1 - Complex.I * ((θ * (1 - q) : ℝ) : ℂ)))
      have h2 := norm_sub_le (g3Rem θ (1 - q) - g3Rem θ (-q))
        (Complex.I * (θ : ℂ) * ((1 - q : ℝ) : ℂ) * (Complex.exp (Complex.I * ((-θ * q : ℝ) : ℂ)) - 1 - Complex.I * ((-θ * q : ℝ) : ℂ)))
      have h3 := norm_sub_le (g3Rem θ (1 - q)) (g3Rem θ (-q))
      linarith only [h1, h2, h3, hg1, hg2, ht1, ht2]
    have hmul := mul_le_mul_of_nonneg_left htri (abs_nonneg (q₁ - q₂))
    have hnn : 0 ≤ |q₁ - q₂| * |θ| ^ 3 := by positivity
    linarith only [hmul, hnn, show |q₁ - q₂| * (12 * |θ| ^ 3) = 12 * (|q₁ - q₂| * |θ| ^ 3) by ring,
      show 20 * |q₁ - q₂| * |θ| ^ 3 = 20 * (|q₁ - q₂| * |θ| ^ 3) by ring]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (s := Set.Icc (0 : ℝ) 1) (C := 20 * |q₁ - q₂| * |θ| ^ 3)
    (fun t _ => (hf_deriv t).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [f, one_mul, zero_mul, add_zero, add_sub_cancel, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  exact hmvt

set_option maxHeartbeats 600000 in
/-- **Case B' Fourier Peak Ratio Bound (`0 < n_> < n_i / 2`, `α = 0`):**
On any column subset `J ⊆ univ` with `Si_le := ∑_{j ∈ J} b_j x (1 - x) > Si / 2`,
`Si_til_le := ∑_{j ∈ J} σ̃_j^2 ≥ Si_le / 2`, and `δ_i ≤ δ_0`:
`(∑ m ∈ slice, ∏ j, p j (m j)) / binomPMF n_i x a_i`
`≤ √(Si / Si_til_le) * exp(1 / (6 * Si) + 400000 * ρ / Si_le) + 3 * √Si * (exp(-(1 / 400000) * Si * δ_i^2) + exp(-(1 / (4 * 10^10 * ρ)) * Si))`. -/
public theorem engine1_caseB_ratio_le {k n_i a_i ρ : ℕ} {J : Finset (Fin k)}
    {b : Fin k → ℕ} {p : Fin k → ℕ → ℝ} {δ_i : ℝ}
    (ha1 : 1 ≤ a_i) (han : a_i < n_i) (hρ : 1000 ≤ ρ)
    (hsum_b : ∑ j : Fin k, b j = n_i)
    (hp_lo : ∀ j ∈ J, ∀ m ∈ range (b j + 1), Real.exp (-(1 / 2 : ℝ)) * binomPMF (b j) ((a_i : ℝ) / (n_i : ℝ)) m ≤ p j m)
    (hp_hi : ∀ j ∈ J, ∀ m ∈ range (b j + 1), p j m ≤ Real.exp (1 / 2 : ℝ) * binomPMF (b j) ((a_i : ℝ) / (n_i : ℝ)) m)
    (hp_nn : ∀ j, ∀ m ∈ range (b j + 1), 0 ≤ p j m)
    (hp_sum : ∀ j, ∑ m ∈ range (b j + 1), p j m = 1)
    (hp_tv : ∀ j ∈ J, ∑ m ∈ range (b j + 1), |p j m - binomPMF (b j) ((a_i : ℝ) / (n_i : ℝ)) m| ≤ 1 / 20000)
    (hσ2_le : ∀ j ∈ J, (b j : ℝ) * ((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)) ≤ 24 * (ρ : ℝ))
    (hJ_half : ((a_i : ℝ) * (1 - (a_i : ℝ) / (n_i : ℝ))) / 2 ≤ ∑ j ∈ J, (b j : ℝ) * ((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)))
    (hδ_pos : 0 < δ_i) (hδ_le : δ_i ≤ 1 / (80 * Real.sqrt (12 * (ρ : ℝ))))
    (hδ_quartic : 500 * (ρ : ℝ) * (∑ j ∈ J, (b j : ℝ) * ((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ))) * δ_i ^ 4 ≤ 1 / 2) :
    let x : ℝ := (a_i : ℝ) / (n_i : ℝ)
    let Si : ℝ := (a_i : ℝ) * (1 - x)
    let Si_le : ℝ := ∑ j ∈ J, (b j : ℝ) * x * (1 - x)
    let Si_til_le : ℝ := ∑ j ∈ J, ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - ∑ r ∈ range (b j + 1), p j r * (r : ℝ)) ^ 2
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = a_i)
    (∑ m ∈ slice, ∏ j : Fin k, p j (m j)) / binomPMF n_i x a_i
      ≤ Real.sqrt (Si / Si_til_le) * Real.exp (1 / (12 * (a_i : ℝ)) + 1 / (12 * ((n_i - a_i : ℕ) : ℝ)) + 500000 * (ρ : ℝ) / Si_le)
        + 3 * Real.sqrt Si * (Real.exp (-(1 / 400000) * Si * δ_i ^ 2) + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)) := by
  intro x Si Si_le Si_til_le box slice
  have hρ_ge : (1000 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ_ge]
  have hn_pos : (0 : ℝ) < (n_i : ℝ) := by exact_mod_cast (by omega : 0 < n_i)
  have ha_pos : (0 : ℝ) < (a_i : ℝ) := by positivity
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx1 : x ≤ 1 := by dsimp only [x]; rw [div_le_one hn_pos]; exact_mod_cast han.le
  have h1x_pos : 0 < 1 - x := by dsimp only [x]; rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast han
  have hSi_pos : 0 < Si := mul_pos ha_pos h1x_pos
  have hSi_le_pos : 0 < Si_le := lt_of_lt_of_le (by positivity) hJ_half
  -- Lower bound `Si_til_le ≥ (1/2) * Si_le` (using `e^{-1/2} ≥ 1/2`):
  have hcol_var_ge : ∀ j ∈ J, ((b j : ℝ) * x * (1 - x)) / 2
      ≤ ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - ∑ r ∈ range (b j + 1), p j r * (r : ℝ)) ^ 2 := fun j hj => by
    set μj : ℝ := ∑ r ∈ range (b j + 1), p j r * (r : ℝ)
    set σ2j : ℝ := (b j : ℝ) * x * (1 - x)
    have hμ_bin : ∑ m ∈ range (b j + 1), binomPMF (b j) x m * (m : ℝ) = x * (b j : ℝ) := by
      have h1 := binom_falling_moment 1 (b j) x
      simp only [fallingReal, pow_one, mul_one] at h1
      linarith only [h1, show (b j : ℝ) * x = x * (b j : ℝ) by ring]
    have hmin : σ2j + (μj - x * (b j : ℝ)) ^ 2 = ∑ m ∈ range (b j + 1), binomPMF (b j) x m * ((m : ℝ) - μj) ^ 2 := by
      have h1 : ∀ m ∈ range (b j + 1),
          binomPMF (b j) x m * ((m : ℝ) - μj) ^ 2
            = binomPMF (b j) x m * ((m : ℝ) - x * (b j : ℝ)) ^ 2
              - 2 * (μj - x * (b j : ℝ)) * (binomPMF (b j) x m * (m : ℝ))
              + 2 * (μj - x * (b j : ℝ)) * (x * (b j : ℝ)) * binomPMF (b j) x m
              + (μj - x * (b j : ℝ)) ^ 2 * binomPMF (b j) x m := fun m _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, binomPMF_sum_eq_one, hμ_bin, binom_central_pow_2]
      dsimp only [σ2j]; ring
    have h2 : Real.exp (-(1 / 2 : ℝ)) * ∑ m ∈ range (b j + 1), binomPMF (b j) x m * ((m : ℝ) - μj) ^ 2
        ≤ ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μj) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have h3 := mul_le_mul_of_nonneg_right (hp_lo j hj m hm) (sq_nonneg ((m : ℝ) - μj))
      linarith only [h3, show Real.exp (-(1 / 2 : ℝ)) * (binomPMF (b j) x m * ((m : ℝ) - μj) ^ 2)
          = Real.exp (-(1 / 2 : ℝ)) * binomPMF (b j) x m * ((m : ℝ) - μj) ^ 2 by ring]
    rw [← hmin] at h2
    have he_nhalf : 1 / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := 1 / 2) (by norm_num))).2
        norm_num at h; linarith only [h]
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith only [he_half]
    have hσ2j_nn : 0 ≤ σ2j := by dsimp only [σ2j]; positivity
    nlinarith only [h2, he_nhalf, hσ2j_nn, sq_nonneg (μj - x * (b j : ℝ)), Real.exp_pos (-(1 / 2 : ℝ))]
  have hSi_til_ge : Si_le / 2 ≤ Si_til_le := by
    dsimp only [Si_le, Si_til_le]
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hcol_var_ge
  have hSi_til_pos : 0 < Si_til_le := lt_of_lt_of_le (by positivity) hSi_til_ge
  -- Major-arc single-column quartic bound for ALL `j ∈ J` and ALL `θ ∈ ℝ`:
  -- `‖colCharFn (b j) (p j) θ‖ ≤ exp(-(1/2) σ̃_j^2 θ^2 + 500 ρ σ_j^2 θ^4)`!
  have hmajor_col : ∀ j ∈ J, ∀ θ : ℝ,
      ‖colCharFn (b j) (p j) θ‖
        ≤ Real.exp (-(1 / 2) * (∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - ∑ r ∈ range (b j + 1), p j r * (r : ℝ)) ^ 2) * θ ^ 2
            + 500 * (ρ : ℝ) * ((b j : ℝ) * x * (1 - x)) * θ ^ 4) := fun j hj θ => by
    set μj : ℝ := ∑ r ∈ range (b j + 1), p j r * (r : ℝ)
    set σ2j : ℝ := (b j : ℝ) * x * (1 - x)
    set σ2tj : ℝ := ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μj) ^ 2
    have hσ2j_nn : 0 ≤ σ2j := by dsimp only [σ2j]; positivity
    have hσ2j_le : σ2j ≤ 24 * (ρ : ℝ) := hσ2_le j hj
    have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := 1 / 2) (by norm_num))).2
      norm_num at h; linarith only [h]
    have hμ_bin : ∑ m ∈ range (b j + 1), binomPMF (b j) x m * (m : ℝ) = x * (b j : ℝ) := by
      have h1 := binom_falling_moment 1 (b j) x
      simp only [fallingReal, pow_one, mul_one] at h1
      linarith only [h1, show (b j : ℝ) * x = x * (b j : ℝ) by ring]
    have hσ2tj_le : σ2tj ≤ 2 * σ2j := by
      have hmin : σ2tj ≤ ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - x * (b j : ℝ)) ^ 2 := by
        have hid : ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - x * (b j : ℝ)) ^ 2
            = σ2tj + (μj - x * (b j : ℝ)) ^ 2 := by
          dsimp only [σ2tj]
          have h1 : ∀ m ∈ range (b j + 1),
              p j m * ((m : ℝ) - x * (b j : ℝ)) ^ 2
                = p j m * ((m : ℝ) - μj) ^ 2 + 2 * (μj - x * (b j : ℝ)) * (p j m * (m : ℝ))
                  - 2 * (μj - x * (b j : ℝ)) * μj * p j m + (μj - x * (b j : ℝ)) ^ 2 * p j m :=
            fun m _ => by ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum j]
          dsimp only [μj]; ring
        rw [hid]; linarith only [sq_nonneg (μj - x * (b j : ℝ))]
      refine le_trans hmin ?_
      have h2 : ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - x * (b j : ℝ)) ^ 2
          ≤ Real.exp (1 / 2 : ℝ) * ∑ m ∈ range (b j + 1), binomPMF (b j) x m * ((m : ℝ) - x * (b j : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have := mul_le_mul_of_nonneg_right (hp_hi j hj m hm) (sq_nonneg ((m : ℝ) - x * (b j : ℝ)))
        linarith only [this, show Real.exp (1 / 2 : ℝ) * binomPMF (b j) x m * ((m : ℝ) - x * (b j : ℝ)) ^ 2
            = Real.exp (1 / 2 : ℝ) * (binomPMF (b j) x m * ((m : ℝ) - x * (b j : ℝ)) ^ 2) by ring]
      rw [binom_central_pow_2] at h2
      exact le_trans h2 (by nlinarith only [he_half, hσ2j_nn])
    have hμ_diff_sq : (μj - x * (b j : ℝ)) ^ 2 ≤ 4 * σ2j := by
      have hmin : σ2j + (μj - x * (b j : ℝ)) ^ 2 = ∑ m ∈ range (b j + 1), binomPMF (b j) x m * ((m : ℝ) - μj) ^ 2 := by
        have h1 : ∀ m ∈ range (b j + 1),
            binomPMF (b j) x m * ((m : ℝ) - μj) ^ 2
              = binomPMF (b j) x m * ((m : ℝ) - x * (b j : ℝ)) ^ 2
                - 2 * (μj - x * (b j : ℝ)) * (binomPMF (b j) x m * (m : ℝ))
                + 2 * (μj - x * (b j : ℝ)) * (x * (b j : ℝ)) * binomPMF (b j) x m
                + (μj - x * (b j : ℝ)) ^ 2 * binomPMF (b j) x m := fun m _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, binomPMF_sum_eq_one, hμ_bin, binom_central_pow_2]
        dsimp only [σ2j]; ring
      have h2 : ∑ m ∈ range (b j + 1), binomPMF (b j) x m * ((m : ℝ) - μj) ^ 2 ≤ Real.exp (1 / 2 : ℝ) * σ2tj := by
        dsimp only [σ2tj]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hlo := hp_lo j hj m hm
        have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos (1 / 2 : ℝ)).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
        have h3 := mul_le_mul_of_nonneg_right hmul (sq_nonneg ((m : ℝ) - μj))
        linarith only [h3, show Real.exp (1 / 2 : ℝ) * p j m * ((m : ℝ) - μj) ^ 2
            = Real.exp (1 / 2 : ℝ) * (p j m * ((m : ℝ) - μj) ^ 2) by ring]
      rw [← hmin] at h2
      have hσ2tj_nn : 0 ≤ σ2tj := Finset.sum_nonneg fun m hm => mul_nonneg (hp_nn j m hm) (sq_nonneg _)
      nlinarith only [h2, he_half, hσ2tj_le, hσ2tj_nn, hσ2j_nn]
    -- 4th central moment `m4 + 3 σ2tj^2 ≤ 12000 * ρ * σ2j`:
    set m4 : ℝ := ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μj) ^ 4
    have hm4_bound : m4 + 3 * σ2tj ^ 2 ≤ 12000 * (ρ : ℝ) * σ2j := by
      have hpt : ∀ m : ℕ, ((m : ℝ) - μj) ^ 4 ≤ 8 * (((m : ℝ) - x * (b j : ℝ)) ^ 4 + (μj - x * (b j : ℝ)) ^ 4) := fun m => by
        set u := (m : ℝ) - x * (b j : ℝ); set v := x * (b j : ℝ) - μj
        rw [show (m : ℝ) - μj = u + v by dsimp only [u, v]; ring, show (μj - x * (b j : ℝ)) ^ 4 = v ^ 4 by dsimp only [v]; ring]
        nlinarith only [sq_nonneg (u - v), sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u + v)]
      have hsum_le : m4 ≤ 8 * Real.exp (1 / 2 : ℝ) * (3 * σ2j ^ 2 + σ2j) + 8 * (4 * σ2j) ^ 2 := by
        have h1 : m4 ≤ 8 * (Real.exp (1 / 2 : ℝ) * ∑ m ∈ range (b j + 1), binomPMF (b j) x m * ((m : ℝ) - x * (b j : ℝ)) ^ 4)
            + 8 * (μj - x * (b j : ℝ)) ^ 4 := by
          dsimp only [m4]
          calc ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μj) ^ 4
              ≤ ∑ m ∈ range (b j + 1), p j m * (8 * (((m : ℝ) - x * (b j : ℝ)) ^ 4 + (μj - x * (b j : ℝ)) ^ 4)) :=
                Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hpt m) (hp_nn j m hm)
            _ = 8 * (∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - x * (b j : ℝ)) ^ 4)
                  + 8 * (μj - x * (b j : ℝ)) ^ 4 * (∑ m ∈ range (b j + 1), p j m) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun m _ => by ring
            _ ≤ 8 * (Real.exp (1 / 2 : ℝ) * ∑ m ∈ range (b j + 1), binomPMF (b j) x m * ((m : ℝ) - x * (b j : ℝ)) ^ 4)
                  + 8 * (μj - x * (b j : ℝ)) ^ 4 := by
                rw [hp_sum j, mul_one]
                have hhi : ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - x * (b j : ℝ)) ^ 4
                    ≤ Real.exp (1 / 2 : ℝ) * ∑ m ∈ range (b j + 1), binomPMF (b j) x m * ((m : ℝ) - x * (b j : ℝ)) ^ 4 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun m hm => ?_
                  have := mul_le_mul_of_nonneg_right (hp_hi j hj m hm) (by positivity : 0 ≤ ((m : ℝ) - x * (b j : ℝ)) ^ 4)
                  linarith only [this, show Real.exp (1 / 2 : ℝ) * binomPMF (b j) x m * ((m : ℝ) - x * (b j : ℝ)) ^ 4
                      = Real.exp (1 / 2 : ℝ) * (binomPMF (b j) x m * ((m : ℝ) - x * (b j : ℝ)) ^ 4) by ring]
                linarith only [hhi]
        have hbin4 := binom_central_pow_4_le (b j) hx0 hx1
        have hμ4 : (μj - x * (b j : ℝ)) ^ 4 ≤ (4 * σ2j) ^ 2 := by
          have := pow_le_pow_left₀ (sq_nonneg _) hμ_diff_sq 2
          linarith only [this, show ((μj - x * (b j : ℝ)) ^ 2) ^ 2 = (μj - x * (b j : ℝ)) ^ 4 by ring]
        have hstep := mul_le_mul_of_nonneg_left hbin4 (show 0 ≤ 8 * Real.exp (1 / 2 : ℝ) by positivity)
        linarith only [h1, hstep, hμ4]
      have hσ2j_sq : σ2j ^ 2 ≤ 24 * (ρ : ℝ) * σ2j := by
        have := mul_le_mul_of_nonneg_right hσ2j_le hσ2j_nn
        linarith only [this, show σ2j * σ2j = σ2j ^ 2 by ring]
      have hσ2tj_sq : σ2tj ^ 2 ≤ 4 * σ2j ^ 2 := by
        have hnn : 0 ≤ σ2tj := Finset.sum_nonneg fun m hm => mul_nonneg (hp_nn j m hm) (sq_nonneg _)
        nlinarith only [hσ2tj_le, hnn, hσ2j_nn]
      have h1 : 8 * Real.exp (1 / 2 : ℝ) * (3 * σ2j ^ 2 + σ2j) ≤ 16 * (3 * σ2j ^ 2 + σ2j) :=
        mul_le_mul_of_nonneg_right (by linarith only [he_half]) (by positivity)
      have h2 : 16 * σ2j ≤ 16 * (ρ : ℝ) * σ2j := by nlinarith only [hρ_ge, hσ2j_nn]
      linarith only [hsum_le, h1, h2, hσ2j_sq, hσ2tj_sq,
        show (4 * σ2j) ^ 2 = 16 * σ2j ^ 2 by ring,
        show 16 * (3 * σ2j ^ 2 + σ2j) + 8 * (16 * σ2j ^ 2) + 3 * (4 * σ2j ^ 2)
            = 188 * σ2j ^ 2 + 16 * σ2j by ring,
        show 188 * (24 * (ρ : ℝ) * σ2j) + 16 * (ρ : ℝ) * σ2j ≤ 12000 * (ρ : ℝ) * σ2j by
          have : 0 ≤ (ρ : ℝ) * σ2j := by positivity
          linarith only [this]]
    -- Apply `cos_le_one_sub_sq_add_pow4` inside `colCharFn_sq_norm_eq`:
    have hsq_le : ‖colCharFn (b j) (p j) θ‖ ^ 2 ≤ 1 - σ2tj * θ ^ 2 + 1000 * (ρ : ℝ) * σ2j * θ ^ 4 := by
      rw [colCharFn_sq_norm_eq]
      have hpt := Finset.sum_le_sum fun m (hm : m ∈ range (b j + 1)) =>
        Finset.sum_le_sum fun m' (hm' : m' ∈ range (b j + 1)) =>
          mul_le_mul_of_nonneg_left (cos_le_one_sub_sq_add_pow4 (θ * ((m : ℝ) - (m' : ℝ))))
            (mul_nonneg (hp_nn j m hm) (hp_nn j m' hm'))
      set W : ℕ → ℝ := fun m => (m : ℝ) - μj
      have hEW1 : ∑ m ∈ range (b j + 1), p j m * W m = 0 := by
        dsimp only [W]
        have h1 : ∀ m ∈ range (b j + 1), p j m * ((m : ℝ) - μj) = p j m * (m : ℝ) - μj * p j m := fun m _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum j]; dsimp only [μj]; ring
      have hexact : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1), p j m * p j m'
            * (1 - (θ * ((m : ℝ) - (m' : ℝ))) ^ 2 / 2 + (θ * ((m : ℝ) - (m' : ℝ))) ^ 4 / 24)
          = 1 - σ2tj * θ ^ 2 + (θ ^ 4 / 12) * (m4 + 3 * σ2tj ^ 2) := by
        have hdiff : ∀ m m' : ℕ, (m : ℝ) - (m' : ℝ) = W m - W m' := fun m m' => by dsimp only [W]; ring
        have hcongr : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1), p j m * p j m'
              * (1 - (θ * ((m : ℝ) - (m' : ℝ))) ^ 2 / 2 + (θ * ((m : ℝ) - (m' : ℝ))) ^ 4 / 24)
            = ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1),
              ((p j m * p j m')
                - (θ ^ 2 / 2) * (p j m * (W m) ^ 2 * p j m' - 2 * (p j m * W m) * (p j m' * W m') + p j m * (p j m' * (W m') ^ 2))
                + (θ ^ 4 / 24) * (p j m * (W m) ^ 4 * p j m' - 4 * (p j m * (W m) ^ 3) * (p j m' * W m')
                    + 6 * (p j m * (W m) ^ 2) * (p j m' * (W m') ^ 2) - 4 * (p j m * W m) * (p j m' * (W m') ^ 3)
                    + p j m * (p j m' * (W m') ^ 4))) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by rw [hdiff m m']; ring
        have hsp : ∀ f g : ℕ → ℝ, ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1), f m * g m'
            = (∑ m ∈ range (b j + 1), f m) * (∑ m' ∈ range (b j + 1), g m') := fun f g =>
          (Finset.sum_mul_sum _ _ f g).symm
        rw [hcongr]
        have hs1 : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1), p j m * p j m' = 1 := by rw [hsp, hp_sum j, one_mul]
        have hs2a : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1), p j m * (W m) ^ 2 * p j m' = σ2tj := by
          rw [hsp (fun m => p j m * (W m) ^ 2) (p j), hp_sum j, mul_one]
        have hs2b : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1), 2 * (p j m * W m) * (p j m' * W m') = 0 := by
          rw [hsp (fun m => 2 * (p j m * W m)) (fun m' => p j m' * W m'), hEW1, mul_zero]
        have hs2c : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1), p j m * (p j m' * (W m') ^ 2) = σ2tj := by
          rw [hsp (p j) (fun m' => p j m' * (W m') ^ 2), hp_sum j, one_mul]
        have hs4a : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1), p j m * (W m) ^ 4 * p j m' = m4 := by
          rw [hsp (fun m => p j m * (W m) ^ 4) (p j), hp_sum j, mul_one]
        have hs4b : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1), 4 * (p j m * (W m) ^ 3) * (p j m' * W m') = 0 := by
          rw [hsp (fun m => 4 * (p j m * (W m) ^ 3)) (fun m' => p j m' * W m'), hEW1, mul_zero]
        have hs4c : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1), 6 * (p j m * (W m) ^ 2) * (p j m' * (W m') ^ 2) = 6 * σ2tj ^ 2 := by
          rw [hsp (fun m => 6 * (p j m * (W m) ^ 2)) (fun m' => p j m' * (W m') ^ 2), ← Finset.mul_sum]; ring
        have hs4d : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1), 4 * (p j m * W m) * (p j m' * (W m') ^ 3) = 0 := by
          rw [hsp (fun m => 4 * (p j m * W m)) (fun m' => p j m' * (W m') ^ 3), ← Finset.mul_sum, hEW1, mul_zero, zero_mul]
        have hs4e : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1), p j m * (p j m' * (W m') ^ 4) = m4 := by
          rw [hsp (p j) (fun m' => p j m' * (W m') ^ 4), hp_sum j, one_mul]
        have hp2 : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1),
            (θ ^ 2 / 2) * (p j m * (W m) ^ 2 * p j m' - 2 * (p j m * W m) * (p j m' * W m') + p j m * (p j m' * (W m') ^ 2))
            = (θ ^ 2 / 2) * (2 * σ2tj) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [hs2a, hs2b, hs2c]; ring
        have hp4 : ∑ m ∈ range (b j + 1), ∑ m' ∈ range (b j + 1),
            (θ ^ 4 / 24) * (p j m * (W m) ^ 4 * p j m' - 4 * (p j m * (W m) ^ 3) * (p j m' * W m')
              + 6 * (p j m * (W m) ^ 2) * (p j m' * (W m') ^ 2) - 4 * (p j m * W m) * (p j m' * (W m') ^ 3)
              + p j m * (p j m' * (W m') ^ 4))
            = (θ ^ 4 / 24) * (2 * m4 + 6 * σ2tj ^ 2) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [hs4a, hs4b, hs4c, hs4d, hs4e]; ring
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hs1, hp2, hp4]; ring
      rw [hexact] at hpt
      have hmul := mul_le_mul_of_nonneg_left hm4_bound (show 0 ≤ θ ^ 4 / 12 by positivity)
      linarith only [hpt, hmul, show (θ ^ 4 / 12) * (12000 * (ρ : ℝ) * σ2j) = 1000 * (ρ : ℝ) * σ2j * θ ^ 4 by ring]
    have hsq_exp : ‖colCharFn (b j) (p j) θ‖ ^ 2 ≤ Real.exp (-σ2tj * θ ^ 2 + 1000 * (ρ : ℝ) * σ2j * θ ^ 4) :=
      le_trans hsq_le (by linarith only [Real.add_one_le_exp (-σ2tj * θ ^ 2 + 1000 * (ρ : ℝ) * σ2j * θ ^ 4)])
    have hsq_rhs : (Real.exp (-(1 / 2) * σ2tj * θ ^ 2 + 500 * (ρ : ℝ) * σ2j * θ ^ 4)) ^ 2
        = Real.exp (-σ2tj * θ ^ 2 + 1000 * (ρ : ℝ) * σ2j * θ ^ 4) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    nlinarith only [hsq_exp, hsq_rhs, norm_nonneg (colCharFn (b j) (p j) θ),
      Real.exp_pos (-(1 / 2) * σ2tj * θ ^ 2 + 500 * (ρ : ℝ) * σ2j * θ ^ 4)]
  -- Apply `indepSumProb_le_subset_fourier_norm_integral` and split `[-π, π]` into `[-δ_i, δ_i]` and minor arcs!
  have hfourier := indepSumProb_le_subset_fourier_norm_integral b p a_i J hp_nn hp_sum
  set δ0 : ℝ := 1 / (80 * Real.sqrt (12 * (ρ : ℝ)))
  have hδ0_lt_pi : δ0 ≤ Real.pi := by
    have hpi3 : (3 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_three.le
    have h1 : δ0 ≤ 1 := by
      dsimp only [δ0]; rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ Real.sqrt (12 * (ρ : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith only [hρ_ge]
      linarith only [this]
    linarith only [h1, hpi3]
  have hδ_le_pi : δ_i ≤ Real.pi := le_trans hδ_le hδ0_lt_pi
  set F : ℝ → ℝ := fun θ => ∏ j ∈ J, ‖colCharFn (b j) (p j) θ‖
  have hF_cont : Continuous F := by
    dsimp only [F]; unfold colCharFn; fun_prop
  have hF_nn : ∀ θ, 0 ≤ F θ := fun θ => Finset.prod_nonneg fun j _ => norm_nonneg _
  -- Split `∫_{-π}^{π} F = ∫_{-π}^{-δ_i} F + ∫_{-δ_i}^{δ_i} F + ∫_{δ_i}^{π} F`:
  have hsplit_int : ∫ θ in (-Real.pi)..Real.pi, F θ
      = (∫ θ in (-Real.pi)..(-δ_i), F θ) + (∫ θ in (-δ_i)..δ_i, F θ) + (∫ θ in δ_i..Real.pi, F θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (-Real.pi) (-δ_i) (μ := volume))
      (hF_cont.intervalIntegrable (-δ_i) δ_i (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (-Real.pi) δ_i (μ := volume))
      (hF_cont.intervalIntegrable δ_i Real.pi (μ := volume))
    linarith only [h1, h2]
  -- Bound minor arcs `δ_i ≤ |θ| ≤ π` by `exp(-(1/400000) * Si * δ_i^2) + exp(-(1 / (4 * 10^10 * ρ)) * Si)`:
  set M_tail : ℝ := Real.exp (-(1 / 400000) * Si * δ_i ^ 2) + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)
  have hminor_pt : ∀ θ : ℝ, δ_i ≤ |θ| → |θ| ≤ Real.pi → F θ ≤ M_tail := fun θ hθ_ge hθ_pi => by
    have hdec := engine1_minor_arc_decay (Si := Si) hρ (fun _ _ => hx0) (fun _ _ => hx1) hp_lo hp_hi
      (fun j _ => hp_sum j) hp_tv hσ2_le (by dsimp only [Si, x] at hSi_pos ⊢; linarith only [hJ_half, hSi_pos]) hθ_pi
    rcases le_or_gt |θ| δ0 with hmid | hout
    · have h1 := hdec.1 hmid
      have hθ2 : δ_i ^ 2 ≤ θ ^ 2 := by
        have := pow_le_pow_left₀ hδ_pos.le hθ_ge 2; rwa [sq_abs] at this
      have h2 : Real.exp (-(1 / 400000) * Si * θ ^ 2) ≤ Real.exp (-(1 / 400000) * Si * δ_i ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith only [hθ2, hSi_pos])
      dsimp only [F, M_tail]; linarith only [h1, h2, Real.exp_pos (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)]
    · have h1 := hdec.2 hout.le
      dsimp only [F, M_tail]; linarith only [h1, Real.exp_pos (-(1 / 400000) * Si * δ_i ^ 2)]
  have hminor_hi : ∫ θ in δ_i..Real.pi, F θ ≤ Real.pi * M_tail := by
    have h1 := intervalIntegral.integral_mono_on hδ_le_pi
      (hF_cont.intervalIntegrable δ_i Real.pi (μ := volume))
      (continuous_const.intervalIntegrable δ_i Real.pi (μ := volume)) (fun θ hθ => hminor_pt θ (by rw [abs_of_nonneg (le_trans hδ_pos.le hθ.1)]; exact hθ.1)
        (by rw [abs_of_nonneg (le_trans hδ_pos.le hθ.1)]; exact hθ.2))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hM_nn : 0 ≤ M_tail := by dsimp only [M_tail]; positivity
    nlinarith only [h1, hδ_pos, hM_nn]
  have hminor_lo : ∫ θ in (-Real.pi)..(-δ_i), F θ ≤ Real.pi * M_tail := by
    have h1 := intervalIntegral.integral_mono_on (show -Real.pi ≤ -δ_i by linarith only [hδ_le_pi])
      (hF_cont.intervalIntegrable (-Real.pi) (-δ_i) (μ := volume))
      (continuous_const.intervalIntegrable (-Real.pi) (-δ_i) (μ := volume)) (fun θ hθ => hminor_pt θ
        (by rw [abs_of_nonpos (by linarith only [hδ_pos, hθ.2])]; linarith only [hθ.2])
        (by rw [abs_of_nonpos (by linarith only [hδ_pos, hθ.2])]; linarith only [hθ.1]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hM_nn : 0 ≤ M_tail := by dsimp only [M_tail]; positivity
    nlinarith only [h1, hδ_pos, hM_nn]
  -- Bound the major arc `[-δ_i, δ_i]`:
  have hmajor_int : (1 / (2 * Real.pi)) * ∫ θ in (-δ_i)..δ_i, F θ
      ≤ (1 / Real.sqrt (2 * Real.pi * Si_til_le)) * (1 + 500000 * (ρ : ℝ) / Si_le) := by
    have hF_maj : ∀ θ ∈ Set.Icc (-δ_i) δ_i,
        F θ ≤ Real.exp (-(1 / 2) * Si_til_le * θ ^ 2)
            + (1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2)) * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2) := fun θ hθ => by
      have hprod : F θ ≤ Real.exp (-(1 / 2) * Si_til_le * θ ^ 2 + 500 * (ρ : ℝ) * Si_le * θ ^ 4) := by
        dsimp only [F]
        calc ∏ j ∈ J, ‖colCharFn (b j) (p j) θ‖
            ≤ ∏ j ∈ J, Real.exp (-(1 / 2) * (∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - ∑ r ∈ range (b j + 1), p j r * (r : ℝ)) ^ 2) * θ ^ 2
                + 500 * (ρ : ℝ) * ((b j : ℝ) * x * (1 - x)) * θ ^ 4) := by
              gcongr with j hj; exact hmajor_col j hj θ
          _ = Real.exp (∑ j ∈ J, (-(1 / 2) * (∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - ∑ r ∈ range (b j + 1), p j r * (r : ℝ)) ^ 2) * θ ^ 2
                + 500 * (ρ : ℝ) * ((b j : ℝ) * x * (1 - x)) * θ ^ 4)) := by rw [Real.exp_sum]
          _ = Real.exp (-(1 / 2) * Si_til_le * θ ^ 2 + 500 * (ρ : ℝ) * Si_le * θ ^ 4) := by
              congr 1
              rw [Finset.sum_add_distrib]
              dsimp only [Si_til_le, Si_le]
              have h1 : ∑ j ∈ J, -(1 / 2) * (∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - ∑ r ∈ range (b j + 1), p j r * (r : ℝ)) ^ 2) * θ ^ 2
                  = -(1 / 2) * (∑ j ∈ J, ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - ∑ r ∈ range (b j + 1), p j r * (r : ℝ)) ^ 2) * θ ^ 2 := by
                rw [Finset.mul_sum, Finset.sum_mul]
              have h2 : ∑ j ∈ J, 500 * (ρ : ℝ) * ((b j : ℝ) * x * (1 - x)) * θ ^ 4
                  = 500 * (ρ : ℝ) * (∑ j ∈ J, (b j : ℝ) * x * (1 - x)) * θ ^ 4 := by
                rw [Finset.mul_sum, Finset.sum_mul]
              rw [h1, h2]
      refine le_trans hprod ?_
      rw [Real.exp_add]
      set u : ℝ := 500 * (ρ : ℝ) * Si_le * θ ^ 4
      have hu0 : 0 ≤ u := by dsimp only [u]; positivity
      have hu12 : u ≤ 1 / 2 := by
        have hθ4 : θ ^ 4 ≤ δ_i ^ 4 := by
          have h1 : |θ| ≤ δ_i := abs_le.mpr ⟨hθ.1, hθ.2⟩
          have h2 := pow_le_pow_left₀ (abs_nonneg θ) h1 4
          rwa [show |θ| ^ 4 = θ ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at h2
        have hmul := mul_le_mul_of_nonneg_left hθ4 (show 0 ≤ 500 * (ρ : ℝ) * Si_le by positivity)
        dsimp only [u]; linarith only [hmul, hδ_quartic]
      have heu : Real.exp u ≤ 1 + 2 * u := by
        have h := (abs_le.mp (abs_exp_sub_one_sub_le (u := u) (by rw [abs_of_nonneg hu0]; exact hu12))).2
        nlinarith only [h, hu0, hu12]
      have hmul_e := mul_le_mul_of_nonneg_left heu (Real.exp_pos (-(1 / 2) * Si_til_le * θ ^ 2)).le
      -- Use `θ^4 * exp(-(1/4) Si_til_le θ^2) ≤ 32 / Si_til_le^2` via `sq_le_two_div_sq_mul_exp`!
      have hθ4_exp : θ ^ 4 * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2) ≤ 32 / Si_til_le ^ 2 := by
        have h1 := Real.sum_le_exp_of_nonneg (x := (1 / 4) * Si_til_le * θ ^ 2) (by positivity) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ, Nat.cast_mul] at h1
        norm_num at h1
        have h2 : ((1 / 4) * Si_til_le * θ ^ 2) ^ 2 / 2 ≤ Real.exp ((1 / 4) * Si_til_le * θ ^ 2) := by
          have hnn : 0 ≤ (1 / 4) * Si_til_le * θ ^ 2 := by positivity
          linarith only [h1, hnn]
        have hmul2 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(1 / 4) * Si_til_le * θ ^ 2)).le
        rw [← Real.exp_add, show (1 / 4) * Si_til_le * θ ^ 2 + -(1 / 4) * Si_til_le * θ ^ 2 = 0 by ring, Real.exp_zero] at hmul2
        have h3 := mul_le_mul_of_nonneg_left hmul2 (show 0 ≤ 32 / Si_til_le ^ 2 by positivity)
        have hsimp : (32 / Si_til_le ^ 2) * (((1 / 4) * Si_til_le * θ ^ 2) ^ 2 / 2 * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2))
            = θ ^ 4 * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2) := by
          field_simp [hSi_til_pos.ne']; ring
        linarith only [h3, hsimp]
      have hsplit_e : Real.exp (-(1 / 2) * Si_til_le * θ ^ 2)
          = Real.exp (-(1 / 4) * Si_til_le * θ ^ 2) * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hterm2 : Real.exp (-(1 / 2) * Si_til_le * θ ^ 2) * (2 * u)
          ≤ (1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2)) * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2) := by
        rw [hsplit_e]; dsimp only [u]
        have hmul3 := mul_le_mul_of_nonneg_left hθ4_exp (show 0 ≤ 1000 * (ρ : ℝ) * Si_le * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2) by positivity)
        linarith only [hmul3,
          show 1000 * (ρ : ℝ) * Si_le * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2) * (θ ^ 4 * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2))
              = Real.exp (-(1 / 4) * Si_til_le * θ ^ 2) * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2) * (2 * (500 * (ρ : ℝ) * Si_le * θ ^ 4)) by ring,
          show 1000 * (ρ : ℝ) * Si_le * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2) * (32 / Si_til_le ^ 2)
              = (1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2)) * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2) by ring]
      linarith only [hmul_e, hterm2]
    have hint_mono := intervalIntegral.integral_mono_on (show -δ_i ≤ δ_i by linarith only [hδ_pos])
      (hF_cont.intervalIntegrable (-δ_i) δ_i (μ := volume))
      ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-(1 / 2) * Si_til_le * θ ^ 2)
          + (1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2)) * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2)).intervalIntegrable (-δ_i) δ_i (μ := volume))
      hF_maj
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-(1 / 2) * Si_til_le * θ ^ 2)).intervalIntegrable (-δ_i) δ_i (μ := volume))
        ((by fun_prop : Continuous fun θ : ℝ => (1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2)) * Real.exp (-(1 / 4) * Si_til_le * θ ^ 2)).intervalIntegrable (-δ_i) δ_i (μ := volume)),
        intervalIntegral.integral_const_mul] at hint_mono
    -- Exact Gaussian integral upper bound on `[-δ_i, δ_i]` via `integral_gaussian`:
    have hgauss_le : ∀ B : ℝ, 0 < B → ∫ θ in (-δ_i)..δ_i, Real.exp (-B * θ ^ 2) ≤ Real.sqrt (Real.pi / B) := fun B hB => by
      have h1 : ∫ θ in (-δ_i)..δ_i, Real.exp (-B * θ ^ 2) = ∫ θ in Set.Ioc (-δ_i) δ_i, Real.exp (-B * θ ^ 2) :=
        intervalIntegral.integral_of_le (by linarith only [hδ_pos])
      rw [h1]
      have h2 : ∫ θ in Set.Ioc (-δ_i) δ_i, Real.exp (-B * θ ^ 2) ≤ ∫ θ : ℝ, Real.exp (-B * θ ^ 2) :=
        MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq hB)
          (Filter.Eventually.of_forall fun θ => (Real.exp_pos _).le)
      rw [integral_gaussian B] at h2; exact h2
    have hg1 : ∫ θ in (-δ_i)..δ_i, Real.exp (-(1 / 2) * Si_til_le * θ ^ 2)
        ≤ Real.sqrt (Real.pi / ((1 / 2) * Si_til_le)) := by
      simpa [neg_mul] using hgauss_le ((1 / 2) * Si_til_le) (by positivity)
    have hg2 : ∫ θ in (-δ_i)..δ_i, Real.exp (-(1 / 4) * Si_til_le * θ ^ 2)
        ≤ Real.sqrt (Real.pi / ((1 / 4) * Si_til_le)) := by
      simpa [neg_mul] using hgauss_le ((1 / 4) * Si_til_le) (by positivity)
    -- Rewrite `(1 / (2 π)) * √(π / ((1/2) Si_til_le)) = 1 / √(2 π Si_til_le)`:
    have hnorm1 : (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / ((1 / 2) * Si_til_le))
        = 1 / Real.sqrt (2 * Real.pi * Si_til_le) := by
      have hsq : ((1 / (2 * Real.pi)) * Real.sqrt (Real.pi / ((1 / 2) * Si_til_le))) ^ 2
          = (1 / Real.sqrt (2 * Real.pi * Si_til_le)) ^ 2 := by
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), div_pow, one_pow, Real.sq_sqrt (by positivity)]
        field_simp [Real.pi_pos.ne', hSi_til_pos.ne']
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    have hnorm2 : (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / ((1 / 4) * Si_til_le))
        ≤ 2 / Real.sqrt (2 * Real.pi * Si_til_le) := by
      have hsq : ((1 / (2 * Real.pi)) * Real.sqrt (Real.pi / ((1 / 4) * Si_til_le))) ^ 2
          ≤ (2 / Real.sqrt (2 * Real.pi * Si_til_le)) ^ 2 := by
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity)]
        have h1 : 1 / (2 * Real.pi) ^ 2 * (Real.pi / ((1 / 4) * Si_til_le))
            = 2 / (2 * Real.pi * Si_til_le) := by field_simp [Real.pi_pos.ne', hSi_til_pos.ne']; ring
        rw [h1]
        have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h2]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      nlinarith only [hsq, (show 0 ≤ (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / ((1 / 4) * Si_til_le)) by positivity),
        (show 0 ≤ 2 / Real.sqrt (2 * Real.pi * Si_til_le) by positivity)]
    have hcoef2 : 1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2) * 2 ≤ 500000 * (ρ : ℝ) / Si_le := by
      have hsq : Si_le ^ 2 / 4 ≤ Si_til_le ^ 2 := by nlinarith only [hSi_til_ge, hSi_le_pos]
      have h1 : 32 / Si_til_le ^ 2 ≤ 128 / Si_le ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hSi_til_pos) (sq_pos_of_pos hSi_le_pos)]; linarith only [hsq]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2000 * (ρ : ℝ) * Si_le by positivity)
      have h3 : 2000 * (ρ : ℝ) * Si_le * (128 / Si_le ^ 2) = 256000 * (ρ : ℝ) / Si_le := by
        field_simp [hSi_le_pos.ne']; ring
      have h4 : 256000 * (ρ : ℝ) / Si_le ≤ 500000 * (ρ : ℝ) / Si_le :=
        div_le_div_of_nonneg_right (by linarith only [hρ_pos]) hSi_le_pos.le
      linarith only [h2, h3, h4,
        show 1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2) * 2 = 2000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2) by ring]
    have hmul_int := mul_le_mul_of_nonneg_left hint_mono (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    have hpart1 : (1 / (2 * Real.pi)) * ∫ θ in (-δ_i)..δ_i, Real.exp (-(1 / 2) * Si_til_le * θ ^ 2)
        ≤ 1 / Real.sqrt (2 * Real.pi * Si_til_le) := by
      rw [← hnorm1]; exact mul_le_mul_of_nonneg_left hg1 (by positivity)
    have hpart2 : (1 / (2 * Real.pi)) * ((1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2))
            * ∫ θ in (-δ_i)..δ_i, Real.exp (-(1 / 4) * Si_til_le * θ ^ 2))
        ≤ (1 / Real.sqrt (2 * Real.pi * Si_til_le)) * (500000 * (ρ : ℝ) / Si_le) := by
      have ha : (1 / (2 * Real.pi)) * ((1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2))
              * ∫ θ in (-δ_i)..δ_i, Real.exp (-(1 / 4) * Si_til_le * θ ^ 2))
          = (1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2))
              * ((1 / (2 * Real.pi)) * ∫ θ in (-δ_i)..δ_i, Real.exp (-(1 / 4) * Si_til_le * θ ^ 2)) := by ring
      rw [ha]
      have hb := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hg2 (by positivity)) hnorm2)
        (show 0 ≤ 1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2) by positivity)
      have hc := mul_le_mul_of_nonneg_left hcoef2 (show 0 ≤ 1 / Real.sqrt (2 * Real.pi * Si_til_le) by positivity)
      linarith only [hb, hc,
        show 1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2) * (2 / Real.sqrt (2 * Real.pi * Si_til_le))
            = (1 / Real.sqrt (2 * Real.pi * Si_til_le)) * (1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2) * 2) by ring]
    linarith only [hmul_int, hpart1, hpart2,
      show 1 / (2 * Real.pi) * ((∫ θ in (-δ_i)..δ_i, Real.exp (-(1 / 2) * Si_til_le * θ ^ 2))
            + 1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2) * ∫ θ in (-δ_i)..δ_i, Real.exp (-(1 / 4) * Si_til_le * θ ^ 2))
          = (1 / (2 * Real.pi)) * (∫ θ in (-δ_i)..δ_i, Real.exp (-(1 / 2) * Si_til_le * θ ^ 2))
            + (1 / (2 * Real.pi)) * (1000 * (ρ : ℝ) * Si_le * (32 / Si_til_le ^ 2) * ∫ θ in (-δ_i)..δ_i, Real.exp (-(1 / 4) * Si_til_le * θ ^ 2)) by ring]
  -- Combine major + minor arcs and divide by `binomPMF n_i x a_i`!
  have hnum_le : ∑ m ∈ slice, ∏ j : Fin k, p j (m j)
      ≤ (1 / Real.sqrt (2 * Real.pi * Si_til_le)) * (1 + 500000 * (ρ : ℝ) / Si_le) + M_tail := by
    have h1 : (1 / (2 * Real.pi)) * ((∫ θ in (-Real.pi)..(-δ_i), F θ) + (∫ θ in δ_i..Real.pi, F θ)) ≤ M_tail := by
      have hsum : (∫ θ in (-Real.pi)..(-δ_i), F θ) + (∫ θ in δ_i..Real.pi, F θ) ≤ 2 * Real.pi * M_tail := by
        linarith only [hminor_lo, hminor_hi]
      have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (2 * Real.pi) by positivity)
      have hcan : 1 / (2 * Real.pi) * (2 * Real.pi * M_tail) = M_tail := by field_simp [Real.pi_pos.ne']
      linarith only [hm, hcan]
    have h2 : (1 / (2 * Real.pi)) * (∫ θ in (-Real.pi)..Real.pi, F θ)
        = (1 / (2 * Real.pi)) * (∫ θ in (-δ_i)..δ_i, F θ)
          + (1 / (2 * Real.pi)) * ((∫ θ in (-Real.pi)..(-δ_i), F θ) + (∫ θ in δ_i..Real.pi, F θ)) := by
      rw [hsplit_int]; ring
    have hfourier' : ∑ m ∈ slice, ∏ j : Fin k, p j (m j) ≤ (1 / (2 * Real.pi)) * (∫ θ in (-Real.pi)..Real.pi, F θ) := hfourier
    linarith only [hfourier', h2, hmajor_int, h1]
  have hden_st := binomPMF_peak_lower_stirling ha1 han
  have hden_sim := (binomPMF_peak_lower_simple ha1 han).2
  have hden_pos : 0 < binomPMF n_i x a_i := lt_of_lt_of_le (by positivity) hden_sim
  have hdiv_le : (∑ m ∈ slice, ∏ j : Fin k, p j (m j)) / binomPMF n_i x a_i
      ≤ ((1 / Real.sqrt (2 * Real.pi * Si_til_le)) * (1 + 500000 * (ρ : ℝ) / Si_le)) / binomPMF n_i x a_i
        + M_tail / binomPMF n_i x a_i := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hnum_le hden_pos.le
  have hterm1 : ((1 / Real.sqrt (2 * Real.pi * Si_til_le)) * (1 + 500000 * (ρ : ℝ) / Si_le)) / binomPMF n_i x a_i
      ≤ Real.sqrt (Si / Si_til_le) * Real.exp (1 / (12 * (a_i : ℝ)) + 1 / (12 * ((n_i - a_i : ℕ) : ℝ)) + 500000 * (ρ : ℝ) / Si_le) := by
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ (1 / Real.sqrt (2 * Real.pi * Si_til_le)) * (1 + 500000 * (ρ : ℝ) / Si_le) by positivity)
      (by positivity) hden_st
    have hsqrt_ratio : (1 / Real.sqrt (2 * Real.pi * Si_til_le)) / (1 / Real.sqrt (2 * Real.pi * Si)) = Real.sqrt (Si / Si_til_le) := by
      have hsq : ((1 / Real.sqrt (2 * Real.pi * Si_til_le)) / (1 / Real.sqrt (2 * Real.pi * Si))) ^ 2
          = (Real.sqrt (Si / Si_til_le)) ^ 2 := by
        rw [div_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
        field_simp [Real.pi_pos.ne', hSi_pos.ne', hSi_til_pos.ne']
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    have hrew : ((1 / Real.sqrt (2 * Real.pi * Si_til_le)) * (1 + 500000 * (ρ : ℝ) / Si_le))
          / ((1 / Real.sqrt (2 * Real.pi * Si)) * Real.exp (-(1 / (12 * (a_i : ℝ)) + 1 / (12 * ((n_i - a_i : ℕ) : ℝ)))))
        = Real.sqrt (Si / Si_til_le) * Real.exp (1 / (12 * (a_i : ℝ)) + 1 / (12 * ((n_i - a_i : ℕ) : ℝ)))
          * (1 + 500000 * (ρ : ℝ) / Si_le) := by
      rw [← hsqrt_ratio, Real.exp_neg]
      have hne1 : Real.sqrt (2 * Real.pi * Si_til_le) ≠ 0 := by positivity
      have hne2 : Real.sqrt (2 * Real.pi * Si) ≠ 0 := by positivity
      have hne3 : Real.exp (1 / (12 * (a_i : ℝ)) + 1 / (12 * ((n_i - a_i : ℕ) : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne1, hne2, hne3]
    rw [hrew] at h1
    have he2 : 1 + 500000 * (ρ : ℝ) / Si_le ≤ Real.exp (500000 * (ρ : ℝ) / Si_le) := by
      linarith only [Real.add_one_le_exp (500000 * (ρ : ℝ) / Si_le)]
    have h2 := mul_le_mul_of_nonneg_left he2 (show 0 ≤ Real.sqrt (Si / Si_til_le) * Real.exp (1 / (12 * (a_i : ℝ)) + 1 / (12 * ((n_i - a_i : ℕ) : ℝ))) by positivity)
    have h2' : Real.sqrt (Si / Si_til_le) * Real.exp (1 / (12 * (a_i : ℝ)) + 1 / (12 * ((n_i - a_i : ℕ) : ℝ))) * (1 + 500000 * (ρ : ℝ) / Si_le)
        ≤ Real.sqrt (Si / Si_til_le) * Real.exp (1 / (12 * (a_i : ℝ)) + 1 / (12 * ((n_i - a_i : ℕ) : ℝ)) + 500000 * (ρ : ℝ) / Si_le) := by
      rw [Real.exp_add (1 / (12 * (a_i : ℝ)) + 1 / (12 * ((n_i - a_i : ℕ) : ℝ))) (500000 * (ρ : ℝ) / Si_le), ← mul_assoc]; exact h2
    exact le_trans h1 h2'
  have hterm2 : M_tail / binomPMF n_i x a_i ≤ 3 * Real.sqrt Si * M_tail := by
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ M_tail by dsimp only [M_tail]; positivity) (by positivity) hden_sim
    have h2 : M_tail / (1 / (3 * Real.sqrt Si)) = 3 * Real.sqrt Si * M_tail := by
      field_simp [Real.sqrt_pos.mpr hSi_pos |>.ne']
    linarith only [h1, h2]
  linarith only [hdiv_le, hterm1, hterm2]

end ChiGnpE2E
