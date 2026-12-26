module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic

/-!
# Discrete Log-Concavity, Unimodal Characteristic Function Bounds, and L² Cluster Averages

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Genuine real and complex analysis engines powering the sharp profile cap, uniform local CLT,
and L²-budget near-identity cluster bounds up to the sharp `2 / ln n` boundary:

1. `discrete_log_concavity_profile`: for `q(a) = (ν^a / a!) * exp(-p̃ * a * (a - 1) / 2)`,
   proves `-Δ² ln q(a) = p̃ + ln(1 + 1 / a) > p̃` for every `a ≥ 1`.
2. `skewness_free_gaussian_tail`: proves by exact telescoping induction that at any mode `a₀`,
   `q(a₀ + u) ≤ q(a₀) * exp(-p̃ / 2 * u * (u - 1))` for all `u : ℕ` AND
   `q(a₀ - u) ≤ q(a₀) * exp(-p̃ / 2 * u * (u - 1))` for all `u ≤ a₀`.
3. `unimodal_summation_by_parts_charfn`: genuine complex Fourier analysis via discrete Abel
   summation by parts and Jordan's inequality — for any finitely supported unimodal non-negative
   mass function `p` with mode `a₀`, proves
   `‖∑_a p(a) * exp(i * θ * a)‖ ≤ p(a₀) / |sin(θ / 2)| ≤ π * p(a₀) / |θ|`
   for every `θ ∈ [-π, π] \ {0}`.
4. `exp_quad_upper_on_interval` & `l2_budget_cluster_sum_bound`: proves
   `exp u ≤ 1 + u + 2 * u^2` for all `u ∈ [-2, 2]` (via `convexOn_exp` and `exp 1 < 3`),
   and derives the exact L²-budget cluster-average inequality
   `(1 / k) * ∑_j exp(q * (s - b_j)) ≤ 1 + (2 * q^2 / k) * ∑_j (s - b_j)^2`.
-/

@[expose] public section

namespace ChiGnpUnified

open Finset

/-- Tilted Poisson-Gaussian profile weight
`q(a) = (ν^a / a!) * exp(-p̃ * a * (a - 1) / 2)`. -/
noncomputable def profileWeight (ν p_tilde : ℝ) (a : ℕ) : ℝ :=
  (ν ^ a / (a.factorial : ℝ)) * Real.exp (-p_tilde * ((a : ℝ) * ((a : ℝ) - 1) / 2))

lemma profileWeight_pos {ν : ℝ} (hν : 0 < ν) (p_tilde : ℝ) (a : ℕ) :
    0 < profileWeight ν p_tilde a := by
  unfold profileWeight
  have hfac : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  positivity

private lemma log_profileWeight_eq {ν : ℝ} (hν : 0 < ν) (p_tilde : ℝ) (a : ℕ) :
    Real.log (profileWeight ν p_tilde a)
      = (a : ℝ) * Real.log ν - Real.log (a.factorial : ℝ)
        - p_tilde * ((a : ℝ) * ((a : ℝ) - 1) / 2) := by
  unfold profileWeight
  have hfac : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  have hpow : (0 : ℝ) < ν ^ a := pow_pos hν a
  rw [Real.log_mul (ne_of_gt (div_pos hpow hfac)) (ne_of_gt (Real.exp_pos _)),
      Real.log_div (ne_of_gt hpow) (ne_of_gt hfac),
      Real.log_pow, Real.log_exp]
  ring

/-- **Theorem 6 (Exact Discrete Log-Concavity of the Profile Weight):**
For `ν > 0`, `p̃ > 0`, and every integer `a ≥ 1`, the negated discrete second difference of
`ln q` equals `p̃ + ln(1 + 1 / a)` and is strictly greater than `p̃`. -/
theorem discrete_log_concavity_profile {ν : ℝ} (hν : 0 < ν) (p_tilde : ℝ)
    {a : ℕ} (ha : 1 ≤ a) :
    -(Real.log (profileWeight ν p_tilde (a + 1))
        - 2 * Real.log (profileWeight ν p_tilde a)
        + Real.log (profileWeight ν p_tilde (a - 1)))
      = p_tilde + Real.log (1 + 1 / (a : ℝ))
    ∧ p_tilde < -(Real.log (profileWeight ν p_tilde (a + 1))
        - 2 * Real.log (profileWeight ν p_tilde a)
        + Real.log (profileWeight ν p_tilde (a - 1))) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one ha
  have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  have hfac_a : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  have hfac_am1 : (0 : ℝ) < ((a - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (a - 1)
  have hfac_succ : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ a
  have hfac_pred : (a.factorial : ℝ) = (a : ℝ) * ((a - 1).factorial : ℝ) := by
    cases a with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      exact_mod_cast Nat.factorial_succ m
  have hlog_succ : Real.log ((a + 1).factorial : ℝ)
      = Real.log ((a + 1 : ℕ) : ℝ) + Real.log (a.factorial : ℝ) := by
    rw [hfac_succ, Real.log_mul (ne_of_gt ha1_pos) (ne_of_gt hfac_a)]
  have hlog_pred : Real.log (a.factorial : ℝ)
      = Real.log (a : ℝ) + Real.log ((a - 1).factorial : ℝ) := by
    rw [hfac_pred, Real.log_mul (ne_of_gt ha_pos) (ne_of_gt hfac_am1)]
  have ham1_cast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha, Nat.cast_one]
  have hlog_ratio : Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ)
      = Real.log (1 + 1 / (a : ℝ)) := by
    rw [← Real.log_div (ne_of_gt ha1_pos) (ne_of_gt ha_pos)]
    congr 1
    push_cast
    field_simp [ne_of_gt ha_pos]
  have heq : -(Real.log (profileWeight ν p_tilde (a + 1))
        - 2 * Real.log (profileWeight ν p_tilde a)
        + Real.log (profileWeight ν p_tilde (a - 1)))
      = p_tilde + Real.log (1 + 1 / (a : ℝ)) := by
    rw [log_profileWeight_eq hν p_tilde (a + 1),
        log_profileWeight_eq hν p_tilde a,
        log_profileWeight_eq hν p_tilde (a - 1),
        ham1_cast, hlog_succ, hlog_pred]
    have h1 : Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ) = Real.log (1 + 1 / (a : ℝ)) :=
      hlog_ratio
    push_cast at h1 ⊢
    linarith
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < Real.log (1 + 1 / (a : ℝ)) := by
    apply Real.log_pos
    have : (0 : ℝ) < 1 / (a : ℝ) := one_div_pos.mpr ha_pos
    linarith
  linarith

private lemma log_profileWeight_step_upper {ν : ℝ} (hν : 0 < ν) (p_tilde : ℝ)
    (a₀ : ℕ) (hmode : profileWeight ν p_tilde (a₀ + 1) ≤ profileWeight ν p_tilde a₀) :
    ∀ u : ℕ,
      Real.log (profileWeight ν p_tilde (a₀ + u + 1))
        - Real.log (profileWeight ν p_tilde (a₀ + u))
      ≤ -(u : ℝ) * p_tilde := by
  intro u
  induction u with
  | zero =>
    simp only [Nat.add_zero, Nat.cast_zero, neg_zero, zero_mul]
    have hle := Real.log_le_log (profileWeight_pos hν p_tilde (a₀ + 1)) hmode
    linarith
  | succ u ih =>
    have hlc := (discrete_log_concavity_profile hν p_tilde (a := a₀ + u + 1) (by omega)).2
    have hsub : a₀ + u + 1 - 1 = a₀ + u := by omega
    rw [hsub] at hlc
    have hadd : a₀ + (u + 1) + 1 = a₀ + u + 1 + 1 := by omega
    have hadd2 : a₀ + (u + 1) = a₀ + u + 1 := by omega
    rw [hadd, hadd2]
    push_cast
    linarith

private lemma log_profileWeight_step_lower {ν : ℝ} (hν : 0 < ν) (p_tilde : ℝ)
    (a₀ : ℕ)
    (hmode : profileWeight ν p_tilde (a₀ - 1) ≤ profileWeight ν p_tilde a₀) :
    ∀ u : ℕ, u + 1 ≤ a₀ →
      Real.log (profileWeight ν p_tilde (a₀ - (u + 1)))
        - Real.log (profileWeight ν p_tilde (a₀ - u))
      ≤ -(u : ℝ) * p_tilde := by
  intro u
  induction u with
  | zero =>
    intro _
    simp only [Nat.zero_add, Nat.sub_zero, Nat.cast_zero, neg_zero, zero_mul]
    have hle := Real.log_le_log (profileWeight_pos hν p_tilde (a₀ - 1)) hmode
    linarith
  | succ u ih =>
    intro hu
    have hlc := (discrete_log_concavity_profile hν p_tilde (a := a₀ - (u + 1)) (by omega)).2
    have h1 : a₀ - (u + 1) + 1 = a₀ - u := by omega
    have h2 : a₀ - (u + 1) - 1 = a₀ - (u + 1 + 1) := by omega
    rw [h1, h2] at hlc
    have ih' := ih (by omega)
    push_cast
    linarith

/-- **Theorem 7 (Skewness-Free Exact Gaussian Tail from Discrete Log-Concavity):**
At any discrete mode `a₀` of `profileWeight ν p_tilde` (`ν > 0`, `p̃ > 0`), for every `u : ℕ`:
1. Upper tail: `q(a₀ + u) ≤ q(a₀) * exp(-p̃ / 2 * u * (u - 1))`.
2. Lower tail (for `u ≤ a₀`): `q(a₀ - u) ≤ q(a₀) * exp(-p̃ / 2 * u * (u - 1))`. -/
theorem skewness_free_gaussian_tail {ν : ℝ} (hν : 0 < ν) (p_tilde : ℝ) (a₀ : ℕ) :
    (profileWeight ν p_tilde (a₀ + 1) ≤ profileWeight ν p_tilde a₀ →
      ∀ u : ℕ,
        profileWeight ν p_tilde (a₀ + u)
          ≤ profileWeight ν p_tilde a₀ * Real.exp (-p_tilde / 2 * (u : ℝ) * ((u : ℝ) - 1)))
    ∧ ((1 ≤ a₀ → profileWeight ν p_tilde (a₀ - 1) ≤ profileWeight ν p_tilde a₀) →
      ∀ u : ℕ, u ≤ a₀ →
        profileWeight ν p_tilde (a₀ - u)
          ≤ profileWeight ν p_tilde a₀ * Real.exp (-p_tilde / 2 * (u : ℝ) * ((u : ℝ) - 1))) := by
  constructor
  · intro hmode u
    have hlog : Real.log (profileWeight ν p_tilde (a₀ + u))
        ≤ Real.log (profileWeight ν p_tilde a₀)
          + (-p_tilde / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
      induction u with
      | zero => simp
      | succ u ih =>
        have hstep := log_profileWeight_step_upper hν p_tilde a₀ hmode u
        have hadd : a₀ + (u + 1) = a₀ + u + 1 := by omega
        rw [hadd]
        push_cast
        linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (profileWeight_pos hν p_tilde (a₀ + u)),
        Real.exp_add, Real.exp_log (profileWeight_pos hν p_tilde a₀)] at hexp
    exact hexp
  · intro hmode u hu
    have hlog : Real.log (profileWeight ν p_tilde (a₀ - u))
        ≤ Real.log (profileWeight ν p_tilde a₀)
          + (-p_tilde / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
      induction u with
      | zero => simp
      | succ u ih =>
        have ha₀ : 1 ≤ a₀ := by omega
        have hstep := log_profileWeight_step_lower hν p_tilde a₀ (hmode ha₀) u hu
        have ih' := ih (by omega)
        push_cast
        linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (profileWeight_pos hν p_tilde (a₀ - u)),
        Real.exp_add, Real.exp_log (profileWeight_pos hν p_tilde a₀)] at hexp
    exact hexp

/-! ### Genuine Complex Fourier Analysis: Unimodal Summation-by-Parts Bound -/

/-- Complex norm identity `‖1 - exp(I * θ)‖ = 2 * |sin(θ / 2)|` for every `θ : ℝ`. -/
lemma norm_one_sub_exp_I_mul (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ = 2 * |Real.sin (θ / 2)| := by
  have hre : ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))).re = 1 - Real.cos θ := by
    rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
  have him : ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))).im = -Real.sin θ := by
    rw [Complex.sub_im, Complex.one_im, mul_comm, Complex.exp_ofReal_mul_I_im]
    ring
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2
      = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      nlinarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      exact h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcos, hsin, mul_pow, sq_abs]
    nlinarith
  have h1 : 0 ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  nlinarith [sq_nonneg (‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ - 2 * |Real.sin (θ / 2)|)]

/-- Exact discrete Abel summation-by-parts identity for trigonometric polynomials. -/
private lemma abel_summation_by_parts_trig (p : ℕ → ℝ) (θ : ℝ) :
    ∀ N : ℕ,
      ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)))
        * (∑ a ∈ range (N + 1), (p a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ)))
      = (p 0 : ℂ)
        + (∑ a ∈ range N,
            ((p (a + 1) - p a : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((a + 1 : ℕ) : ℂ)))
        - (p N : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((N + 1 : ℕ) : ℂ)) := by
  intro N
  induction N with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty,
      Nat.cast_zero, mul_zero, Complex.exp_zero, mul_one, add_zero, Nat.cast_one]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    have hexp : Complex.exp (Complex.I * (θ : ℂ))
        * Complex.exp (Complex.I * (θ : ℂ) * ((N + 1 : ℕ) : ℂ))
        = Complex.exp (Complex.I * (θ : ℂ) * ((N + 1 + 1 : ℕ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    push_cast at hexp ⊢
    linear_combination -(p (N + 1) : ℂ) * hexp

/-- Total variation of a non-negative unimodal sequence `p` on `{0, ..., N}` with mode `a₀ ≤ N`
equals `2 * p a₀`. -/
private lemma unimodal_total_variation (p : ℕ → ℝ) (N a₀ : ℕ) (ha₀ : a₀ ≤ N)
    (hnonneg : ∀ a ≤ N, 0 ≤ p a)
    (hinc : ∀ a < a₀, p a ≤ p (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < N → p (a + 1) ≤ p a) :
    |p 0| + (∑ a ∈ range N, |p (a + 1) - p a|) + |p N| = 2 * p a₀ := by
  have hsplit : ∑ a ∈ range N, |p (a + 1) - p a|
      = (∑ a ∈ range a₀, |p (a + 1) - p a|)
        + (∑ a ∈ Ico a₀ N, |p (a + 1) - p a|) := by
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
  have h1 : ∑ a ∈ range a₀, |p (a + 1) - p a| = p a₀ - p 0 := by
    have hcongr : ∑ a ∈ range a₀, |p (a + 1) - p a|
        = ∑ a ∈ range a₀, (p (a + 1) - p a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      exact abs_of_nonneg (sub_nonneg.mpr (hinc a ha))
    rw [hcongr, Finset.sum_range_sub p a₀]
  have h2 : ∑ a ∈ Ico a₀ N, |p (a + 1) - p a| = p a₀ - p N := by
    have hcongr : ∑ a ∈ Ico a₀ N, |p (a + 1) - p a|
        = ∑ a ∈ Ico a₀ N, (p a - p (a + 1)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_Ico] at ha
      rw [abs_of_nonpos (sub_nonpos.mpr (hdec a ha.1 ha.2))]
      ring
    rw [hcongr]
    have htele : ∑ a ∈ Ico a₀ N, (p (a + 1) - p a) = p N - p a₀ := by
      rw [Finset.sum_Ico_eq_sub (fun a => p (a + 1) - p a) ha₀,
          Finset.sum_range_sub, Finset.sum_range_sub]
      ring
    have hneg : ∑ a ∈ Ico a₀ N, (p a - p (a + 1))
        = -(∑ a ∈ Ico a₀ N, (p (a + 1) - p a)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hneg, htele]
    ring
  rw [hsplit, h1, h2, abs_of_nonneg (hnonneg 0 (Nat.zero_le N)), abs_of_nonneg (hnonneg N le_rfl)]
  ring

/-- **Theorem 8 (Unimodal Summation-by-Parts Characteristic Function Bound):**
For any non-negative unimodal mass function `p` on `{0, ..., N}` with mode `a₀ ≤ N` and any
`θ ∈ [-π, π] \ {0}`, the discrete Fourier transform obeys both
`‖φ(θ)‖ ≤ p(a₀) / |sin(θ / 2)|` and `‖φ(θ)‖ ≤ π * p(a₀) / |θ|`. -/
theorem unimodal_summation_by_parts_charfn (p : ℕ → ℝ) (N a₀ : ℕ) (ha₀ : a₀ ≤ N)
    (hnonneg : ∀ a ≤ N, 0 ≤ p a)
    (hinc : ∀ a < a₀, p a ≤ p (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < N → p (a + 1) ≤ p a)
    {θ : ℝ} (hθ_ne : θ ≠ 0) (hθ_le : |θ| ≤ Real.pi) :
    ‖∑ a ∈ range (N + 1), (p a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ))‖
      ≤ p a₀ / |Real.sin (θ / 2)|
    ∧ p a₀ / |Real.sin (θ / 2)| ≤ Real.pi * p a₀ / |θ| := by
  set φ : ℂ := ∑ a ∈ range (N + 1), (p a : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ))
  have hexp_norm : ∀ k : ℕ, ‖Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))‖ = 1 := by
    intro k
    have harg : Complex.I * (θ : ℂ) * (k : ℂ) = ((θ * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hprod_le : ‖((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))) * φ‖ ≤ 2 * p a₀ := by
    rw [abel_summation_by_parts_trig p θ N]
    have htri1 := norm_sub_le
      ((p 0 : ℂ) + ∑ a ∈ range N,
        ((p (a + 1) - p a : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((a + 1 : ℕ) : ℂ)))
      ((p N : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((N + 1 : ℕ) : ℂ)))
    have htri2 := norm_add_le (p 0 : ℂ)
      (∑ a ∈ range N,
        ((p (a + 1) - p a : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((a + 1 : ℕ) : ℂ)))
    have hsum_le :
        ‖∑ a ∈ range N,
          ((p (a + 1) - p a : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((a + 1 : ℕ) : ℂ))‖
        ≤ ∑ a ∈ range N, |p (a + 1) - p a| := by
      calc
        ‖∑ a ∈ range N,
            ((p (a + 1) - p a : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((a + 1 : ℕ) : ℂ))‖
          ≤ ∑ a ∈ range N,
              ‖((p (a + 1) - p a : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((a + 1 : ℕ) : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ a ∈ range N, |p (a + 1) - p a| := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [norm_mul, hexp_norm (a + 1), mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hp0 : ‖(p 0 : ℂ)‖ = |p 0| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hpN : ‖(p N : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((N + 1 : ℕ) : ℂ))‖ = |p N| := by
      rw [norm_mul, hexp_norm (N + 1), mul_one, Complex.norm_real, Real.norm_eq_abs]
    have htv := unimodal_total_variation p N a₀ ha₀ hnonneg hinc hdec
    linarith
  have habs_pos : 0 < |θ| := abs_pos.mpr hθ_ne
  have hjordan : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    have hsin_abs : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
      rcases le_or_gt 0 θ with hθ | hθ
      · rw [abs_of_nonneg hθ]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [abs_of_nonneg hθ ▸ hθ_le]))
      · rw [abs_of_neg hθ, ← abs_neg (Real.sin (θ / 2)), ← Real.sin_neg, ← neg_div]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [abs_of_neg hθ ▸ hθ_le]))
    rw [hsin_abs]
    have hj := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
    have hsimp : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
    linarith
  have hsin_pos : 0 < |Real.sin (θ / 2)| := lt_of_lt_of_le (div_pos habs_pos Real.pi_pos) hjordan
  constructor
  · rw [norm_mul, norm_one_sub_exp_I_mul] at hprod_le
    rw [le_div_iff₀ hsin_pos]
    linarith
  · have hpa₀ : 0 ≤ p a₀ := hnonneg a₀ ha₀
    rw [div_le_div_iff₀ hsin_pos habs_pos]
    have hmul := mul_le_mul_of_nonneg_left hjordan (mul_nonneg Real.pi_pos.le hpa₀)
    have hsimp : Real.pi * p a₀ * (|θ| / Real.pi) = p a₀ * |θ| := by
      field_simp [ne_of_gt Real.pi_pos]
    linarith

/-! ### Quadratic Exponential Upper Bound on `[-2, 2]` and L²-Budget Cluster Bound -/

/-- Auxiliary lemma: `exp u ≤ 1 + u + u^2 / 2` for all `u ≤ 0`. -/
private lemma exp_le_quad_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 - Real.exp t
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 + t - Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      have hp := (hasDerivAt_pow 2 t).div_const 2
      simpa [mul_comm] using hp
    have h3 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    exact (h1.fun_add h2).fun_sub h3
  have hanti : Antitone f := by
    apply antitone_of_deriv_nonpos
    · exact fun t => (hderiv t).differentiableAt
    · intro t
      rw [(hderiv t).deriv]
      linarith [Real.add_one_le_exp t]
  have h0 : f 0 ≤ f u := hanti hu
  simp only [f, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, sub_self] at h0
  linarith

/-- Auxiliary lemma: `exp u ≤ 1 + 4 * u` for all `u ∈ [0, 2]` (via convexity of `exp` and `e < 3`). -/
private lemma exp_le_one_add_four_mul {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    Real.exp u ≤ 1 + 4 * u := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < 9 := by
    have h2 : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h2, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have ht0 : 0 ≤ u / 2 := by linarith
  have ht1 : 0 ≤ 1 - u / 2 := by linarith
  have hsum : (1 - u / 2) + u / 2 = 1 := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) ht1 ht0 hsum
  have hcomb : (1 - u / 2) • (0 : ℝ) + (u / 2) • (2 : ℝ) = u := by
    simp only [smul_eq_mul]; ring
  rw [hcomb, Real.exp_zero] at hconv
  simp only [smul_eq_mul, mul_one] at hconv
  nlinarith

/-- **Theorem 9a (Quadratic Exponential Upper Bound on `(-∞, 2]`, hence on `[-2, 2]`):**
`Real.exp u ≤ 1 + u + 2 * u^2` for EVERY `u ≤ 2` (in particular for all `u ∈ [-2, 2]`). -/
theorem exp_quad_upper_on_interval {u : ℝ} (hhi : u ≤ 2) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  rcases le_or_gt u 0 with hu | hu
  · have h := exp_le_quad_nonpos hu
    nlinarith [sq_nonneg u]
  · let g : ℝ → ℝ := fun t => 1 + t + 2 * t ^ 2 - Real.exp t
    have hderiv : ∀ t : ℝ, HasDerivAt g (1 + 4 * t - Real.exp t) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t := by
        have hp := (hasDerivAt_pow 2 t).const_mul 2
        convert hp using 1
        ring
      have h3 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      exact (h1.fun_add h2).fun_sub h3
    have hmono : MonotoneOn g (Set.Icc 0 2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
      · exact (continuous_iff_continuousAt.mpr fun t =>
          (hderiv t).differentiableAt.continuousAt).continuousOn
      · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        linarith [exp_le_one_add_four_mul ht.1.le ht.2.le]
    have h0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu.le, hhi⟩ hu.le
    simp only [g, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, sub_self] at h0
    linarith

/-- **Theorem 9b (Exact L²-Budget Cluster Average Bound):**
If `∑_{j : Fin k} (s - b j) = 0` and `|q * (s - b j)| ≤ 2` for every column `j`, then
`(1 / k) * ∑_j exp(q * (s - b j)) ≤ 1 + (2 * q^2 / k) * ∑_j (s - b j)^2`.
If moreover `∑_j (s - b j)^2 ≤ 2 * k / q` (for `q > 0`), the average is at most `1 + 4 * q`. -/
theorem l2_budget_cluster_sum_bound {k : ℕ} (hk : 0 < k) (q s : ℝ) (b : Fin k → ℝ)
    (hsum : ∑ j : Fin k, (s - b j) = 0)
    (hcap : ∀ j : Fin k, |q * (s - b j)| ≤ 2) :
    (1 / (k : ℝ)) * ∑ j : Fin k, Real.exp (q * (s - b j))
      ≤ 1 + (2 * q ^ 2 / (k : ℝ)) * ∑ j : Fin k, (s - b j) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpoint : ∑ j : Fin k, Real.exp (q * (s - b j))
      ≤ ∑ j : Fin k, (1 + q * (s - b j) + 2 * (q * (s - b j)) ^ 2) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have habs := abs_le.mp (hcap j)
    exact exp_quad_upper_on_interval habs.2
  have hlin : ∑ j : Fin k, (q * (s - b j)) = 0 := by
    rw [← Finset.mul_sum, hsum, mul_zero]
  have hquad : ∑ j : Fin k, (2 * (q * (s - b j)) ^ 2)
      = 2 * q ^ 2 * ∑ j : Fin k, (s - b j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcards : (∑ _j : Fin k, (1 : ℝ)) = (k : ℝ) := by
    simp
  have hrhs : ∑ j : Fin k, (1 + q * (s - b j) + 2 * (q * (s - b j)) ^ 2)
      = (k : ℝ) + 2 * q ^ 2 * ∑ j : Fin k, (s - b j) ^ 2 := by
    simp_rw [Finset.sum_add_distrib, hcards, hlin, hquad]
    ring
  rw [hrhs] at hpoint
  have hmul := mul_le_mul_of_nonneg_left hpoint (one_div_nonneg.mpr hk_pos.le)
  have hsimp : (1 / (k : ℝ)) * ((k : ℝ) + 2 * q ^ 2 * ∑ j : Fin k, (s - b j) ^ 2)
      = 1 + (2 * q ^ 2 / (k : ℝ)) * ∑ j : Fin k, (s - b j) ^ 2 := by
    field_simp [ne_of_gt hk_pos]
  linarith

/-- Corollary of Theorem 9b under the L² profile budget `∑_j (s - b j)^2 ≤ 2 * k / q`:
the cluster average `(1 / k) * ∑_j exp(q * (s - b j))` is at most `1 + 4 * q`. -/
theorem l2_budget_cluster_sum_le_one_add_four_q {k : ℕ} (hk : 0 < k) {q : ℝ} (hq : 0 < q)
    (s : ℝ) (b : Fin k → ℝ)
    (hsum : ∑ j : Fin k, (s - b j) = 0)
    (hcap : ∀ j : Fin k, |q * (s - b j)| ≤ 2)
    (hl2 : ∑ j : Fin k, (s - b j) ^ 2 ≤ 2 * (k : ℝ) / q) :
    (1 / (k : ℝ)) * ∑ j : Fin k, Real.exp (q * (s - b j)) ≤ 1 + 4 * q := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 := l2_budget_cluster_sum_bound hk q s b hsum hcap
  have hcoef : 0 ≤ 2 * q ^ 2 / (k : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hl2 hcoef
  have hsimp : (2 * q ^ 2 / (k : ℝ)) * (2 * (k : ℝ) / q) = 4 * q := by
    field_simp [ne_of_gt hk_pos, ne_of_gt hq]
    ring
  linarith

end ChiGnpUnified

end
