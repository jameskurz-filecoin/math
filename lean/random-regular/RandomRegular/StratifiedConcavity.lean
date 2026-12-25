module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Stratified-Sample Concavity at Sharp `4 z*` (`RandomRegular.StratifiedConcavity`)

Formalizes the crown-jewel engine of Paper 11 — **Lemma 3.3 (Stratified-sample concavity)** —
end-to-end over `Real.log` and `Finset`:

1. **KL-Excess Bound (`stratified_kl_excess`):**
   For `v ∈ [0, 1)`, `f_j, f ∈ [0, 1/2]` with weighted mean `∑ s_j f_j = (∑ s_j) f`,
   `g_j = (1 - v) f_j`, and `f* = (1 - v) f`:
   `∑ s_j KL(f_j ‖ g_j) - (∑ s_j) KL(f ‖ f*) ≤ 4 v^2 ∑ s_j (f_j - f)^2`.

2. **Global Tangent-Line Concavity (`log_one_sub_mul_exp_le`):**
   For `z* ∈ [0, 1)` and `z* e^η < 1`:
   `ln(1 - z* e^η) ≤ ln(1 - z*) - (z* / (1 - z*)) η`.

3. **Block-Concavity Hit Bound (`stratified_block_hit_bound`):**
   Summing over arbitrary blocks `v ∈ V` with arbitrary stratum counts `c_{vj}` satisfying
   `∑_v c_{vj} = s_j` and `∑_j c_{vj} = d`, the per-vertex compositions `c_{vj}` cancel identically:
   `∑_v ln(1 - ∏_j (1 - g_j)^{c_{vj}}) ≤ |V| ln(1 - z*) - (z* / (1 - z*)) ∑_j s_j ln((1 - g_j)/(1 - f*))`,
   and the linear residual is bounded by `4 z* (1 - z*) ∑_j s_j (f_j - f)^2`.

4. **Combined Sharp Global `4 z*` Theorem (`stratified_concavity_four_z`):**
   Since `4 (z*)^2 + 4 z* (1 - z*) = 4 z*`, the total exponent excess satisfies
   `∑_v ln(1 - ∏_j (1 - g_j)^{c_{vj}}) + ∑_j s_j KL(f_j ‖ g_j)
     ≤ |V| ln(1 - z*) + |V| d KL(f ‖ f*) + 4 z* ∑_j s_j (f_j - f)^2`.
-/

@[expose] public section

namespace RandomRegular

open Finset

section StratifiedConcavity

/-- Binary Kullback–Leibler divergence
$\mathrm{KL}(x \| y) = x \ln(x/y) + (1 - x) \ln((1 - x)/(1 - y))$. -/
noncomputable def klDiv (x y : ℝ) : ℝ :=
  x * Real.log (x / y) + (1 - x) * Real.log ((1 - x) / (1 - y))

/-- Helper function $\varphi_2(\kappa, y) = (1 - y) \ln((1 - y) / (1 - \kappa y))$. -/
noncomputable def phi2 (κ y : ℝ) : ℝ :=
  (1 - y) * Real.log ((1 - y) / (1 - κ * y))

/-- Exact decomposition `KL(y ‖ κ y) = y ln(1 / κ) + φ₂(κ, y)` valid on `[0, 1/2]`
(including `y = 0` via `0 * log 0 = 0`). -/
lemma klDiv_mul_eq (κ y : ℝ) (hκ : 0 < κ) :
    klDiv y (κ * y) = y * Real.log (1 / κ) + phi2 κ y := by
  unfold klDiv phi2
  by_cases hy : y = 0
  · subst hy; simp
  · have hdiv : y / (κ * y) = 1 / κ := by
      field_simp [hy, ne_of_gt hκ]
    rw [hdiv]

/-- First derivative of `phi2 κ` at any `t` with `1 - t > 0` and `1 - κ t > 0`. -/
lemma hasDerivAt_phi2 (κ t : ℝ) (h1t : 0 < 1 - t) (h1kt : 0 < 1 - κ * t) :
    HasDerivAt (phi2 κ)
      (-(Real.log (1 - t) - Real.log (1 - κ * t)) - (1 - κ) / (1 - κ * t)) t := by
  have h_eq : ∀ᶠ x in nhds t,
      phi2 κ x = (1 - x) * (Real.log (1 - x) - Real.log (1 - κ * x)) := by
    have h1 : ∀ᶠ x in nhds t, 0 < 1 - x :=
      (continuous_const.sub continuous_id).continuousAt.eventually (Ioi_mem_nhds h1t)
    have h2 : ∀ᶠ x in nhds t, 0 < 1 - κ * x :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually
        (Ioi_mem_nhds h1kt)
    filter_upwards [h1, h2] with x hx1 hx2
    unfold phi2
    rw [Real.log_div (ne_of_gt hx1) (ne_of_gt hx2)]
  have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hd_log1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t :=
    hd1.log (ne_of_gt h1t)
  have hd2 : HasDerivAt (fun x : ℝ => 1 - κ * x) (-κ) t := by
    have hmul : HasDerivAt (fun x : ℝ => κ * x) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hmul
  have hd_log2 : HasDerivAt (fun x : ℝ => Real.log (1 - κ * x)) ((-κ) / (1 - κ * t)) t :=
    hd2.log (ne_of_gt h1kt)
  have hd_prod := hd1.fun_mul (hd_log1.fun_sub hd_log2)
  have hrat :
      (1 - t) * ((-1) / (1 - t) - (-κ) / (1 - κ * t)) = -(1 - κ) / (1 - κ * t) := by
    rw [eq_div_iff (ne_of_gt h1kt)]
    have e1 : (-1) / (1 - t) * (1 - t) = -1 := div_mul_cancel₀ _ (ne_of_gt h1t)
    have e2 : (-κ) / (1 - κ * t) * (1 - κ * t) = -κ := div_mul_cancel₀ _ (ne_of_gt h1kt)
    linear_combination (1 - κ * t) * e1 - (1 - t) * e2
  have hval :
      (-1) * (Real.log (1 - t) - Real.log (1 - κ * t)) +
        (1 - t) * ((-1) / (1 - t) - (-κ) / (1 - κ * t)) =
      -(Real.log (1 - t) - Real.log (1 - κ * t)) - (1 - κ) / (1 - κ * t) := by
    rw [hrat]
    ring
  rw [hval] at hd_prod
  exact hd_prod.congr_of_eventuallyEq h_eq

/-- Second derivative of `phi2 κ`:
`φ₂''(t) = (1 - κ)^2 / ((1 - t) (1 - κ t)^2)`. -/
lemma hasDerivAt_phi2_deriv (κ t : ℝ) (h1t : 0 < 1 - t) (h1kt : 0 < 1 - κ * t) :
    HasDerivAt
      (fun x => -(Real.log (1 - x) - Real.log (1 - κ * x)) - (1 - κ) / (1 - κ * x))
      ((1 - κ) ^ 2 / ((1 - t) * (1 - κ * t) ^ 2)) t := by
  have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hd_log1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t :=
    hd1.log (ne_of_gt h1t)
  have hd2 : HasDerivAt (fun x : ℝ => 1 - κ * x) (-κ) t := by
    have hmul : HasDerivAt (fun x : ℝ => κ * x) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hmul
  have hd_log2 : HasDerivAt (fun x : ℝ => Real.log (1 - κ * x)) ((-κ) / (1 - κ * t)) t :=
    hd2.log (ne_of_gt h1kt)
  have hd_frac : HasDerivAt (fun x : ℝ => (1 - κ) / (1 - κ * x))
      ((0 * (1 - κ * t) - (1 - κ) * (-κ)) / (1 - κ * t) ^ 2) t :=
    (hasDerivAt_const t (1 - κ)).fun_div hd2 (ne_of_gt h1kt)
  have hd_all := (hd_log1.fun_sub hd_log2).fun_neg.fun_sub hd_frac
  have hval :
      -((-1) / (1 - t) - (-κ) / (1 - κ * t)) -
        (0 * (1 - κ * t) - (1 - κ) * (-κ)) / (1 - κ * t) ^ 2 =
      (1 - κ) ^ 2 / ((1 - t) * (1 - κ * t) ^ 2) := by
    have h1 : 1 - t ≠ 0 := ne_of_gt h1t
    have h2 : 1 - κ * t ≠ 0 := ne_of_gt h1kt
    rw [eq_div_iff (mul_ne_zero h1 (pow_ne_zero 2 h2))]
    have e1 : (-1) / (1 - t) * (1 - t) = -1 := div_mul_cancel₀ _ h1
    have e2 : (-κ) / (1 - κ * t) * (1 - κ * t) = -κ := div_mul_cancel₀ _ h2
    have e3 : (0 * (1 - κ * t) - (1 - κ) * (-κ)) / (1 - κ * t) ^ 2 * (1 - κ * t) ^ 2 =
        (1 - κ) * κ := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 h2)]; ring
    linear_combination -(1 - κ * t) ^ 2 * e1 + (1 - t) * (1 - κ * t) * e2 - (1 - t) * e3
  rw [hval] at hd_all
  exact hd_all

/-- General quadratic upper bound on `φ₂(κ, y)` around `f ∈ [0, 1/2]`:
if `φ₂''(t) ≤ 2 C` uniformly on `[0, 1/2]`, then
`φ₂(κ, y) - φ₂(κ, f) - φ₂'(κ, f) (y - f) ≤ C (y - f)^2` for all `y ∈ [0, 1/2]`. -/
lemma phi2_taylor_le (κ C f y : ℝ)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2)
    (h1k : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < 1 - κ * t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      (1 - κ) ^ 2 / ((1 - t) * (1 - κ * t) ^ 2) ≤ 2 * C) :
    let dphi2 : ℝ → ℝ := fun x =>
      -(Real.log (1 - x) - Real.log (1 - κ * x)) - (1 - κ) / (1 - κ * x)
    phi2 κ y - phi2 κ f - dphi2 f * (y - f) ≤ C * (y - f) ^ 2 := by
  intro dphi2
  let ψ : ℝ → ℝ := fun x => C * (x - f) ^ 2 - phi2 κ x + phi2 κ f + dphi2 f * (x - f)
  let ψ' : ℝ → ℝ := fun x => 2 * C * (x - f) - dphi2 x + dphi2 f
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1kt : 0 < 1 - κ * t := h1k t ht
    have hq : HasDerivAt (fun x : ℝ => C * (x - f) ^ 2) (2 * C * (t - f)) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - f) 1 t := by
        simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t f)
      have hsq : HasDerivAt (fun x : ℝ => (x - f) ^ 2) (2 * (t - f) ^ 1 * 1) t := hsub.fun_pow 2
      have hmul := hsq.const_mul C
      convert hmul using 1
      ring
    have hl : HasDerivAt (fun x : ℝ => dphi2 f * (x - f)) (dphi2 f) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - f) 1 t := by
        simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t f)
      simpa using hsub.const_mul (dphi2 f)
    have hphi := hasDerivAt_phi2 κ t h1t h1kt
    have hcomb := ((hq.fun_sub hphi).fun_add (hasDerivAt_const t (phi2 κ f))).fun_add hl
    convert hcomb using 1
    simp only [ψ', dphi2]
    ring
  have hψ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt ψ' (2 * C - (1 - κ) ^ 2 / ((1 - t) * (1 - κ * t) ^ 2)) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1kt : 0 < 1 - κ * t := h1k t ht
    have hlin : HasDerivAt (fun x : ℝ => 2 * C * (x - f)) (2 * C) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - f) 1 t := by
        simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t f)
      simpa using hsub.const_mul (2 * C)
    have hd := hasDerivAt_phi2_deriv κ t h1t h1kt
    have hcomb := (hlin.fun_sub hd).fun_add (hasDerivAt_const t (dphi2 f))
    convert hcomb using 1
    ring
  have hψ'_mono : MonotoneOn ψ' (Set.Icc (0 : ℝ) (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
    · intro t ht
      exact (hψ'_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hψ'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht
      rw [(hψ'_deriv t ht').deriv]
      linarith [hbound t ht']
  have hψ'f : ψ' f = 0 := by simp [ψ']
  have hψf : ψ f = 0 := by simp [ψ]
  have hψy_nonneg : 0 ≤ ψ y := by
    rcases le_total f y with hfy | hyf
    · have hmono : MonotoneOn ψ (Set.Icc f (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc f (1 / 2))
        · intro t ht
          have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_trans hf0 ht.1, ht.2⟩
          exact (hψ_deriv t ht').continuousAt.continuousWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 2) :=
            ⟨le_trans hf0 (interior_subset ht).1, (interior_subset ht).2⟩
          exact (hψ_deriv t ht').differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 2) :=
            ⟨le_trans hf0 (interior_subset ht).1, (interior_subset ht).2⟩
          rw [(hψ_deriv t ht').deriv]
          have := hψ'_mono ⟨hf0, hf1⟩ ht' (interior_subset ht).1
          linarith
      have := hmono ⟨le_rfl, hf1⟩ ⟨hfy, hy1⟩ hfy
      linarith
    · have hanti : AntitoneOn ψ (Set.Icc (0 : ℝ) f) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) f)
        · intro t ht
          have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1, le_trans ht.2 hf1⟩
          exact (hψ_deriv t ht').continuousAt.continuousWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 2) :=
            ⟨(interior_subset ht).1, le_trans (interior_subset ht).2 hf1⟩
          exact (hψ_deriv t ht').differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 2) :=
            ⟨(interior_subset ht).1, le_trans (interior_subset ht).2 hf1⟩
          rw [(hψ_deriv t ht').deriv]
          have := hψ'_mono ht' ⟨hf0, hf1⟩ (interior_subset ht).2
          linarith
      have := hanti ⟨hy0, hyf⟩ ⟨hf0, le_rfl⟩ hyf
      linarith
  simp only [ψ] at hψy_nonneg
  linarith

/-- General weighted KL-excess bound from a uniform second-derivative bound `φ₂'' ≤ 2 C`. -/
lemma weighted_kl_excess_of_bound {ι : Type*} (J : Finset ι) (s f_j : ι → ℝ)
    (f κ C : ℝ)
    (hs : ∀ j ∈ J, 0 ≤ s j)
    (hfj : ∀ j ∈ J, 0 ≤ f_j j ∧ f_j j ≤ 1 / 2)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2)
    (hκ : 0 < κ)
    (hmean : ∑ j ∈ J, s j * f_j j = (∑ j ∈ J, s j) * f)
    (h1k : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < 1 - κ * t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      (1 - κ) ^ 2 / ((1 - t) * (1 - κ * t) ^ 2) ≤ 2 * C) :
    ∑ j ∈ J, s j * klDiv (f_j j) (κ * f_j j) -
      (∑ j ∈ J, s j) * klDiv f (κ * f) ≤
      C * ∑ j ∈ J, s j * (f_j j - f) ^ 2 := by
  let dphi2 : ℝ := -(Real.log (1 - f) - Real.log (1 - κ * f)) - (1 - κ) / (1 - κ * f)
  have hdiff_zero : ∑ j ∈ J, s j * (f_j j - f) = 0 := by
    have : ∑ j ∈ J, s j * (f_j j - f) =
        ∑ j ∈ J, s j * f_j j - (∑ j ∈ J, s j) * f := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    linarith
  have hrewrite :
      ∑ j ∈ J, s j * klDiv (f_j j) (κ * f_j j) - (∑ j ∈ J, s j) * klDiv f (κ * f) =
        ∑ j ∈ J, s j * (phi2 κ (f_j j) - phi2 κ f - dphi2 * (f_j j - f)) := by
    have h1 :
        ∑ j ∈ J, s j * klDiv (f_j j) (κ * f_j j) - (∑ j ∈ J, s j) * klDiv f (κ * f) =
          ∑ j ∈ J, s j * (klDiv (f_j j) (κ * f_j j) - klDiv f (κ * f)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [h1]
    have h2 :
        ∑ j ∈ J, s j * (klDiv (f_j j) (κ * f_j j) - klDiv f (κ * f)) =
          ∑ j ∈ J, s j * (phi2 κ (f_j j) - phi2 κ f) +
            Real.log (1 / κ) * ∑ j ∈ J, s j * (f_j j - f) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [klDiv_mul_eq κ (f_j j) hκ, klDiv_mul_eq κ f hκ]
      ring
    have h3 :
        ∑ j ∈ J, s j * (phi2 κ (f_j j) - phi2 κ f - dphi2 * (f_j j - f)) =
          ∑ j ∈ J, s j * (phi2 κ (f_j j) - phi2 κ f) -
            dphi2 * ∑ j ∈ J, s j * (f_j j - f) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [h2, h3, hdiff_zero]
    ring
  rw [hrewrite, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hpt := phi2_taylor_le κ C f (f_j j) hf0 hf1 (hfj j hj).1 (hfj j hj).2 h1k hbound
  have := mul_le_mul_of_nonneg_left hpt (hs j hj)
  linarith

/-- **Lemma 3.3(a) (KL-Excess Bound):**
For `v ∈ [0, 1)` and `f_j, f ∈ [0, 1/2]` with weighted mean `∑ s_j f_j = (∑ s_j) f`,
setting `g_j = (1 - v) f_j` and `f* = (1 - v) f`:
`∑ s_j KL(f_j ‖ g_j) - (∑ s_j) KL(f ‖ f*) ≤ 4 v^2 ∑ s_j (f_j - f)^2`. -/
theorem stratified_kl_excess {ι : Type*} (J : Finset ι) (s f_j : ι → ℝ)
    (f v : ℝ)
    (hs : ∀ j ∈ J, 0 ≤ s j)
    (hfj : ∀ j ∈ J, 0 ≤ f_j j ∧ f_j j ≤ 1 / 2)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2)
    (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hmean : ∑ j ∈ J, s j * f_j j = (∑ j ∈ J, s j) * f) :
    ∑ j ∈ J, s j * klDiv (f_j j) ((1 - v) * f_j j) -
      (∑ j ∈ J, s j) * klDiv f ((1 - v) * f) ≤
      4 * v ^ 2 * ∑ j ∈ J, s j * (f_j j - f) ^ 2 := by
  apply weighted_kl_excess_of_bound J s f_j f (1 - v) (4 * v ^ 2) hs hfj hf0 hf1 (by linarith) hmean
  · intro t ht
    nlinarith [ht.1, ht.2, hv0, hv1]
  · intro t ht
    have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
    have h1kt : (1 / 2 : ℝ) ≤ 1 - (1 - v) * t := by nlinarith [ht.1, ht.2, hv0, hv1]
    have hdenom : (1 / 8 : ℝ) ≤ (1 - t) * (1 - (1 - v) * t) ^ 2 := by nlinarith
    have hdenom_pos : 0 < (1 - t) * (1 - (1 - v) * t) ^ 2 := by linarith
    rw [div_le_iff₀ hdenom_pos]
    have hsq : (1 - (1 - v)) ^ 2 = v ^ 2 := by ring
    rw [hsq]
    nlinarith [sq_nonneg v]

/-- **Lemma 3.3(b1) (Global Tangent-Line Concavity of `η ↦ ln(1 - z* e^η)`):**
For `z* ∈ [0, 1)` and `z* e^η < 1`,
`ln(1 - z* e^η) ≤ ln(1 - z*) - (z* / (1 - z*)) η`. -/
theorem log_one_sub_mul_exp_le {zStar η : ℝ}
    (hz0 : 0 ≤ zStar) (hz1 : zStar < 1) (hze : zStar * Real.exp η < 1) :
    Real.log (1 - zStar * Real.exp η) ≤ Real.log (1 - zStar) - (zStar / (1 - zStar)) * η := by
  have h1z : 0 < 1 - zStar := sub_pos.mpr hz1
  have h1ze : 0 < 1 - zStar * Real.exp η := sub_pos.mpr hze
  have hratio : 0 < (1 - zStar * Real.exp η) / (1 - zStar) := div_pos h1ze h1z
  have hlog : Real.log ((1 - zStar * Real.exp η) / (1 - zStar)) ≤
      (1 - zStar * Real.exp η) / (1 - zStar) - 1 :=
    Real.log_le_sub_one_of_pos hratio
  rw [Real.log_div (ne_of_gt h1ze) (ne_of_gt h1z)] at hlog
  have hexp : η ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
  have hcoeff : 0 ≤ zStar / (1 - zStar) := div_nonneg hz0 (le_of_lt h1z)
  have hmul : (zStar / (1 - zStar)) * η ≤ (zStar / (1 - zStar)) * (Real.exp η - 1) :=
    mul_le_mul_of_nonneg_left hexp hcoeff
  have halg : (1 - zStar * Real.exp η) / (1 - zStar) - 1 =
      -(zStar / (1 - zStar)) * (Real.exp η - 1) := by
    field_simp [ne_of_gt h1z]
    ring
  linarith

/-- Elementary log-quadratic lower bound (Paper 11 line 368):
`ln(1 - x) ≥ -x - x^2` for every `x ≤ 1/2`. -/
lemma log_one_sub_ge_neg_add_sq {x : ℝ} (hx : x ≤ 1 / 2) :
    -x - x ^ 2 ≤ Real.log (1 - x) := by
  let q : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2
  have hq_deriv : ∀ t < 1, HasDerivAt q (t * (1 - 2 * t) / (1 - t)) t := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht
    have hd1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hd_log : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((-1) / (1 - t)) t :=
      hd1.log (ne_of_gt h1t)
    have hd_sq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).fun_pow 2
    have hcomb := (hd_log.fun_add (hasDerivAt_id t)).fun_add hd_sq
    have hval : (-1) / (1 - t) + 1 + 2 * t = t * (1 - 2 * t) / (1 - t) := by
      have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t
      field_simp
      ring
    rw [hval] at hcomb
    exact hcomb
  have hq0 : q 0 = 0 := by simp [q]
  have hqx_nonneg : 0 ≤ q x := by
    rcases le_total (0 : ℝ) x with hx0 | hx0
    · have hmono : MonotoneOn q (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
        · intro t ht
          exact (hq_deriv t (by linarith [ht.2])).continuousAt.continuousWithinAt
        · intro t ht
          exact (hq_deriv t (by linarith [(interior_subset ht).2])).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hq_deriv t (by linarith [ht'.2])).deriv]
          exact div_nonneg (mul_nonneg ht'.1 (by linarith [ht'.2])) (by linarith [ht'.2])
      have := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx⟩ hx0
      linarith
    · have hanti : AntitoneOn q (Set.Iic (0 : ℝ)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic (0 : ℝ))
        · intro t ht
          exact (hq_deriv t (by linarith [Set.mem_Iic.mp ht])).continuousAt.continuousWithinAt
        · intro t ht
          exact (hq_deriv t (by linarith [Set.mem_Iic.mp (interior_subset ht)])).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ≤ 0 := Set.mem_Iic.mp (interior_subset ht)
          rw [(hq_deriv t (by linarith)).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht' (by linarith)) (by linarith)
      have := hanti hx0 le_rfl hx0
      linarith
  simp only [q] at hqx_nonneg
  linarith

/-- **Lemma 3.3(b) (Exact Block-Concavity Hit Bound — Per-Vertex Counts Cancel Identically):**
For arbitrary blocks `V`, strata `J`, block compositions `c : β → ι → ℕ` with `∑_v c_{vj} = s_j`
and `∑_j c_{vj} = d`, and `z* = (1 - f*)^d` where `f* = (1 - z*) f` and `g_j = (1 - z*) f_j`:
1. `∑_v ln(1 - ∏_j (1 - g_j)^{c_{vj}}) ≤ |V| ln(1 - z*) - (z* / (1 - z*)) ∑_j s_j ln((1 - g_j)/(1 - f*))`,
2. `-(z* / (1 - z*)) ∑_j s_j ln((1 - g_j)/(1 - f*)) ≤ 4 z* (1 - z*) ∑_j s_j (f_j - f)^2`. -/
theorem stratified_block_hit_bound {β ι : Type*} (V : Finset β) (J : Finset ι)
    (d : ℕ) (c : β → ι → ℕ) (s f_j : ι → ℝ) (f zStar : ℝ)
    (hs : ∀ j ∈ J, s j = ∑ v ∈ V, (c v j : ℝ))
    (hd : ∀ v ∈ V, ∑ j ∈ J, c v j = d)
    (hfj : ∀ j ∈ J, 0 ≤ f_j j ∧ f_j j ≤ 1 / 2)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2)
    (hmean : ∑ j ∈ J, s j * f_j j = (∑ j ∈ J, s j) * f)
    (hz0 : 0 ≤ zStar) (hz1 : zStar < 1)
    (hz_eq : zStar = (1 - (1 - zStar) * f) ^ d)
    (hblock : ∀ v ∈ V, ∏ j ∈ J, (1 - (1 - zStar) * f_j j) ^ (c v j) < 1) :
    let g : ι → ℝ := fun j => (1 - zStar) * f_j j
    let fStar : ℝ := (1 - zStar) * f
    (∑ v ∈ V, Real.log (1 - ∏ j ∈ J, (1 - g j) ^ (c v j)) ≤
      (V.card : ℝ) * Real.log (1 - zStar) -
        (zStar / (1 - zStar)) * ∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar))) ∧
    (-(zStar / (1 - zStar)) * ∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar)) ≤
      4 * zStar * (1 - zStar) * ∑ j ∈ J, s j * (f_j j - f) ^ 2) := by
  intro g fStar
  have h1z : 0 < 1 - zStar := sub_pos.mpr hz1
  have hfStar_nonneg : 0 ≤ fStar := mul_nonneg (le_of_lt h1z) hf0
  have hfStar_le : fStar ≤ 1 / 2 := by
    change (1 - zStar) * f ≤ 1 / 2
    nlinarith
  have h1fStar : 0 < 1 - fStar := by linarith
  have h1gj : ∀ j ∈ J, 0 < 1 - g j := by
    intro j hj
    change 0 < 1 - (1 - zStar) * f_j j
    nlinarith [(hfj j hj).1, (hfj j hj).2]
  -- Define η_v = ∑_j c_{vj} ln((1 - g_j)/(1 - f*)).
  let η : β → ℝ := fun v => ∑ j ∈ J, (c v j : ℝ) * Real.log ((1 - g j) / (1 - fStar))
  -- Exact identity: z* * exp(η_v) = ∏_j (1 - g_j)^{c_{vj}}.
  have hmiss : ∀ v ∈ V, zStar * Real.exp (η v) = ∏ j ∈ J, (1 - g j) ^ (c v j) := by
    intro v hv
    have hexp_eta : Real.exp (η v) = ∏ j ∈ J, ((1 - g j) / (1 - fStar)) ^ (c v j) := by
      simp only [η]
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl
      intro j hj
      have hpos : 0 < (1 - g j) / (1 - fStar) := div_pos (h1gj j hj) h1fStar
      rw [Real.exp_natCast_mul, Real.exp_log hpos]
    rw [hexp_eta, hz_eq]
    have hprod_div :
        ∏ j ∈ J, ((1 - g j) / (1 - fStar)) ^ (c v j) =
          (∏ j ∈ J, (1 - g j) ^ (c v j)) / ∏ j ∈ J, (1 - fStar) ^ (c v j) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [div_pow]
    rw [hprod_div, Finset.prod_pow_eq_pow_sum, hd v hv]
    have hpow_ne : (1 - fStar) ^ d ≠ 0 := pow_ne_zero d (ne_of_gt h1fStar)
    dsimp only [fStar] at hpow_ne ⊢
    field_simp [hpow_ne]
  -- Sum of η_v eliminates c_{vj} completely!
  have hsum_eta : ∑ v ∈ V, η v = ∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar)) := by
    simp only [η]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul, hs j hj]
  -- Part 1: tangent-line concavity summed over V.
  have hpart1 :
      ∑ v ∈ V, Real.log (1 - ∏ j ∈ J, (1 - g j) ^ (c v j)) ≤
        (V.card : ℝ) * Real.log (1 - zStar) -
          (zStar / (1 - zStar)) * ∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar)) := by
    calc ∑ v ∈ V, Real.log (1 - ∏ j ∈ J, (1 - g j) ^ (c v j))
        = ∑ v ∈ V, Real.log (1 - zStar * Real.exp (η v)) := by
            apply Finset.sum_congr rfl
            intro v hv; rw [hmiss v hv]
      _ ≤ ∑ v ∈ V, (Real.log (1 - zStar) - (zStar / (1 - zStar)) * η v) := by
            apply Finset.sum_le_sum
            intro v hv
            apply log_one_sub_mul_exp_le hz0 hz1
            rw [hmiss v hv]
            exact hblock v hv
      _ = (V.card : ℝ) * Real.log (1 - zStar) - (zStar / (1 - zStar)) * ∑ v ∈ V, η v := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ = (V.card : ℝ) * Real.log (1 - zStar) -
            (zStar / (1 - zStar)) * ∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar)) := by
            rw [hsum_eta]
  -- Part 2: quadratic bound using ln(1 - x_j) ≥ -x_j - x_j^2.
  have hpart2 :
      -(zStar / (1 - zStar)) * ∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar)) ≤
        4 * zStar * (1 - zStar) * ∑ j ∈ J, s j * (f_j j - f) ^ 2 := by
    let x : ι → ℝ := fun j => (g j - fStar) / (1 - fStar)
    have hs_nn : ∀ j ∈ J, 0 ≤ s j := by
      intro j hj
      rw [hs j hj]
      exact Finset.sum_nonneg (fun v _ => Nat.cast_nonneg _)
    have h1sub_x : ∀ j ∈ J, 1 - x j = (1 - g j) / (1 - fStar) := by
      intro j _
      simp only [x]
      field_simp [ne_of_gt h1fStar]
      ring
    have hx_le : ∀ j ∈ J, x j ≤ 1 / 2 := by
      intro j hj
      simp only [x]
      rw [div_le_iff₀ h1fStar]
      have hgj_le : g j ≤ 1 / 2 := by
        change (1 - zStar) * f_j j ≤ 1 / 2
        nlinarith [(hfj j hj).1, (hfj j hj).2]
      linarith
    have hsum_x : ∑ j ∈ J, s j * x j = 0 := by
      have hfactor : ∑ j ∈ J, s j * x j =
          ((1 - zStar) / (1 - fStar)) * ∑ j ∈ J, s j * (f_j j - f) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [x, g, fStar]
        field_simp [ne_of_gt h1fStar]
      have hdiff_zero : ∑ j ∈ J, s j * (f_j j - f) = 0 := by
        have : ∑ j ∈ J, s j * (f_j j - f) =
            ∑ j ∈ J, s j * f_j j - (∑ j ∈ J, s j) * f := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _; ring
        linarith
      rw [hfactor, hdiff_zero, mul_zero]
    have hsum_log :
        -∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar)) ≤ ∑ j ∈ J, s j * (x j) ^ 2 := by
      have hge : ∑ j ∈ J, s j * (-x j - (x j) ^ 2) ≤
          ∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [← h1sub_x j hj]
        exact mul_le_mul_of_nonneg_left (log_one_sub_ge_neg_add_sq (hx_le j hj)) (hs_nn j hj)
      have hlhs : ∑ j ∈ J, s j * (-x j - (x j) ^ 2) =
          -(∑ j ∈ J, s j * x j) - ∑ j ∈ J, s j * (x j) ^ 2 := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _; ring
      rw [hlhs, hsum_x] at hge
      linarith
    have hsum_xsq :
        ∑ j ∈ J, s j * (x j) ^ 2 =
          ((1 - zStar) ^ 2 / (1 - fStar) ^ 2) * ∑ j ∈ J, s j * (f_j j - f) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [x, g, fStar]
      field_simp [ne_of_gt h1fStar]
    have hcoeff : 0 ≤ zStar / (1 - zStar) := div_nonneg hz0 (le_of_lt h1z)
    have hmul :
        (zStar / (1 - zStar)) * (-∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar))) ≤
          (zStar / (1 - zStar)) * ∑ j ∈ J, s j * (x j) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_log hcoeff
    have hstep :
        -(zStar / (1 - zStar)) * ∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar)) ≤
          (zStar * (1 - zStar) / (1 - fStar) ^ 2) * ∑ j ∈ J, s j * (f_j j - f) ^ 2 := by
      have heq1 : -(zStar / (1 - zStar)) * ∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar)) =
          (zStar / (1 - zStar)) * (-∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar))) := by ring
      have heq2 : (zStar / (1 - zStar)) * (((1 - zStar) ^ 2 / (1 - fStar) ^ 2) *
          ∑ j ∈ J, s j * (f_j j - f) ^ 2) =
          (zStar * (1 - zStar) / (1 - fStar) ^ 2) * ∑ j ∈ J, s j * (f_j j - f) ^ 2 := by
        field_simp [ne_of_gt h1z, ne_of_gt h1fStar]
      rw [heq1, ← heq2, ← hsum_xsq]
      exact hmul
    have hvar_nn : 0 ≤ ∑ j ∈ J, s j * (f_j j - f) ^ 2 :=
      Finset.sum_nonneg (fun j hj => mul_nonneg (hs_nn j hj) (sq_nonneg _))
    have hinv : zStar * (1 - zStar) / (1 - fStar) ^ 2 ≤ 4 * zStar * (1 - zStar) := by
      have h1f2 : (1 / 4 : ℝ) ≤ (1 - fStar) ^ 2 := by nlinarith
      rw [div_le_iff₀ (sq_pos_of_pos h1fStar)]
      nlinarith [mul_nonneg hz0 (le_of_lt h1z)]
    exact le_trans hstep (mul_le_mul_of_nonneg_right hinv hvar_nn)
  exact ⟨hpart1, hpart2⟩

/-- **Lemma 3.3 (Crown-Jewel Stratified-Sample Concavity Theorem at Sharp `4 z*`):**
Combining the KL-excess bound `4 (z*)^2` and the block-concavity hit bound `4 z* (1 - z*)`
yields the global sharp constant `4 (z*)^2 + 4 z* (1 - z*) = 4 z*` uniformly in all block
compositions `c_{vj}` and all `z* ∈ [0, 1)`. -/
theorem stratified_concavity_four_z {β ι : Type*} (V : Finset β) (J : Finset ι)
    (d : ℕ) (c : β → ι → ℕ) (s f_j : ι → ℝ) (f zStar : ℝ)
    (hs : ∀ j ∈ J, s j = ∑ v ∈ V, (c v j : ℝ))
    (hd : ∀ v ∈ V, ∑ j ∈ J, c v j = d)
    (hfj : ∀ j ∈ J, 0 ≤ f_j j ∧ f_j j ≤ 1 / 2)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2)
    (hmean : ∑ j ∈ J, s j * f_j j = (∑ j ∈ J, s j) * f)
    (hz0 : 0 ≤ zStar) (hz1 : zStar < 1)
    (hz_eq : zStar = (1 - (1 - zStar) * f) ^ d)
    (hblock : ∀ v ∈ V, ∏ j ∈ J, (1 - (1 - zStar) * f_j j) ^ (c v j) < 1) :
    let g : ι → ℝ := fun j => (1 - zStar) * f_j j
    let fStar : ℝ := (1 - zStar) * f
    ∑ v ∈ V, Real.log (1 - ∏ j ∈ J, (1 - g j) ^ (c v j)) +
      ∑ j ∈ J, s j * klDiv (f_j j) (g j) ≤
      (V.card : ℝ) * Real.log (1 - zStar) +
      ((V.card : ℝ) * (d : ℝ)) * klDiv f fStar +
      4 * zStar * ∑ j ∈ J, s j * (f_j j - f) ^ 2 := by
  intro g fStar
  have hs_nn : ∀ j ∈ J, 0 ≤ s j := by
    intro j hj
    rw [hs j hj]
    exact Finset.sum_nonneg (fun v _ => Nat.cast_nonneg _)
  have hsum_s : ∑ j ∈ J, s j = (V.card : ℝ) * (d : ℝ) := by
    calc ∑ j ∈ J, s j
        = ∑ j ∈ J, ∑ v ∈ V, (c v j : ℝ) := Finset.sum_congr rfl hs
      _ = ∑ v ∈ V, ∑ j ∈ J, (c v j : ℝ) := Finset.sum_comm
      _ = ∑ v ∈ V, ((∑ j ∈ J, c v j : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro v _; rw [Nat.cast_sum]
      _ = ∑ _v ∈ V, (d : ℝ) := by
            apply Finset.sum_congr rfl
            intro v hv; rw [hd v hv]
      _ = (V.card : ℝ) * (d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hkl := stratified_kl_excess J s f_j f zStar hs_nn hfj hf0 hf1 hz0 hz1 hmean
  have hhit := stratified_block_hit_bound V J d c s f_j f zStar hs hd hfj hf0 hf1 hmean hz0 hz1 hz_eq hblock
  have hcomb_hit :
      ∑ v ∈ V, Real.log (1 - ∏ j ∈ J, (1 - g j) ^ (c v j)) ≤
        (V.card : ℝ) * Real.log (1 - zStar) +
          4 * zStar * (1 - zStar) * ∑ j ∈ J, s j * (f_j j - f) ^ 2 := by
    linarith [hhit.1, hhit.2]
  rw [hsum_s] at hkl
  linarith

end StratifiedConcavity

end RandomRegular
