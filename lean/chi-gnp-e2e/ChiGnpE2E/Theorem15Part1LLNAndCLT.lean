module

public import ChiGnpE2E.Theorem11cAnd14bGnpExt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Theorem 1.5 Part (1): Uniform-`M` LLN, Conditional LLN, Log-Normal CLT, and Unconditional LLN Failure

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves the complete Part (1) of Theorem 1.5 across the full density range
`n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n` on native Mathlib `SimpleGraph (Fin n)`:
- Near-threshold uniform-`M` second-moment closure (`near_threshold_second_moment_single` and
  `near_threshold_eq_second_moment_single`) for all `k ∈ [K(n, M) + 1, K(n, M) + K(n, M) / (1000 log n)]`
  (and `k ∈ [K_eq(n, M) + 1, K_eq(n, M) + K_eq(n, M) / (1000 log n)]` for equitable colorings).
- Exact uniform-`M` Law of Large Numbers (`main_thm_1_5_1_lln_uniform_gnm`) simultaneously for
  `Z_tame`, `Z_surj`, `Z_all`, `Y_all`, and `Z_eq`, plus conditional `G(n, p)` LLN
  (`main_thm_1_5_1_cond_lln_gnp`).
- Exact Stirling Binomial Local Limit Theorem (`binomial_local_clt_bounds`) and de Moivre–Laplace
  Binomial CLT (`binomial_clt_gnp`) directly on `G(n, p)` against the native Gaussian CDF
  `stdNormalCDF t = ∫ x in Set.Iic t, (1 / √(2π)) exp(-x²/2)`.
- Uniform unit-edge linearization (`log_Z_unit_edge_linearization`), exact **Log-Normal CLT**
  (`main_thm_1_5_1_lognormal_clt_gnp`), and strict-concavity **unconditional LLN failure**
  (`main_thm_1_5_1_uncond_lln_failure_gnp`) in `G(n, p)`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology MeasureTheory
open scoped Classical BigOperators

/-! ### Part 1: Native Coloring Counts, Pointwise Sandwich, and Standard Normal CDF -/

/-- All surjective `k`-colorings `σ : Fin n → Fin k`. -/
noncomputable def surjectiveColorings (n k : ℕ) : Finset (Fin n → Fin k) :=
  Finset.univ.filter (fun σ : Fin n → Fin k => Function.Surjective σ)

/-- Unordered surjective proper `k`-coloring count `Z_surj(G, k) = Y_surj(G, k) / k!`. -/
noncomputable def Z_surj {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  (coloringSubsetCount (surjectiveColorings n k) G : ℝ) / (k.factorial : ℝ)

/-- Ordered proper `k`-coloring count `Y_all(G, k) = |G.Coloring (Fin k)|`. -/
noncomputable def Y_all {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  (Fintype.card (G.Coloring (Fin k)) : ℝ)

/-- Unordered proper `k`-coloring count `Z_all(G, k) = Y_all(G, k) / k!`. -/
noncomputable def Z_all {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  Y_all G k / (k.factorial : ℝ)

/-- Unordered tame proper `k`-coloring count `Z_tame(G, k, t_cap, L2_cap) = Y_tame / k!`. -/
noncomputable def Z_tame {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (t_cap L2_cap : ℝ) : ℝ :=
  (tameColoringCount G k t_cap L2_cap : ℝ) / (k.factorial : ℝ)

/-- Unordered equitable proper `k`-coloring count `Z_eq(G, k) = Y_eq(G, k) / k!`. -/
noncomputable def Z_eq {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  (equitableColoringCount G k : ℝ) / (k.factorial : ℝ)

/-- Edge-fluctuation log-scale standard deviation `σ_edge(n, p, k) := F_bal(n, k) * √(p / ((1 - p) N))`. -/
noncomputable def sigma_edge (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (equitableMonoPairs n k : ℝ) * Real.sqrt (p / ((1 - p) * (n.choose 2 : ℝ)))

/-- Standard normal probability density `φ(x) = (1 / √(2π)) exp(-x² / 2)`. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)

/-- Standard normal cumulative distribution function `Φ(t) = ∫_{-∞}^t φ(x) dx`. -/
noncomputable def stdNormalCDF (t : ℝ) : ℝ :=
  ∫ x in Set.Iic t, stdNormalPDF x

/-- Upper endpoint of the `ω`-standard-deviation edge window
`p * C(n, 2) + ω * √(p (1 - p) C(n, 2))`, capped at `C(n, 2)`. -/
noncomputable def M_plus (n : ℕ) (p ω : ℝ) : ℕ :=
  min (Nat.ceil (p * (n.choose 2 : ℝ) + ω * Real.sqrt (p * (1 - p) * (n.choose 2 : ℝ)))) (n.choose 2)

/-- Every tame coloring with `t_cap < n / k` has strictly positive color classes, hence is surjective. -/
theorem tameColorings_subset_surjectiveColorings {n k : ℕ} {t_cap L2_cap : ℝ}
    (ht : t_cap < (n : ℝ) / (k : ℝ)) :
    tameColorings n k t_cap L2_cap ⊆ surjectiveColorings n k := by
  intro σ hσ
  rw [surjectiveColorings, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun c => ?_⟩
  have h1 := (abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).1
  have hpos : (0 : ℝ) < ((colorClassFinset σ c).card : ℝ) := by linarith
  have hcard : 0 < (colorClassFinset σ c).card := by exact_mod_cast hpos
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-- Pointwise sandwich `Z_tame ≤ Z_surj ≤ Z_all` whenever `t_cap < n / k`. -/
theorem Z_tame_le_Z_surj_le_Z_all {n k : ℕ} {t_cap L2_cap : ℝ}
    (ht : t_cap < (n : ℝ) / (k : ℝ)) (G : SimpleGraph (Fin n)) :
    Z_tame G k t_cap L2_cap ≤ Z_surj G k ∧ Z_surj G k ≤ Z_all G k := by
  have hsub := tameColorings_subset_surjectiveColorings (L2_cap := L2_cap) ht
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  constructor
  · unfold Z_tame Z_surj tameColoringCount
    refine div_le_div_of_nonneg_right ?_ hfac.le
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  · unfold Z_surj Z_all Y_all
    refine div_le_div_of_nonneg_right ?_ hfac.le
    rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
      split_ifs <;> positivity

theorem Z_tame_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (t_cap L2_cap : ℝ) :
    0 ≤ Z_tame G k t_cap L2_cap := by
  unfold Z_tame; positivity

theorem Z_surj_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    0 ≤ Z_surj G k := by
  unfold Z_surj; positivity

theorem Z_all_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    0 ≤ Z_all G k := by
  unfold Z_all Y_all; positivity

theorem Z_eq_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    0 ≤ Z_eq G k := by
  unfold Z_eq; positivity

theorem gnmExp_Z_all_eq {n m k : ℕ} :
    gnmExp n m (fun G => Z_all G k) = Z_all_gnm n m k := by
  rw [Z_all_gnm_eq_div_factorial]
  unfold Z_all Y_all gnmExp
  rw [← Finset.sum_div, div_right_comm]

theorem gnmExp_Z_eq_eq {n m k : ℕ} :
    gnmExp n m (fun G => Z_eq G k) = Z_eq_gnm n m k := by
  rw [Z_eq_gnm_eq_div_factorial]
  unfold Z_eq gnmExp
  rw [← Finset.sum_div, div_right_comm]

/-- Basic properties of `stdNormalPDF` and `stdNormalCDF`: integrability, total mass `1`,
symmetry `stdNormalCDF (-t) + stdNormalCDF t = 1`, and elementary tail bound `≤ 1 / R`. -/
theorem integrable_stdNormalPDF : Integrable stdNormalPDF := by
  have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
  have heq : stdNormalPDF = fun x : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; unfold stdNormalPDF; congr 2; ring
  rw [heq]
  exact h.const_mul _

theorem integral_stdNormalPDF_eq_one : ∫ x : ℝ, stdNormalPDF x = 1 := by
  have heq : stdNormalPDF = fun x : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; unfold stdNormalPDF; congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrw : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hrw, one_div, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

theorem stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x := by
  unfold stdNormalPDF; positivity

theorem stdNormalPDF_le_one (x : ℝ) : stdNormalPDF x ≤ 1 := by
  unfold stdNormalPDF
  have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have := Real.pi_gt_three; linarith
  have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ hpi (by positivity)
  have h2 : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  linarith

theorem stdNormalPDF_lipschitz (x y : ℝ) : |stdNormalPDF x - stdNormalPDF y| ≤ |x - y| := by
  -- Use MVT: `|φ'(u)| = (1/√(2π)) * |u| * exp(-u²/2) ≤ 1` since `|u| ≤ exp(u²/2)`!
  have hderiv : ∀ u : ℝ, HasDerivAt stdNormalPDF (-u * stdNormalPDF u) u := by
    intro u
    unfold stdNormalPDF
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-u) u := by
      have hsq := hasDerivAt_pow 2 u
      have hneg := hsq.neg
      have hdiv := hneg.div_const (2 : ℝ)
      convert hdiv using 1; ring
    have hexp := h1.exp
    have hmul := hexp.const_mul (1 / Real.sqrt (2 * Real.pi))
    convert hmul using 1; ring
  have hbound : ∀ u : ℝ, ‖-u * stdNormalPDF u‖ ≤ 1 := by
    intro u
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (stdNormalPDF_nonneg u)]
    unfold stdNormalPDF
    have h1 : |u| * Real.exp (-(u ^ 2) / 2) ≤ 1 := by
      have hexp : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by linarith [Real.add_one_le_exp (u ^ 2 / 2)]
      have habs : |u| ≤ 1 + u ^ 2 / 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
      have h2 : |u| ≤ Real.exp (u ^ 2 / 2) := le_trans habs hexp
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(u ^ 2) / 2)).le
      rw [← Real.exp_add, show u ^ 2 / 2 + -(u ^ 2) / 2 = 0 by ring, Real.exp_zero] at h3
      exact h3
    have hpi : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have := Real.pi_gt_three; linarith
    calc |u| * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(u ^ 2) / 2))
        = (1 / Real.sqrt (2 * Real.pi)) * (|u| * Real.exp (-(u ^ 2) / 2)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hpi h1 (by positivity) (by norm_num)
      _ = 1 := one_mul 1
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := stdNormalPDF) (f' := fun u => -u * stdNormalPDF u) (s := Set.univ) (C := 1)
    (fun u _ => (hderiv u).hasDerivWithinAt) (fun u _ => hbound u) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hlip

theorem stdNormalCDF_symm (t : ℝ) : stdNormalCDF (-t) + stdNormalCDF t = 1 := by
  have hint := integrable_stdNormalPDF
  have h1 : stdNormalCDF (-t) = ∫ x in Set.Ioi t, stdNormalPDF x := by
    unfold stdNormalCDF
    have heven : ∀ x : ℝ, stdNormalPDF (-x) = stdNormalPDF x := fun x => by
      unfold stdNormalPDF; rw [neg_sq]
    have hneg : ∫ x in Set.Iic (-t), stdNormalPDF x = ∫ x in Set.Ici t, stdNormalPDF x := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iic, ← MeasureTheory.integral_indicator measurableSet_Ici]
      rw [← MeasureTheory.integral_neg_eq_self (fun x => (Set.Ici t).indicator stdNormalPDF x)]
      congr 1; ext x
      simp only [Set.indicator, Set.mem_Iic, Set.mem_Ici, heven]
      exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl
    rw [hneg]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici.symm
  rw [h1, add_comm]
  have hcompl : (Set.Iic t)ᶜ = Set.Ioi t := Set.compl_Iic
  rw [← hcompl]
  exact (MeasureTheory.integral_add_compl measurableSet_Iic hint).trans integral_stdNormalPDF_eq_one

theorem stdNormalCDF_sub_le_abs (s t : ℝ) : |stdNormalCDF s - stdNormalCDF t| ≤ |s - t| := by
  have hle : ∀ a b : ℝ, a ≤ b → stdNormalCDF b - stdNormalCDF a ≤ b - a := by
    intro a b hab
    unfold stdNormalCDF
    have h1 : ∫ x in Set.Iic b, stdNormalPDF x = (∫ x in Set.Iic a, stdNormalPDF x) + ∫ x in Set.Ioc a b, stdNormalPDF x := by
      rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn,
        Set.Iic_union_Ioc_eq_Iic hab]
    have h2 : ∫ x in Set.Ioc a b, stdNormalPDF x ≤ ∫ _x in Set.Ioc a b, (1 : ℝ) := by
      refine MeasureTheory.setIntegral_mono_on integrable_stdNormalPDF.integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioc fun x _ => stdNormalPDF_le_one x
    have h3 : ∫ _x in Set.Ioc a b, (1 : ℝ) = b - a := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hab]
    linarith
  have hmono : ∀ a b : ℝ, a ≤ b → stdNormalCDF a ≤ stdNormalCDF b := by
    intro a b hab
    unfold stdNormalCDF
    exact MeasureTheory.setIntegral_mono_set integrable_stdNormalPDF.integrableOn
      (Filter.Eventually.of_forall stdNormalPDF_nonneg) (Filter.Eventually.of_forall (Set.Iic_subset_Iic.mpr hab))
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono s t hst)), abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith [hle s t hst]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono t s hts)), abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hle t s hts

theorem stdNormalCDF_tail_le {R : ℝ} (hR : 1 ≤ R) :
    stdNormalCDF (-R) ≤ 1 / R := by
  unfold stdNormalCDF
  have hR_pos : 0 < R := by linarith
  -- For any `M > R`, `∫_{x ∈ Ioc (-M) (-R)} φ(x) ≤ (1/R) ∫_{x ∈ Ioc (-M) (-R)} (-x) φ(x) = (1/R) (φ(-R) - φ(-M)) ≤ 1/R`:
  have hfin : ∀ M : ℝ, R ≤ M → ∫ x in Set.Ioc (-M) (-R), stdNormalPDF x ≤ 1 / R := by
    intro M hRM
    have hderiv : ∀ x : ℝ, HasDerivAt (fun u => (1 / R) * stdNormalPDF u) ((1 / R) * (-x * stdNormalPDF x)) x := by
      intro x
      unfold stdNormalPDF
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
        convert (hasDerivAt_pow 2 x).neg.div_const (2 : ℝ) using 1; ring
      have h2 := (h1.exp.const_mul (1 / Real.sqrt (2 * Real.pi))).const_mul (1 / R)
      convert h2 using 1; ring
    have hcont : Continuous (fun x : ℝ => (1 / R) * (-x * stdNormalPDF x)) := by
      unfold stdNormalPDF; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -M) (b := -R)
      (fun x _ => hderiv x) (hcont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by linarith)] at hftc
    have hmono : ∫ x in Set.Ioc (-M) (-R), stdNormalPDF x ≤ ∫ x in Set.Ioc (-M) (-R), (1 / R) * (-x * stdNormalPDF x) := by
      refine MeasureTheory.setIntegral_mono_on integrable_stdNormalPDF.integrableOn
        (hcont.integrableOn_Ioc) measurableSet_Ioc fun x hx => ?_
      have hxR : R ≤ -x := by linarith [hx.2]
      have h1 : 1 ≤ (1 / R) * (-x) := by
        rw [one_div_mul_eq_div, one_le_div hR_pos]; exact hxR
      have h2 := mul_le_mul_of_nonneg_right h1 (stdNormalPDF_nonneg x)
      linarith [show (1 / R) * (-x) * stdNormalPDF x = (1 / R) * (-x * stdNormalPDF x) by ring]
    rw [hftc] at hmono
    have hsub : (1 / R) * stdNormalPDF (-R) - (1 / R) * stdNormalPDF (-M) ≤ 1 / R := by
      have h1 : (1 / R) * stdNormalPDF (-R) ≤ 1 / R := by
        have := mul_le_mul_of_nonneg_left (stdNormalPDF_le_one (-R)) (by positivity : 0 ≤ 1 / R)
        linarith
      have h2 : 0 ≤ (1 / R) * stdNormalPDF (-M) := mul_nonneg (by positivity) (stdNormalPDF_nonneg _)
      linarith
    exact le_trans hmono hsub
  have hlim : Tendsto (fun m : ℕ => ∫ x in Set.Ioc (-(R + (m : ℝ))) (-R), stdNormalPDF x)
      atTop (nhds (∫ x in Set.Iic (-R), stdNormalPDF x)) := by
    have ha : Tendsto (fun m : ℕ => -(R + (m : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    have hlim' := MeasureTheory.intervalIntegral_tendsto_integral_Iic (-R) integrable_stdNormalPDF.integrableOn ha
    refine hlim'.congr' ?_
    filter_upwards with m
    rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) m])]
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun m => hfin (R + m) (by linarith [Nat.cast_nonneg (α := ℝ) m]))

theorem stdNormalCDF_sub_intervalIntegral_le {R t : ℝ} (hR : 1 ≤ R) (ht : -R ≤ t) :
    |stdNormalCDF t - ∫ x in (-R)..t, stdNormalPDF x| ≤ 1 / R := by
  unfold stdNormalCDF
  rw [intervalIntegral.integral_of_le ht]
  have hsplit : ∫ x in Set.Iic t, stdNormalPDF x
      = (∫ x in Set.Iic (-R), stdNormalPDF x) + ∫ x in Set.Ioc (-R) t, stdNormalPDF x := by
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn,
      Set.Iic_union_Ioc_eq_Iic ht]
  rw [hsplit, add_sub_cancel_right]
  rw [abs_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Iic fun x _ => stdNormalPDF_nonneg x)]
  exact stdNormalCDF_tail_le hR

/-! ### Part 2: Near-Threshold Uniform-`M` Second-Moment Engine -/

/-- Elementary `|log(k + d) - log k| ≤ d / k` for `1 ≤ k`. -/
theorem log_add_sub_log_le {k d : ℕ} (hk : 1 ≤ k) :
    Real.log ((k + d : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (d : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (by omega : 0 < k + d)) hk_pos)
  rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) hk_pos.ne'] at h1
  have hrw : ((k + d : ℕ) : ℝ) / (k : ℝ) - 1 = (d : ℝ) / (k : ℝ) := by
    push_cast; field_simp [hk_pos.ne']; ring
  linarith

/-- **NEAR-THRESHOLD UNIFORM-`M` SECOND-MOMENT ENGINE FOR `Z_tame`, `Z_surj`, `Z_all`, `Y_all`:**
At ANY single `n, M, k` in the full density range where `K(n, M, 1/ω) + 1 ≤ k` and
`(k - K(n, M, 1/ω) : ℝ) ≤ (K(n, M, 1/ω) : ℝ) / (1000 * log n)`:
1. `|q_M * (n / k) - 2 * log k| ≤ 1 / 100` and `t_cap < n / k` (so `tameColorings ⊆ surjectiveColorings`),
2. `0 < E[Z_tame]` and `(E[Z_all] - E[Z_tame]) / E[Z_tame] ≤ 4 * k^{-(ε/32)}`,
3. `E[Z_tame²] / E[Z_tame]² ≤ 1 + 3 / log n`! -/
theorem near_threshold_second_moment_single {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {n M k : ℕ} {ω_val : ℝ}
    (hn : 10000 ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hω4 : 4 ≤ ω_val) (hωhi : ω_val ≤ Real.log (n : ℝ))
    (hk_lo_K : K_gnm n M (1 / ω_val) + 1 ≤ k)
    (hk_hi_K : ((k - K_gnm n M (1 / ω_val) : ℕ) : ℝ) ≤ (K_gnm n M (1 / ω_val) : ℝ) / (1000 * Real.log (n : ℝ))) :
    let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
    let L2_cap : ℝ := 2 * (k : ℝ) / q_M
    |q_M * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100 ∧
    t_cap < (n : ℝ) / (k : ℝ) ∧
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ∧
    0 < gnmExp n M (fun G => Z_tame G k t_cap L2_cap) ∧
    (gnmExp n M (fun G => Z_all G k) - gnmExp n M (fun G => Z_tame G k t_cap L2_cap))
      / gnmExp n M (fun G => Z_tame G k t_cap L2_cap) ≤ 4 * (k : ℝ) ^ (-(ε / 32 : ℝ)) ∧
    gnmExp n M (fun G => (Z_tame G k t_cap L2_cap) ^ 2)
      / (gnmExp n M (fun G => Z_tame G k t_cap L2_cap)) ^ 2 ≤ 1 + 3 / Real.log (n : ℝ) := by
  intro p_M q_M t_cap L2_cap
  set K := K_gnm n M (1 / ω_val)
  set d := k - K
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpM_hi3 : p_M ≤ 3 / Real.log (n : ℝ) :=
    le_trans hpM_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hloc := threshold_qs_sharp_location hn hM1 hM_lt hlogn12 hn001 hpM_lo hpM_hi3
    (one_div_le_one_div_of_le (by linarith only [hω4]) hωhi)
    (by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4])
  dsimp only at hloc
  obtain ⟨hK_n13, hK94, hK_le_Keq, hKeq_le_n, _, hK_qs, _⟩ := hloc
  have hK1 : 1 ≤ K := by omega
  have hKn : K ≤ n := le_trans hK_le_Keq hKeq_le_n
  have hd1 : 1 ≤ d := by omega
  have hk_eq : k = K + d := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hK_le_k : K ≤ k := by omega
  have hk_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := le_trans hK_n13 (by exact_mod_cast hK_le_k)
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hpM_sm : p_M ≤ 2 / Real.log (n : ℝ) :=
    le_trans hpM_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hqM_ge_p : p_M ≤ q_M := by
    have hlt1 : p_M < 1 := lt_of_le_of_lt hpM_sm (by rw [div_lt_one hlogn_pos]; linarith only [hlogn12])
    dsimp only [q_M]; linarith only [log_one_sub_le hlt1]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hqM_le_3log : q_M ≤ 3 / Real.log (n : ℝ) := by
    have hhalf : p_M ≤ 1 / 2 := le_trans hpM_sm (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
    have hq := le_log_one_sub_quad hpM_pos.le hhalf
    have hsq : p_M ^ 2 ≤ 1 / Real.log (n : ℝ) := by
      have ha := pow_le_pow_left₀ hpM_pos.le hpM_sm 2
      have hb : (2 / Real.log (n : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]; nlinarith only [hlogn12]
      exact le_trans ha hb
    dsimp only [q_M]; linarith only [hq, hsq, hpM_sm, show 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 3 / Real.log (n : ℝ) by ring]
  -- Check `k ≤ n` (from `K ≤ 4 n q_M / log n ≤ 12 n / (log n)^2` and `d ≤ K / (1000 log n)`):
  have hkn : k ≤ n := by
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hKn)
    have hK_qs_lo : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (K : ℝ)) := by
      have hlogK_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hK_n13; rwa [Real.log_rpow hn_pos] at h
      have h1 := (abs_le.mp hK_qs).1
      have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
      linarith only [h1, hlogK_ge3, h200, hlogn12]
    have hK_ub : (K : ℝ) ≤ (n : ℝ) / 2 := by
      have h1 : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (3 / Real.log (n : ℝ)) * ((n : ℝ) / (K : ℝ)) :=
        le_trans hK_qs_lo (mul_le_mul_of_nonneg_right hqM_le_3log (by positivity))
      have h2 : (1 / 2 : ℝ) * Real.log (n : ℝ) * (K : ℝ) ≤ (3 / Real.log (n : ℝ)) * (n : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right h1 hK_pos.le
        rw [mul_assoc (3 / Real.log (n : ℝ)), div_mul_cancel₀ _ hK_pos.ne'] at hm
        exact hm
      have h3 := mul_le_mul_of_nonneg_left h2 hlogn_pos.le
      rw [show Real.log (n : ℝ) * (3 / Real.log (n : ℝ) * (n : ℝ)) = 3 * (n : ℝ) by field_simp [hlogn_pos.ne'],
        show Real.log (n : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ) * (K : ℝ)) = (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 * (K : ℝ) by ring] at h3
      have hlogsq : (10 : ℝ) ^ 24 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
      nlinarith only [h3, hlogsq, hK_pos, hn_pos]
    have hd_le_K : (d : ℝ) ≤ (K : ℝ) := le_trans hk_hi_K (div_le_self hK_pos.le (by linarith only [hlogn12]))
    exact_mod_cast (show (k : ℝ) ≤ (n : ℝ) by rw [hk_eq]; push_cast; linarith only [hK_ub, hd_le_K])
  -- 1. `|q_M * (n / k) - 2 * log k| ≤ 1 / 100`:
  have hqs_close : |q_M * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := by
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hKn)
    have h200 : 200 / Real.log (n : ℝ) ≤ 1 / 1000 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
    have hqK_le : q_M * ((n : ℝ) / (K : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
      linarith only [(abs_le.mp hK_qs).2, hlogK_le, h200, hlogn12]
    have hdiff_q : 0 ≤ q_M * ((n : ℝ) / (K : ℝ)) - q_M * ((n : ℝ) / (k : ℝ)) ∧
        q_M * ((n : ℝ) / (K : ℝ)) - q_M * ((n : ℝ) / (k : ℝ)) ≤ 3 / 1000 := by
      have heq : q_M * ((n : ℝ) / (K : ℝ)) - q_M * ((n : ℝ) / (k : ℝ))
          = q_M * ((n : ℝ) / (K : ℝ)) * ((d : ℝ) / (k : ℝ)) := by
        rw [hk_eq]; push_cast; field_simp [hK_pos.ne', (show (K : ℝ) + (d : ℝ) ≠ 0 by positivity)]; ring
      rw [heq]
      refine ⟨by positivity, ?_⟩
      have hd_div : (d : ℝ) / (k : ℝ) ≤ 1 / (1000 * Real.log (n : ℝ)) := by
        have h1 : (d : ℝ) / (k : ℝ) ≤ (d : ℝ) / (K : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hK_pos (by exact_mod_cast hK_le_k)
        have h2 : (d : ℝ) / (K : ℝ) ≤ 1 / (1000 * Real.log (n : ℝ)) := by
          rw [div_le_div_iff₀ hK_pos (by positivity), one_mul]
          have := (le_div_iff₀ (show 0 < 1000 * Real.log (n : ℝ) by positivity)).mp hk_hi_K
          linarith only [this]
        exact le_trans h1 h2
      have hm := mul_le_mul hqK_le hd_div (by positivity) (by positivity)
      have hrw : 3 * Real.log (n : ℝ) * (1 / (1000 * Real.log (n : ℝ))) = 3 / 1000 := by
        field_simp [hlogn_pos.ne']
      linarith only [hm, hrw]
    have hdiff_log : 0 ≤ Real.log (k : ℝ) - Real.log (K : ℝ) ∧ Real.log (k : ℝ) - Real.log (K : ℝ) ≤ 1 / 1000 := by
      refine ⟨sub_nonneg.mpr (Real.log_le_log hK_pos (by exact_mod_cast hK_le_k)), ?_⟩
      have h1 : Real.log (k : ℝ) - Real.log (K : ℝ) ≤ (d : ℝ) / (K : ℝ) := by
        rw [hk_eq]; exact log_add_sub_log_le hK1
      have h2 : (d : ℝ) / (K : ℝ) ≤ 1 / (1000 * Real.log (n : ℝ)) := by
        rw [div_le_div_iff₀ hK_pos (by positivity), one_mul]
        have := (le_div_iff₀ (show 0 < 1000 * Real.log (n : ℝ) by positivity)).mp hk_hi_K
        linarith only [this]
      have h3 : 1 / (1000 * Real.log (n : ℝ)) ≤ 1 / 1000 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [hlogn12])
      linarith only [h1, h2, h3]
    rw [abs_le]
    have hK_ab := abs_le.mp hK_qs
    constructor <;> linarith only [hK_ab.1, hK_ab.2, h200, hdiff_q.1, hdiff_q.2, hdiff_log.1, hdiff_log.2]
  -- 2. `t_cap < n / k`:
  have hs_pos : 0 < (n : ℝ) / (k : ℝ) := div_pos hn_pos hk_pos
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_n13; rwa [Real.log_rpow hn_pos] at h
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge3, hlogn12]
  have htcap_lt_s : t_cap < (n : ℝ) / (k : ℝ) := by
    have hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (k : ℝ)) := by
      linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
    have hsq : t_cap ^ 2 < ((n : ℝ) / (k : ℝ)) ^ 2 := by
      dsimp only [t_cap]
      rw [Real.sq_sqrt (by positivity)]
      have h1 : (2 + ε / 4) * Real.log (k : ℝ) / q_M ≤ 3 * Real.log (n : ℝ) / q_M := by
        have hlk : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
        exact div_le_div_of_nonneg_right (by nlinarith only [hlk, hε2, hlogk_pos]) hqM_pos.le
      have h2 : (1 / 2 : ℝ) * Real.log (n : ℝ) / q_M ≤ (n : ℝ) / (k : ℝ) := (div_le_iff₀ hqM_pos).mpr (by linarith only [hqs_ge])
      have h3 : (100 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
        have h1' := le_trans hqs_ge (mul_le_mul_of_nonneg_right hqM_le_3log hs_pos.le)
        have h2' := (le_div_iff₀ hlogn_pos).mp (by linarith only [h1', show 3 / Real.log (n : ℝ) * ((n : ℝ) / (k : ℝ)) = 3 * ((n : ℝ) / (k : ℝ)) / Real.log (n : ℝ) by ring] : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ 3 * ((n : ℝ) / (k : ℝ)) / Real.log (n : ℝ))
        nlinarith only [h2', hlogn12]
      have hrw : 3 * Real.log (n : ℝ) / q_M = 6 * ((1 / 2 : ℝ) * Real.log (n : ℝ) / q_M) := by ring
      nlinarith only [h1, h2, h3, hrw, hs_pos]
    nlinarith only [hsq, Real.sqrt_nonneg ((2 + ε / 4) * Real.log (k : ℝ) / q_M), hs_pos]
  -- 3. Tame mass ratio via `tame_mass_half_of_qs_close`:
  have htm := tame_mass_half_of_qs_close hε0 hε2 hn hk1 hkn hM1 hM_lt hlogn hn001 hpM_lo hpM_hi hqs_close
  dsimp only at htm
  -- 4. Multistep lower bound `log (E[Z_tame]) ≥ 2 * (n / k) + log(4 * log n)` via `Z_all_gnm_multistep_lower`:
  have hK_spec := K_gnm_spec (n := n) (m := M) (η := 1 / ω_val) (by omega) hM_lt.le
    (by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4])
  have hmulti := Z_all_gnm_multistep_lower (n := n) (M := M) (k := K) (d := d)
    hn hK1 hd1 (by omega) hM1 hM_lt hlogn12 hn001 hpM_lo hpM_hi3 (by rwa [← hk_eq])
  rw [← hk_eq] at hmulti
  have hs_lo : (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ) := by
    have hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (k : ℝ)) := by
      linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
    have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hqM_le_3log hs_pos.le)
    have h2 := (le_div_iff₀ hlogn_pos).mp (by linarith only [h1, show 3 / Real.log (n : ℝ) * ((n : ℝ) / (k : ℝ)) = 3 * ((n : ℝ) / (k : ℝ)) / Real.log (n : ℝ) by ring] : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ 3 * ((n : ℝ) / (k : ℝ)) / Real.log (n : ℝ))
    nlinarith only [h2]
  have hEZ_big : 4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ)))
      ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
    have h1 : (1 / (2 * ω_val)) * Real.exp ((d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) - 3 * Real.log (n : ℝ))
        ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
      have ha := mul_le_mul_of_nonneg_right hK_spec.2.2.1
        (Real.exp_pos ((d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) - 3 * Real.log (n : ℝ))).le
      have hb := le_trans ha hmulti.2
      have hc := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      dsimp only [t_cap, L2_cap, q_M, p_M]
      linarith only [hc, htm.2.2, show (1 / 2 : ℝ) * (1 / ω_val * Real.exp ((d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) - 3 * Real.log (n : ℝ)))
          = 1 / (2 * ω_val) * Real.exp ((d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) - 3 * Real.log (n : ℝ)) by ring]
    refine le_trans ?_ h1
    have hlog2ω : 4 * Real.log (n : ℝ) * (2 * ω_val) ≤ Real.exp (3 * Real.log (n : ℝ)) := by
      have h1' : 8 * (Real.log (n : ℝ)) ^ 2 ≤ Real.exp (3 * Real.log (n : ℝ)) := by
        have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 3 * Real.log (n : ℝ) by positivity) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        norm_num at hsum; nlinarith only [hsum, hlogn12]
      nlinarith only [h1', hωhi, hlogn_pos]
    have hcoeff : 4 * Real.log (n : ℝ) ≤ (1 / (2 * ω_val)) * Real.exp (3 * Real.log (n : ℝ)) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by linarith only [hω4])]; exact hlog2ω
    have hexp_gap : 2 * ((n : ℝ) / (k : ℝ)) + 3 * Real.log (n : ℝ)
        ≤ (d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) - 3 * Real.log (n : ℝ) := by
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have h20 : 20 / Real.log (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogk_pos (by norm_num)]; linarith only [hlogk_ge3, hlogn12]
      have hhalf : (1 / 2 : ℝ) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ)
          ≤ (d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) := by
        have h1' : (1 / 2 : ℝ) ≤ (d : ℝ) * (1 - 20 / Real.log (k : ℝ)) := by nlinarith only [hd1R, h20]
        have hm := mul_le_mul_of_nonneg_right h1' (show 0 ≤ ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) by positivity)
        linarith only [hm, show (1 / 2 : ℝ) * (((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ)) = (1 / 2 : ℝ) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) by ring,
          show (d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * (((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ)) = (d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) by ring]
      have h6log : 6 * Real.log (n : ℝ) ≤ (n : ℝ) / (k : ℝ) := by nlinarith only [hs_lo, hlogn12]
      nlinarith only [hhalf, h6log, hlogk_ge3, hlogn12, hs_pos]
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_gap) (show 0 ≤ 1 / (2 * ω_val) by positivity)
    rw [Real.exp_add] at h2
    have h3 := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos (2 * ((n : ℝ) / (k : ℝ)))).le
    linarith only [h2, h3, show (1 / (2 * ω_val)) * Real.exp (3 * Real.log (n : ℝ)) * Real.exp (2 * ((n : ℝ) / (k : ℝ)))
      = (1 / (2 * ω_val)) * (Real.exp (2 * ((n : ℝ) / (k : ℝ))) * Real.exp (3 * Real.log (n : ℝ))) by ring]
  have hEZ_ge1 : 1 ≤ gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)) / (k.factorial : ℝ) := by
    have h4 : (1 : ℝ) ≤ 4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ))) := by
      have he1 : 1 ≤ Real.exp (2 * ((n : ℝ) / (k : ℝ))) := Real.one_le_exp (by positivity)
      nlinarith only [hlogn12, he1]
    exact le_trans h4 hEZ_big
  -- 5. Apply `generic_subset_second_moment_unified_coarse` directly!
  have hsm := generic_subset_second_moment_unified_coarse hε0 hε2 hn hk1 hkn hM1 hM_lt
    hlogn hn001 hlog2_rpow hpM_lo hpM_hi hqs_close (Real.sqrt_nonneg _) le_rfl (Finset.Subset.refl _) hEZ_ge1
  dsimp only at hsm
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hZT_eq : gnmExp n M (fun G => Z_tame G k t_cap L2_cap)
      = gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
    unfold Z_tame gnmExp; rw [← Finset.sum_div, div_right_comm]
  have hZT2_eq : gnmExp n M (fun G => (Z_tame G k t_cap L2_cap) ^ 2)
      = gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ) ^ 2) / (k.factorial : ℝ) ^ 2 := by
    unfold Z_tame gnmExp
    simp_rw [div_pow]; rw [← Finset.sum_div, div_right_comm]
  have hZall_eq : gnmExp n M (fun G => Z_all G k)
      = gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ) := by
    unfold Z_all Y_all gnmExp; rw [← Finset.sum_div, div_right_comm]
  refine ⟨hqs_close, htcap_lt_s, hk_n13, ?_, ?_, ?_⟩
  · rw [hZT_eq]; exact div_pos htm.1 hfac_pos
  · rw [hZall_eq, hZT_eq, ← sub_div, div_div_div_cancel_right₀ hfac_pos.ne']
    exact htm.2.1
  · rw [hZT2_eq, hZT_eq, div_pow, div_div_div_cancel_right₀ (pow_pos hfac_pos 2).ne']
    have hrem : ((k.factorial : ℝ) / gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)))
        * (4 * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) ≤ 1 / Real.log (n : ℝ) := by
      have hinv : (k.factorial : ℝ) / gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
          ≤ 1 / (4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) := by
        rw [div_le_div_iff₀ htm.1 (by positivity), one_mul]
        have := (le_div_iff₀ hfac_pos).mp hEZ_big
        rwa [mul_comm]
      have hm := mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ 4 * Real.exp (2 * ((n : ℝ) / (k : ℝ))))
      have hrw : 1 / (4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ))))
          * (4 * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) = 1 / Real.log (n : ℝ) := by
        field_simp [hlogn_pos.ne', (Real.exp_pos (2 * ((n : ℝ) / (k : ℝ)))).ne']
      linarith only [hm, hrw]
    change ((k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)))
        * (4 * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) ≤ 1 / Real.log (n : ℝ) at hrem
    dsimp only [t_cap, L2_cap, q_M, p_M] at hrem
    change gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k (Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))) (2 * (k : ℝ) / -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))) G : ℝ) ^ 2)
      / (gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k (Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))) (2 * (k : ℝ) / -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))) G : ℝ))) ^ 2 ≤ _
    linarith only [hsm.2, hrem, show 1 + 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 1 + 3 / Real.log (n : ℝ) by ring]

/-- **NEAR-THRESHOLD UNIFORM-`M` SECOND-MOMENT ENGINE FOR EQUITABLE COLORINGS `Z_eq`:**
At ANY single `n, M, k` in the full density range where `K_eq(n, M, 1/ω) + 1 ≤ k` and
`(k - K_eq(n, M, 1/ω) : ℝ) ≤ (K_eq(n, M, 1/ω) : ℝ) / (1000 * log n)`:
1. `|q_M * (n / k) - 2 * log k| ≤ 1 / 100`,
2. `0 < E[Z_eq]`,
3. `E[Z_eq²] / E[Z_eq]² ≤ 1 + 3 / log n`! -/
theorem near_threshold_eq_second_moment_single {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {n M k : ℕ} {ω_val : ℝ}
    (hn : 10000 ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hω4 : 4 ≤ ω_val) (hωhi : ω_val ≤ Real.log (n : ℝ))
    (hk_lo_K : K_eq_gnm n M (1 / ω_val) + 1 ≤ k)
    (hk_hi_K : ((k - K_eq_gnm n M (1 / ω_val) : ℕ) : ℝ) ≤ (K_eq_gnm n M (1 / ω_val) : ℝ) / (1000 * Real.log (n : ℝ))) :
    let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    |q_M * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100 ∧
    0 < gnmExp n M (fun G => Z_eq G k) ∧
    gnmExp n M (fun G => (Z_eq G k) ^ 2)
      / (gnmExp n M (fun G => Z_eq G k)) ^ 2 ≤ 1 + 3 / Real.log (n : ℝ) := by
  intro p_M q_M
  set K := K_eq_gnm n M (1 / ω_val)
  set d := k - K
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpM_hi3 : p_M ≤ 3 / Real.log (n : ℝ) :=
    le_trans hpM_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hloc := threshold_qs_sharp_location hn hM1 hM_lt hlogn12 hn001 hpM_lo hpM_hi3
    (one_div_le_one_div_of_le (by linarith only [hω4]) hωhi)
    (by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4])
  dsimp only at hloc
  obtain ⟨hKall_n13, hKall94, hKall_le_K, hKeq_le_n, _, _, hKeq_qs⟩ := hloc
  have hKall1 : 1 ≤ K_gnm n M (1 / ω_val) := by omega
  have hK1 : 1 ≤ K := le_trans hKall1 hKall_le_K
  have hK_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (K : ℝ) := le_trans hKall_n13 (by exact_mod_cast hKall_le_K)
  have hd1 : 1 ≤ d := by omega
  have hk_eq : k = K + d := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hK_le_k : K ≤ k := by omega
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hpM_sm : p_M ≤ 2 / Real.log (n : ℝ) :=
    le_trans hpM_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hqM_ge_p : p_M ≤ q_M := by
    have hlt1 : p_M < 1 := lt_of_le_of_lt hpM_sm (by rw [div_lt_one hlogn_pos]; linarith only [hlogn12])
    dsimp only [q_M]; linarith only [log_one_sub_le hlt1]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hqM_le_3log : q_M ≤ 3 / Real.log (n : ℝ) := by
    have hhalf : p_M ≤ 1 / 2 := le_trans hpM_sm (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
    have hq := le_log_one_sub_quad hpM_pos.le hhalf
    have hsq : p_M ^ 2 ≤ 1 / Real.log (n : ℝ) := by
      have ha := pow_le_pow_left₀ hpM_pos.le hpM_sm 2
      have hb : (2 / Real.log (n : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]; nlinarith only [hlogn12]
      exact le_trans ha hb
    dsimp only [q_M]; linarith only [hq, hsq, hpM_sm, show 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 3 / Real.log (n : ℝ) by ring]
  have hkn : k ≤ n := by
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hKeq_le_n)
    have hK_qs_lo : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (K : ℝ)) := by
      have hlogK_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hK_n13; rwa [Real.log_rpow hn_pos] at h
      have h1 := (abs_le.mp hKeq_qs).1
      have h200 : 200 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
      linarith only [h1, hlogK_ge3, h200, hlogn12]
    have hK_ub : (K : ℝ) ≤ (n : ℝ) / 2 := by
      have h1 : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (3 / Real.log (n : ℝ)) * ((n : ℝ) / (K : ℝ)) :=
        le_trans hK_qs_lo (mul_le_mul_of_nonneg_right hqM_le_3log (by positivity))
      have h2 : (1 / 2 : ℝ) * Real.log (n : ℝ) * (K : ℝ) ≤ (3 / Real.log (n : ℝ)) * (n : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right h1 hK_pos.le
        rw [mul_assoc (3 / Real.log (n : ℝ)), div_mul_cancel₀ _ hK_pos.ne'] at hm
        exact hm
      have h3 := mul_le_mul_of_nonneg_left h2 hlogn_pos.le
      rw [show Real.log (n : ℝ) * (3 / Real.log (n : ℝ) * (n : ℝ)) = 3 * (n : ℝ) by field_simp [hlogn_pos.ne'],
        show Real.log (n : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ) * (K : ℝ)) = (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 * (K : ℝ) by ring] at h3
      have hlogsq : (10 : ℝ) ^ 24 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
      nlinarith only [h3, hlogsq, hK_pos, hn_pos]
    have hd_le_K : (d : ℝ) ≤ (K : ℝ) := le_trans hk_hi_K (div_le_self hK_pos.le (by linarith only [hlogn12]))
    exact_mod_cast (show (k : ℝ) ≤ (n : ℝ) by rw [hk_eq]; push_cast; linarith only [hK_ub, hd_le_K])
  -- Uniform `|q_M * (n / k') - 2 * log k'| ≤ 1 / 100` for EVERY `k' ∈ [K, k]`!
  have hqs_Icc : ∀ k' : ℕ, K ≤ k' → k' ≤ k → |q_M * ((n : ℝ) / (k' : ℝ)) - 2 * Real.log (k' : ℝ)| ≤ 1 / 100 := by
    intro k' hk'1 hk'2
    set d' := k' - K
    have hk'_eq : k' = K + d' := by omega
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd'_le : (d' : ℝ) ≤ (K : ℝ) / (1000 * Real.log (n : ℝ)) :=
      le_trans (by exact_mod_cast (show d' ≤ d by omega)) hk_hi_K
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hKeq_le_n)
    have h200 : 200 / Real.log (n : ℝ) ≤ 1 / 1000 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
    have hqK_le : q_M * ((n : ℝ) / (K : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
      linarith only [(abs_le.mp hKeq_qs).2, hlogK_le, h200, hlogn12]
    have hdiff_q : 0 ≤ q_M * ((n : ℝ) / (K : ℝ)) - q_M * ((n : ℝ) / (k' : ℝ)) ∧
        q_M * ((n : ℝ) / (K : ℝ)) - q_M * ((n : ℝ) / (k' : ℝ)) ≤ 3 / 1000 := by
      have heq : q_M * ((n : ℝ) / (K : ℝ)) - q_M * ((n : ℝ) / (k' : ℝ))
          = q_M * ((n : ℝ) / (K : ℝ)) * ((d' : ℝ) / (k' : ℝ)) := by
        rw [hk'_eq]; push_cast; field_simp [hK_pos.ne', (show (K : ℝ) + (d' : ℝ) ≠ 0 by positivity)]; ring
      rw [heq]; refine ⟨by positivity, ?_⟩
      have hd_div : (d' : ℝ) / (k' : ℝ) ≤ 1 / (1000 * Real.log (n : ℝ)) := by
        have h1 : (d' : ℝ) / (k' : ℝ) ≤ (d' : ℝ) / (K : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hK_pos (by exact_mod_cast hk'1)
        have h2 : (d' : ℝ) / (K : ℝ) ≤ 1 / (1000 * Real.log (n : ℝ)) := by
          rw [div_le_div_iff₀ hK_pos (by positivity), one_mul]
          have := (le_div_iff₀ (show 0 < 1000 * Real.log (n : ℝ) by positivity)).mp hd'_le
          linarith only [this]
        exact le_trans h1 h2
      have hm := mul_le_mul hqK_le hd_div (by positivity) (by positivity)
      have hrw : 3 * Real.log (n : ℝ) * (1 / (1000 * Real.log (n : ℝ))) = 3 / 1000 := by field_simp [hlogn_pos.ne']
      linarith only [hm, hrw]
    have hdiff_log : 0 ≤ Real.log (k' : ℝ) - Real.log (K : ℝ) ∧ Real.log (k' : ℝ) - Real.log (K : ℝ) ≤ 1 / 1000 := by
      refine ⟨sub_nonneg.mpr (Real.log_le_log hK_pos (by exact_mod_cast hk'1)), ?_⟩
      have h1 : Real.log (k' : ℝ) - Real.log (K : ℝ) ≤ (d' : ℝ) / (K : ℝ) := by rw [hk'_eq]; exact log_add_sub_log_le hK1
      have h2 : (d' : ℝ) / (K : ℝ) ≤ 1 / (1000 * Real.log (n : ℝ)) := by
        rw [div_le_div_iff₀ hK_pos (by positivity), one_mul]
        have := (le_div_iff₀ (show 0 < 1000 * Real.log (n : ℝ) by positivity)).mp hd'_le
        linarith only [this]
      have h3 : 1 / (1000 * Real.log (n : ℝ)) ≤ 1 / 1000 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [hlogn12])
      linarith only [h1, h2, h3]
    rw [abs_le]
    have hK_ab := abs_le.mp hKeq_qs
    constructor <;> linarith only [hK_ab.1, hK_ab.2, h200, hdiff_q.1, hdiff_q.2, hdiff_log.1, hdiff_log.2]
  have hqs_close := hqs_Icc k hK_le_k le_rfl
  -- Stepwise lower bound on `Z_eq_gnm n M k'` for `k' ∈ [K, k - 1]`: each step multiplies by `≥ exp(4 * (n / k))`!
  have hs_lo_all : ∀ k' : ℕ, K ≤ k' → k' ≤ k → (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k' : ℝ) := by
    intro k' hk'1 hk'2
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk'_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k' : ℝ) := le_trans hK_n13 (by exact_mod_cast hk'1)
    have hlogk'_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k' : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk'_n13; rwa [Real.log_rpow hn_pos] at h
    have hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (k' : ℝ)) := by
      linarith only [(abs_le.mp (hqs_Icc k' hk'1 hk'2)).1, hlogk'_ge3, hlogn12]
    have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hqM_le_3log (by positivity))
    have h2 := (le_div_iff₀ hlogn_pos).mp (by linarith only [h1, show 3 / Real.log (n : ℝ) * ((n : ℝ) / (k' : ℝ)) = 3 * ((n : ℝ) / (k' : ℝ)) / Real.log (n : ℝ) by ring] : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ 3 * ((n : ℝ) / (k' : ℝ)) / Real.log (n : ℝ))
    nlinarith only [h2]
  have hstep_eq : ∀ k' : ℕ, K ≤ k' → k' < k →
      Z_eq_gnm n M k' * Real.exp (4 * ((n : ℝ) / (k : ℝ))) ≤ Z_eq_gnm n M (k' + 1) := by
    intro k' hk'1 hk'2
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk'_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k' : ℝ) := le_trans hK_n13 (by exact_mod_cast hk'1)
    have hk'100 : 100 ≤ k' := by
      have h1 : (100 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        have h2 := le_trans (show (100 : ℝ) ≤ (10 : ℝ) ^ 6 by norm_num) hn001
        exact le_trans h2 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      exact_mod_cast le_trans h1 hk'_n13
    have hFM : equitableMonoPairs n k' + M ≤ n.choose 2 := by
      have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
        rw [choose_two_cast]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hnR]
      have hFeq := equitableMonoPairs_le_ns_half (n := n) (by omega : 1 ≤ k')
      have hs_le : (n : ℝ) / (k' : ℝ) ≤ (n : ℝ) / 100 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast hk'100)
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hF_le : (equitableMonoPairs n k' : ℝ) ≤ (n.choose 2 : ℝ) / 2 := by nlinarith only [hFeq, hs_le, hnR, hN_ge, hn_pos]
      have hM_le : (M : ℝ) ≤ (n.choose 2 : ℝ) / 4 := by
        have h1 : p_M ≤ 1 / 4 := le_trans hpM_sm (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
        linarith only [(div_le_iff₀ hN_pos).mp h1]
      exact_mod_cast (show ((equitableMonoPairs n k' + M : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) by push_cast; linarith only [hF_le, hM_le, hN_pos])
    have hs'_ge : (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / ((k' + 1 : ℕ) : ℝ) := hs_lo_all (k' + 1) (by omega) (by omega)
    have hs'_nat : (1 / 8 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ ((n / (k' + 1) : ℕ) : ℝ) := by
      have hdiv : (n : ℝ) / ((k' + 1 : ℕ) : ℝ) - 1 ≤ ((n / (k' + 1) : ℕ) : ℝ) := by
        have h := Nat.div_add_mod n (k' + 1)
        have hm := Nat.mod_lt n (show 0 < k' + 1 by omega)
        have hR : ((k' + 1 : ℕ) : ℝ) * ((n / (k' + 1) : ℕ) : ℝ) + ((n % (k' + 1) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h
        have hmR : ((n % (k' + 1) : ℕ) : ℝ) < ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hm
        rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k' + 1))]; nlinarith only [hR, hmR]
      nlinarith only [hdiv, hs'_ge, hlogn12]
    have hs0_ge : (n : ℝ) / (k : ℝ) - 1 ≤ ((n / k' : ℕ) : ℝ) := by
      have h1 : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / (k' : ℝ) := div_le_div_of_nonneg_left hn_pos.le hk'_pos (by exact_mod_cast hk'2.le)
      have hdiv : (n : ℝ) / (k' : ℝ) - 1 ≤ ((n / k' : ℕ) : ℝ) := by
        have h := Nat.div_add_mod n k'
        have hm := Nat.mod_lt n (show 0 < k' by omega)
        have hR : (k' : ℝ) * ((n / k' : ℕ) : ℝ) + ((n % k' : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h
        have hmR : ((n % k' : ℕ) : ℝ) < (k' : ℝ) := by exact_mod_cast hm
        rw [sub_le_iff_le_add, div_le_iff₀ hk'_pos]; nlinarith only [hR, hmR]
      linarith only [h1, hdiv]
    have hsk_ge : (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ) := hs_lo_all k hK_le_k le_rfl
    have hsk_le_s' : (n : ℝ) / (k : ℝ) ≤ ((n / (k' + 1) : ℕ) : ℝ) + 1 := by
      have h1 : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / ((k' + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show k' + 1 ≤ k by omega))
      have hdiv : (n : ℝ) / ((k' + 1 : ℕ) : ℝ) - 1 ≤ ((n / (k' + 1) : ℕ) : ℝ) := by
        have h := Nat.div_add_mod n (k' + 1)
        have hm := Nat.mod_lt n (show 0 < k' + 1 by omega)
        have hR : ((k' + 1 : ℕ) : ℝ) * ((n / (k' + 1) : ℕ) : ℝ) + ((n % (k' + 1) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h
        have hmR : ((n % (k' + 1) : ℕ) : ℝ) < ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hm
        rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k' + 1))]; nlinarith only [hR, hmR]
      linarith only [h1, hdiv]
    have hlogk'_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k' : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk'_n13; rwa [Real.log_rpow hn_pos] at h
    by_cases hcase : n / k' ≤ k'
    · have hs0_1 : 1 ≤ n / k' := by
        have : (1 : ℝ) ≤ ((n / k' : ℕ) : ℝ) := by nlinarith only [hs0_ge, hsk_ge, hlogn12]
        exact_mod_cast this
      have hst := zero_stirling_step_eq_ge_sqrt (by omega) (by omega) (by omega) hs0_1 hcase hM_lt hFM
      dsimp only at hst
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n M k')) hst
      have hε_le : max (0 : ℝ) (2 * Real.log (k' : ℝ) - q_M * ((n : ℝ) / (k' : ℝ))) ≤ 1 / 100 :=
        max_le (by norm_num) (by linarith only [(abs_le.mp (hqs_Icc k' hk'1 hk'2.le)).1])
      have hs0_big : Real.exp 10 ≤ ((n / k' : ℕ) : ℝ) := by
        have h1 : Real.exp 10 ≤ (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 10
          rw [← Real.exp_natCast_mul] at h2; norm_num at h2
          nlinarith only [h2, hlogn12]
        nlinarith only [h1, hs0_ge, hsk_ge, hlogn12]
      have hlogs0 : (10 : ℝ) ≤ Real.log ((n / k' : ℕ) : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos 10) hs0_big; rwa [Real.log_exp] at h
      have h3log : 3 * Real.log (n : ℝ) ≤ (n : ℝ) / (k : ℝ) := by nlinarith only [hsk_ge, hlogn12]
      have hs0_ge_half : (1 / 2 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ ((n / k' : ℕ) : ℝ) := by nlinarith only [hs0_ge, hsk_ge, hlogn12]
      nlinarith only [hlogs0, hε_le, h3log, hs0_ge_half, hsk_ge, hlogn12]
    · push Not at hcase
      have hst := zero_stirling_step_eq_lt_sqrt hn hk'100 hcase (by nlinarith only [hs'_nat, hlogn12])
        hM_lt hFM (by linarith only [(abs_le.mp (hqs_Icc k' hk'1 hk'2.le)).1])
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n M k')) hst
      have hs'_ge_half : (1 / 2 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ ((n / (k' + 1) : ℕ) : ℝ) := by
        nlinarith only [hsk_le_s', hsk_ge, hlogn12]
      nlinarith only [hs'_ge_half, hlogk'_ge3, hlogn12, hsk_ge]
  -- Induct from `K` to `k`: `Z_eq_gnm n M k ≥ Z_eq_gnm n M K * exp (4 * (n / k))`!
  have hZeq_step : Z_eq_gnm n M K * Real.exp (4 * ((n : ℝ) / (k : ℝ))) ≤ Z_eq_gnm n M k := by
    have haux : ∀ j : ℕ, K + 1 ≤ j → j ≤ k → Z_eq_gnm n M K * Real.exp (4 * ((n : ℝ) / (k : ℝ))) ≤ Z_eq_gnm n M j := by
      intro j hj1 hj2
      induction j, hj1 using Nat.le_induction with
      | base => exact hstep_eq K le_rfl (by omega)
      | succ j hj1' ih =>
        have h1 := ih (by omega)
        have h2 := hstep_eq j (by omega) (by omega)
        have he1 : (1 : ℝ) ≤ Real.exp (4 * ((n : ℝ) / (k : ℝ))) := Real.one_le_exp (by positivity)
        have h3 : Z_eq_gnm n M j ≤ Z_eq_gnm n M j * Real.exp (4 * ((n : ℝ) / (k : ℝ))) :=
          le_mul_of_one_le_right (Z_eq_gnm_nonneg n M j) he1
        exact le_trans h1 (le_trans h3 h2)
    exact haux k hk_lo_K le_rfl
  have hK_spec := K_eq_gnm_spec (n := n) (m := M) (η := 1 / ω_val) (by omega) hM_lt.le
    (by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4])
  have hsk_ge : (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ) := hs_lo_all k hK_le_k le_rfl
  have hZeq_big : 4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ))) ≤ Z_eq_gnm n M k := by
    have h1 : (1 / ω_val) * Real.exp (4 * ((n : ℝ) / (k : ℝ))) ≤ Z_eq_gnm n M k :=
      le_trans (mul_le_mul_of_nonneg_right hK_spec.2.2.1 (Real.exp_pos _).le) hZeq_step
    refine le_trans ?_ h1
    have hlog4ω : 4 * Real.log (n : ℝ) * ω_val ≤ Real.exp (2 * ((n : ℝ) / (k : ℝ))) := by
      have h1' : (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ 2 * ((n : ℝ) / (k : ℝ)) := by nlinarith only [hsk_ge]
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * ((n : ℝ) / (k : ℝ)) by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      have hsq : (1 / 9 : ℝ) * (Real.log (n : ℝ)) ^ 4 ≤ (2 * ((n : ℝ) / (k : ℝ))) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h1' 2
        linarith only [this, show ((1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2) ^ 2 = (1 / 9 : ℝ) * (Real.log (n : ℝ)) ^ 4 by ring]
      have hlog4 : 4 * (Real.log (n : ℝ)) ^ 2 ≤ (1 / 18 : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
        have hsqn : (10 : ℝ) ^ 24 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
        nlinarith only [hsqn, sq_nonneg (Real.log (n : ℝ))]
      nlinarith only [hsum, hsq, hlog4, hωhi, hlogn12, h1']
    have hcoeff : 4 * Real.log (n : ℝ) ≤ (1 / ω_val) * Real.exp (2 * ((n : ℝ) / (k : ℝ))) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by linarith only [hω4])]; exact hlog4ω
    have h2 := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos (2 * ((n : ℝ) / (k : ℝ)))).le
    rw [mul_assoc (1 / ω_val), ← Real.exp_add, show 2 * ((n : ℝ) / (k : ℝ)) + 2 * ((n : ℝ) / (k : ℝ)) = 4 * ((n : ℝ) / (k : ℝ)) by ring] at h2
    exact h2
  -- Apply `generic_subset_second_moment_unified_coarse` to `tameColorings n k (1 - 1/(2k)) k = equitableColorings n k`!
  set t_eq : ℝ := 1 - 1 / (2 * (k : ℝ))
  have heq_tame : equitableColorings n k = tameColorings n k t_eq (k : ℝ) :=
    equitableColorings_eq_tameColorings (n := n) (k := k) hk1
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hEZ_eq : gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_eq (k : ℝ)) G : ℝ)) / (k.factorial : ℝ)
      = Z_eq_gnm n M k := by
    rw [← heq_tame, Z_eq_gnm_eq_div_factorial]; rfl
  have hEZ_ge1 : 1 ≤ gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_eq (k : ℝ)) G : ℝ)) / (k.factorial : ℝ) := by
    rw [hEZ_eq]
    have h1 : (1 : ℝ) ≤ 4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ))) := by
      have he1 : 1 ≤ Real.exp (2 * ((n : ℝ) / (k : ℝ))) := Real.one_le_exp (by positivity)
      nlinarith only [hlogn12, he1]
    exact le_trans h1 hZeq_big
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) (le_trans hK_n13 (show (K : ℝ) ≤ (k : ℝ) by exact_mod_cast hK_le_k))
    rwa [Real.log_rpow hn_pos] at h
  have hteq_nn : 0 ≤ t_eq := by
    dsimp only [t_eq]
    have : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]
    linarith only [this]
  have hteq_le1 : t_eq ≤ 1 := by dsimp only [t_eq]; linarith [show 0 ≤ 1 / (2 * (k : ℝ)) by positivity]
  have ht1_le : t_eq ≤ Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M) := by
    refine le_trans hteq_le1 ?_
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    rw [one_pow, one_le_div hqM_pos]
    have hq1 : q_M ≤ 1 := le_trans hqM_le_3log (by rw [div_le_one hlogn_pos]; linarith only [hlogn12])
    nlinarith only [hq1, hlogk_ge3, hlogn12, hε0]
  have hL2_le : (k : ℝ) ≤ 2 * (k : ℝ) / q_M := by
    have hq1 : q_M ≤ 1 := le_trans hqM_le_3log (by rw [div_le_one hlogn_pos]; linarith only [hlogn12])
    rw [le_div_iff₀ hqM_pos]; nlinarith only [hq1, hk_pos]
  have hA_sub : tameColorings n k t_eq (k : ℝ) ⊆
      tameColorings n k (Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)) (2 * (k : ℝ) / q_M) := by
    intro σ hσ
    rw [tameColorings, Finset.mem_filter] at hσ ⊢
    exact ⟨Finset.mem_univ _, fun c => le_trans (hσ.2.1 c) ht1_le, le_trans hσ.2.2 hL2_le⟩
  have hsm := generic_subset_second_moment_unified_coarse hε0 hε2 hn hk1 hkn hM1 hM_lt
    hlogn hn001 hlog2_rpow hpM_lo hpM_hi hqs_close hteq_nn ht1_le hA_sub hEZ_ge1
  dsimp only at hsm
  have hZeq_exp : gnmExp n M (fun G => Z_eq G k)
      = gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_eq (k : ℝ)) G : ℝ)) / (k.factorial : ℝ) := by
    rw [← heq_tame]; unfold Z_eq equitableColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
  have hZeq2_exp : gnmExp n M (fun G => (Z_eq G k) ^ 2)
      = gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_eq (k : ℝ)) G : ℝ) ^ 2) / (k.factorial : ℝ) ^ 2 := by
    rw [← heq_tame]; unfold Z_eq equitableColoringCount gnmExp; simp_rw [div_pow]; rw [← Finset.sum_div, div_right_comm]
  refine ⟨hqs_close, ?_, ?_⟩
  · rw [hZeq_exp]; exact div_pos hsm.1 hfac_pos
  · rw [hZeq2_exp, hZeq_exp, div_pow, div_div_div_cancel_right₀ (pow_pos hfac_pos 2).ne']
    have hrem : ((k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_eq (k : ℝ)) G : ℝ)))
        * (4 * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) ≤ 1 / Real.log (n : ℝ) := by
      have hinv : (k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_eq (k : ℝ)) G : ℝ))
          ≤ 1 / (4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) := by
        rw [div_le_div_iff₀ hsm.1 (by positivity), one_mul]
        have := (le_div_iff₀ hfac_pos).mp (by rwa [hEZ_eq] : 4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ))) ≤ _)
        rwa [mul_comm]
      have hm := mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ 4 * Real.exp (2 * ((n : ℝ) / (k : ℝ))))
      have hrw : 1 / (4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ))))
          * (4 * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) = 1 / Real.log (n : ℝ) := by
        field_simp [hlogn_pos.ne', (Real.exp_pos (2 * ((n : ℝ) / (k : ℝ)))).ne']
      linarith only [hm, hrw]
    linarith only [hsm.2, hrem, show 1 + 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 1 + 3 / Real.log (n : ℝ) by ring]

/-- **SANDWICH RATIO LLN LEMMA:**
Whenever `0 ≤ Z_lo G ≤ Z G ≤ Z_hi G` pointwise, `E[Z_lo] > 0`, `E[Z_lo²]/E[Z_lo]² ≤ 1 + η₁`,
and `(E[Z_hi] - E[Z_lo]) / E[Z_lo] ≤ η₂ ≤ δ / 3`:
`P_{G(n, M)}(|Z / E[Z] - 1| ≥ δ) ≤ (9 / δ²) * η₁ + (3 / δ) * η₂`. -/
theorem gnmProb_ratio_lln_of_sandwich {n M : ℕ} (hM : M ≤ n.choose 2)
    (Z_lo Z Z_hi : SimpleGraph (Fin n) → ℝ) {δ η₁ η₂ : ℝ}
    (hδ : 0 < δ) (hη₂ : η₂ ≤ δ / 3)
    (hlo_le : ∀ G, Z_lo G ≤ Z G) (hle_hi : ∀ G, Z G ≤ Z_hi G)
    (hElo_pos : 0 < gnmExp n M Z_lo)
    (hsm : gnmExp n M (fun G => Z_lo G ^ 2) / (gnmExp n M Z_lo) ^ 2 ≤ 1 + η₁)
    (hgap : (gnmExp n M Z_hi - gnmExp n M Z_lo) / gnmExp n M Z_lo ≤ η₂) :
    gnmProb n M (fun G => δ ≤ |Z G / gnmExp n M Z - 1|)
      ≤ (9 / δ ^ 2) * η₁ + (3 / δ) * η₂ := by
  set μ₀ := gnmExp n M Z_lo
  set μ := gnmExp n M Z
  set μ₁ := gnmExp n M Z_hi
  have hμ₀_le_μ : μ₀ ≤ μ := by
    unfold μ₀ μ gnmExp
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => hlo_le G) (Nat.cast_nonneg _)
  have hμ_le_μ₁ : μ ≤ μ₁ := by
    unfold μ μ₁ gnmExp
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => hle_hi G) (Nat.cast_nonneg _)
  have hμ_pos : 0 < μ := lt_of_lt_of_le hElo_pos hμ₀_le_μ
  have hμ_gap : (μ - μ₀) / μ₀ ≤ η₂ :=
    le_trans (div_le_div_of_nonneg_right (by linarith only [hμ_le_μ₁]) hElo_pos.le) hgap
  have hsub : gnmProb n M (fun G => δ ≤ |Z G / μ - 1|)
      ≤ gnmProb n M (fun G => δ / 3 ≤ |Z_lo G / μ₀ - 1| ∨ δ / 3 ≤ (Z_hi G - Z_lo G) / μ₀) := by
    refine gnmProb_mono n M fun G hG => ?_
    by_contra hnot; push Not at hnot
    have h1 : |Z G / μ - 1| ≤ |Z_lo G / μ₀ - 1| + (Z_hi G - Z_lo G) / μ₀ + (μ - μ₀) / μ₀ := by
      have hid : Z G / μ - 1 = (Z_lo G - μ₀) / μ + (Z G - Z_lo G) / μ - (μ - μ₀) / μ := by
        field_simp [hμ_pos.ne']; ring
      have htri : |Z G / μ - 1| ≤ |(Z_lo G - μ₀) / μ| + |(Z G - Z_lo G) / μ| + |(μ - μ₀) / μ| := by
        rw [hid]
        calc |(Z_lo G - μ₀) / μ + (Z G - Z_lo G) / μ - (μ - μ₀) / μ|
            ≤ |(Z_lo G - μ₀) / μ + (Z G - Z_lo G) / μ| + |(μ - μ₀) / μ| := abs_sub _ _
          _ ≤ |(Z_lo G - μ₀) / μ| + |(Z G - Z_lo G) / μ| + |(μ - μ₀) / μ| := by linarith [abs_add_le ((Z_lo G - μ₀) / μ) ((Z G - Z_lo G) / μ)]
      have ha : |(Z_lo G - μ₀) / μ| ≤ |Z_lo G / μ₀ - 1| := by
        rw [abs_div, abs_of_pos hμ_pos, show Z_lo G / μ₀ - 1 = (Z_lo G - μ₀) / μ₀ by field_simp [hElo_pos.ne'],
          abs_div, abs_of_pos hElo_pos]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hElo_pos hμ₀_le_μ
      have hb : |(Z G - Z_lo G) / μ| ≤ (Z_hi G - Z_lo G) / μ₀ := by
        have hnn : 0 ≤ Z G - Z_lo G := sub_nonneg.mpr (hlo_le G)
        rw [abs_of_nonneg (div_nonneg hnn hμ_pos.le)]
        exact div_le_div₀ (sub_nonneg.mpr (le_trans (hlo_le G) (hle_hi G))) (by linarith only [hle_hi G]) hElo_pos hμ₀_le_μ
      have hc : |(μ - μ₀) / μ| ≤ (μ - μ₀) / μ₀ := by
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hμ₀_le_μ) hμ_pos.le)]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hμ₀_le_μ) hElo_pos hμ₀_le_μ
      linarith only [htri, ha, hb, hc]
    linarith only [hG, h1, hnot.1, hnot.2, hμ_gap, hη₂]
  have hunion := gnmProb_union_le n M
    (fun G => δ / 3 ≤ |Z_lo G / μ₀ - 1|) (fun G => δ / 3 ≤ (Z_hi G - Z_lo G) / μ₀)
  have hcheb := gnmProb_chebyshev_ratio_lln hM Z_lo hElo_pos (show 0 < δ / 3 by positivity)
  have hcheb' : gnmProb n M (fun G => δ / 3 ≤ |Z_lo G / μ₀ - 1|) ≤ (9 / δ ^ 2) * η₁ := by
    have hrew : 1 / (δ / 3) ^ 2 = 9 / δ ^ 2 := by field_simp [hδ.ne']; ring
    rw [hrew] at hcheb
    exact le_trans hcheb (mul_le_mul_of_nonneg_left (by linarith only [hsm]) (by positivity))
  have hmk := gnmExp_markov (n := n) (m := M) (show 0 < δ / 3 by positivity)
    (fun G => (Z_hi G - Z_lo G) / μ₀) (fun G => div_nonneg (sub_nonneg.mpr (le_trans (hlo_le G) (hle_hi G))) hElo_pos.le)
  have hEgap : gnmExp n M (fun G => (Z_hi G - Z_lo G) / μ₀) = (μ₁ - μ₀) / μ₀ := by
    unfold μ₁ μ₀ gnmExp
    rw [← Finset.sum_div, div_right_comm, Finset.sum_sub_distrib, sub_div]
  rw [hEgap] at hmk
  have hmk' : gnmProb n M (fun G => δ / 3 ≤ (Z_hi G - Z_lo G) / μ₀) ≤ (3 / δ) * η₂ := by
    have h1 : (μ₁ - μ₀) / μ₀ / (δ / 3) ≤ η₂ / (δ / 3) := div_le_div_of_nonneg_right hgap (by positivity)
    have hrew : η₂ / (δ / 3) = (3 / δ) * η₂ := by field_simp [hδ.ne']
    linarith only [hmk, h1, hrew]
  linarith only [hsub, hunion, hcheb', hmk']

/-! ### Part 3: Flagship Uniform-`M` LLN & Conditional `G(n, p)` LLN (Theorem 1.5(1)a) -/

/-- **THEOREM 1.5(1) — UNIFORM-`M` LAW OF LARGE NUMBERS IN `G(n, M)` FOR ALL FIVE COUNTS:**
Across the full density range `n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n`, uniformly over all
`M ∈ 𝓜 = {M : |M - p(n) C(n, 2)| ≤ ω(n) √(p(n)(1 - p(n)) C(n, 2))}` and all near-threshold `k`
(`K(n, M) + 1 ≤ k ≤ K(n, M) + K(n, M) / (1000 log n)` for `Z_tame, Z_surj, Z_all, Y_all`, and
`K_eq(n, M) + 1 ≤ k ≤ K_eq(n, M) + K_eq(n, M) / (1000 log n)` for `Z_eq`),
`P_{G(n, M)}(|Z / E[Z] - 1| ≥ δ) → 0` uniformly! -/
theorem main_thm_1_5_1_lln_uniform_gnm {ε δ : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hδ : 0 < δ)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        ∀ M : ℕ, M ≤ n.choose 2 →
          |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
          let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
          let q_M : ℝ := -Real.log (1 - p_M)
          (∀ k : ℕ, K_gnm n M (1 / ω n) + 1 ≤ k →
            ((k - K_gnm n M (1 / ω n) : ℕ) : ℝ) ≤ (K_gnm n M (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ)) →
            let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
            let L2_cap : ℝ := 2 * (k : ℝ) / q_M
            gnmProb n M (fun G => δ ≤ |Z_tame G k t_cap L2_cap / gnmExp n M (fun H => Z_tame H k t_cap L2_cap) - 1|) ≤ η ∧
            gnmProb n M (fun G => δ ≤ |Z_surj G k / gnmExp n M (fun H => Z_surj H k) - 1|) ≤ η ∧
            gnmProb n M (fun G => δ ≤ |Z_all G k / gnmExp n M (fun H => Z_all H k) - 1|) ≤ η ∧
            gnmProb n M (fun G => δ ≤ |Y_all G k / gnmExp n M (fun H => Y_all H k) - 1|) ≤ η) ∧
          (∀ k : ℕ, K_eq_gnm n M (1 / ω n) + 1 ≤ k →
            ((k - K_eq_gnm n M (1 / ω n) : ℕ) : ℝ) ≤ (K_eq_gnm n M (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ)) →
            gnmProb n M (fun G => δ ≤ |Z_eq G k / gnmExp n M (fun H => Z_eq H k) - 1|) ≤ η) := by
  intro η hη
  have hlog_big : ∀ᶠ n : ℕ in atTop,
      max (max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2)) (100 / (δ ^ 2 * η)) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hgap_ev : ∀ᶠ n : ℕ in atTop,
      4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)) ≤ min (δ / 3) (δ * η / 6) := by
    have h1 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ))) atTop (nhds 0) := by
      have hrw : (fun n : ℕ => 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)))
          =ᶠ[atTop] (fun n : ℕ => 4 * (n : ℝ) ^ (-(ε / 96 : ℝ))) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [← Real.rpow_mul (Nat.cast_nonneg n)]; congr 2; ring
      refine Tendsto.congr' hrw.symm ?_
      have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(ε / 96 : ℝ))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (show (0 : ℝ) < ε / 96 by positivity)).comp tendsto_natCast_atTop_atTop
      simpa using h0.const_mul 4
    exact h1.eventually (Iic_mem_nhds (lt_min (by positivity) (by positivity)))
  filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev, hp_lo, hp_hi,
    hω_top.eventually_ge_atTop 4, hω_ub, hgap_ev] with n hn hlog_all hn001 hlog2r hplo hphi hω4 hωhi hgap_n
  have hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_all
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlog_η : 100 / (δ ^ 2 * η) ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog_all
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
  have hp_le2 : p n ≤ 2 / Real.log (n : ℝ) := le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hp_lt1 : p n < 1 := lt_of_le_of_lt hp_le2 (by rw [div_lt_one hlogn_pos]; linarith only [hlogn12])
  -- Bound `ω √(p(1-p)N) ≤ (1/4) p N` and `ω √(p(1-p)N) / N ≤ (ε / 4) / log n`:
  have hwin_sm : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ (1 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) ∧
      ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) / (n.choose 2 : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
    have hpN_ge : 16 * (Real.log (n : ℝ)) ^ 2 ≤ p n * (n.choose 2 : ℝ) := by
      have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) ≤ p n * (n.choose 2 : ℝ) :=
        mul_le_mul hplo hN_ge (by positivity) hp_pos.le
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have h43 : (64 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
        have := le_trans (show (64 : ℝ) ≤ (10 : ℝ) ^ 6 by norm_num) hn001
        exact le_trans this (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
          = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
      rw [hrw] at h1; nlinarith only [h1, h43, sq_nonneg (Real.log (n : ℝ))]
    have hsq1 : Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p n), hN_pos])
    have h1 : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ (1 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) := by
      have ha : 4 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith only [hpN_ge]
      have hb := mul_le_mul hωhi hsq1 (Real.sqrt_nonneg _) hlogn_pos.le
      have hc := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (p n * (n.choose 2 : ℝ)) by linarith only [ha])
        (Real.sqrt_nonneg (p n * (n.choose 2 : ℝ)))
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hc
      linarith only [hb, hc]
    have h2 : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) / (n.choose 2 : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
      have hsqN : Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]; refine ⟨hn_pos.le, ?_⟩
        have hN_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [choose_two_cast]; nlinarith only [hn_pos]
        have hp1m : p n * (1 - p n) ≤ 1 := by nlinarith only [hp_pos, hp_lt1]
        nlinarith only [hN_le, hp1m, hN_pos, hn_pos]
      have hnum : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ Real.log (n : ℝ) * (n : ℝ) :=
        mul_le_mul hωhi hsqN (Real.sqrt_nonneg _) hlogn_pos.le
      have hdiv : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) / (n.choose 2 : ℝ) ≤ 4 * Real.log (n : ℝ) / (n : ℝ) := by
        have ha := div_le_div₀ (by positivity) hnum (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
        have hrw : Real.log (n : ℝ) * (n : ℝ) / ((n : ℝ) ^ 2 / 4) = 4 * Real.log (n : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
        linarith only [ha, hrw]
      have hε_n : 4 * Real.log (n : ℝ) / (n : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hlogn_pos]
        have hlog_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
        have hε_ge : (10 : ℝ) ^ 6 / Real.log (n : ℝ) ≤ ε := by
          have ha : (10 : ℝ) ^ 12 ≤ ε ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp hlog_ε]
          rw [div_le_iff₀ hlogn_pos]
          nlinarith only [ha, hε0, hlogn12]
        have hlog3_le_n : 8 * (Real.log (n : ℝ)) ^ 3 ≤ (10 : ℝ) ^ 6 * (n : ℝ) := by
          have ha : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlogn12]
          have hpow : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
            have := pow_le_pow_left₀ hlogn_pos.le ha 3
            rwa [← Real.rpow_natCast ((n : ℝ) ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul hn_pos.le,
              show (1 / 1000 : ℝ) * (3 : ℕ) = 3 / 1000 by norm_num] at this
          have hle_n : (n : ℝ) ^ (3 / 1000 : ℝ) ≤ (n : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (n : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
          linarith only [hpow, hle_n, hn_pos]
        have hm := mul_le_mul_of_nonneg_right hε_ge hn_pos.le
        have h3 := (le_div_iff₀ hlogn_pos).mpr (by linarith only [hlog3_le_n] : 8 * (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) ≤ (10 : ℝ) ^ 6 * (n : ℝ))
        have hrw : (10 : ℝ) ^ 6 * (n : ℝ) / Real.log (n : ℝ) = (10 : ℝ) ^ 6 / Real.log (n : ℝ) * (n : ℝ) := by ring
        nlinarith only [hm, h3, hrw]
      exact le_trans hdiv hε_n
    exact ⟨h1, h2⟩
  intro M hM_le hM_win
  have hM_ab := abs_le.mp hM_win
  have hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ) := by
    have h1 : (3 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) ≤ (M : ℝ) := by linarith only [hM_ab.1, hwin_sm.1]
    have h2 : (3 / 4 : ℝ) * p n ≤ (M : ℝ) / (n.choose 2 : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith only [h1])
    nlinarith only [h2, hplo, hp_pos]
  have hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
    have h1 : (M : ℝ) / (n.choose 2 : ℝ) ≤ p n + ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) / (n.choose 2 : ℝ) := by
      rw [div_le_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne']; linarith only [hM_ab.2]
    linarith only [h1, hphi, hwin_sm.2, show (2 - ε) / Real.log (n : ℝ) + (ε / 2) / Real.log (n : ℝ) = (2 - ε / 2) / Real.log (n : ℝ) by ring]
  have hM1 : 1 ≤ M := by
    have hpos : (1 : ℝ) ≤ (M : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hpM_lo hN_pos.le
      rw [div_mul_cancel₀ _ hN_pos.ne'] at h1
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 by positivity)
      have hrw : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
          = ((n : ℝ) ^ (4 / 3 : ℝ) / 8) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
      rw [hrw] at h2; nlinarith only [h1, h2, h43, hlogn12]
    exact_mod_cast hpos
  have hM_lt : M < n.choose 2 := by
    have h1 : (M : ℝ) / (n.choose 2 : ℝ) < 1 := lt_of_le_of_lt hpM_hi (by rw [div_lt_one hlogn_pos]; linarith only [hlogn12, hε0])
    exact_mod_cast (div_lt_one hN_pos).mp h1
  have h9_log : (9 / δ ^ 2) * (3 / Real.log (n : ℝ)) ≤ η / 2 := by
    have h1 : 100 ≤ δ ^ 2 * η * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (show 0 < δ ^ 2 * η by positivity)).mp hlog_η]
    rw [show (9 / δ ^ 2) * (3 / Real.log (n : ℝ)) = 27 / (δ ^ 2 * Real.log (n : ℝ)) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h1]
  refine ⟨?_, ?_⟩
  · intro k hk_lo hk_hi
    have hsm := near_threshold_second_moment_single hε0 hε2 hn hM1 hM_lt hlogn hn001 hlog2 hpM_lo hpM_hi hω4 hωhi hk_lo hk_hi
    dsimp only at hsm
    obtain ⟨_, htcap_lt, hk_n13, hEpos, hgap_k, hrat⟩ := hsm
    set p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
    set q_M : ℝ := -Real.log (1 - p_M)
    set t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
    set L2_cap : ℝ := 2 * (k : ℝ) / q_M
    have hgap_k' : 4 * (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ min (δ / 3) (δ * η / 6) := by
      have hmono : (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hk_n13 (by linarith only [hε0])
      linarith only [hgap_n, mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 4)]
    have h3_gap : (3 / δ) * (4 * (k : ℝ) ^ (-(ε / 32 : ℝ))) ≤ η / 2 := by
      have h1 := le_trans hgap_k' (min_le_right _ _)
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 / δ by positivity)
      have hrw : (3 / δ) * (δ * η / 6) = η / 2 := by field_simp [hδ.ne']; ring
      linarith only [hm, hrw]
    have hsw : ∀ (Z : SimpleGraph (Fin n) → ℝ), (∀ G, Z_tame G k t_cap L2_cap ≤ Z G) →
        (∀ G, Z G ≤ Z_all G k) →
        gnmProb n M (fun G => δ ≤ |Z G / gnmExp n M Z - 1|) ≤ η := fun Z h1 h2 =>
      le_trans (gnmProb_ratio_lln_of_sandwich hM_le (fun G => Z_tame G k t_cap L2_cap) Z (fun G => Z_all G k)
        hδ (le_trans hgap_k' (min_le_left _ _)) h1 h2 hEpos hrat hgap_k) (by linarith only [h9_log, h3_gap])
    have hY_eq : gnmProb n M (fun G => δ ≤ |Y_all G k / gnmExp n M (fun H => Y_all H k) - 1|)
        = gnmProb n M (fun G => δ ≤ |Z_all G k / gnmExp n M (fun H => Z_all H k) - 1|) := by
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hEZ : gnmExp n M (fun H => Z_all H k) = gnmExp n M (fun H => Y_all H k) / (k.factorial : ℝ) := by
        unfold Z_all gnmExp; rw [← Finset.sum_div, div_right_comm]
      congr 1; ext G; rw [hEZ]; unfold Z_all; rw [div_div_div_cancel_right₀ hfac_pos.ne']
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hsw _ (fun _ => le_rfl) (fun G => le_trans (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).1 (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).2)
    · exact hsw _ (fun G => (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).1) (fun G => (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).2)
    · exact hsw _ (fun G => le_trans (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).1 (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).2) (fun _ => le_rfl)
    · rw [hY_eq]
      exact hsw _ (fun G => le_trans (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).1 (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).2) (fun _ => le_rfl)
  · intro k hk_lo hk_hi
    have hsm := near_threshold_eq_second_moment_single hε0 hε2 hn hM1 hM_lt hlogn hn001 hlog2 hpM_lo hpM_hi hω4 hωhi hk_lo hk_hi
    dsimp only at hsm
    have hch := gnmProb_chebyshev_ratio_lln hM_le (fun G => Z_eq G k) hsm.2.1 hδ
    have hsub1 : gnmExp n M (fun G => (Z_eq G k) ^ 2) / (gnmExp n M (fun G => Z_eq G k)) ^ 2 - 1 ≤ 3 / Real.log (n : ℝ) := by
      linarith only [hsm.2.2]
    have h1 := le_trans hch (mul_le_mul_of_nonneg_left hsub1 (by positivity))
    have h2 : (1 / δ ^ 2) * (3 / Real.log (n : ℝ)) ≤ (9 / δ ^ 2) * (3 / Real.log (n : ℝ)) := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg δ)) (by positivity)
    linarith only [h1, h2, h9_log, hη]

/-- **THEOREM 1.5(1) — CONDITIONAL LLN IN `G(n, p)`:**
Integrating `main_thm_1_5_1_lln_uniform_gnm` over `M = e(G) ∈ 𝓜` gives the conditional LLN
`Z(G) / E[Z | e(G)] → 1` in probability under `G(n, p)` for `Z ∈ {Z_surj, Z_all, Y_all}`
(for any near-threshold sequence `k(n)` in `[K(n, M_plus) + 1, K(n, M_minus) + K(n, M_minus) / (1000 log n)]`)
and for `Z_eq` (for `k_eq(n)` in `[K_eq(n, M_plus) + 1, K_eq(n, M_minus) + K_eq(n, M_minus) / (1000 log n)]`). -/
theorem main_thm_1_5_1_cond_lln_gnp {ε δ : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hδ : 0 < δ)
    (p ω : ℕ → ℝ) (k k_eq : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ)))
    (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n)
    (hkeq_hi : ∀ᶠ n : ℕ in atTop,
      ((k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        δ ≤ |Z_surj G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_surj H (k n)) - 1|)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        δ ≤ |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1|)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        δ ≤ |Y_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Y_all H (k n)) - 1|)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        δ ≤ |Z_eq G (k_eq n) / gnmExp n G.edgeFinset.card (fun H => Z_eq H (k_eq n)) - 1|)) atTop (nhds 0) := by
  have hunif := main_thm_1_5_1_lln_uniform_gnm hε0 hε2 hδ p ω hp_lo hp_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  have hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, hlog_big] with n hn hlo hlog
    have : 0 < Real.log (n : ℝ) := by linarith only [hlog]
    exact lt_of_lt_of_le (by positivity) hlo
  have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
    filter_upwards [hp_hi, hlog_big] with n hhi hlog
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / 10 :=
      le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlog]))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog)
    linarith only [hhi, h1]
  have hwin : Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
          ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)))) atTop (nhds 1) :=
    tendsto_gnpProb_edgeCard_window p ω hp0 hp1 hω_top
  -- Helper: from uniform `gnmProb ≤ η / 2` on the edge window, deduce `gnpProb → 0`:
  have hreduce : ∀ (E : (n : ℕ) → SimpleGraph (Fin n) → Prop),
      (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        gnmProb n M (E n) ≤ η) →
      Tendsto (fun n : ℕ => gnpProb n (p n) (E n)) atTop (nhds 0) := by
    intro E hE
    rw [Metric.tendsto_atTop]
    intro η hη
    have hE' := hE (η / 2) (by positivity)
    have hwin' : ∀ᶠ n : ℕ in atTop,
        1 - η / 4 ≤ gnpProb n (p n) (fun G =>
          |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))) :=
      hwin.eventually (Ici_mem_nhds (by linarith))
    have hall : ∀ᶠ n : ℕ in atTop, dist (gnpProb n (p n) (E n)) 0 < η := by
      filter_upwards [hp0, hp1, hE', hwin'] with n hp_pos hp_lt1 hEn hwn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (gnpProb_nonneg hp_pos.le hp_lt1.le _)]
      set W : SimpleGraph (Fin n) → Prop := fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
          ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
      have hdecomp := gnpProb_eq_sum_gnmProb n (p n) (E n)
      have hW_decomp := gnpProb_eq_sum_gnmProb n (p n) W
      have h1_eq : ∑ M ∈ Finset.range (n.choose 2 + 1), gnpProb n (p n) (fun G => G.edgeFinset.card = M) = 1 := by
        have h := gnpProb_eq_sum_gnmProb n (p n) (fun _ => True)
        rw [show gnpProb n (p n) (fun _ => True) = 1 from by simpa [gnpProb] using gnpProb_univ n (p n)] at h
        have h2 : ∑ M ∈ Finset.range (n.choose 2 + 1), gnpProb n (p n) (fun G => G.edgeFinset.card = M) * gnmProb n M (fun _ => True)
            = ∑ M ∈ Finset.range (n.choose 2 + 1), gnpProb n (p n) (fun G => G.edgeFinset.card = M) := by
          refine Finset.sum_congr rfl fun M hM => ?_
          have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
          rw [show gnmProb n M (fun _ => True) = 1 from by simpa [gnmProb] using gnmProb_univ hM_le, mul_one]
        linarith only [h, h2]
      have hsum_le : ∑ M ∈ Finset.range (n.choose 2 + 1),
            gnpProb n (p n) (fun G => G.edgeFinset.card = M) * gnmProb n M (E n)
          ≤ ∑ M ∈ Finset.range (n.choose 2 + 1),
            gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (if |(M : ℝ) - p n * (n.choose 2 : ℝ)|
              ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) then η / 2 else 1) := by
        refine Finset.sum_le_sum fun M hM => ?_
        have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
        refine mul_le_mul_of_nonneg_left ?_ (gnpProb_nonneg hp_pos.le hp_lt1.le _)
        split_ifs with hMW
        · exact hEn M hM_le hMW
        · exact gnmProb_le_one hM_le _
      have hrhs : ∑ M ∈ Finset.range (n.choose 2 + 1),
            gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (if |(M : ℝ) - p n * (n.choose 2 : ℝ)|
              ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) then η / 2 else 1)
          = (η / 2) * gnpProb n (p n) W + (1 - gnpProb n (p n) W) := by
        have hW_eq : gnpProb n (p n) W = ∑ M ∈ Finset.range (n.choose 2 + 1),
            gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (if |(M : ℝ) - p n * (n.choose 2 : ℝ)|
              ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) then (1 : ℝ) else 0) := by
          rw [hW_decomp]
          refine Finset.sum_congr rfl fun M hM => ?_
          have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
          congr 1; split_ifs with hMW
          · rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
            refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
            ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            exact and_iff_left_of_imp fun hcard => by dsimp only [W]; rwa [hcard]
          · rw [gnmProb_eq_exp_indicator]; unfold gnmExp; rw [div_eq_zero_iff]; left
            refine Finset.sum_eq_zero fun G hG => ?_
            have hcard : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
            have hnot : ¬ W G := by dsimp only [W]; rwa [hcard]
            simp [hnot]
        have h1mW : 1 - gnpProb n (p n) W = ∑ M ∈ Finset.range (n.choose 2 + 1),
            gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (if |(M : ℝ) - p n * (n.choose 2 : ℝ)|
              ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) then (0 : ℝ) else 1) := by
          conv_lhs => rw [← h1_eq, hW_eq]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun M _ => ?_
          split_ifs <;> ring
        rw [h1mW, hW_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun M _ => ?_
        split_ifs <;> ring
      have hW_le1 : gnpProb n (p n) W ≤ 1 := gnpProb_le_one hp_pos.le hp_lt1.le _
      have hW_nn : 0 ≤ gnpProb n (p n) W := gnpProb_nonneg hp_pos.le hp_lt1.le _
      nlinarith only [hdecomp, hsum_le, hrhs, hwn, hW_le1, hW_nn, hη]
    exact Filter.eventually_atTop.mp hall
  have hM_mono : ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M ≤ n.choose 2 →
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
      M_minus n (p n) (ω n) ≤ M ∧ M ≤ M_plus n (p n) (ω n) ∧
      K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) ≤ K_gnm n M (1 / ω n) ∧
      K_gnm n M (1 / ω n) ≤ K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) ∧
      K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) ≤ K_eq_gnm n M (1 / ω n) ∧
      K_eq_gnm n M (1 / ω n) ≤ K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) := by
    filter_upwards [eventually_ge_atTop 10, hp0, hp1, hω_top.eventually_ge_atTop 4] with n hn hp_pos hp_lt1 hω4
    intro M hM_le hM_win
    have hM_ab := abs_le.mp hM_win
    have hMlo : M_minus n (p n) (ω n) ≤ M := by
      unfold M_minus
      by_cases hneg : p n * (n.choose 2 : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ 0
      · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
      · push Not at hneg; rw [max_eq_right hneg.le]
        exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
    have hMhi : M ≤ M_plus n (p n) (ω n) := by
      unfold M_plus
      exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (n.choose 2 : ℝ) + ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
    have hMhi_le : M_plus n (p n) (ω n) ≤ n.choose 2 := min_le_right _ _
    have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
    exact ⟨hMlo, hMhi,
      K_gnm_monotone_m (by omega) hMlo hM_le hη1, K_gnm_monotone_m (by omega) hMhi hMhi_le hη1,
      K_eq_gnm_monotone_m (by omega) hMlo hM_le hη1, K_eq_gnm_monotone_m (by omega) hMhi hMhi_le hη1⟩
  have hK_range : ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M ≤ n.choose 2 →
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
      (K_gnm n M (1 / ω n) + 1 ≤ k n ∧
        ((k n - K_gnm n M (1 / ω n) : ℕ) : ℝ) ≤ (K_gnm n M (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) ∧
      (K_eq_gnm n M (1 / ω n) + 1 ≤ k_eq n ∧
        ((k_eq n - K_eq_gnm n M (1 / ω n) : ℕ) : ℝ) ≤ (K_eq_gnm n M (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) := by
    filter_upwards [hM_mono, hk_lo, hk_hi, hkeq_lo, hkeq_hi, hlog_big] with n hMm hkl hkh hkeql hkeqh hlog
    intro M hM_le hM_win
    obtain ⟨_, _, hK1, hK2, hKe1, hKe2⟩ := hMm M hM_le hM_win
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog]
    refine ⟨⟨by omega, le_trans (by exact_mod_cast (show k n - K_gnm n M (1 / ω n) ≤ k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
        (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1) (by positivity)))⟩,
      ⟨by omega, le_trans (by exact_mod_cast (show k_eq n - K_eq_gnm n M (1 / ω n) ≤ k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
        (le_trans hkeqh (div_le_div_of_nonneg_right (by exact_mod_cast hKe1) (by positivity)))⟩⟩
  have hgnm_card_eq : ∀ {n M : ℕ} (P : ℕ → SimpleGraph (Fin n) → Prop),
      gnmProb n M (fun G => P G.edgeFinset.card G) = gnmProb n M (P M) := by
    intro n M P; unfold gnmProb; congr 1
    refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
    ext G; simp only [graphsWithEdges, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1.2] at h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1.2]; exact h2⟩
  refine ⟨hreduce _ fun η hη => ?_, hreduce _ fun η hη => ?_, hreduce _ fun η hη => ?_, hreduce _ fun η hη => ?_⟩
  · filter_upwards [hunif η hη, hK_range] with n hu hKr M hM_le hM_win
    rw [hgnm_card_eq (fun m G => δ ≤ |Z_surj G (k n) / gnmExp n m (fun H => Z_surj H (k n)) - 1|)]
    exact ((hu M hM_le hM_win).1 (k n) (hKr M hM_le hM_win).1.1 (hKr M hM_le hM_win).1.2).2.1
  · filter_upwards [hunif η hη, hK_range] with n hu hKr M hM_le hM_win
    rw [hgnm_card_eq (fun m G => δ ≤ |Z_all G (k n) / gnmExp n m (fun H => Z_all H (k n)) - 1|)]
    exact ((hu M hM_le hM_win).1 (k n) (hKr M hM_le hM_win).1.1 (hKr M hM_le hM_win).1.2).2.2.1
  · filter_upwards [hunif η hη, hK_range] with n hu hKr M hM_le hM_win
    rw [hgnm_card_eq (fun m G => δ ≤ |Y_all G (k n) / gnmExp n m (fun H => Y_all H (k n)) - 1|)]
    exact ((hu M hM_le hM_win).1 (k n) (hKr M hM_le hM_win).1.1 (hKr M hM_le hM_win).1.2).2.2.2
  · filter_upwards [hunif η hη, hK_range] with n hu hKr M hM_le hM_win
    rw [hgnm_card_eq (fun m G => δ ≤ |Z_eq G (k_eq n) / gnmExp n m (fun H => Z_eq H (k_eq n)) - 1|)]
    exact (hu M hM_le hM_win).2 (k_eq n) (hKr M hM_le hM_win).2.1 (hKr M hM_le hM_win).2.2

/-! ### Part 4: Exact Stirling Binomial Local Limit Theorem & de Moivre–Laplace CLT -/

/-- Exact Robbins two-sided log-factorial bound: for `n ≥ 1`,
`0 ≤ log(n!) - (n * log n - n + (1/2) * log(2πn)) ≤ 1 / (12 * n)`. -/
theorem log_factorial_stirling_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.log (n.factorial : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ))) ∧
    Real.log (n.factorial : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ)))
      ≤ 1 / (12 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog2pi : Real.log (2 * Real.pi * (n : ℝ)) = Real.log (2 * Real.pi) + Real.log (n : ℝ) :=
    Real.log_mul (by positivity) hn_pos.ne'
  constructor
  · have hlo := Stirling.le_factorial_stirling n
    have hlog := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (pow_pos (by positivity) n).ne',
      Real.log_sqrt (by positivity), Real.log_pow,
      Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
    linarith only [hlog]
  · have hrob := log_factorial_le_robbins hn
    rw [hlog2pi]; linarith only [hrob]

/-- Elementary cubic remainder bound for `(1 + u) * log (1 + u) - u - u² / 2` on `|u| ≤ 1 / 2`!
Proved cleanly via `|log (1 + u) - (u - u² / 2)| ≤ |u|³` using `exp_neg_le_one_sub_add_four_sq` / MVT! -/
theorem one_add_mul_log_sub_quad_abs_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) * Real.log (1 + u) - u - u ^ 2 / 2| ≤ |u| ^ 3 := by
  -- Define `g(t) := (1 + t) * log (1 + t) - t - t^2 / 2`: `g(0) = 0`, `g'(t) = log (1 + t) - t`.
  -- For `t ∈ [-1/2, 1/2]`: `|g'(t)| ≤ t^2` (since `0 ≤ t - log(1 + t) ≤ t^2` for `|t| ≤ 1/2`!).
  -- Wait: `g'(t) = log(1 + t) - t` has `|g'(t)| ≤ t^2` ⇒ by MVT on `[0, u]` (or `[u, 0]`),
  -- `|g(u) - g(0)| ≤ |u| * sup_{|t| ≤ |u|} |g'(t)| ≤ |u| * |u|^2 = |u|^3`!!
  have hg_deriv : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
      HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x) - x - x ^ 2 / 2) (Real.log (1 + t) - t) t := by
    intro t ht
    have h1t : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using h1.log h1t.ne'
    have hmul := h1.mul hlog
    have hsub := (hmul.sub (hasDerivAt_id t)).sub ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    refine hsub.congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]; field_simp [h1t.ne']; ring
  have hg'_bound : ∀ t : ℝ, |t| ≤ |u| → |Real.log (1 + t) - t| ≤ |u| ^ 2 := by
    intro t ht
    have ht_half : |t| ≤ 1 / 2 := le_trans ht hu
    have h1t : (0 : ℝ) < 1 + t := by linarith [(abs_le.mp ht_half).1]
    have hle0 : Real.log (1 + t) - t ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1t]
    -- Lower bound: `Real.log (1 + t) ≥ t - t^2` on `|t| ≤ 1/2`:
    -- Proof: `log(1 + t) = -log(1 - t / (1 + t))`, and `t / (1 + t) ≤ t` or use `1 / (1 + t) - 1 = -t / (1 + t)`:
    -- Since `log(1 / (1 + t)) ≤ 1 / (1 + t) - 1 = -t / (1 + t)`, we get `log(1 + t) ≥ t / (1 + t)`!
    -- And `t - t / (1 + t) = t^2 / (1 + t) ≤ 2 * t^2`... wait! Need `≤ t^2` or `≤ 2 * t^2`?
    -- Actually for `t ≥ 0`: `t^2 / (1 + t) ≤ t^2`! For `-1/2 ≤ t < 0`: `-log(1 - (-t)) ≤ (-t) + (-t)^2` from `le_log_one_sub_quad`!
    -- BOTH cases give `0 ≤ t - log(1 + t) ≤ t^2`!!
    have hge : -(t ^ 2) ≤ Real.log (1 + t) - t := by
      by_cases ht0 : 0 ≤ t
      · have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1t)
        rw [one_div, Real.log_inv] at h1
        have h2 : t - t / (1 + t) ≤ t ^ 2 := by
          have hrw : t - t / (1 + t) = t ^ 2 / (1 + t) := by field_simp [h1t.ne']; ring
          rw [hrw]; exact div_le_self (sq_nonneg t) (by linarith)
        have hrw2 : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by field_simp [h1t.ne']; ring
        linarith only [h1, h2, hrw2]
      · push Not at ht0
        have hq := le_log_one_sub_quad (show 0 ≤ -t by linarith) (show -t ≤ 1 / 2 by linarith [(abs_le.mp ht_half).1])
        have hrw : 1 - -t = 1 + t := by ring
        rw [hrw, neg_sq] at hq
        linarith only [hq]
    rw [abs_of_nonpos hle0]
    have hsq : t ^ 2 ≤ |u| ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
    linarith only [hge, hsq]
  -- Apply MVT on `Icc (min 0 u) (max 0 u)`!
  set a := min (0 : ℝ) u
  set b := max (0 : ℝ) u
  have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
  have hsub_Icc : Set.Icc a b ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := fun t ht => by
    dsimp only [a, b] at ht
    have hlo_a : -(1 / 2 : ℝ) ≤ min (0 : ℝ) u := le_min (by norm_num) (abs_le.mp hu).1
    have hhi_b : max (0 : ℝ) u ≤ 1 / 2 := max_le (by norm_num) (abs_le.mp hu).2
    exact ⟨le_trans hlo_a ht.1, le_trans ht.2 hhi_b⟩
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => (1 + x) * Real.log (1 + x) - x - x ^ 2 / 2)
    (f' := fun x : ℝ => Real.log (1 + x) - x)
    (s := Set.Icc a b) (C := |u| ^ 2)
    (fun t ht => (hg_deriv t (hsub_Icc ht)).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      refine hg'_bound t ?_
      rw [abs_le]
      rcases le_total 0 u with hu0 | hu0
      · have ha : a = 0 := min_eq_left hu0
        have hb : b = u := max_eq_right hu0
        rw [ha, hb] at ht; rw [abs_of_nonneg hu0]; exact ⟨by linarith [ht.1], ht.2⟩
      · have ha : a = u := min_eq_right hu0
        have hb : b = 0 := max_eq_left hu0
        rw [ha, hb] at ht; rw [abs_of_nonpos hu0]; exact ⟨by linarith [ht.1], by linarith [ht.2, hu0]⟩)
    (convex_Icc a b)
    (Set.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
    (Set.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
  simp only [add_zero, Real.log_one, mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
    Real.norm_eq_abs] at hlip
  have hrw : |u| ^ 2 * |u| = |u| ^ 3 := by ring
  linarith only [hlip, hrw]

set_option maxHeartbeats 800000 in
/-- **EXACT STIRLING BINOMIAL LOCAL LIMIT THEOREM:**
For any `N ≥ 100`, `p ∈ (0, 1)`, `M ∈ [1, N - 1]` with `σ := √(p (1 - p) N) ≥ 10`,
`R ≥ 1`, `|M - p N| ≤ R * σ`, and `R * σ ≤ (1 / 4) * min (p N) ((1 - p) N)`:
`|log(C(N, M) p^M (1 - p)^{N - M}) - (-log(σ √(2π)) - ((M - p N) / σ)² / 2)| ≤ 20 * R³ / σ`! -/
theorem binomial_local_clt_bounds {N M : ℕ} {p R : ℝ}
    (hN : 100 ≤ N) (hp0 : 0 < p) (hp1 : p < 1) (hR : 1 ≤ R)
    (hσ10 : 10 ≤ Real.sqrt (p * (1 - p) * (N : ℝ)))
    (hdev : |(M : ℝ) - p * (N : ℝ)| ≤ R * Real.sqrt (p * (1 - p) * (N : ℝ)))
    (hR_sm1 : R * Real.sqrt (p * (1 - p) * (N : ℝ)) ≤ (1 / 4 : ℝ) * (p * (N : ℝ)))
    (hR_sm2 : R * Real.sqrt (p * (1 - p) * (N : ℝ)) ≤ (1 / 4 : ℝ) * ((1 - p) * (N : ℝ))) :
    let σ := Real.sqrt (p * (1 - p) * (N : ℝ))
    0 < ((N.choose M : ℕ) : ℝ) * p ^ M * (1 - p) ^ (N - M) ∧
    |Real.log (((N.choose M : ℕ) : ℝ) * p ^ M * (1 - p) ^ (N - M))
      - (-Real.log (σ * Real.sqrt (2 * Real.pi)) - (((M : ℝ) - p * (N : ℝ)) / σ) ^ 2 / 2)|
      ≤ 20 * R ^ 3 / σ := by
  intro σ
  have h1p : 0 < 1 - p := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < σ := by linarith only [hσ10]
  have hσ_sq : σ ^ 2 = p * (1 - p) * (N : ℝ) := Real.sq_sqrt (by positivity)
  have hdev_ab := abs_le.mp hdev
  have hM_lo : (3 / 4 : ℝ) * (p * (N : ℝ)) ≤ (M : ℝ) := by linarith only [hdev_ab.1, hR_sm1]
  have hM_hi : (M : ℝ) ≤ (5 / 4 : ℝ) * (p * (N : ℝ)) := by linarith only [hdev_ab.2, hR_sm1]
  have hNM_lo : (3 / 4 : ℝ) * ((1 - p) * (N : ℝ)) ≤ (N : ℝ) - (M : ℝ) := by linarith only [hdev_ab.2, hR_sm2]
  have hNM_hi : (N : ℝ) - (M : ℝ) ≤ (5 / 4 : ℝ) * ((1 - p) * (N : ℝ)) := by linarith only [hdev_ab.1, hR_sm2]
  have hpN_ge : 4 * R * σ ≤ p * (N : ℝ) := by linarith only [hR_sm1]
  have h1pN_ge : 4 * R * σ ≤ (1 - p) * (N : ℝ) := by linarith only [hR_sm2]
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by nlinarith only [hM_lo, hpN_ge, hR, hσ10]
    exact_mod_cast this
  have hM_lt : M < N := by
    have : (1 : ℝ) ≤ (N : ℝ) - (M : ℝ) := by nlinarith only [hNM_lo, h1pN_ge, hR, hσ10]
    exact_mod_cast (show (M : ℝ) < (N : ℝ) by linarith only [this])
  have hNM1 : 1 ≤ N - M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hNM_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := Nat.cast_pos.mpr hNM1
  have hNM_cast : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := Nat.cast_sub hM_lt.le
  have hprob_pos : 0 < ((N.choose M : ℕ) : ℝ) * p ^ M * (1 - p) ^ (N - M) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hM_lt.le)) (pow_pos hp0 M)) (pow_pos h1p (N - M))
  refine ⟨hprob_pos, ?_⟩
  -- Rewrite `log(C(N, M) p^M (1-p)^{N-M})` using `N! = C(N, M) * M! * (N-M)!`:
  have hch_eq : ((N.choose M : ℕ) : ℝ) = (N.factorial : ℝ) / ((M.factorial : ℝ) * ((N - M).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hM_lt.le
    have hR' : ((N.choose M : ℕ) : ℝ) * ((M.factorial : ℝ) * ((N - M).factorial : ℝ)) = (N.factorial : ℝ) := by
      have : ((N.choose M * M.factorial * (N - M).factorial : ℕ) : ℝ) = (N.factorial : ℝ) := by exact_mod_cast hnat
      push_cast at this; linarith
    exact eq_div_of_mul_eq (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos M)) (Nat.cast_pos.mpr (Nat.factorial_pos (N - M)))).ne' hR'
  have hlog_prob : Real.log (((N.choose M : ℕ) : ℝ) * p ^ M * (1 - p) ^ (N - M))
      = Real.log (N.factorial : ℝ) - Real.log (M.factorial : ℝ) - Real.log ((N - M).factorial : ℝ)
        + (M : ℝ) * Real.log p + ((N - M : ℕ) : ℝ) * Real.log (1 - p) := by
    rw [Real.log_mul (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hM_lt.le)) (pow_pos hp0 M)).ne' (pow_pos h1p _).ne',
      Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos hM_lt.le)).ne' (pow_pos hp0 M).ne',
      hch_eq, Real.log_div (Nat.cast_ne_zero.mpr (Nat.factorial_pos N).ne')
        (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos M)) (Nat.cast_pos.mpr (Nat.factorial_pos (N - M)))).ne',
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_pos M).ne') (Nat.cast_ne_zero.mpr (Nat.factorial_pos (N - M)).ne'),
      Real.log_pow, Real.log_pow]
    ring
  have hstN := log_factorial_stirling_bounds (by omega : 1 ≤ N)
  have hstM := log_factorial_stirling_bounds hM1
  have hstNM := log_factorial_stirling_bounds hNM1
  set δ₁ : ℝ := ((M : ℝ) - p * (N : ℝ)) / (p * (N : ℝ))
  set δ₂ : ℝ := -((M : ℝ) - p * (N : ℝ)) / ((1 - p) * (N : ℝ))
  have hδ₁_abs : |δ₁| ≤ 1 / 4 := by
    dsimp only [δ₁]; rw [abs_div, abs_of_pos (by positivity : 0 < p * (N : ℝ)), div_le_iff₀ (by positivity)]
    linarith only [hdev, hR_sm1]
  have hδ₂_abs : |δ₂| ≤ 1 / 4 := by
    dsimp only [δ₂]; rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < (1 - p) * (N : ℝ)), div_le_iff₀ (by positivity)]
    linarith only [hdev, hR_sm2]
  have h1δ₁ : 1 + δ₁ = (M : ℝ) / (p * (N : ℝ)) := by dsimp only [δ₁]; field_simp [hp0.ne', hN_pos.ne']; ring
  have h1δ₂ : 1 + δ₂ = ((N - M : ℕ) : ℝ) / ((1 - p) * (N : ℝ)) := by
    dsimp only [δ₂]; rw [hNM_cast]; field_simp [h1p.ne', hN_pos.ne']; ring
  -- Exact Stirling main-term algebraic identity:
  have hmain_id :
      ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (N : ℝ)))
      - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (M : ℝ)))
      - (((N - M : ℕ) : ℝ) * Real.log ((N - M : ℕ) : ℝ) - ((N - M : ℕ) : ℝ)
          + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((N - M : ℕ) : ℝ)))
      + (M : ℝ) * Real.log p + ((N - M : ℕ) : ℝ) * Real.log (1 - p)
      = -Real.log (σ * Real.sqrt (2 * Real.pi))
        - (1 / 2 : ℝ) * Real.log (1 + δ₁) - (1 / 2 : ℝ) * Real.log (1 + δ₂)
        - (p * (N : ℝ)) * ((1 + δ₁) * Real.log (1 + δ₁) - δ₁)
        - ((1 - p) * (N : ℝ)) * ((1 + δ₂) * Real.log (1 + δ₂) - δ₂) := by
    have hlog_σ : Real.log (σ * Real.sqrt (2 * Real.pi))
        = (1 / 2 : ℝ) * Real.log (2 * Real.pi * (p * (1 - p) * (N : ℝ))) := by
      dsimp only [σ]
      rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.sqrt_pos.mpr (by positivity)).ne',
        Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
        Real.log_mul (by positivity : (2 * Real.pi) ≠ 0) (by positivity : p * (1 - p) * (N : ℝ) ≠ 0)]
      ring
    have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
    rw [hlog_σ, h1δ₁, h1δ₂,
      Real.log_div hM_pos.ne' (by positivity), Real.log_div hNM_pos.ne' (by positivity),
      Real.log_mul hp0.ne' hN_pos.ne', Real.log_mul h1p.ne' hN_pos.ne',
      Real.log_mul hpi_ne hN_pos.ne', Real.log_mul hpi_ne hM_pos.ne', Real.log_mul hpi_ne hNM_pos.ne',
      Real.log_mul hpi_ne (by positivity : p * (1 - p) * (N : ℝ) ≠ 0),
      Real.log_mul (by positivity : p * (1 - p) ≠ 0) hN_pos.ne',
      Real.log_mul hp0.ne' h1p.ne']
    have hM_mul : p * (N : ℝ) * ((M : ℝ) / (p * (N : ℝ))) = (M : ℝ) := mul_div_cancel₀ _ (by positivity)
    have hNM_mul : (1 - p) * (N : ℝ) * (((N - M : ℕ) : ℝ) / ((1 - p) * (N : ℝ))) = ((N - M : ℕ) : ℝ) :=
      mul_div_cancel₀ _ (by positivity)
    have hδ1_mul : p * (N : ℝ) * δ₁ = (M : ℝ) - p * (N : ℝ) := mul_div_cancel₀ _ (by positivity)
    have hδ2_mul : (1 - p) * (N : ℝ) * δ₂ = -((M : ℝ) - p * (N : ℝ)) := mul_div_cancel₀ _ (by positivity)
    have h1' : (p * (N : ℝ)) * (((M : ℝ) / (p * (N : ℝ))) * (Real.log (M : ℝ) - (Real.log p + Real.log (N : ℝ))) - δ₁)
        = (M : ℝ) * (Real.log (M : ℝ) - Real.log p - Real.log (N : ℝ)) - ((M : ℝ) - p * (N : ℝ)) := by
      rw [mul_sub, ← mul_assoc, hM_mul, hδ1_mul]; ring
    have h2' : ((1 - p) * (N : ℝ)) * ((((N - M : ℕ) : ℝ) / ((1 - p) * (N : ℝ))) * (Real.log ((N - M : ℕ) : ℝ) - (Real.log (1 - p) + Real.log (N : ℝ))) - δ₂)
        = ((N - M : ℕ) : ℝ) * (Real.log ((N - M : ℕ) : ℝ) - Real.log (1 - p) - Real.log (N : ℝ)) + ((M : ℝ) - p * (N : ℝ)) := by
      rw [mul_sub, ← mul_assoc, hNM_mul, hδ2_mul]; ring
    rw [h1', h2', hNM_cast]; ring
  -- Quadratic identity: `(p N) * (δ₁² / 2) + ((1 - p) N) * (δ₂² / 2) = ((M - p N) / σ)² / 2`!
  have hquad_id : (p * (N : ℝ)) * (δ₁ ^ 2 / 2) + ((1 - p) * (N : ℝ)) * (δ₂ ^ 2 / 2)
      = (((M : ℝ) - p * (N : ℝ)) / σ) ^ 2 / 2 := by
    dsimp only [δ₁, δ₂]
    rw [div_pow, div_pow, div_pow, hσ_sq]; field_simp [hp0.ne', h1p.ne', hN_pos.ne']; ring
  -- Bound each error piece:
  have herr_cub1 := one_add_mul_log_sub_quad_abs_le (le_trans hδ₁_abs (by norm_num))
  have herr_cub2 := one_add_mul_log_sub_quad_abs_le (le_trans hδ₂_abs (by norm_num))
  have hcub_sum : (p * (N : ℝ)) * |δ₁| ^ 3 + ((1 - p) * (N : ℝ)) * |δ₂| ^ 3 ≤ 2 * R ^ 3 / σ := by
    have h1 : (p * (N : ℝ)) * |δ₁| ^ 3 ≤ R ^ 3 / σ := by
      have ha : |δ₁| ≤ R * σ / (p * (N : ℝ)) := by
        dsimp only [δ₁]; rw [abs_div, abs_of_pos (by positivity : 0 < p * (N : ℝ))]
        exact div_le_div_of_nonneg_right hdev (by positivity)
      have hb : (p * (N : ℝ)) * |δ₁| ^ 3 ≤ (p * (N : ℝ)) * (R * σ / (p * (N : ℝ))) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha 3) (by positivity)
      have hc : (p * (N : ℝ)) * (R * σ / (p * (N : ℝ))) ^ 3 = (R ^ 3 / σ) * ((σ ^ 2 / (p * (N : ℝ))) ^ 2) := by
        field_simp [hp0.ne', hN_pos.ne', hσ_pos.ne']
      have hd : σ ^ 2 / (p * (N : ℝ)) ≤ 1 := by
        rw [hσ_sq, show p * (1 - p) * (N : ℝ) / (p * (N : ℝ)) = 1 - p by field_simp [hp0.ne', hN_pos.ne']]
        linarith
      have he : (σ ^ 2 / (p * (N : ℝ))) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ σ ^ 2 / (p * (N : ℝ)) := by positivity
        nlinarith only [hd, hnn]
      have hf := mul_le_mul_of_nonneg_left he (show 0 ≤ R ^ 3 / σ by positivity)
      linarith only [hb, hc, hf]
    have h2 : ((1 - p) * (N : ℝ)) * |δ₂| ^ 3 ≤ R ^ 3 / σ := by
      have ha : |δ₂| ≤ R * σ / ((1 - p) * (N : ℝ)) := by
        dsimp only [δ₂]; rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < (1 - p) * (N : ℝ))]
        exact div_le_div_of_nonneg_right hdev (by positivity)
      have hb : ((1 - p) * (N : ℝ)) * |δ₂| ^ 3 ≤ ((1 - p) * (N : ℝ)) * (R * σ / ((1 - p) * (N : ℝ))) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha 3) (by positivity)
      have hc : ((1 - p) * (N : ℝ)) * (R * σ / ((1 - p) * (N : ℝ))) ^ 3 = (R ^ 3 / σ) * ((σ ^ 2 / ((1 - p) * (N : ℝ))) ^ 2) := by
        field_simp [h1p.ne', hN_pos.ne', hσ_pos.ne']
      have hd : σ ^ 2 / ((1 - p) * (N : ℝ)) ≤ 1 := by
        rw [hσ_sq, show p * (1 - p) * (N : ℝ) / ((1 - p) * (N : ℝ)) = p by field_simp [h1p.ne', hN_pos.ne']]
        linarith
      have he : (σ ^ 2 / ((1 - p) * (N : ℝ))) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ σ ^ 2 / ((1 - p) * (N : ℝ)) := by positivity
        nlinarith only [hd, hnn]
      have hf := mul_le_mul_of_nonneg_left he (show 0 ≤ R ^ 3 / σ by positivity)
      linarith only [hb, hc, hf]
    linarith only [h1, h2, show R ^ 3 / σ + R ^ 3 / σ = 2 * R ^ 3 / σ by ring]
  have hlog_δ : |(1 / 2 : ℝ) * Real.log (1 + δ₁)| + |(1 / 2 : ℝ) * Real.log (1 + δ₂)| ≤ 2 * R / σ := by
    have hlog_u : ∀ u : ℝ, |u| ≤ 1 / 4 → |Real.log (1 + u)| ≤ 2 * |u| := by
      intro u hu
      have h1u : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
      have hup : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u]
      have hlo : -(2 * |u|) ≤ Real.log (1 + u) := by
        have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1u)
        rw [one_div, Real.log_inv] at h1
        have h2 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u.ne']; ring
        have h3 : -u / (1 + u) ≤ 2 * |u| := by
          rw [div_le_iff₀ h1u]
          have h1u_ge : (3 / 4 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
          have hneg_le : -u ≤ |u| := neg_le_abs u
          nlinarith only [hneg_le, abs_nonneg u, h1u_ge]
        linarith only [h1, h2, h3, show -u / (1 + u) = -(u / (1 + u)) by ring]
      exact abs_le.mpr ⟨hlo, le_trans hup (by linarith [le_abs_self u, abs_nonneg u])⟩
    have h1 : |Real.log (1 + δ₁)| ≤ 2 * (R / σ) := by
      have ha : |δ₁| ≤ R / σ := by
        dsimp only [δ₁]; rw [abs_div, abs_of_pos (by positivity : 0 < p * (N : ℝ))]
        have h1' : σ ^ 2 ≤ p * (N : ℝ) := by rw [hσ_sq]; nlinarith [hp0, h1p, hN_pos]
        have h2' : R * σ / (p * (N : ℝ)) ≤ R * σ / σ ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hσ_pos) h1'
        have hrw : R * σ / σ ^ 2 = R / σ := by field_simp [hσ_pos.ne']
        exact le_trans (div_le_div_of_nonneg_right hdev (by positivity)) (by linarith only [h2', hrw])
      linarith only [hlog_u δ₁ hδ₁_abs, ha]
    have h2 : |Real.log (1 + δ₂)| ≤ 2 * (R / σ) := by
      have ha : |δ₂| ≤ R / σ := by
        dsimp only [δ₂]; rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < (1 - p) * (N : ℝ))]
        have h1' : σ ^ 2 ≤ (1 - p) * (N : ℝ) := by rw [hσ_sq]; nlinarith [hp0, h1p, hN_pos]
        have h2' : R * σ / ((1 - p) * (N : ℝ)) ≤ R * σ / σ ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hσ_pos) h1'
        have hrw : R * σ / σ ^ 2 = R / σ := by field_simp [hσ_pos.ne']
        exact le_trans (div_le_div_of_nonneg_right hdev (by positivity)) (by linarith only [h2', hrw])
      linarith only [hlog_u δ₂ hδ₂_abs, ha]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [h1, h2, show (1 / 2 : ℝ) * (2 * (R / σ)) + (1 / 2 : ℝ) * (2 * (R / σ)) = 2 * R / σ by ring]
  have hst_err : 1 / (12 * (N : ℝ)) + 1 / (12 * (M : ℝ)) + 1 / (12 * ((N - M : ℕ) : ℝ)) ≤ 1 / σ := by
    have hN_σ : σ ≤ (N : ℝ) := by
      have hp1m : p * (1 - p) ≤ 1 := by nlinarith only [hp0, hp1]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have : σ ^ 2 ≤ (N : ℝ) ^ 2 := by rw [hσ_sq]; nlinarith only [hp1m, hN1, hN_pos]
      nlinarith only [this, hσ_pos, hN_pos]
    have hM_σ : σ ≤ (M : ℝ) := by nlinarith only [hM_lo, hpN_ge, hR, hσ_pos]
    have hNM_σ : σ ≤ ((N - M : ℕ) : ℝ) := by rw [hNM_cast]; nlinarith only [hNM_lo, h1pN_ge, hR, hσ_pos]
    have h1 := one_div_le_one_div_of_le (show 0 < 12 * σ by positivity) (by linarith only [hN_σ] : 12 * σ ≤ 12 * (N : ℝ))
    have h2 := one_div_le_one_div_of_le (show 0 < 12 * σ by positivity) (by linarith only [hM_σ] : 12 * σ ≤ 12 * (M : ℝ))
    have h3 := one_div_le_one_div_of_le (show 0 < 12 * σ by positivity) (by linarith only [hNM_σ] : 12 * σ ≤ 12 * ((N - M : ℕ) : ℝ))
    linarith only [h1, h2, h3, show 1 / (12 * σ) + 1 / (12 * σ) + 1 / (12 * σ) = (1 / 4 : ℝ) * (1 / σ) by ring, show (0 : ℝ) < 1 / σ by positivity]
  have hR_le_R3 : R ≤ R ^ 3 := by nlinarith [hR, sq_nonneg R]
  have h1_le_R3 : 1 ≤ R ^ 3 := by nlinarith [hR, sq_nonneg R]
  -- Combine all pieces!
  set eN := Real.log (N.factorial : ℝ) - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (N : ℝ)))
  set eM := Real.log (M.factorial : ℝ) - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (M : ℝ)))
  set eNM := Real.log ((N - M).factorial : ℝ) - (((N - M : ℕ) : ℝ) * Real.log ((N - M : ℕ) : ℝ) - ((N - M : ℕ) : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((N - M : ℕ) : ℝ)))
  set c1 := (1 + δ₁) * Real.log (1 + δ₁) - δ₁ - δ₁ ^ 2 / 2
  set c2 := (1 + δ₂) * Real.log (1 + δ₂) - δ₂ - δ₂ ^ 2 / 2
  have hdiff_eq : Real.log (((N.choose M : ℕ) : ℝ) * p ^ M * (1 - p) ^ (N - M))
      - (-Real.log (σ * Real.sqrt (2 * Real.pi)) - (((M : ℝ) - p * (N : ℝ)) / σ) ^ 2 / 2)
      = (eN - eM - eNM) - (1 / 2 : ℝ) * Real.log (1 + δ₁) - (1 / 2 : ℝ) * Real.log (1 + δ₂)
        - (p * (N : ℝ)) * c1 - ((1 - p) * (N : ℝ)) * c2 := by
    rw [hlog_prob, ← hquad_id]
    dsimp only [eN, eM, eNM, c1, c2]
    linear_combination hmain_id
  rw [hdiff_eq]
  have htri : |(eN - eM - eNM) - (1 / 2 : ℝ) * Real.log (1 + δ₁) - (1 / 2 : ℝ) * Real.log (1 + δ₂)
        - (p * (N : ℝ)) * c1 - ((1 - p) * (N : ℝ)) * c2|
      ≤ |eN| + |eM| + |eNM| + |(1 / 2 : ℝ) * Real.log (1 + δ₁)| + |(1 / 2 : ℝ) * Real.log (1 + δ₂)|
        + (p * (N : ℝ)) * |c1| + ((1 - p) * (N : ℝ)) * |c2| := by
    have hab1 : |eN - eM - eNM| ≤ |eN| + |eM| + |eNM| := by
      calc |eN - eM - eNM| ≤ |eN - eM| + |eNM| := abs_sub _ _
        _ ≤ |eN| + |eM| + |eNM| := by linarith [abs_sub eN eM]
    have hab2 : |(p * (N : ℝ)) * c1| = (p * (N : ℝ)) * |c1| := by rw [abs_mul, abs_of_pos (by positivity)]
    have hab3 : |((1 - p) * (N : ℝ)) * c2| = ((1 - p) * (N : ℝ)) * |c2| := by rw [abs_mul, abs_of_pos (by positivity)]
    calc |(eN - eM - eNM) - (1 / 2 : ℝ) * Real.log (1 + δ₁) - (1 / 2 : ℝ) * Real.log (1 + δ₂)
            - (p * (N : ℝ)) * c1 - ((1 - p) * (N : ℝ)) * c2|
        ≤ |(eN - eM - eNM) - (1 / 2 : ℝ) * Real.log (1 + δ₁) - (1 / 2 : ℝ) * Real.log (1 + δ₂)
            - (p * (N : ℝ)) * c1| + |((1 - p) * (N : ℝ)) * c2| := abs_sub _ _
      _ ≤ |(eN - eM - eNM) - (1 / 2 : ℝ) * Real.log (1 + δ₁) - (1 / 2 : ℝ) * Real.log (1 + δ₂)|
            + |(p * (N : ℝ)) * c1| + |((1 - p) * (N : ℝ)) * c2| := by linarith [abs_sub ((eN - eM - eNM) - (1 / 2 : ℝ) * Real.log (1 + δ₁) - (1 / 2 : ℝ) * Real.log (1 + δ₂)) ((p * (N : ℝ)) * c1)]
      _ ≤ |(eN - eM - eNM) - (1 / 2 : ℝ) * Real.log (1 + δ₁)| + |(1 / 2 : ℝ) * Real.log (1 + δ₂)|
            + |(p * (N : ℝ)) * c1| + |((1 - p) * (N : ℝ)) * c2| := by linarith [abs_sub ((eN - eM - eNM) - (1 / 2 : ℝ) * Real.log (1 + δ₁)) ((1 / 2 : ℝ) * Real.log (1 + δ₂))]
      _ ≤ |eN - eM - eNM| + |(1 / 2 : ℝ) * Real.log (1 + δ₁)| + |(1 / 2 : ℝ) * Real.log (1 + δ₂)|
            + |(p * (N : ℝ)) * c1| + |((1 - p) * (N : ℝ)) * c2| := by linarith [abs_sub (eN - eM - eNM) ((1 / 2 : ℝ) * Real.log (1 + δ₁))]
      _ ≤ _ := by rw [hab2, hab3]; linarith only [hab1]
  have he_sum : |eN| + |eM| + |eNM| ≤ 1 / σ := by
    rw [abs_of_nonneg hstN.1, abs_of_nonneg hstM.1, abs_of_nonneg hstNM.1]
    linarith only [hstN.2, hstM.2, hstNM.2, hst_err]
  have hc_sum : (p * (N : ℝ)) * |c1| + ((1 - p) * (N : ℝ)) * |c2| ≤ 2 * R ^ 3 / σ := by
    have h1 := mul_le_mul_of_nonneg_left herr_cub1 (show 0 ≤ p * (N : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left herr_cub2 (show 0 ≤ (1 - p) * (N : ℝ) by positivity)
    linarith only [h1, h2, hcub_sum]
  have h1_R3 : 1 / σ ≤ R ^ 3 / σ := div_le_div_of_nonneg_right h1_le_R3 hσ_pos.le
  have h2_R3 : 2 * R / σ ≤ 2 * R ^ 3 / σ := div_le_div_of_nonneg_right (by linarith only [hR_le_R3]) hσ_pos.le
  linarith only [htri, he_sum, hlog_δ, hc_sum, h1_R3, h2_R3,
    show R ^ 3 / σ + 2 * R ^ 3 / σ + 2 * R ^ 3 / σ = 5 * R ^ 3 / σ by ring,
    show 5 * R ^ 3 / σ ≤ 20 * R ^ 3 / σ from div_le_div_of_nonneg_right (by nlinarith only [h1_le_R3]) hσ_pos.le]

/-- **EXACT DE MOIVRE–LAPLACE BINOMIAL CLT ON `G(n, p)`:**
Whenever `p(n) ∈ (0, 1)` and `p(n)(1 - p(n)) C(n, 2) → ∞`, for EVERY `t : ℝ`,
`gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - p n * C(n, 2)) / √(p n (1 - p n) C(n, 2)) ≤ t) → stdNormalCDF t`! -/
theorem binomial_clt_gnp (p : ℕ → ℝ)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hp1 : ∀ᶠ n : ℕ in atTop, p n < 1)
    (hvar_top : Tendsto (fun n : ℕ => p n * (1 - p n) * (n.choose 2 : ℝ)) atTop atTop)
    (t : ℝ) :
    Tendsto
      (fun n : ℕ =>
        gnpProb n (p n) (fun G =>
          ((G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ))
            / Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ t))
      atTop (nhds (stdNormalCDF t)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose `R ≥ max (max (|t| + 2) (10 / η)) η`:
  set R : ℝ := max (max (|t| + 2) (10 / η)) η
  have hR_ge2 : 2 ≤ R := le_trans (by linarith [abs_nonneg t]) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hR_gt_t : -R + 2 ≤ t ∧ t ≤ R - 2 := by
    have h1 : |t| + 2 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 := abs_le.mp (show |t| ≤ R - 2 by linarith)
    exact ⟨by linarith [h2.1], h2.2⟩
  have hR_ge_η : η ≤ R := le_max_right _ _
  have hR_tail : 1 / R ≤ η / 10 := by
    have h1 : 10 / η ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [div_le_div_iff₀ (by linarith only [hR_ge2]) (by norm_num)]
    have h2 := (div_le_iff₀ hη).mp h1
    linarith only [h2]
  have hR2_tail : 1 / R ^ 2 ≤ η / 10 := by
    have h1 : 1 / R ^ 2 ≤ 1 / R := one_div_le_one_div_of_le (by linarith only [hR_ge2]) (by nlinarith only [hR_ge2])
    linarith only [h1, hR_tail]
  -- Wait for `σ = √(p(1-p)N)` huge enough that `20 R^3 / σ ≤ min (1/2) (η / (100 * R))` and `4 R ≤ σ`:
  set σ_req : ℝ := max (max (100 * R) (4000 * R ^ 4 / η)) (100 * R / η)
  have hσ_ev : ∀ᶠ n : ℕ in atTop, σ_req ≤ Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
    have h1 := hvar_top.eventually_ge_atTop (σ_req ^ 2)
    filter_upwards [h1] with n hn
    exact Real.le_sqrt_of_sq_le hn
  have hfin : ∀ᶠ n : ℕ in atTop,
      dist (gnpProb n (p n) (fun G =>
        ((G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ))
          / Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ t)) (stdNormalCDF t) < η := by
    filter_upwards [eventually_ge_atTop 100, hp0, hp1, hσ_ev] with n hn hp_pos hp_lt1 hσ_ge
    set N := n.choose 2
    set μ : ℝ := p n * (N : ℝ)
    set σ : ℝ := Real.sqrt (p n * (1 - p n) * (N : ℝ))
    have h1p : 0 < 1 - p n := by linarith
    have hN100 : 100 ≤ N := by
      dsimp only [N]; rw [Nat.choose_two_right]; have : 100 * 99 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega); omega
    have hσ_100R : 100 * R ≤ σ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hσ_ge
    have hσ_R4 : 4000 * R ^ 4 / η ≤ σ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hσ_ge
    have hσ_Rη : 100 * R / η ≤ σ := le_trans (le_max_right _ _) hσ_ge
    have hσ_pos : 0 < σ := by linarith only [hσ_100R, hR_ge2]
    have hσ_sq : σ ^ 2 = p n * (1 - p n) * (N : ℝ) := Real.sq_sqrt (by positivity)
    have hR_sm1 : R * σ ≤ (1 / 4 : ℝ) * (p n * (N : ℝ)) := by
      have h1 : σ ^ 2 ≤ p n * (N : ℝ) := by rw [hσ_sq]; nlinarith [hp_pos, h1p, Nat.cast_nonneg (α := ℝ) N]
      nlinarith only [h1, hσ_100R, hR_ge2]
    have hR_sm2 : R * σ ≤ (1 / 4 : ℝ) * ((1 - p n) * (N : ℝ)) := by
      have h1 : σ ^ 2 ≤ (1 - p n) * (N : ℝ) := by rw [hσ_sq]; nlinarith [hp_pos, h1p, Nat.cast_nonneg (α := ℝ) N]
      nlinarith only [h1, hσ_100R, hR_ge2]
    -- Split `gnpProb (X ≤ t)` into `X < -R` (mass `≤ 1/R²` by Chebyshev) and `-R ≤ X ≤ t` (sum over `M ∈ Icc M_lo M_hi`):
    set M_lo : ℕ := Nat.ceil (μ - R * σ)
    set M_hi : ℕ := Nat.floor (μ + t * σ)
    have hμ_ge : R * σ + 1 ≤ μ := by nlinarith only [hR_sm1, hσ_100R, hR_ge2]
    have hμ_sub_pos : 0 ≤ μ - R * σ := by linarith only [hμ_ge]
    have hμ_add_pos : 0 ≤ μ + t * σ := by nlinarith only [hμ_ge, hR_gt_t.1, hσ_pos]
    have hMlo_le_hi : M_lo ≤ M_hi := by
      have h1 : (M_lo : ℝ) < μ - R * σ + 1 := Nat.ceil_lt_add_one hμ_sub_pos
      have h2 : μ + t * σ - 1 < (M_hi : ℝ) := Nat.sub_one_lt_floor _
      have h3 : (M_lo : ℝ) ≤ (M_hi : ℝ) := by nlinarith only [h1, h2, hR_gt_t.1, hR_gt_t.2, hσ_100R, hR_ge2]
      exact_mod_cast h3
    have hMhi_le_N : M_hi ≤ N := by
      have h1 : (M_hi : ℝ) ≤ μ + R * σ := le_trans (Nat.floor_le hμ_add_pos) (by nlinarith only [hR_gt_t.2, hσ_pos])
      have h2 : μ + R * σ ≤ (N : ℝ) := by
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have : μ + (1 - p n) * (N : ℝ) = (N : ℝ) := by dsimp only [μ]; ring
        nlinarith only [this, hR_sm2, h1p, hN_nn]
      exact_mod_cast le_trans h1 h2
    -- Relate `gnpProb (X ≤ t)` and `∑ M ∈ Icc M_lo M_hi, Bin(N, p, M)`:
    set S_bin : ℝ := ∑ M ∈ Finset.Icc M_lo M_hi, ((N.choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (N - M)
    have hprob_S : |gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - μ) / σ ≤ t) - S_bin| ≤ 1 / R ^ 2 := by
      have h1 : gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - μ) / σ ≤ t)
          = ∑ M ∈ (Finset.range (n.choose 2 + 1)).filter (fun M : ℕ => ((M : ℝ) - μ) / σ ≤ t),
              (((n.choose 2).choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (n.choose 2 - M) := by
        rw [gnpProb_eq_sum_gnmProb, Finset.sum_filter]
        refine Finset.sum_congr rfl fun M hM => ?_
        have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
        rw [gnpProb_edgeCard_eq (n := n) (p := p n) M]
        split_ifs with hMt
        · have hind : gnmProb n M (fun G => ((G.edgeFinset.card : ℝ) - μ) / σ ≤ t) = 1 := by
            rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
            refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
            ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            exact and_iff_left_of_imp fun hcard => by rwa [hcard]
          rw [hind, mul_one]
        · have hind : gnmProb n M (fun G => ((G.edgeFinset.card : ℝ) - μ) / σ ≤ t) = 0 := by
            rw [gnmProb_eq_exp_indicator]; unfold gnmExp; rw [div_eq_zero_iff]; left
            refine Finset.sum_eq_zero fun G hG => ?_
            have hcard : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
            simp [hcard, hMt]
          rw [hind, mul_zero]
      have hIcc_sub : Finset.Icc M_lo M_hi ⊆ (Finset.range (n.choose 2 + 1)).filter (fun M : ℕ => ((M : ℝ) - μ) / σ ≤ t) := by
        intro M hM
        rw [Finset.mem_Icc] at hM
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [div_le_iff₀ hσ_pos]
        have : (M : ℝ) ≤ (M_hi : ℝ) := by exact_mod_cast hM.2
        linarith only [this, Nat.floor_le hμ_add_pos]
      have hS_bin_eq : S_bin = ∑ M ∈ Finset.Icc M_lo M_hi,
          (((n.choose 2).choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (n.choose 2 - M) := rfl
      have hdiff_ge0 : 0 ≤ gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - μ) / σ ≤ t) - S_bin := by
        rw [h1, hS_bin_eq]; exact sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun _ _ _ => by positivity)
      rw [abs_of_nonneg hdiff_ge0]
      -- The difference is a sum over `M < M_lo`, where `|M - μ| ≥ R * σ`, bounded by `gnpProb_edgeCard_dev_chebyshev`!
      have hdiff_eq : gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - μ) / σ ≤ t) - S_bin
          = ∑ M ∈ ((Finset.range (n.choose 2 + 1)).filter (fun M : ℕ => ((M : ℝ) - μ) / σ ≤ t)) \ Finset.Icc M_lo M_hi,
              (((n.choose 2).choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (n.choose 2 - M) := by
        rw [h1, hS_bin_eq]; exact (Finset.sum_sdiff_eq_sub hIcc_sub).symm
      rw [hdiff_eq]
      have hcheb := gnpProb_edgeCard_dev_chebyshev (n := n) hp_pos.le hp_lt1.le (show 0 < R * σ by positivity)
      have hcheb_rhs : p n * (1 - p n) * (n.choose 2 : ℝ) / (R * σ) ^ 2 = 1 / R ^ 2 := by
        rw [mul_pow, show σ ^ 2 = p n * (1 - p n) * (n.choose 2 : ℝ) from hσ_sq]
        field_simp [hp_pos.ne', h1p.ne', (Nat.cast_pos.mpr (show 0 < n.choose 2 by omega)).ne', (show R ≠ 0 by linarith only [hR_ge2])]
      rw [hcheb_rhs] at hcheb
      refine le_trans ?_ hcheb
      rw [gnpProb_eq_sum_gnmProb]
      have hsub_ch : ((Finset.range (n.choose 2 + 1)).filter (fun M : ℕ => ((M : ℝ) - μ) / σ ≤ t)) \ Finset.Icc M_lo M_hi
          ⊆ (Finset.range (n.choose 2 + 1)).filter (fun M : ℕ => R * σ ≤ |(M : ℝ) - μ|) := by
        intro M hM
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hM
        rw [Finset.mem_filter]; refine ⟨hM.1.1, ?_⟩
        have hM_le_hi : M ≤ M_hi := Nat.le_floor (by linarith [(div_le_iff₀ hσ_pos).mp hM.1.2])
        have hM_lt_lo : M < M_lo := by omega
        have hM_lt_real : (M : ℝ) < μ - R * σ := by
          by_contra hge; push Not at hge
          have : M_lo ≤ M := Nat.ceil_le.mpr hge
          omega
        rw [abs_of_neg (by nlinarith only [hM_lt_real, hR_ge2, hσ_pos])]
        linarith only [hM_lt_real]
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub_ch (f := fun M => (((n.choose 2).choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (n.choose 2 - M))
        fun _ _ _ => by positivity
      refine le_trans h2 (le_of_eq ?_)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun M hM => ?_
      have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
      rw [gnpProb_edgeCard_eq (n := n) (p := p n) M]
      split_ifs with hMR
      · have hind : gnmProb n M (fun G => R * σ ≤ |(G.edgeFinset.card : ℝ) - μ|) = 1 := by
          rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
          refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
          ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact and_iff_left_of_imp fun hcard => by rwa [hcard]
        rw [hind, mul_one]
      · have hind : gnmProb n M (fun G => R * σ ≤ |(G.edgeFinset.card : ℝ) - μ|) = 0 := by
          rw [gnmProb_eq_exp_indicator]; unfold gnmExp; rw [div_eq_zero_iff]; left
          refine Finset.sum_eq_zero fun G hG => ?_
          have hcard : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
          simp [hcard, hMR]
        rw [hind, mul_zero]
    -- Compare `S_bin` with the Riemann sum `S_riem := ∑ M ∈ Icc M_lo M_hi, (1/σ) * stdNormalPDF ((M - μ)/σ)`:
    set S_riem : ℝ := ∑ M ∈ Finset.Icc M_lo M_hi, (1 / σ) * stdNormalPDF (((M : ℝ) - μ) / σ)
    have hbin_riem : |S_bin - S_riem| ≤ η / 10 := by
      have herr_pt : ∀ M ∈ Finset.Icc M_lo M_hi,
          |((N.choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (N - M) - (1 / σ) * stdNormalPDF (((M : ℝ) - μ) / σ)|
            ≤ (40 * R ^ 3 / σ) * ((1 / σ) * stdNormalPDF (((M : ℝ) - μ) / σ)) := by
        intro M hM
        rw [Finset.mem_Icc] at hM
        have hM_dev : |(M : ℝ) - μ| ≤ R * σ := by
          rw [abs_le]; constructor
          · have : (M_lo : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM.1
            linarith only [this, Nat.le_ceil (μ - R * σ)]
          · have : (M : ℝ) ≤ (M_hi : ℝ) := by exact_mod_cast hM.2
            have hfl := Nat.floor_le hμ_add_pos
            nlinarith only [this, hfl, hR_gt_t.2, hσ_pos]
        have hclt := binomial_local_clt_bounds hN100 hp_pos hp_lt1 (by linarith only [hR_ge2])
          (by linarith only [hσ_100R, hR_ge2]) hM_dev hR_sm1 hR_sm2
        dsimp only at hclt
        set P_M := ((N.choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (N - M)
        set Q_M := (1 / σ) * stdNormalPDF (((M : ℝ) - μ) / σ)
        have hQ_eq : Q_M = Real.exp (-Real.log (σ * Real.sqrt (2 * Real.pi)) - (((M : ℝ) - μ) / σ) ^ 2 / 2) := by
          dsimp only [Q_M, stdNormalPDF]
          rw [Real.exp_sub, Real.exp_neg, Real.exp_log (by positivity),
            show -((((M : ℝ) - μ) / σ) ^ 2) / 2 = -((((M : ℝ) - μ) / σ) ^ 2 / 2) by ring, Real.exp_neg]
          field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne', (Real.exp_pos _).ne']
        have hQ_pos : 0 < Q_M := by rw [hQ_eq]; exact Real.exp_pos _
        set e := Real.log P_M - (-Real.log (σ * Real.sqrt (2 * Real.pi)) - (((M : ℝ) - μ) / σ) ^ 2 / 2)
        have he_abs : |e| ≤ 20 * R ^ 3 / σ := hclt.2
        have hP_eq : P_M = Real.exp e * Q_M := by
          rw [hQ_eq, ← Real.exp_add]; dsimp only [e]; rw [sub_add_cancel, Real.exp_log hclt.1]
        rw [hP_eq, show Real.exp e * Q_M - Q_M = (Real.exp e - 1) * Q_M by ring, abs_mul, abs_of_pos hQ_pos]
        refine mul_le_mul_of_nonneg_right ?_ hQ_pos.le
        have he_half : |e| ≤ 1 / 2 := by
          have h1 : 20 * R ^ 3 / σ ≤ 1 / 2 := by
            rw [div_le_iff₀ hσ_pos]
            have hR3 : 40 * R ^ 3 ≤ σ := by
              have h1' : 40 * R ^ 3 ≤ 4000 * R ^ 4 / η := by
                have hRη : 1 ≤ R / η := (one_le_div hη).mpr hR_ge_η
                have h2' : 40 * R ^ 3 * 1 ≤ 40 * R ^ 3 * (R / η) := mul_le_mul_of_nonneg_left hRη (by positivity)
                have hrw : 40 * R ^ 3 * (R / η) = 40 * R ^ 4 / η := by ring
                have h3' : 40 * R ^ 4 / η ≤ 4000 * R ^ 4 / η := div_le_div_of_nonneg_right (by nlinarith [pow_pos (by linarith only [hR_ge2] : 0 < R) 4]) hη.le
                linarith only [h2', hrw, h3']
              linarith only [h1', hσ_R4]
            linarith only [hR3]
          exact le_trans he_abs h1
        have hexp_abs : |Real.exp e - 1| ≤ 2 * |e| := by
          rw [abs_le]; constructor
          · linarith [Real.add_one_le_exp e, neg_abs_le e, abs_nonneg e]
          · have h1 := Real.add_one_le_exp (-e)
            have h2 : 1 - e ≤ Real.exp (-e) := by linarith
            have h3 : 1 / 2 ≤ 1 - e := by linarith [(abs_le.mp he_half).2]
            have h4 : Real.exp e ≤ 1 / (1 - e) := by
              rw [le_div_iff₀ (by linarith only [h3])]
              have hm := mul_le_mul_of_nonneg_left h2 (Real.exp_pos e).le
              rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
            have h5 : 1 / (1 - e) - 1 ≤ 2 * |e| := by
              rw [show 1 / (1 - e) - 1 = e / (1 - e) by field_simp [show 1 - e ≠ 0 by linarith only [h3]]; ring]
              rw [div_le_iff₀ (by linarith only [h3])]
              nlinarith [le_abs_self e, abs_nonneg e, h3]
            linarith only [h4, h5]
        linarith only [hexp_abs, he_abs, show 2 * (20 * R ^ 3 / σ) = 40 * R ^ 3 / σ by ring]
      have htri : |S_bin - S_riem| ≤ ∑ M ∈ Finset.Icc M_lo M_hi,
          |((N.choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (N - M) - (1 / σ) * stdNormalPDF (((M : ℝ) - μ) / σ)| := by
        dsimp only [S_bin, S_riem]; rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
      have hsum1 : ∑ M ∈ Finset.Icc M_lo M_hi,
            |((N.choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (N - M) - (1 / σ) * stdNormalPDF (((M : ℝ) - μ) / σ)|
          ≤ (40 * R ^ 3 / σ) * S_riem := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum herr_pt
      have hSriem_le : S_riem ≤ 3 * R := by
        have h1 : S_riem ≤ ∑ _M ∈ Finset.Icc M_lo M_hi, (1 / σ) * 1 :=
          Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (stdNormalPDF_le_one _) (by positivity)
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at h1
        have hcard : ((M_hi + 1 - M_lo : ℕ) : ℝ) ≤ 3 * R * σ := by
          have h1' : (M_hi : ℝ) ≤ μ + R * σ := le_trans (Nat.floor_le hμ_add_pos) (by nlinarith only [hR_gt_t.2, hσ_pos])
          have h2' : μ - R * σ ≤ (M_lo : ℝ) := Nat.le_ceil _
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          nlinarith only [h1', h2', hσ_100R, hR_ge2]
        have hm := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 1 / σ by positivity)
        have hrw : 3 * R * σ * (1 / σ) = 3 * R := by field_simp [hσ_pos.ne']
        linarith only [h1, hm, hrw]
      have hprod : (40 * R ^ 3 / σ) * (3 * R) ≤ η / 10 := by
        rw [show (40 * R ^ 3 / σ) * (3 * R) = 120 * R ^ 4 / σ by ring, div_le_div_iff₀ hσ_pos (by norm_num)]
        have := (div_le_iff₀ hη).mp hσ_R4
        nlinarith only [this, hη, pow_pos (by linarith only [hR_ge2] : 0 < R) 4]
      exact le_trans htri (le_trans hsum1 (le_trans (mul_le_mul_of_nonneg_left hSriem_le (by positivity)) hprod))
    -- Compare `S_riem` with `∫ x in (-R)..t, stdNormalPDF x`:
    have hriem_int : |S_riem - ∫ x in (-R)..t, stdNormalPDF x| ≤ η / 10 := by
      -- For each `M ∈ Icc M_lo M_hi`, let `x_M := (M - μ) / σ`; then `x_{M+1} = x_M + 1/σ`.
      -- By `stdNormalPDF_lipschitz`, `|(1/σ) φ(x_M) - ∫_{x_M}^{x_{M+1}} φ(x) dx| ≤ 1 / σ²`!
      set x : ℕ → ℝ := fun M => ((M : ℝ) - μ) / σ
      have hcell : ∀ M : ℕ, |(1 / σ) * stdNormalPDF (x M) - ∫ u in (x M)..(x (M + 1)), stdNormalPDF u| ≤ 1 / σ ^ 2 := by
        intro M
        have hx_step : x (M + 1) = x M + 1 / σ := by dsimp only [x]; push_cast; field_simp [hσ_pos.ne']; ring
        have hconst : (1 / σ) * stdNormalPDF (x M) = ∫ _u in (x M)..(x (M + 1)), stdNormalPDF (x M) := by
          rw [intervalIntegral.integral_const, hx_step, add_sub_cancel_left, smul_eq_mul]
        have hcont : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x M) (b := x (M + 1)) (C := 1 / σ)
          (f := fun u => stdNormalPDF (x M) - stdNormalPDF u) (fun u hu => by
            rw [Real.norm_eq_abs]
            have h1 := stdNormalPDF_lipschitz (x M) u
            rw [Set.uIoc_of_le (by rw [hx_step]; linarith [one_div_pos.mpr hσ_pos])] at hu
            have h2 : |x M - u| ≤ 1 / σ := by rw [abs_le, hx_step] at *; constructor <;> linarith [hu.1, hu.2]
            exact le_trans h1 h2)
        have hdist : |x (M + 1) - x M| = 1 / σ := by
          rw [hx_step, add_sub_cancel_left, abs_of_pos (one_div_pos.mpr hσ_pos)]
        rw [Real.norm_eq_abs, hdist] at hnorm
        have hsq' : (1 / σ) * (1 / σ) = 1 / σ ^ 2 := by ring
        linarith only [hnorm, hsq']
      -- Telescope `∑_{M=M_lo}^{M_hi} ∫_{x_M}^{x_{M+1}} φ = ∫_{x_{M_lo}}^{x_{M_hi + 1}} φ`:
      have hcont : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
      have htel : ∑ M ∈ Finset.Icc M_lo M_hi, ∫ u in (x M)..(x (M + 1)), stdNormalPDF u
          = ∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u := by
        have haux : ∀ k : ℕ, M_lo ≤ k →
            ∑ M ∈ Finset.Icc M_lo k, ∫ u in (x M)..(x (M + 1)), stdNormalPDF u
              = ∫ u in (x M_lo)..(x (k + 1)), stdNormalPDF u := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ k hk' ih =>
            rw [show Finset.Icc M_lo (k + 1) = insert (k + 1) (Finset.Icc M_lo k) by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, add_comm]
            exact intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        exact haux M_hi hMlo_le_hi
      have hsum_err : |S_riem - ∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u| ≤ 3 * R / σ := by
        rw [← htel]; dsimp only [S_riem]
        rw [← Finset.sum_sub_distrib]
        have h1 := Finset.abs_sum_le_sum_abs (f := fun M => (1 / σ) * stdNormalPDF (x M) - ∫ u in (x M)..(x (M + 1)), stdNormalPDF u) (Finset.Icc M_lo M_hi)
        have h2 := Finset.sum_le_sum (s := Finset.Icc M_lo M_hi) fun M _ => hcell M
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at h2
        have hcard : ((M_hi + 1 - M_lo : ℕ) : ℝ) ≤ 3 * R * σ := by
          have h1' : (M_hi : ℝ) ≤ μ + R * σ := le_trans (Nat.floor_le hμ_add_pos) (by nlinarith only [hR_gt_t.2, hσ_pos])
          have h2' : μ - R * σ ≤ (M_lo : ℝ) := Nat.le_ceil _
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          nlinarith only [h1', h2', hσ_100R, hR_ge2]
        have hm := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 1 / σ ^ 2 by positivity)
        have hrw : 3 * R * σ * (1 / σ ^ 2) = 3 * R / σ := by field_simp [hσ_pos.ne']
        linarith only [h1, h2, hm, hrw]
      -- Boundary adjustment: `|x M_lo - (-R)| ≤ 1 / σ` and `|x (M_hi + 1) - t| ≤ 1 / σ`:
      have hbd_lo : |x M_lo - (-R)| ≤ 1 / σ := by
        dsimp only [x]
        have h1 : μ - R * σ ≤ (M_lo : ℝ) := Nat.le_ceil _
        have h2 : (M_lo : ℝ) < μ - R * σ + 1 := Nat.ceil_lt_add_one hμ_sub_pos
        rw [abs_le]; constructor
        · rw [le_sub_iff_add_le, show -(1 / σ) + -R = -(R * σ + 1) / σ by field_simp [hσ_pos.ne']; ring,
            div_le_div_iff_of_pos_right hσ_pos]; linarith only [h1]
        · rw [sub_le_iff_le_add, show 1 / σ + -R = (1 - R * σ) / σ by field_simp [hσ_pos.ne']; ring,
            div_le_div_iff_of_pos_right hσ_pos]; linarith only [h2]
      have hbd_hi : |x (M_hi + 1) - t| ≤ 1 / σ := by
        dsimp only [x]; push_cast
        have h1 : μ + t * σ < (M_hi : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (M_hi : ℝ) ≤ μ + t * σ := Nat.floor_le hμ_add_pos
        rw [abs_le]; constructor
        · rw [le_sub_iff_add_le, show -(1 / σ) + t = (t * σ - 1) / σ by field_simp [hσ_pos.ne']; ring,
            div_le_div_iff_of_pos_right hσ_pos]; linarith only [h1]
        · rw [sub_le_iff_le_add, show 1 / σ + t = (t * σ + 1) / σ by field_simp [hσ_pos.ne']; ring,
            div_le_div_iff_of_pos_right hσ_pos]; linarith only [h2]
      have hint_bd : |(∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u) - ∫ u in (-R)..t, stdNormalPDF u| ≤ 2 / σ := by
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := -R) (b := x M_lo) (c := x (M_hi + 1)) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := -R) (b := t) (c := x (M_hi + 1)) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        have hdiff : (∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u) - ∫ u in (-R)..t, stdNormalPDF u
            = (∫ u in t..(x (M_hi + 1)), stdNormalPDF u) - ∫ u in (-R)..(x M_lo), stdNormalPDF u := by linarith only [hsplit1, hsplit2]
        rw [hdiff]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := x (M_hi + 1)) (C := 1)
          (f := stdNormalPDF) (fun u _ => by rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalPDF_nonneg u)]; exact stdNormalPDF_le_one u)
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := x M_lo) (C := 1)
          (f := stdNormalPDF) (fun u _ => by rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalPDF_nonneg u)]; exact stdNormalPDF_le_one u)
        rw [Real.norm_eq_abs, one_mul] at h1 h2
        have htri := abs_sub (∫ u in t..(x (M_hi + 1)), stdNormalPDF u) (∫ u in (-R)..(x M_lo), stdNormalPDF u)
        linarith only [htri, h1, h2, hbd_lo, hbd_hi, show 1 / σ + 1 / σ = 2 / σ by ring]
      have h5R : 3 * R / σ + 2 / σ ≤ η / 10 := by
        have h1 : 3 * R / σ + 2 / σ ≤ 5 * R / σ := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hR_ge2]) hσ_pos.le
        have h2 : 5 * R / σ ≤ η / 10 := by
          rw [div_le_div_iff₀ hσ_pos (by norm_num)]
          have := (div_le_iff₀ hη).mp hσ_Rη
          nlinarith only [this, hR_ge2, hη]
        exact le_trans h1 h2
      calc |S_riem - ∫ u in (-R)..t, stdNormalPDF u|
          = |(S_riem - ∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u)
              + ((∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u) - ∫ u in (-R)..t, stdNormalPDF u)| := by ring_nf
        _ ≤ |S_riem - ∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u|
              + |(∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u) - ∫ u in (-R)..t, stdNormalPDF u| := abs_add_le _ _
        _ ≤ 3 * R / σ + 2 / σ := add_le_add hsum_err hint_bd
        _ ≤ η / 10 := h5R
    have hcdf_int := stdNormalCDF_sub_intervalIntegral_le (R := R) (t := t) (by linarith only [hR_ge2]) (by linarith only [hR_gt_t.1])
    rw [Real.dist_eq]
    have h1 := abs_sub ((gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - μ) / σ ≤ t) - S_bin)
          + (S_bin - S_riem) + (S_riem - ∫ x in (-R)..t, stdNormalPDF x))
          (stdNormalCDF t - ∫ x in (-R)..t, stdNormalPDF x)
    have h2 := abs_add_le ((gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - μ) / σ ≤ t) - S_bin)
          + (S_bin - S_riem)) (S_riem - ∫ x in (-R)..t, stdNormalPDF x)
    have h3 := abs_add_le (gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - μ) / σ ≤ t) - S_bin)
          (S_bin - S_riem)
    have h4 : |gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - μ) / σ ≤ t) - stdNormalCDF t|
        ≤ 1 / R ^ 2 + η / 10 + η / 10 + 1 / R := by
      have hid : gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - μ) / σ ≤ t) - stdNormalCDF t
          = (gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - μ) / σ ≤ t) - S_bin)
            + (S_bin - S_riem)
            + (S_riem - ∫ x in (-R)..t, stdNormalPDF x)
            - (stdNormalCDF t - ∫ x in (-R)..t, stdNormalPDF x) := by ring
      rw [hid]
      linarith only [h1, h2, h3, hprob_S, hbin_riem, hriem_int, hcdf_int]
    linarith only [h4, hR2_tail, hR_tail, hη]
  exact Filter.eventually_atTop.mp hfin

/-! ### Part 5: Unit-Edge Linearization, Log-Normal CLT, and Unconditional LLN Failure -/

/-- Exact hypergeometric unit-edge step ratio for fixed `F`:
`((N - F).choose (j + 1) / N.choose (j + 1)) = (1 - F / (N - j)) * ((N - F).choose j / N.choose j)`. -/
theorem choose_sub_div_choose_succ_m {N F j : ℕ} (hFj : F + j + 1 ≤ N) :
    (((N - F).choose (j + 1) : ℕ) : ℝ) / ((N.choose (j + 1) : ℕ) : ℝ)
      = (1 - (F : ℝ) / ((N - j : ℕ) : ℝ))
        * ((((N - F).choose j : ℕ) : ℝ) / ((N.choose j : ℕ) : ℝ)) := by
  have hstep_nat : ∀ a : ℕ, j + 1 ≤ a → (j + 1) * a.choose (j + 1) = (a - j) * a.choose j := by
    intro a hja
    have ha := Nat.choose_mul_factorial_mul_factorial hja
    have hb := Nat.choose_mul_factorial_mul_factorial (show j ≤ a by omega)
    have hfac1 : (j + 1) * j.factorial = (j + 1).factorial := Nat.factorial_succ j |>.symm
    have hfac2 : (a - j) * (a - (j + 1)).factorial = (a - j).factorial := by
      have hsub : a - (j + 1) = a - j - 1 := by omega
      rw [hsub]; exact Nat.mul_factorial_pred (by omega)
    have hmul : ((j + 1) * a.choose (j + 1)) * (j.factorial * (a - (j + 1)).factorial)
        = ((a - j) * a.choose j) * (j.factorial * (a - (j + 1)).factorial) := by
      calc ((j + 1) * a.choose (j + 1)) * (j.factorial * (a - (j + 1)).factorial)
          = a.choose (j + 1) * ((j + 1) * j.factorial) * (a - (j + 1)).factorial := by ring
        _ = a.choose (j + 1) * (j + 1).factorial * (a - (j + 1)).factorial := by rw [hfac1]
        _ = a.factorial := ha
        _ = a.choose j * j.factorial * (a - j).factorial := hb.symm
        _ = a.choose j * j.factorial * ((a - j) * (a - (j + 1)).factorial) := by rw [← hfac2]
        _ = ((a - j) * a.choose j) * (j.factorial * (a - (j + 1)).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos _)) hmul
  have h1 : ((j + 1 : ℕ) : ℝ) * (((N - F).choose (j + 1) : ℕ) : ℝ)
      = (((N - F - j : ℕ) : ℝ)) * (((N - F).choose j : ℕ) : ℝ) := by
    exact_mod_cast hstep_nat (N - F) (by omega)
  have h2 : ((j + 1 : ℕ) : ℝ) * ((N.choose (j + 1) : ℕ) : ℝ)
      = ((N - j : ℕ) : ℝ) * ((N.choose j : ℕ) : ℝ) := by
    exact_mod_cast hstep_nat N (by omega)
  have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hNj_pos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_ne : ((N.choose j : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hch1_ne : ((N.choose (j + 1) : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hsub_cast : ((N - F - j : ℕ) : ℝ) = ((N - j : ℕ) : ℝ) - (F : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
  rw [show (((N - F).choose (j + 1) : ℕ) : ℝ) = ((N - F - j : ℕ) : ℝ) * (((N - F).choose j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)
        from eq_div_of_mul_eq hj1_ne (by linarith only [h1]),
      show ((N.choose (j + 1) : ℕ) : ℝ) = ((N - j : ℕ) : ℝ) * ((N.choose j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)
        from eq_div_of_mul_eq hj1_ne (by linarith only [h2]),
      hsub_cast]
  field_simp [hj1_ne, hNj_pos.ne', hch_ne]

/-- Exact finite-product linearization of `log (C(N - F, M) / C(N, M)) - log (C(N - F, m) / C(N, m))`
around `- (F_bal / ((1 - p) * N)) * (M - m)`! -/
theorem log_hypergeom_linearization {N F F_bal m M : ℕ} {p ΔM : ℝ}
    (hN : 100 ≤ N) (_hp0 : 0 < p) (hp_half : p ≤ 1 / 4)
    (hF_ge : F_bal ≤ F) (hF_N : (F : ℝ) ≤ (N : ℝ) / 8)
    (hm_N : (m : ℝ) ≤ (N : ℝ) / 2) (hM_N : (M : ℝ) ≤ (N : ℝ) / 2)
    (hm_dev : |(m : ℝ) - p * (N : ℝ)| ≤ ΔM) (hM_dev : |(M : ℝ) - p * (N : ℝ)| ≤ ΔM)
    (_hΔM_N : ΔM ≤ (N : ℝ) / 8) :
    |Real.log ((((N - F).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
      - Real.log ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
      + ((F_bal : ℝ) / ((1 - p) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))|
      ≤ |(M : ℝ) - (m : ℝ)|
        * (2 * ((F - F_bal : ℕ) : ℝ) / (N : ℝ) + 4 * ((F : ℝ) / (N : ℝ)) ^ 2 + 4 * (F : ℝ) * ΔM / (N : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1p : (3 / 4 : ℝ) ≤ 1 - p := by linarith
  -- Prove for ordered endpoints `a ≤ b` (then apply to `m ≤ M` or `M ≤ m`):
  have hordered : ∀ a b : ℕ, a ≤ b → (a : ℝ) ≤ (N : ℝ) / 2 → (b : ℝ) ≤ (N : ℝ) / 2 →
      |(a : ℝ) - p * (N : ℝ)| ≤ ΔM → |(b : ℝ) - p * (N : ℝ)| ≤ ΔM →
      |Real.log ((((N - F).choose b : ℕ) : ℝ) / ((N.choose b : ℕ) : ℝ))
        - Real.log ((((N - F).choose a : ℕ) : ℝ) / ((N.choose a : ℕ) : ℝ))
        + ((F_bal : ℝ) / ((1 - p) * (N : ℝ))) * ((b : ℝ) - (a : ℝ))|
        ≤ ((b : ℝ) - (a : ℝ))
          * (2 * ((F - F_bal : ℕ) : ℝ) / (N : ℝ) + 4 * ((F : ℝ) / (N : ℝ)) ^ 2 + 4 * (F : ℝ) * ΔM / (N : ℝ) ^ 2) := by
    intro a b hab haN hbN ha_dev hb_dev
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ j haj ih =>
      have hjN : (j : ℝ) ≤ (N : ℝ) / 2 := le_trans (by exact_mod_cast Nat.le_succ j) hbN
      have hj_dev : |(j : ℝ) - p * (N : ℝ)| ≤ ΔM := by
        rw [abs_le]; constructor
        · linarith [(abs_le.mp ha_dev).1, (show (a : ℝ) ≤ (j : ℝ) by exact_mod_cast haj)]
        · linarith [(abs_le.mp hb_dev).2, (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ j)]
      have hih := ih hjN hj_dev
      have hFj1 : F + j + 1 ≤ N := by
        have h1 : (F : ℝ) + (j : ℝ) + 1 ≤ (N : ℝ) := by
          have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith only [hF_N, hjN, hN100]
        exact_mod_cast (show ((F + j + 1 : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [h1])
      have hstep := choose_sub_div_choose_succ_m hFj1
      have hNj_pos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNj_ge : (N : ℝ) / 2 ≤ ((N - j : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; linarith only [hjN]
      have hx_le : (F : ℝ) / ((N - j : ℕ) : ℝ) ≤ 1 / 4 := by
        rw [div_le_iff₀ hNj_pos]; linarith only [hF_N, hNj_ge]
      have h1mx_pos : 0 < 1 - (F : ℝ) / ((N - j : ℕ) : ℝ) := by linarith only [hx_le]
      have hrj_pos : 0 < (((N - F).choose j : ℕ) : ℝ) / ((N.choose j : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      have hlog_step : Real.log ((((N - F).choose (j + 1) : ℕ) : ℝ) / ((N.choose (j + 1) : ℕ) : ℝ))
          - Real.log ((((N - F).choose j : ℕ) : ℝ) / ((N.choose j : ℕ) : ℝ))
          = Real.log (1 - (F : ℝ) / ((N - j : ℕ) : ℝ)) := by
        rw [hstep, Real.log_mul h1mx_pos.ne' hrj_pos.ne', add_sub_cancel_right]
      -- Bound `|log (1 - F / (N - j)) + F_bal / ((1 - p) N)|`:
      have hstep_err : |Real.log (1 - (F : ℝ) / ((N - j : ℕ) : ℝ)) + (F_bal : ℝ) / ((1 - p) * (N : ℝ))|
          ≤ 2 * ((F - F_bal : ℕ) : ℝ) / (N : ℝ) + 4 * ((F : ℝ) / (N : ℝ)) ^ 2 + 4 * (F : ℝ) * ΔM / (N : ℝ) ^ 2 := by
        set x : ℝ := (F : ℝ) / ((N - j : ℕ) : ℝ)
        have hx_nn : 0 ≤ x := by positivity
        have hlog_quad : |Real.log (1 - x) + x| ≤ x ^ 2 := by
          have h1 := log_one_sub_le (show x < 1 by linarith only [hx_le])
          have h2 := le_log_one_sub_quad hx_nn (by linarith only [hx_le] : x ≤ 1 / 2)
          rw [abs_le]; constructor <;> linarith only [h1, h2]
        have hx2_le : x ^ 2 ≤ 4 * ((F : ℝ) / (N : ℝ)) ^ 2 := by
          have h1 : x ≤ 2 * ((F : ℝ) / (N : ℝ)) := by
            dsimp only [x]; rw [show 2 * ((F : ℝ) / (N : ℝ)) = (F : ℝ) / ((N : ℝ) / 2) by ring]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg F) (by positivity) hNj_ge
          have h2 := pow_le_pow_left₀ hx_nn h1 2
          linarith only [h2, show (2 * ((F : ℝ) / (N : ℝ))) ^ 2 = 4 * ((F : ℝ) / (N : ℝ)) ^ 2 by ring]
        have hlin_err : |-x + (F_bal : ℝ) / ((1 - p) * (N : ℝ))|
            ≤ 2 * ((F - F_bal : ℕ) : ℝ) / (N : ℝ) + 4 * (F : ℝ) * ΔM / (N : ℝ) ^ 2 := by
          have hid : -x + (F_bal : ℝ) / ((1 - p) * (N : ℝ))
              = -(((F - F_bal : ℕ) : ℝ) / ((1 - p) * (N : ℝ)))
                + (F : ℝ) * ((p * (N : ℝ) - (j : ℝ)) / (((N - j : ℕ) : ℝ) * ((1 - p) * (N : ℝ)))) := by
            dsimp only [x]
            rw [Nat.cast_sub hF_ge, Nat.cast_sub (by omega : j ≤ N)]
            have h1pN_ne : (1 - p) * (N : ℝ) ≠ 0 := by positivity
            have hNj_ne : (N : ℝ) - (j : ℝ) ≠ 0 := by rw [Nat.cast_sub (by omega)] at hNj_ge; linarith only [hNj_ge, hN_pos]
            field_simp [h1pN_ne, hNj_ne]; ring
          rw [hid]
          have htri := abs_add_le (-(((F - F_bal : ℕ) : ℝ) / ((1 - p) * (N : ℝ))))
            ((F : ℝ) * ((p * (N : ℝ) - (j : ℝ)) / (((N - j : ℕ) : ℝ) * ((1 - p) * (N : ℝ)))))
          have ha : |-(((F - F_bal : ℕ) : ℝ) / ((1 - p) * (N : ℝ)))| ≤ 2 * ((F - F_bal : ℕ) : ℝ) / (N : ℝ) := by
            rw [abs_neg, abs_of_nonneg (by positivity)]
            have hden : (N : ℝ) / 2 ≤ (1 - p) * (N : ℝ) := by nlinarith only [h1p, hN_pos]
            have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg (F - F_bal)) (by positivity) hden
            linarith only [h1, show ((F - F_bal : ℕ) : ℝ) / ((N : ℝ) / 2) = 2 * ((F - F_bal : ℕ) : ℝ) / (N : ℝ) by ring]
          have hb : |(F : ℝ) * ((p * (N : ℝ) - (j : ℝ)) / (((N - j : ℕ) : ℝ) * ((1 - p) * (N : ℝ))))|
              ≤ 4 * (F : ℝ) * ΔM / (N : ℝ) ^ 2 := by
            have hden_pos : 0 < ((N - j : ℕ) : ℝ) * ((1 - p) * (N : ℝ)) := by positivity
            rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg F), abs_of_pos hden_pos]
            have hnum : |p * (N : ℝ) - (j : ℝ)| ≤ ΔM := by rwa [abs_sub_comm]
            have hden : (N : ℝ) ^ 2 / 4 ≤ ((N - j : ℕ) : ℝ) * ((1 - p) * (N : ℝ)) := by
              have h1 : (N : ℝ) / 2 ≤ (1 - p) * (N : ℝ) := by nlinarith only [h1p, hN_pos]
              have hm := mul_le_mul hNj_ge h1 (by positivity) (by positivity)
              linarith only [hm, show (N : ℝ) / 2 * ((N : ℝ) / 2) = (N : ℝ) ^ 2 / 4 by ring]
            have h1 := div_le_div₀ (by linarith [abs_nonneg (p * (N : ℝ) - (j : ℝ)), hnum]) hnum (by positivity) hden
            have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg F)
            have hrw : (F : ℝ) * (ΔM / ((N : ℝ) ^ 2 / 4)) = 4 * (F : ℝ) * ΔM / (N : ℝ) ^ 2 := by ring
            linarith only [h2, hrw]
          linarith only [htri, ha, hb]
        have htri := abs_add_le (Real.log (1 - x) + x) (-x + (F_bal : ℝ) / ((1 - p) * (N : ℝ)))
        have hrew : (Real.log (1 - x) + x) + (-x + (F_bal : ℝ) / ((1 - p) * (N : ℝ)))
            = Real.log (1 - x) + (F_bal : ℝ) / ((1 - p) * (N : ℝ)) := by ring
        rw [hrew] at htri
        linarith only [htri, hlog_quad, hx2_le, hlin_err]
      have hsplit : Real.log ((((N - F).choose (j + 1) : ℕ) : ℝ) / ((N.choose (j + 1) : ℕ) : ℝ))
            - Real.log ((((N - F).choose a : ℕ) : ℝ) / ((N.choose a : ℕ) : ℝ))
            + ((F_bal : ℝ) / ((1 - p) * (N : ℝ))) * (((j + 1 : ℕ) : ℝ) - (a : ℝ))
          = (Real.log ((((N - F).choose j : ℕ) : ℝ) / ((N.choose j : ℕ) : ℝ))
              - Real.log ((((N - F).choose a : ℕ) : ℝ) / ((N.choose a : ℕ) : ℝ))
              + ((F_bal : ℝ) / ((1 - p) * (N : ℝ))) * ((j : ℝ) - (a : ℝ)))
            + (Real.log (1 - (F : ℝ) / ((N - j : ℕ) : ℝ)) + (F_bal : ℝ) / ((1 - p) * (N : ℝ))) := by
        push_cast; linarith only [hlog_step]
      rw [hsplit]
      have htri := abs_add_le
        (Real.log ((((N - F).choose j : ℕ) : ℝ) / ((N.choose j : ℕ) : ℝ))
          - Real.log ((((N - F).choose a : ℕ) : ℝ) / ((N.choose a : ℕ) : ℝ))
          + ((F_bal : ℝ) / ((1 - p) * (N : ℝ))) * ((j : ℝ) - (a : ℝ)))
        (Real.log (1 - (F : ℝ) / ((N - j : ℕ) : ℝ)) + (F_bal : ℝ) / ((1 - p) * (N : ℝ)))
      push_cast
      linarith only [htri, hih, hstep_err]
  rcases le_total m M with hmM | hMm
  · have h := hordered m M hmM hm_N hM_N hm_dev hM_dev
    rwa [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmM))]
  · have h := hordered M m hMm hM_N hm_N hM_dev hm_dev
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hMm)), neg_sub]
    have hneg : Real.log ((((N - F).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
          - Real.log ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
          + ((F_bal : ℝ) / ((1 - p) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))
        = -(Real.log ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
          - Real.log ((((N - F).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
          + ((F_bal : ℝ) / ((1 - p) * (N : ℝ))) * ((m : ℝ) - (M : ℝ))) := by ring
    rw [hneg, abs_neg]; exact h

/-- **EXACT ZERO-CALCULUS STRICT-CONCAVITY LOWER BOUND ON `P_{G(n, p)}(σ proper) / P_{G(n, m)}(σ proper)`:**
For EVERY `N ≥ 10`, `p ∈ (0, 1)`, `m = ⌊p N⌋₊`, and EVERY `F` with `2 * F ≤ N` and `F + m < N`:
`C(N - F, m) / C(N, m) ≤ exp(- p * F * (F - 1) / (2 * (1 - p) * N) + 2 * F / ((1 - p) * N)) * (1 - p) ^ F`!
Summing over ANY nonempty subset `A` of `k`-colorings immediately gives
`E_{G(n, m)}[Z_A] ≤ exp(-(1/2) σ_edge² + O(s / n)) * E_{G(n, p)}[Z_A]`! -/
theorem hypergeom_le_exp_neg_sq_mul_gnp {N F m : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hm_ge : p * (N : ℝ) - 1 ≤ (m : ℝ))
    (hF_half : 2 * F ≤ N)
    (hFm_lt : F + m < N) :
    (((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)
      ≤ Real.exp (-(p * (F : ℝ) * ((F : ℝ) - 1) / (2 * (1 - p) * (N : ℝ)))
          + 2 * (F : ℝ) / ((1 - p) * (N : ℝ)))
        * (1 - p) ^ F := by
  have h1p : 0 < 1 - p := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  induction F with
  | zero =>
    have hch : ((N.choose m : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
    simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, neg_zero, add_zero,
      Real.exp_zero, pow_zero, mul_one, div_self hch]
    exact le_refl _
  | succ r ih =>
    have hrm : r + m < N := by omega
    have hih := ih (by omega) hrm
    have hstep : (((N - (r + 1)).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)
        = (1 - (m : ℝ) / ((N - r : ℕ) : ℝ)) * ((((N - r).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
      have h1 : (((N - r : ℕ) : ℝ)) * (((N - (r + 1)).choose m : ℕ) : ℝ)
          = ((N - r - m : ℕ) : ℝ) * (((N - r).choose m : ℕ) : ℝ) := by
        have hnat : (N - r) * (N - r - 1).choose m = (N - r - m) * (N - r).choose m := by
          have ha := Nat.choose_mul_factorial_mul_factorial (show m ≤ N - r - 1 by omega)
          have hb := Nat.choose_mul_factorial_mul_factorial (show m ≤ N - r by omega)
          have hfac1 : (N - r) * (N - r - 1).factorial = (N - r).factorial :=
            Nat.mul_factorial_pred (show N - r ≠ 0 by omega)
          have hfac2 : (N - r - m) * (N - r - 1 - m).factorial = (N - r - m).factorial := by
            have hsub : N - r - 1 - m = N - r - m - 1 := by omega
            rw [hsub]; exact Nat.mul_factorial_pred (show N - r - m ≠ 0 by omega)
          have hmul : ((N - r) * (N - r - 1).choose m) * (m.factorial * (N - r - 1 - m).factorial)
              = ((N - r - m) * (N - r).choose m) * (m.factorial * (N - r - 1 - m).factorial) := by
            calc ((N - r) * (N - r - 1).choose m) * (m.factorial * (N - r - 1 - m).factorial)
                = (N - r) * ((N - r - 1).choose m * m.factorial * (N - r - 1 - m).factorial) := by ring
              _ = (N - r) * (N - r - 1).factorial := by rw [ha]
              _ = (N - r).factorial := hfac1
              _ = (N - r).choose m * m.factorial * (N - r - m).factorial := hb.symm
              _ = (N - r).choose m * m.factorial * ((N - r - m) * (N - r - 1 - m).factorial) := by rw [← hfac2]
              _ = ((N - r - m) * (N - r).choose m) * (m.factorial * (N - r - 1 - m).factorial) := by ring
          exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos _)) hmul
        have hrw : N - (r + 1) = N - r - 1 := by omega
        rw [hrw]; exact_mod_cast hnat
      have hNr_pos : (0 : ℝ) < ((N - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hchN_ne : ((N.choose m : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
      have hsub_cast : ((N - r - m : ℕ) : ℝ) = ((N - r : ℕ) : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
      rw [show (((N - (r + 1)).choose m : ℕ) : ℝ) = ((N - r - m : ℕ) : ℝ) * (((N - r).choose m : ℕ) : ℝ) / ((N - r : ℕ) : ℝ)
            from eq_div_of_mul_eq hNr_pos.ne' (by linarith only [h1]), hsub_cast]
      field_simp [hNr_pos.ne', hchN_ne]
    have hfac_step : 1 - (m : ℝ) / ((N - r : ℕ) : ℝ)
        ≤ Real.exp (-(p * (r : ℝ) / ((1 - p) * (N : ℝ))) + 2 / ((1 - p) * (N : ℝ))) * (1 - p) := by
      have hNr_pos : (0 : ℝ) < ((N - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNr_le : ((N - r : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N r
      have hNr_ge : (N : ℝ) / 2 ≤ ((N - r : ℕ) : ℝ) := by
        have hnat : N ≤ 2 * (N - r) := by omega
        have hR : (N : ℝ) ≤ 2 * ((N - r : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      have hNr_cast : ((N - r : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
      have hdiv_ge : (m : ℝ) / ((N - r : ℕ) : ℝ) - p ≥ (p * (r : ℝ) - 1) / ((N - r : ℕ) : ℝ) := by
        rw [ge_iff_le, div_le_iff₀ hNr_pos, sub_mul, div_mul_cancel₀ _ hNr_pos.ne', hNr_cast]
        linarith only [hm_ge]
      have hratio : (1 - (m : ℝ) / ((N - r : ℕ) : ℝ)) / (1 - p)
          ≤ 1 - (p * (r : ℝ)) / ((1 - p) * ((N - r : ℕ) : ℝ)) + 1 / ((1 - p) * ((N - r : ℕ) : ℝ)) := by
        rw [div_le_iff₀ h1p]
        have hrw : (1 - (p * (r : ℝ)) / ((1 - p) * ((N - r : ℕ) : ℝ)) + 1 / ((1 - p) * ((N - r : ℕ) : ℝ))) * (1 - p)
            = (1 - p) - (p * (r : ℝ) - 1) / ((N - r : ℕ) : ℝ) := by field_simp [h1p.ne', hNr_pos.ne']; ring
        rw [hrw]; linarith only [hdiv_ge]
      have hterm1 : p * (r : ℝ) / ((1 - p) * (N : ℝ)) ≤ p * (r : ℝ) / ((1 - p) * ((N - r : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hNr_le h1p.le)
      have hterm2 : 1 / ((1 - p) * ((N - r : ℕ) : ℝ)) ≤ 2 / ((1 - p) * (N : ℝ)) := by
        have h1 := one_div_le_one_div_of_le (show 0 < (1 - p) * ((N : ℝ) / 2) by positivity)
          (mul_le_mul_of_nonneg_left hNr_ge h1p.le)
        have hrw : 1 / ((1 - p) * ((N : ℝ) / 2)) = 2 / ((1 - p) * (N : ℝ)) := by field_simp [h1p.ne', hN_pos.ne']
        linarith only [h1, hrw]
      have hcomb : (1 - (m : ℝ) / ((N - r : ℕ) : ℝ)) / (1 - p)
          ≤ 1 + (-(p * (r : ℝ) / ((1 - p) * (N : ℝ))) + 2 / ((1 - p) * (N : ℝ))) := by
        linarith only [hratio, hterm1, hterm2]
      have h1 := (div_le_iff₀ h1p).mp hcomb
      exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(p * (r : ℝ) / ((1 - p) * (N : ℝ))) + 2 / ((1 - p) * (N : ℝ)))]) h1p.le)
    rw [hstep]
    have h1 := mul_le_mul hfac_step hih (by positivity) (by positivity)
    refine le_trans h1 (le_of_eq ?_)
    have hrearr : Real.exp (-(p * (r : ℝ) / ((1 - p) * (N : ℝ))) + 2 / ((1 - p) * (N : ℝ))) * (1 - p)
          * (Real.exp (-(p * (r : ℝ) * ((r : ℝ) - 1) / (2 * (1 - p) * (N : ℝ))) + 2 * (r : ℝ) / ((1 - p) * (N : ℝ))) * (1 - p) ^ r)
        = (Real.exp (-(p * (r : ℝ) / ((1 - p) * (N : ℝ))) + 2 / ((1 - p) * (N : ℝ)))
            * Real.exp (-(p * (r : ℝ) * ((r : ℝ) - 1) / (2 * (1 - p) * (N : ℝ))) + 2 * (r : ℝ) / ((1 - p) * (N : ℝ))))
          * ((1 - p) * (1 - p) ^ r) := by ring
    rw [hrearr, ← Real.exp_add, ← pow_succ']
    congr 2; push_cast; field_simp [h1p.ne', hN_pos.ne']; ring

/-- Exact lower bound on `equitableMonoPairs n k`: `n² / (2 k) - n / 2 ≤ equitableMonoPairs n k`. -/
theorem equitableMonoPairs_ge_ns_sub {n k : ℕ} (hk : 1 ≤ k) :
    (n : ℝ) ^ 2 / (2 * (k : ℝ)) - (n : ℝ) / 2 ≤ (equitableMonoPairs n k : ℝ) := by
  let σ₀ : Fin n → Fin k := fun v => ⟨v.val % k, Nat.mod_lt _ hk⟩
  have hσ₀_eq : σ₀ ∈ equitableColorings n k := by
    rw [equitableColorings, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun c => ?_⟩
    have hcard : (colorClassFinset σ₀ c).card = n / k + if c.val < n % k then 1 else 0 := by
      have hbij : (colorClassFinset σ₀ c).card = (Finset.range (n / k + if c.val < n % k then 1 else 0)).card := by
        refine Finset.card_bij (fun v _ => v.val / k) ?_ ?_ ?_
        · intro v hv
          have hmod : v.val % k = c.val := congrArg Fin.val (Finset.mem_filter.mp hv).2
          rw [Finset.mem_range]
          have hdiv := Nat.div_add_mod v.val k
          have hndiv := Nat.div_add_mod n k
          have hvlt : v.val < n := v.isLt
          split_ifs with hlt
          · by_contra hge; push Not at hge
            have h1 : k * (n / k + 1) ≤ k * (v.val / k) := Nat.mul_le_mul_left k hge
            have h2 : k * (n / k + 1) = k * (n / k) + k := by ring
            have h3 : n % k < k := Nat.mod_lt n hk
            omega
          · by_contra hge; push Not at hge
            have h1 : k * (n / k) ≤ k * (v.val / k) := Nat.mul_le_mul_left k hge
            omega
        · intro v₁ hv₁ v₂ hv₂ heq
          have hm1 : v₁.val % k = c.val := congrArg Fin.val (Finset.mem_filter.mp hv₁).2
          have hm2 : v₂.val % k = c.val := congrArg Fin.val (Finset.mem_filter.mp hv₂).2
          have h1 := Nat.div_add_mod v₁.val k
          have h2 := Nat.div_add_mod v₂.val k
          have heq' : k * (v₁.val / k) = k * (v₂.val / k) := congrArg (k * ·) heq
          exact Fin.ext (by omega)
        · intro q hq
          rw [Finset.mem_range] at hq
          have hlt_n : k * q + c.val < n := by
            have hndiv := Nat.div_add_mod n k
            split_ifs at hq with hlt
            · have : k * q ≤ k * (n / k) := Nat.mul_le_mul_left k (by omega); omega
            · have h1 : k * (q + 1) ≤ k * (n / k) := Nat.mul_le_mul_left k (by omega)
              have h2 : k * (q + 1) = k * q + k := by ring
              have hc : c.val < k := c.isLt; omega
          refine ⟨⟨k * q + c.val, hlt_n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, ?_⟩
          · dsimp only [σ₀]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
          · simp only [Nat.mul_add_div hk, Nat.div_eq_of_lt c.isLt, add_zero]
      rw [hbij, Finset.card_range]
    rw [hcard]; split_ifs <;> omega
  have hcard_eq : (monoEdges σ₀).card = equitableMonoPairs n k := card_monoEdges_of_equitable hk hσ₀_eq
  rw [← hcard_eq, card_monoEdges]
  have hsum_a : ∑ c : Fin k, ((colorClassFinset σ₀ c).card : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_card_colorClassFinset σ₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hchoose : ∑ c : Fin k, (((colorClassFinset σ₀ c).card.choose 2 : ℕ) : ℝ)
      = (1 / 2 : ℝ) * ∑ c : Fin k, ((colorClassFinset σ₀ c).card : ℝ) ^ 2 - (n : ℝ) / 2 := by
    have hpt : ∀ c : Fin k, (((colorClassFinset σ₀ c).card.choose 2 : ℕ) : ℝ)
        = (1 / 2 : ℝ) * ((colorClassFinset σ₀ c).card : ℝ) ^ 2 - (1 / 2 : ℝ) * ((colorClassFinset σ₀ c).card : ℝ) := by
      intro c; rw [choose_two_cast]; ring
    rw [Finset.sum_congr rfl fun c _ => hpt c, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_a]; ring
  have hcs : (n : ℝ) ^ 2 / (k : ℝ) ≤ ∑ c : Fin k, ((colorClassFinset σ₀ c).card : ℝ) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun _ => (1 : ℝ)) (fun c => ((colorClassFinset σ₀ c).card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    rw [hsum_a] at h1
    exact (div_le_iff₀' hk_pos).mpr h1
  push_cast; rw [hchoose]; linarith only [hcs, show (n : ℝ) ^ 2 / (2 * (k : ℝ)) = (1 / 2 : ℝ) * ((n : ℝ) ^ 2 / (k : ℝ)) by ring]

/-- For any coloring `σ : Fin n → Fin k` (`1 ≤ k`), the excess monochromatic pairs satisfy
`((monoEdges σ).card - equitableMonoPairs n k : ℝ) ≤ (1 / 2) * ∑ c, ((colorClassFinset σ c).card - n / k)²`. -/
theorem monoEdges_card_sub_equitable_le_half_L2 {n k : ℕ} (hk : 1 ≤ k) (σ : Fin n → Fin k) :
    (((monoEdges σ).card - equitableMonoPairs n k : ℕ) : ℝ)
      ≤ (1 / 2 : ℝ) * ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 := by
  have hge := equitableMonoPairs_le_card_monoEdges (n := n) (k := k) hk σ
  rw [Nat.cast_sub hge]
  have hF_eq : ((monoEdges σ).card : ℝ)
      = (1 / 2 : ℝ) * ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
        + ((n : ℝ) ^ 2 / (2 * (k : ℝ)) - (n : ℝ) / 2) := by
    rw [card_monoEdges]
    have hsum_a : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by
      exact_mod_cast sum_card_colorClassFinset σ
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hchoose : ∑ c : Fin k, (((colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
        = (1 / 2 : ℝ) * ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2 - (n : ℝ) / 2 := by
      have hpt : ∀ c : Fin k, (((colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
          = (1 / 2 : ℝ) * ((colorClassFinset σ c).card : ℝ) ^ 2 - (1 / 2 : ℝ) * ((colorClassFinset σ c).card : ℝ) := by
        intro c; rw [choose_two_cast]; ring
      rw [Finset.sum_congr rfl fun c _ => hpt c, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_a]; ring
    have hexp : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
        = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) ^ 2 / (k : ℝ) := by
      have hpt : ∀ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
          = ((colorClassFinset σ c).card : ℝ) ^ 2 - 2 * ((n : ℝ) / (k : ℝ)) * ((colorClassFinset σ c).card : ℝ)
            + ((n : ℝ) / (k : ℝ)) ^ 2 := fun c => by ring
      rw [Finset.sum_congr rfl fun c _ => hpt c, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum_a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hk_pos.ne']; ring
    push_cast; rw [hchoose, hexp]; ring
  linarith only [hF_eq, equitableMonoPairs_ge_ns_sub (n := n) hk]

set_option maxHeartbeats 800000 in
/-- **UNIFORM UNIT-EDGE LINEARIZATION FOR `log E_{G(n, M)}[Z_all]`:**
Across the full density range `n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n`, for any
`ω(n) → ∞` with `ω(n) ≤ log n`, any `ω₀(n) → ∞` with `ω₀ ≤ ω`, and any near-threshold `k(n)`,
uniformly over all `M` with `|M - p n * C(n, 2)| ≤ ω₀ n * √(p n (1 - p n) C(n, 2))`:
`log E_{G(n, M)}[Z_all] - log E_{G(n, m)}[Z_all] = -(F_bal / ((1 - p) N)) * (M - m) + O(ω₀² / log n + k^{-ε/32})`,
together with `σ_edge / ((n / k) * √p / √2) = 1 + O(1 / log n)` and `σ_edge ≥ (1/10) (log n)^{3/2}`. -/
theorem log_Z_all_unit_edge_linearization {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω ω₀ : ℕ → ℝ) (k : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hω₀_top : Tendsto ω₀ atTop atTop)
    (hω₀_le_ω : ∀ n, ω₀ n ≤ ω n)
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let s : ℝ := (n : ℝ) / (k n : ℝ)
      let F_bal := equitableMonoPairs n (k n)
      let σ_e := sigma_edge n (p n) (k n)
      10000 ≤ n ∧ 1 ≤ k n ∧ k n ≤ n ∧ (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k n : ℝ) ∧
      (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s ∧
      (1 / 2 : ℝ) * Real.log (n : ℝ) / (2 * p n) ≤ s ∧
      s ≤ 3 * Real.log (n : ℝ) / p n ∧
      (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ σ_e ∧
      |σ_e / (s * Real.sqrt (p n) / Real.sqrt 2) - 1| ≤ 10 / Real.log (n : ℝ) ∧
      (∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        |Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
          + ((F_bal : ℝ) / ((1 - p n) * (n.choose 2 : ℝ))) * ((M : ℝ) - (m : ℝ))|
          ≤ 1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) := by
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev, hp_lo, hp_hi,
    hω_top.eventually_ge_atTop 4, hω_ub, hω₀_top.eventually_ge_atTop 4, hk_lo, hk_hi] with
    n hn hlog hn001 hlog2r hplo hphi hω4 hωhi hω₀4 hkl hkh
  set N := n.choose 2
  set m := Nat.floor (p n * (N : ℝ))
  set s : ℝ := (n : ℝ) / (k n : ℝ)
  set F_bal := equitableMonoPairs n (k n)
  set σ_e := sigma_edge n (p n) (k n)
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hn_pos]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
  have hp_le2 : p n ≤ 2 / Real.log (n : ℝ) := le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hp_le14 : p n ≤ 1 / 4 := le_trans hp_le2 (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
  have h1p : (3 / 4 : ℝ) ≤ 1 - p n := by linarith only [hp_le14]
  have hω₀_le : ω₀ n ≤ ω n := hω₀_le_ω n
  have hω₀_log : ω₀ n ≤ Real.log (n : ℝ) := le_trans hω₀_le hωhi
  have hpN_ge : 16 * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by
    have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) ≤ p n * (N : ℝ) :=
      mul_le_mul hplo hN_ge (by positivity) hp_pos.le
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
    have h43 : (64 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
      have := le_trans (show (64 : ℝ) ≤ (10 : ℝ) ^ 6 by norm_num) hn001
      exact le_trans this (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
    have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
        = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
    rw [hrw] at h1; nlinarith only [h1, h43, sq_nonneg (Real.log (n : ℝ))]
  -- Window bounds for ANY `M` with `|M - p N| ≤ ω n * σ`:
  have hwin_sm : ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ (1 / 4 : ℝ) * (p n * (N : ℝ)) ∧
      ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) / (N : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
    have hsq1 : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ Real.sqrt (p n * (N : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
    have h1 : ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ (1 / 4 : ℝ) * (p n * (N : ℝ)) := by
      have ha : 4 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith only [hpN_ge]
      have hb := mul_le_mul hωhi hsq1 (Real.sqrt_nonneg _) hlogn_pos.le
      have hc := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (p n * (N : ℝ)) by linarith only [ha])
        (Real.sqrt_nonneg (p n * (N : ℝ)))
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hc
      linarith only [hb, hc]
    have h2 : ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) / (N : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
      have hsqN : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]; refine ⟨hn_pos.le, ?_⟩
        have hp1m : p n * (1 - p n) ≤ 1 := by nlinarith only [hp_pos, hp_le14]
        nlinarith only [hN_le, hp1m, hN_pos, hn_pos]
      have hnum : ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ Real.log (n : ℝ) * (n : ℝ) :=
        mul_le_mul hωhi hsqN (Real.sqrt_nonneg _) hlogn_pos.le
      have hdiv : ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) / (N : ℝ) ≤ 4 * Real.log (n : ℝ) / (n : ℝ) := by
        have ha := div_le_div₀ (by positivity) hnum (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
        have hrw : Real.log (n : ℝ) * (n : ℝ) / ((n : ℝ) ^ 2 / 4) = 4 * Real.log (n : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
        linarith only [ha, hrw]
      have hε_n : 4 * Real.log (n : ℝ) / (n : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hlogn_pos]
        have hlog_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog
        have hε_ge : (10 : ℝ) ^ 6 / Real.log (n : ℝ) ≤ ε := by
          have ha : (10 : ℝ) ^ 12 ≤ ε ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp hlog_ε]
          rw [div_le_iff₀ hlogn_pos]; nlinarith only [ha, hε0, hlogn12]
        have hlog3_le_n : 8 * (Real.log (n : ℝ)) ^ 3 ≤ (10 : ℝ) ^ 6 * (n : ℝ) := by
          have ha : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlogn12]
          have hpow : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
            have := pow_le_pow_left₀ hlogn_pos.le ha 3
            rwa [← Real.rpow_natCast ((n : ℝ) ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul hn_pos.le,
              show (1 / 1000 : ℝ) * (3 : ℕ) = 3 / 1000 by norm_num] at this
          have hle_n : (n : ℝ) ^ (3 / 1000 : ℝ) ≤ (n : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (n : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
          linarith only [hpow, hle_n, hn_pos]
        have hm := mul_le_mul_of_nonneg_right hε_ge hn_pos.le
        have h3 := (le_div_iff₀ hlogn_pos).mpr (by linarith only [hlog3_le_n] : 8 * (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) ≤ (10 : ℝ) ^ 6 * (n : ℝ))
        have hrw : (10 : ℝ) ^ 6 * (n : ℝ) / Real.log (n : ℝ) = (10 : ℝ) ^ 6 / Real.log (n : ℝ) * (n : ℝ) := by ring
        nlinarith only [hm, h3, hrw]
      exact le_trans hdiv hε_n
    exact ⟨h1, h2⟩
  -- Helper: for any `M` in the `ω`-window, `near_threshold_second_moment_single` applies to `(M, k n)`!
  have hM_sm : ∀ M : ℕ, M ≤ N →
      |(M : ℝ) - p n * (N : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) →
      let p_M : ℝ := (M : ℝ) / (N : ℝ)
      let q_M : ℝ := -Real.log (1 - p_M)
      let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_M)
      let L2_cap : ℝ := 2 * (k n : ℝ) / q_M
      1 ≤ M ∧ M < N ∧ (1 / 2 : ℝ) * p n ≤ p_M ∧ p_M ≤ (2 - ε / 2) / Real.log (n : ℝ) ∧
      |q_M * s - 2 * Real.log (k n : ℝ)| ≤ 1 / 100 ∧
      (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k n : ℝ) ∧
      0 < gnmExp n M (fun G => Z_tame G (k n) t_cap L2_cap) ∧
      (gnmExp n M (fun G => Z_all G (k n)) - gnmExp n M (fun G => Z_tame G (k n) t_cap L2_cap))
        / gnmExp n M (fun G => Z_tame G (k n) t_cap L2_cap) ≤ 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) := by
    intro M hM_le hM_win
    have hM_ab := abs_le.mp hM_win
    have hpM_ge : (1 / 2 : ℝ) * p n ≤ (M : ℝ) / (N : ℝ) := by
      have h1 : (3 / 4 : ℝ) * (p n * (N : ℝ)) ≤ (M : ℝ) := by linarith only [hM_ab.1, hwin_sm.1]
      have h2 : (3 / 4 : ℝ) * p n ≤ (M : ℝ) / (N : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith only [h1])
      linarith only [h2, hp_pos]
    have hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (N : ℝ) := by
      nlinarith only [hpM_ge, hplo]
    have hpM_hi : (M : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
      have h1 : (M : ℝ) / (N : ℝ) ≤ p n + ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) / (N : ℝ) := by
        rw [div_le_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne']; linarith only [hM_ab.2]
      linarith only [h1, hphi, hwin_sm.2, show (2 - ε) / Real.log (n : ℝ) + (ε / 2) / Real.log (n : ℝ) = (2 - ε / 2) / Real.log (n : ℝ) by ring]
    have hM1 : 1 ≤ M := by
      have h1 := mul_le_mul_of_nonneg_right hpM_lo hN_pos.le
      rw [div_mul_cancel₀ _ hN_pos.ne'] at h1
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 by positivity)
      have hrw : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
          = ((n : ℝ) ^ (4 / 3 : ℝ) / 8) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
      rw [hrw] at h2; exact_mod_cast (show (1 : ℝ) ≤ (M : ℝ) by nlinarith only [h1, h2, h43, hlogn12])
    have hM_lt : M < N := by
      have h1 : (M : ℝ) / (N : ℝ) < 1 := lt_of_le_of_lt hpM_hi (by rw [div_lt_one hlogn_pos]; linarith only [hlogn12, hε0])
      exact_mod_cast (div_lt_one hN_pos).mp h1
    have hMlo : M_minus n (p n) (ω n) ≤ M := by
      unfold M_minus
      by_cases hneg : p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ 0
      · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
      · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
    have hMhi : M ≤ M_plus n (p n) (ω n) := by
      unfold M_plus
      exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (N : ℝ) + ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
    have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
    have hMplus_le : M_plus n (p n) (ω n) ≤ n.choose 2 := min_le_right _ _
    have hK1 := K_gnm_monotone_m (by omega) hMlo hM_le hη1
    have hK2 := K_gnm_monotone_m (by omega) hMhi hMplus_le hη1
    have hsm := near_threshold_second_moment_single (k := k n) hε0 hε2 hn hM1 hM_lt hlog hn001 hlog2 hpM_lo hpM_hi hω4 hωhi
      (by omega) (le_trans (by exact_mod_cast (show k n - K_gnm n M (1 / ω n) ≤ k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
        (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1) (by positivity))))
    dsimp only at hsm
    exact ⟨hM1, hM_lt, hpM_ge, hpM_hi, hsm.1, hsm.2.2.1, hsm.2.2.2.1, hsm.2.2.2.2.1⟩
  -- Apply `hM_sm` at `m = ⌊p N⌋₊`:
  have hm_le : m ≤ N := Nat.floor_le_of_le (by nlinarith only [hp_le14, hN_pos])
  have hσ_ge1 : 1 ≤ Real.sqrt (p n * (1 - p n) * (N : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h1 : 16 * (Real.log (n : ℝ)) ^ 2 * (3 / 4 : ℝ) ≤ p n * (N : ℝ) * (1 - p n) :=
      mul_le_mul hpN_ge h1p (by norm_num) (by positivity)
    have hrw : p n * (N : ℝ) * (1 - p n) = p n * (1 - p n) * (N : ℝ) := by ring
    nlinarith only [h1, hrw, hlogn12]
  have hm_dev1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor
    · linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
    · linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]
  have hm_win : |(m : ℝ) - p n * (N : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) := by
    nlinarith only [hm_dev1, hσ_ge1, hω4]
  have hsm_m := hM_sm m hm_le hm_win
  dsimp only at hsm_m
  obtain ⟨hm1, hm_lt, hpm_ge, hpm_hi, hqm_qs, hk_n13, hEtm_pos, htm_gap⟩ := hsm_m
  have hk1 : 1 ≤ k n := by
    have : (1 : ℝ) ≤ (k n : ℝ) := le_trans (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)) hk_n13
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk1
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k n : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_n13; rwa [Real.log_rpow hn_pos] at h
  set p_m : ℝ := (m : ℝ) / (N : ℝ)
  set q_m : ℝ := -Real.log (1 - p_m)
  have hpm_nn : 0 ≤ p_m := by positivity
  have hpm_le_p : p_m ≤ p n := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
  have hqm_ge_p : p_m ≤ q_m := by
    dsimp only [q_m]; linarith only [log_one_sub_le (show p_m < 1 by linarith only [hpm_le_p, hp_le14])]
  have hqm_le_2p : q_m ≤ 2 * p n := by
    have hq := le_log_one_sub_quad hpm_nn (by linarith only [hpm_le_p, hp_le14])
    dsimp only [q_m]; nlinarith only [hq, hpm_nn, hpm_le_p, hp_le14, hp_pos]
  have hqm_le_3log : q_m ≤ 3 / Real.log (n : ℝ) := by
    have hq := le_log_one_sub_quad hpm_nn (by linarith only [hpm_le_p, hp_le14])
    have hsq : p_m ^ 2 ≤ 1 / Real.log (n : ℝ) := by
      have ha := pow_le_pow_left₀ hpm_nn (le_trans hpm_le_p hp_le2) 2
      have hb : (2 / Real.log (n : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]; nlinarith only [hlogn12]
      exact le_trans ha hb
    dsimp only [q_m]; linarith only [hq, hsq, le_trans hpm_le_p hp_le2, show 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 3 / Real.log (n : ℝ) by ring]
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hqs_ge_half : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_m * s := by
    linarith only [(abs_le.mp hqm_qs).1, hlogk_ge3, hlogn12]
  have hs_lo6 : (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have h1 := le_trans hqs_ge_half (mul_le_mul_of_nonneg_right hqm_le_3log hs_pos.le)
    have h2 := (le_div_iff₀ hlogn_pos).mp (by linarith only [h1, show 3 / Real.log (n : ℝ) * s = 3 * s / Real.log (n : ℝ) by ring] : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ 3 * s / Real.log (n : ℝ))
    nlinarith only [h2]
  have hkn : k n ≤ n := by
    have h1 : (1 : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
    exact_mod_cast (one_le_div hk_pos).mp h1
  have hlogk_le_n : Real.log (k n : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hs_lo_p : (1 / 2 : ℝ) * Real.log (n : ℝ) / (2 * p n) ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := le_trans hqs_ge_half (mul_le_mul_of_nonneg_right hqm_le_2p hs_pos.le)
    linarith only [h1, mul_comm (2 * p n) s]
  have hs_hi_p : s ≤ 3 * Real.log (n : ℝ) / p n := by
    have hpm_9 : (9 / 10 : ℝ) * p n ≤ p_m := by
      have h1 : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
      have h2 : (10 : ℝ) ≤ p n * (N : ℝ) := by nlinarith only [hpN_ge, hlogn12]
      rw [show p_m = (m : ℝ) / (N : ℝ) from rfl, le_div_iff₀ hN_pos]
      linarith only [h1, h2]
    have h1 : (9 / 10 : ℝ) * p n * s ≤ 2 * Real.log (n : ℝ) + 1 := by
      have ha := mul_le_mul_of_nonneg_right (le_trans hpm_9 hqm_ge_p) hs_pos.le
      linarith only [ha, (abs_le.mp hqm_qs).2, hlogk_le_n]
    rw [le_div_iff₀ hp_pos]; nlinarith only [h1, hlogn12]
  -- Compute exact ratio `σ_e / (s * √p / √2)` and lower bound `σ_e ≥ (1/10) (log n)^{3/2}`!
  have hFeq_lo : (n : ℝ) * (s - 1) / 2 ≤ (F_bal : ℝ) := by
    have hge_id := equitableMonoPairs_ge_ns_sub (n := n) hk1
    have hrw : (n : ℝ) * (s - 1) / 2 = (n : ℝ) ^ 2 / (2 * (k n : ℝ)) - (n : ℝ) / 2 := by dsimp only [s]; ring
    linarith only [hge_id, hrw]
  have hFeq_hi : (F_bal : ℝ) ≤ (n : ℝ) * (s + 1) / 2 := equitableMonoPairs_le_ns_half hk1
  have hσ_ratio : |σ_e / (s * Real.sqrt (p n) / Real.sqrt 2) - 1| ≤ 10 / Real.log (n : ℝ) := by
    have hden_pos : 0 < s * Real.sqrt (p n) / Real.sqrt 2 := by positivity
    have hσ_eq : σ_e / (s * Real.sqrt (p n) / Real.sqrt 2)
        = ((F_bal : ℝ) / ((n : ℝ) * s / 2)) * Real.sqrt (((n : ℝ) ^ 2 / 2) / ((1 - p n) * (N : ℝ))) := by
      dsimp only [σ_e, sigma_edge, F_bal, N]
      have hsq1 : Real.sqrt (p n / ((1 - p n) * (n.choose 2 : ℝ)))
          = Real.sqrt (p n) / Real.sqrt ((1 - p n) * (n.choose 2 : ℝ)) := Real.sqrt_div hp_pos.le _
      have hsq2 : Real.sqrt (((n : ℝ) ^ 2 / 2) / ((1 - p n) * (n.choose 2 : ℝ)))
          = ((n : ℝ) / Real.sqrt 2) / Real.sqrt ((1 - p n) * (n.choose 2 : ℝ)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
      rw [hsq1, hsq2]
      have hNpos' : (0 : ℝ) < (n.choose 2 : ℝ) := hN_pos
      field_simp [hn_pos.ne', hs_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne',
        (Real.sqrt_pos.mpr (show 0 < (1 - p n) * (n.choose 2 : ℝ) by positivity)).ne']
      rw [Real.sq_sqrt (by norm_num)]
    rw [hσ_eq]
    have hA_lo : 1 - 1 / Real.log (n : ℝ) ≤ (F_bal : ℝ) / ((n : ℝ) * s / 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hs_ge_log : Real.log (n : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
      have h1 : 1 / Real.log (n : ℝ) ≥ 1 / s := one_div_le_one_div_of_le hlogn_pos hs_ge_log
      have h2 : (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2) ≤ (n : ℝ) * (s - 1) / 2 := by
        have h3 : (1 - 1 / s) * ((n : ℝ) * s / 2) = (n : ℝ) * (s - 1) / 2 := by field_simp [hs_pos.ne']
        have hm := mul_le_mul_of_nonneg_right (show 1 - 1 / Real.log (n : ℝ) ≤ 1 - 1 / s by linarith only [h1]) (show 0 ≤ (n : ℝ) * s / 2 by positivity)
        linarith only [hm, h3]
      linarith only [h2, hFeq_lo]
    have hA_hi : (F_bal : ℝ) / ((n : ℝ) * s / 2) ≤ 1 + 1 / Real.log (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hs_ge_log : Real.log (n : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
      have h1 : 1 / s ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlogn_pos hs_ge_log
      have h2 : (n : ℝ) * (s + 1) / 2 ≤ (1 + 1 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2) := by
        have h3 : (1 + 1 / s) * ((n : ℝ) * s / 2) = (n : ℝ) * (s + 1) / 2 := by field_simp [hs_pos.ne']
        have hm := mul_le_mul_of_nonneg_right (show 1 + 1 / s ≤ 1 + 1 / Real.log (n : ℝ) by linarith only [h1]) (show 0 ≤ (n : ℝ) * s / 2 by positivity)
        linarith only [hm, h3]
      linarith only [h2, hFeq_hi]
    have hB_lo : 1 ≤ Real.sqrt (((n : ℝ) ^ 2 / 2) / ((1 - p n) * (N : ℝ))) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div (by positivity)]
      nlinarith only [hN_le, hp_pos, hN_pos]
    have hB_hi : Real.sqrt (((n : ℝ) ^ 2 / 2) / ((1 - p n) * (N : ℝ))) ≤ 1 + 4 / Real.log (n : ℝ) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hN_lo' : (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]
        have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
        have h1 : 1 / (n : ℝ) ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlogn_pos hlog_n
        have h2 : (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ (1 - 1 / (n : ℝ)) * ((n : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
        have hrw : (1 - 1 / (n : ℝ)) * ((n : ℝ) ^ 2 / 2) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by field_simp [hn_pos.ne']
        linarith only [h2, hrw]
      have h1m : (1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ (1 - p n) * (N : ℝ) := by
        have ha : 1 - 2 / Real.log (n : ℝ) ≤ 1 - p n := by linarith only [hp_le2]
        have h12 : 0 ≤ 1 - 2 / Real.log (n : ℝ) := by
          have : 2 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
          linarith only [this]
        have h11 : 0 ≤ (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) := by
          have : 1 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
          exact mul_nonneg (by linarith only [this]) (by positivity)
        have hb := mul_le_mul ha hN_lo' h11 (by linarith only [hp_le14])
        linarith only [hb, show (1 - 2 / Real.log (n : ℝ)) * ((1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2))
          = (1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) by ring]
      have hsq_ge : 1 ≤ (1 + 4 / Real.log (n : ℝ)) ^ 2 * ((1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ))) := by
        set u := 1 / Real.log (n : ℝ)
        have hu_pos : 0 < u := one_div_pos.mpr hlogn_pos
        have hu_sm : u ≤ 1 / 100 := by
          dsimp only [u]; rw [one_div_le_one_div hlogn_pos (by norm_num)]; linarith only [hlogn12]
        have hrw : (1 + 4 * u) ^ 2 * ((1 - 2 * u) * (1 - u)) - 1
            = u * (5 - 6 * u - 32 * u ^ 2 + 32 * u ^ 3) := by ring
        have hpos : 0 ≤ 5 - 6 * u - 32 * u ^ 2 + 32 * u ^ 3 := by nlinarith only [hu_pos, hu_sm]
        have hmul : 0 ≤ u * (5 - 6 * u - 32 * u ^ 2 + 32 * u ^ 3) := mul_nonneg hu_pos.le hpos
        have hu4 : 4 / Real.log (n : ℝ) = 4 * u := by dsimp only [u]; ring
        have hu2 : 2 / Real.log (n : ℝ) = 2 * u := by dsimp only [u]; ring
        rw [hu4, hu2]; linarith only [hrw, hmul]
      have hm1 := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 + 4 / Real.log (n : ℝ)))
      have hm2 := mul_le_mul_of_nonneg_right hsq_ge (show 0 ≤ (n : ℝ) ^ 2 / 2 by positivity)
      linarith only [hm1, hm2, show (1 + 4 / Real.log (n : ℝ)) ^ 2 * ((1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2))
        = (1 + 4 / Real.log (n : ℝ)) ^ 2 * ((1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ))) * ((n : ℝ) ^ 2 / 2) by ring]
    have hinv10 : 1 / Real.log (n : ℝ) ≤ 1 / 10 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
    rw [abs_le]; constructor
    · have h1 := mul_le_mul hA_lo hB_lo (by norm_num) (by positivity)
      linarith only [h1, show 10 / Real.log (n : ℝ) - 1 / Real.log (n : ℝ) = 9 / Real.log (n : ℝ) by ring,
        show (0 : ℝ) ≤ 9 / Real.log (n : ℝ) by positivity]
    · have h1 := mul_le_mul hA_hi hB_hi (by positivity) (by positivity)
      have hsq : (1 / Real.log (n : ℝ)) * (4 / Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
        have : 4 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
        nlinarith only [this, one_div_pos.mpr hlogn_pos]
      linarith only [h1, hsq, show (1 + 1 / Real.log (n : ℝ)) * (1 + 4 / Real.log (n : ℝ))
        = 1 + 5 / Real.log (n : ℝ) + (1 / Real.log (n : ℝ)) * (4 / Real.log (n : ℝ)) by ring,
        show 5 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 6 / Real.log (n : ℝ) by ring,
        show 10 / Real.log (n : ℝ) - 6 / Real.log (n : ℝ) = 4 / Real.log (n : ℝ) by ring,
        show (0 : ℝ) ≤ 4 / Real.log (n : ℝ) by positivity]
  have hσ_lo : (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ σ_e := by
    have hsqrtp_le : Real.sqrt (p n) ≤ Real.sqrt 2 / Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_div (by norm_num)]; exact Real.sqrt_le_sqrt hp_le2
    have hqm_le_11p : q_m ≤ (11 / 10 : ℝ) * p n := by
      have hq := le_log_one_sub_quad hpm_nn (by linarith only [hpm_le_p, hp_le14])
      have hp10 : p n ≤ 1 / 10 := le_trans hp_le2 (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
      dsimp only [q_m]; nlinarith only [hq, hpm_nn, hpm_le_p, hp10, hp_pos]
    have hs_lo_sharp : (3 / 5 : ℝ) * Real.log (n : ℝ) / ((11 / 10 : ℝ) * p n) ≤ s := by
      have h1 : (3 / 5 : ℝ) * Real.log (n : ℝ) ≤ q_m * s := by linarith only [(abs_le.mp hqm_qs).1, hlogk_ge3, hlogn12]
      rw [div_le_iff₀ (by positivity)]
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_right hqm_le_11p hs_pos.le)
      linarith only [h2, mul_comm ((11 / 10 : ℝ) * p n) s]
    have hsp_sharp : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt 2 ≤ s * Real.sqrt (p n) := by
      have hm := mul_le_mul_of_nonneg_right hs_lo_sharp (Real.sqrt_nonneg (p n))
      have hrw : (3 / 5 : ℝ) * Real.log (n : ℝ) / ((11 / 10 : ℝ) * p n) * Real.sqrt (p n)
          = (6 / 11 : ℝ) * Real.log (n : ℝ) / Real.sqrt (p n) := by
        have hsq : Real.sqrt (p n) * Real.sqrt (p n) = p n := Real.mul_self_sqrt hp_pos.le
        field_simp [hp_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']; linarith [hsq]
      have h1' : (6 / 11 : ℝ) * Real.log (n : ℝ) / (Real.sqrt 2 / Real.sqrt (Real.log (n : ℝ)))
          ≤ (6 / 11 : ℝ) * Real.log (n : ℝ) / Real.sqrt (p n) :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hp_pos) hsqrtp_le
      have hrw2 : (6 / 11 : ℝ) * Real.log (n : ℝ) / (Real.sqrt 2 / Real.sqrt (Real.log (n : ℝ)))
          = (6 / 11 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt 2 := by
        have h32 : Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) = (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]; conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (n : ℝ))]
          rw [← Real.rpow_add hlogn_pos]; norm_num
        field_simp [(Real.sqrt_pos.mpr hlogn_pos).ne', (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne']
        linarith only [h32]
      have hge : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt 2
          ≤ (6 / 11 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt 2 :=
        div_le_div_of_nonneg_right (by nlinarith [Real.rpow_pos_of_pos hlogn_pos (3 / 2 : ℝ)]) (by positivity)
      linarith only [hm, hrw, h1', hrw2, hge]
    have h910 : (9 / 10 : ℝ) * (s * Real.sqrt (p n) / Real.sqrt 2) ≤ σ_e := by
      have h10 : 10 / Real.log (n : ℝ) ≤ 1 / 10 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      have hlo := (abs_le.mp hσ_ratio).1
      have hge910 : (9 / 10 : ℝ) ≤ σ_e / (s * Real.sqrt (p n) / Real.sqrt 2) := by linarith only [hlo, h10]
      exact (le_div_iff₀ (show 0 < s * Real.sqrt (p n) / Real.sqrt 2 by positivity)).mp hge910
    have hdiv := div_le_div_of_nonneg_right hsp_sharp (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).le
    have hrw : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt 2 / Real.sqrt 2
        = (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [(Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne']; linarith [h2]
    nlinarith only [h910, hdiv, hrw, Real.rpow_pos_of_pos hlogn_pos (3 / 2 : ℝ)]
  refine ⟨hn, hk1, hkn, hk_n13, hs_lo6, hs_lo_p, hs_hi_p, hσ_lo, hσ_ratio, ?_⟩
  -- Finally prove uniform unit-edge linearization on `|M - p N| ≤ ω₀ σ`!
  intro M hM_le hM_win₀
  have hM_win : |(M : ℝ) - p n * (N : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) :=
    le_trans hM_win₀ (mul_le_mul_of_nonneg_right hω₀_le (Real.sqrt_nonneg _))
  have hsm_M := hM_sm M hM_le hM_win
  dsimp only at hsm_M
  obtain ⟨hM1, hM_lt, hpM_ge, hpM_hi, hqM_qs, _, hEtM_pos, htM_gap⟩ := hsm_M
  set σ := Real.sqrt (p n * (1 - p n) * (N : ℝ))
  set ΔM := ω₀ n * σ
  have hΔM_pos : 0 < ΔM := mul_pos (by linarith only [hω₀4]) (by linarith only [hσ_ge1])
  have hm_dev_Δ : |(m : ℝ) - p n * (N : ℝ)| ≤ ΔM := by nlinarith only [hm_dev1, hσ_ge1, hω₀4]
  have hM_sub_m : |(M : ℝ) - (m : ℝ)| ≤ 2 * ΔM := by
    have h := abs_sub ((M : ℝ) - p n * (N : ℝ)) ((m : ℝ) - p n * (N : ℝ))
    have hrw : (M : ℝ) - p n * (N : ℝ) - ((m : ℝ) - p n * (N : ℝ)) = (M : ℝ) - (m : ℝ) := by ring
    rw [hrw] at h; linarith only [h, hM_win₀, hm_dev_Δ]
  have hΔM_N8 : ΔM ≤ (N : ℝ) / 8 := by
    have h1 : ΔM ≤ (1 / 4 : ℝ) * (p n * (N : ℝ)) := le_trans (mul_le_mul_of_nonneg_right hω₀_le (Real.sqrt_nonneg _)) hwin_sm.1
    nlinarith only [h1, hp_le14, hN_pos]
  have hm_N2 : (m : ℝ) ≤ (N : ℝ) / 2 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
  have hM_N2 : (M : ℝ) ≤ (N : ℝ) / 2 := by
    have h1 : (M : ℝ) ≤ p n * (N : ℝ) + ΔM := by linarith only [(abs_le.mp hM_win₀).2]
    nlinarith only [h1, hΔM_N8, hp_le14, hN_pos]
  set E_lin : ℝ := 1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ)
  have hlin_pt : ∀ (q_val : ℝ) (σ_col : Fin n → Fin (k n)),
      (1 / 2 : ℝ) * p n ≤ q_val →
      σ_col ∈ tameColorings n (k n) (Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_val)) (2 * (k n : ℝ) / q_val) →
      |Real.log ((((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
        - Real.log ((((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
        + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ E_lin := by
    intro q_val σ_col hq_ge hσ_mem
    have hq_pos : 0 < q_val := lt_of_lt_of_le (by positivity) hq_ge
    have hL2 := (Finset.mem_filter.mp hσ_mem).2.2
    have hF_ge : F_bal ≤ (monoEdges σ_col).card := equitableMonoPairs_le_card_monoEdges hk1 σ_col
    have hF_diff : (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) ≤ (k n : ℝ) / q_val := by
      have h1 := monoEdges_card_sub_equitable_le_half_L2 hk1 σ_col
      linarith only [h1, hL2, show (1 / 2 : ℝ) * (2 * (k n : ℝ) / q_val) = (k n : ℝ) / q_val by ring]
    have hF_ub : ((monoEdges σ_col).card : ℝ) ≤ (n : ℝ) * s := by
      have h1 : ((monoEdges σ_col).card : ℝ) ≤ (F_bal : ℝ) + (k n : ℝ) / q_val := by
        have := Nat.cast_sub (R := ℝ) hF_ge; linarith only [this, hF_diff]
      have hkq_le : (k n : ℝ) / q_val ≤ (n : ℝ) * s / 4 := by
        have hkn_le : (k n : ℝ) / (n : ℝ) ≤ 4 * p n / Real.log (n : ℝ) := by
          rw [div_le_div_iff₀ hn_pos hlogn_pos]
          have h1' := (div_le_iff₀ (by positivity : 0 < 2 * p n)).mp hs_lo_p
          have h2' := mul_le_mul_of_nonneg_right h1' hk_pos.le
          have hrw : s * (2 * p n) * (k n : ℝ) = (n : ℝ) * (2 * p n) := by dsimp only [s]; field_simp [hk_pos.ne']
          rw [hrw] at h2'; linarith only [h2']
        have hsq : ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ 16 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
          calc ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ (4 * p n / Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hkn_le 2
            _ = 16 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by ring
        have hrat : (k n : ℝ) / q_val / ((n : ℝ) * s) ≤ 1 / 4 := by
          have hid : (k n : ℝ) / q_val / ((n : ℝ) * s) = ((k n : ℝ) / (n : ℝ)) ^ 2 / q_val := by
            dsimp only [s]; field_simp [hk_pos.ne', hn_pos.ne', hq_pos.ne']
          rw [hid]
          have h1' := div_le_div₀ (by positivity) hsq (by positivity : 0 < (1 / 2 : ℝ) * p n) hq_ge
          have hrw : 16 * p n ^ 2 / Real.log (n : ℝ) ^ 2 / ((1 / 2 : ℝ) * p n) = 32 * p n / (Real.log (n : ℝ)) ^ 2 := by
            field_simp [hp_pos.ne', hlogn_pos.ne']; ring
          have h2' : 32 * p n / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by norm_num)]; nlinarith only [hp_le14, hlogn12]
          linarith only [h1', hrw, h2']
        exact (div_le_iff₀ (by positivity)).mp hrat |> fun h => by linarith only [h]
      have h1s : (n : ℝ) * (s + 1) / 2 ≤ (3 / 4 : ℝ) * ((n : ℝ) * s) := by
        have h2_le : (2 : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
        nlinarith only [h2_le, hn_pos]
      linarith only [h1, hFeq_hi, hkq_le, h1s]
    have hF_N8 : ((monoEdges σ_col).card : ℝ) ≤ (N : ℝ) / 8 := by
      have hk_ge32 : (32 : ℝ) ≤ (k n : ℝ) := by
        have h1 : (32 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))
        linarith only [h1, hk_n13]
      have hns : (n : ℝ) * s ≤ (n : ℝ) ^ 2 / 32 := by
        dsimp only [s]; rw [show (n : ℝ) * ((n : ℝ) / (k n : ℝ)) = (n : ℝ) ^ 2 / (k n : ℝ) by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hk_ge32
      linarith only [hF_ub, hns, hN_ge]
    have hN100 : 100 ≤ N := by
      dsimp only [N]; rw [Nat.choose_two_right]
      have := Nat.mul_le_mul hn (show 99 ≤ n - 1 by omega)
      omega
    have hlin := log_hypergeom_linearization hN100
      hp_pos hp_le14 hF_ge hF_N8 hm_N2 hM_N2 hm_dev_Δ hM_win₀ hΔM_N8
    refine le_trans hlin ?_
    have hσ_le : σ ≤ Real.sqrt (p n) * (n : ℝ) := by
      dsimp only [σ]
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hp_pos.le]
      have h1' : p n * (1 - p n) * (N : ℝ) ≤ p n * (N : ℝ) := by
        have hsq : 0 ≤ p n ^ 2 * (N : ℝ) := mul_nonneg (sq_nonneg (p n)) hN_pos.le
        linarith only [hsq, show p n * (1 - p n) * (N : ℝ) = p n * (N : ℝ) - p n ^ 2 * (N : ℝ) by ring]
      nlinarith only [h1', hN_le, hp_pos]
    have hT1 : 2 * ΔM * (2 * (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) / (N : ℝ)) ≤ 200 * ω₀ n / Real.log (n : ℝ) := by
      have h1 : (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) ≤ 2 * (k n : ℝ) / p n := by
        have ha := div_le_div_of_nonneg_left hk_pos.le (by positivity : 0 < (1 / 2 : ℝ) * p n) hq_ge
        linarith only [hF_diff, ha, show (k n : ℝ) / ((1 / 2 : ℝ) * p n) = 2 * (k n : ℝ) / p n by ring]
      have hk_le_np : (k n : ℝ) ≤ 4 * (n : ℝ) * p n / Real.log (n : ℝ) := by
        have ha := (div_le_iff₀ (by positivity : 0 < 2 * p n)).mp hs_lo_p
        have hb := mul_le_mul_of_nonneg_right ha hk_pos.le
        have hrw : s * (2 * p n) * (k n : ℝ) = 2 * (n : ℝ) * p n := by dsimp only [s]; field_simp [hk_pos.ne']
        rw [hrw] at hb
        rw [le_div_iff₀ hlogn_pos]; linarith only [hb]
      have h2 : (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) ≤ 8 * (n : ℝ) / Real.log (n : ℝ) := by
        have ha := div_le_div_of_nonneg_right (show 2 * (k n : ℝ) ≤ 8 * (n : ℝ) * p n / Real.log (n : ℝ) by
          linarith only [hk_le_np, show 2 * (4 * (n : ℝ) * p n / Real.log (n : ℝ)) = 8 * (n : ℝ) * p n / Real.log (n : ℝ) by ring]) hp_pos.le
        have hrw : 8 * (n : ℝ) * p n / Real.log (n : ℝ) / p n = 8 * (n : ℝ) / Real.log (n : ℝ) := by field_simp [hp_pos.ne']
        linarith only [h1, ha, hrw]
      have h3 : 2 * (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) / (N : ℝ) ≤ 64 / ((n : ℝ) * Real.log (n : ℝ)) := by
        have ha := div_le_div₀ (by positivity) (show 2 * (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) ≤ 16 * (n : ℝ) / Real.log (n : ℝ) by
          linarith only [h2, show 2 * (8 * (n : ℝ) / Real.log (n : ℝ)) = 16 * (n : ℝ) / Real.log (n : ℝ) by ring])
          (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
        have hrw : 16 * (n : ℝ) / Real.log (n : ℝ) / ((n : ℝ) ^ 2 / 4) = 64 / ((n : ℝ) * Real.log (n : ℝ)) := by
          field_simp [hn_pos.ne', hlogn_pos.ne']; ring
        linarith only [ha, hrw]
      have h4 : 2 * ΔM ≤ 2 * ω₀ n * (n : ℝ) := by
        have hsp1 : Real.sqrt (p n) ≤ 1 := by rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by linarith only [hp_le14]⟩
        have hσn : σ ≤ (n : ℝ) := le_trans hσ_le (by nlinarith only [hsp1, hn_pos])
        dsimp only [ΔM]; nlinarith only [hσn, hω₀4]
      have hm := mul_le_mul h4 h3 (by positivity) (by positivity)
      have hrw : 2 * ω₀ n * (n : ℝ) * (64 / ((n : ℝ) * Real.log (n : ℝ))) = 128 * ω₀ n / Real.log (n : ℝ) := by
        field_simp [hn_pos.ne', hlogn_pos.ne']; ring
      linarith only [hm, hrw, show 128 * ω₀ n / Real.log (n : ℝ) ≤ 200 * ω₀ n / Real.log (n : ℝ)
        from div_le_div_of_nonneg_right (by linarith only [hω₀4]) hlogn_pos.le]
    have hT2 : 2 * ΔM * (4 * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2) ≤ 800 * ω₀ n / Real.log (n : ℝ) := by
      have hk_ge_np : (n : ℝ) * p n / (3 * Real.log (n : ℝ)) ≤ (k n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 := (le_div_iff₀ hp_pos).mp hs_hi_p
        have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
        have hrw : s * p n * (k n : ℝ) = (n : ℝ) * p n := by dsimp only [s]; field_simp [hk_pos.ne']
        rw [hrw] at h2; linarith only [h2]
      have hΔM_le : 2 * ΔM ≤ 2 * ω₀ n * (Real.sqrt (p n) * (n : ℝ)) := by
        dsimp only [ΔM]; nlinarith only [hσ_le, hω₀4]
      have hnp32 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) * p n * Real.sqrt (p n) := by
        have h1 : (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) ≤ Real.sqrt (p n) := by
          rw [Real.le_sqrt (by positivity) hp_pos.le, mul_pow,
            ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
          norm_num; exact hplo
        have h2 := mul_le_mul hplo h1 (by positivity) (by positivity)
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / (n : ℝ) := by
          rw [← Real.rpow_add hn_pos, show -(2 / 3 : ℝ) + -(1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_eq_one_div]
        have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ))
            = (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by
          rw [show (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ))
            = ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ))) * (Real.log (n : ℝ)) ^ 3 by ring, hsp]; ring
        rw [hrw] at h2
        have h3 := (div_le_iff₀ hn_pos).mp h2
        linarith only [h3, show p n * Real.sqrt (p n) * (n : ℝ) = (n : ℝ) * p n * Real.sqrt (p n) by ring]
      have hN_ge3 : (n : ℝ) ^ 2 / 3 ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hnR]
      have hFN3 : ((monoEdges σ_col).card : ℝ) / (N : ℝ) ≤ 3 / (k n : ℝ) := by
        have ha := div_le_div₀ (by positivity) hF_ub (by positivity : 0 < (n : ℝ) ^ 2 / 3) hN_ge3
        have hrw' : (n : ℝ) * s / ((n : ℝ) ^ 2 / 3) = 3 / (k n : ℝ) := by dsimp only [s]; field_simp [hn_pos.ne', hk_pos.ne']
        linarith only [ha, hrw']
      have hFN_p3 : ((monoEdges σ_col).card : ℝ) / (N : ℝ) ≤ 9 * Real.log (n : ℝ) / ((n : ℝ) * p n) := by
        have ha := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by positivity) hk_ge_np
        have hrw' : 3 / ((n : ℝ) * p n / (3 * Real.log (n : ℝ))) = 9 * Real.log (n : ℝ) / ((n : ℝ) * p n) := by
          field_simp [hn_pos.ne', hp_pos.ne', hlogn_pos.ne']; ring
        linarith only [hFN3, ha, hrw']
      have hsq3 : (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2 ≤ 81 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * p n ^ 2) := by
        calc (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2 ≤ (9 * Real.log (n : ℝ) / ((n : ℝ) * p n)) ^ 2 := pow_le_pow_left₀ (by positivity) hFN_p3 2
          _ = 81 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * p n ^ 2) := by ring
      have hm3 := mul_le_mul hΔM_le (mul_le_mul_of_nonneg_left hsq3 (by norm_num : (0 : ℝ) ≤ 4)) (by positivity) (by positivity)
      have hrw3 : 2 * ω₀ n * (Real.sqrt (p n) * (n : ℝ)) * (4 * (81 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * p n ^ 2)))
          = 648 * ω₀ n * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * p n * Real.sqrt (p n)) := by
        field_simp [hn_pos.ne', hp_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']
        rw [Real.sq_sqrt hp_pos.le]; ring
      have hdiv3 := div_le_div_of_nonneg_left (show 0 ≤ 648 * ω₀ n * (Real.log (n : ℝ)) ^ 2 by positivity)
        (pow_pos hlogn_pos 3) hnp32
      have hrw4 : 648 * ω₀ n * (Real.log (n : ℝ)) ^ 2 / (Real.log (n : ℝ)) ^ 3 = 648 * ω₀ n / Real.log (n : ℝ) := by
        field_simp [hlogn_pos.ne']
      have hle800 : 648 * ω₀ n / Real.log (n : ℝ) ≤ 800 * ω₀ n / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hω₀4]) hlogn_pos.le
      linarith only [hm3, hrw3, hdiv3, hrw4, hle800]
    have hT3 : 2 * ΔM * (4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2) ≤ 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by
      have hσ2 : σ ^ 2 ≤ p n * (N : ℝ) := by
        dsimp only [σ]; rw [Real.sq_sqrt (by positivity)]; nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)]
      have hΔM2 : ΔM ^ 2 ≤ (ω₀ n) ^ 2 * (p n * (N : ℝ)) := by
        dsimp only [ΔM]; rw [mul_pow]; exact mul_le_mul_of_nonneg_left hσ2 (sq_nonneg _)
      have hFN : ((monoEdges σ_col).card : ℝ) / (N : ℝ) ≤ 4 / (k n : ℝ) := by
        have ha := div_le_div₀ (by positivity) hF_ub (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
        have hrw : (n : ℝ) * s / ((n : ℝ) ^ 2 / 4) = 4 / (k n : ℝ) := by dsimp only [s]; field_simp [hn_pos.ne', hk_pos.ne']
        linarith only [ha, hrw]
      have hrew : 2 * ΔM * (4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2)
          = 8 * (ΔM ^ 2 / (N : ℝ)) * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) := by ring
      rw [hrew]
      have h1 : ΔM ^ 2 / (N : ℝ) ≤ (ω₀ n) ^ 2 * p n := by
        rw [div_le_iff₀ hN_pos]; linarith only [hΔM2]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)) hFN (by positivity) (by positivity)
      have h3 : 8 * ((ω₀ n) ^ 2 * p n) * (4 / (k n : ℝ)) ≤ 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by
        have hp_k : p n / (k n : ℝ) ≤ 2 / Real.log (n : ℝ) := by
          have h1' : p n / (k n : ℝ) ≤ p n := div_le_self hp_pos.le (by exact_mod_cast hk1)
          linarith only [h1', hp_le2]
        have hm := mul_le_mul_of_nonneg_left hp_k (show 0 ≤ 32 * (ω₀ n) ^ 2 by positivity)
        have hrw : 8 * ((ω₀ n) ^ 2 * p n) * (4 / (k n : ℝ)) = 32 * (ω₀ n) ^ 2 * (p n / (k n : ℝ)) := by ring
        have hrw2 : 32 * (ω₀ n) ^ 2 * (2 / Real.log (n : ℝ)) = 64 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by ring
        have hle : 64 * (ω₀ n) ^ 2 / Real.log (n : ℝ) ≤ 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (ω₀ n)]) hlogn_pos.le
        linarith only [hm, hrw, hrw2, hle]
      exact le_trans h2 h3
    have hmul_ab := mul_le_mul_of_nonneg_right hM_sub_m (show 0 ≤ 2 * (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) / (N : ℝ)
      + 4 * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2 + 4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2 by positivity)
    dsimp only [E_lin]
    linarith only [hmul_ab, hT1, hT2, hT3,
      show 2 * ΔM * (2 * (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) / (N : ℝ)
          + 4 * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2 + 4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2)
        = 2 * ΔM * (2 * (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) / (N : ℝ))
          + 2 * ΔM * (4 * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2)
          + 2 * ΔM * (4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2) by ring,
      show 200 * ω₀ n / Real.log (n : ℝ) + 800 * ω₀ n / Real.log (n : ℝ) = 1000 * ω₀ n / Real.log (n : ℝ) by ring]
  -- Use `T_m ⊆ univ` for the LOWER bound and `T_M ⊆ univ` for the UPPER bound!
  set L_shift : ℝ := -((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))
  have hfac_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hEall_M_pos : 0 < gnmExp n M (fun H => Z_all H (k n)) := by
    have h1 : gnmExp n M (fun H => Z_tame H (k n) (Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / (-Real.log (1 - (M : ℝ) / (N : ℝ)))))
        (2 * (k n : ℝ) / (-Real.log (1 - (M : ℝ) / (N : ℝ))))) ≤ gnmExp n M (fun H => Z_all H (k n)) := by
      unfold gnmExp Z_tame Z_all Y_all tameColoringCount
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => div_le_div_of_nonneg_right ?_ hfac_pos.le) (Nat.cast_nonneg _)
      rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
    exact lt_of_lt_of_le hEtM_pos h1
  have hEall_m_pos : 0 < gnmExp n m (fun H => Z_all H (k n)) := by
    have h1 : gnmExp n m (fun H => Z_tame H (k n) (Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)) (2 * (k n : ℝ) / q_m))
        ≤ gnmExp n m (fun H => Z_all H (k n)) := by
      unfold gnmExp Z_tame Z_all Y_all tameColoringCount
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => div_le_div_of_nonneg_right ?_ hfac_pos.le) (Nat.cast_nonneg _)
      rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
    exact lt_of_lt_of_le hEtm_pos h1
  have hsum_cmp : ∀ (M₁ M₂ : ℕ) (q_val : ℝ), (1 / 2 : ℝ) * p n ≤ q_val →
      (M₁ = M ∧ M₂ = m ∨ M₁ = m ∧ M₂ = M) →
      let A := tameColorings n (k n) (Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_val)) (2 * (k n : ℝ) / q_val)
      Real.exp (-((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M₁ : ℝ) - (M₂ : ℝ)) - E_lin)
        * gnmExp n M₂ (fun H => (coloringSubsetCount A H : ℝ))
        ≤ gnmExp n M₁ (fun H => (coloringSubsetCount A H : ℝ)) := by
    intro M₁ M₂ q_val hq_ge hcases A
    rw [gnmExp_coloringSubsetCount, gnmExp_coloringSubsetCount, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ_col hσ_mem => ?_
    have hpt := hlin_pt q_val σ_col hq_ge hσ_mem
    have hF_le : ((monoEdges σ_col).card : ℝ) ≤ (N : ℝ) / 8 := by
      have hq_pos : 0 < q_val := lt_of_lt_of_le (by positivity) hq_ge
      have hL2 := (Finset.mem_filter.mp hσ_mem).2.2
      have hF_ge := equitableMonoPairs_le_card_monoEdges hk1 σ_col
      have h1 : ((monoEdges σ_col).card : ℝ) ≤ (F_bal : ℝ) + (k n : ℝ) / q_val := by
        have := monoEdges_card_sub_equitable_le_half_L2 hk1 σ_col; rw [Nat.cast_sub hF_ge] at this
        linarith only [this, hL2, show (1 / 2 : ℝ) * (2 * (k n : ℝ) / q_val) = (k n : ℝ) / q_val by ring]
      have hk_ge32 : (32 : ℝ) ≤ (k n : ℝ) :=
        le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))) hk_n13
      have hkq : (k n : ℝ) / q_val ≤ (n : ℝ) * s / 4 := by
        have hkn_le : (k n : ℝ) / (n : ℝ) ≤ 4 * p n / Real.log (n : ℝ) := by
          rw [div_le_div_iff₀ hn_pos hlogn_pos]
          have h1' := (div_le_iff₀ (by positivity : 0 < 2 * p n)).mp hs_lo_p
          have h2' := mul_le_mul_of_nonneg_right h1' hk_pos.le
          have hrw : s * (2 * p n) * (k n : ℝ) = (n : ℝ) * (2 * p n) := by dsimp only [s]; field_simp [hk_pos.ne']
          rw [hrw] at h2'; linarith only [h2']
        have hsq : ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ 16 * p n ^ 2 / Real.log (n : ℝ) ^ 2 := by
          calc ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ (4 * p n / Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hkn_le 2
            _ = 16 * p n ^ 2 / Real.log (n : ℝ) ^ 2 := by ring
        have hrat : (k n : ℝ) / q_val / ((n : ℝ) * s) ≤ 1 / 4 := by
          have hid : (k n : ℝ) / q_val / ((n : ℝ) * s) = ((k n : ℝ) / (n : ℝ)) ^ 2 / q_val := by
            dsimp only [s]; field_simp [hk_pos.ne', hn_pos.ne', hq_pos.ne']
          rw [hid]
          have h1' := div_le_div₀ (by positivity) hsq (by positivity : 0 < (1 / 2 : ℝ) * p n) hq_ge
          have hrw : 16 * p n ^ 2 / Real.log (n : ℝ) ^ 2 / ((1 / 2 : ℝ) * p n) = 32 * p n / (Real.log (n : ℝ)) ^ 2 := by
            field_simp [hp_pos.ne', hlogn_pos.ne']; ring
          have h2' : 32 * p n / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by norm_num)]; nlinarith only [hp_le14, hlogn12]
          linarith only [h1', hrw, h2']
        exact (div_le_iff₀ (by positivity)).mp hrat |> fun h => by linarith only [h]
      have hns : (n : ℝ) * s ≤ (n : ℝ) ^ 2 / 32 := by
        dsimp only [s]; rw [show (n : ℝ) * ((n : ℝ) / (k n : ℝ)) = (n : ℝ) ^ 2 / (k n : ℝ) by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hk_ge32
      have h1s : (n : ℝ) * (s + 1) / 2 ≤ (3 / 4 : ℝ) * ((n : ℝ) * s) := by
        have h2_le : (2 : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
        nlinarith only [h2_le, hn_pos]
      linarith only [h1, hFeq_hi, hkq, h1s, hns, hN_ge]
    have hposM : 0 < (((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ) := by
      have hFM : (monoEdges σ_col).card + M ≤ N := by
        exact_mod_cast (show (((monoEdges σ_col).card + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_le, hM_N2, hN_pos])
      exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos hM_le))
    have hposm : 0 < (((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ) := by
      have hFm : (monoEdges σ_col).card + m ≤ N := by
        exact_mod_cast (show (((monoEdges σ_col).card + m : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_le, hm_N2, hN_pos])
      exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos hm_le))
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      have hlo := (abs_le.mp hpt).1
      have hexp := Real.exp_le_exp.mpr (show -((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ)) - E_lin
          + Real.log ((((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
        ≤ Real.log ((((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ)) by linarith only [hlo])
      rw [Real.exp_add, Real.exp_log hposm, Real.exp_log hposM] at hexp
      rw [← card_monoEdges σ_col]; exact hexp
    · rw [h1, h2]
      have hhi := (abs_le.mp hpt).2
      have hexp := Real.exp_le_exp.mpr (show -((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((m : ℝ) - (M : ℝ)) - E_lin
          + Real.log ((((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
        ≤ Real.log ((((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) by linarith only [hhi])
      rw [Real.exp_add, Real.exp_log hposM, Real.exp_log hposm] at hexp
      rw [← card_monoEdges σ_col]; exact hexp
  have hlog_1p : Real.log (1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) ≤ 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) by positivity)]
  have hlo_bound : L_shift - E_lin - 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ))
      ≤ Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n))) := by
    have h1 := hsum_cmp M m q_m (le_trans hpm_ge hqm_ge_p) (Or.inl ⟨rfl, rfl⟩)
    dsimp only at h1
    have h2 := div_le_div_of_nonneg_right h1 hfac_pos.le
    rw [mul_div_assoc] at h2
    have hdiv_eq : ∀ M', gnmExp n M' (fun H => (coloringSubsetCount (tameColorings n (k n)
          (Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)) (2 * (k n : ℝ) / q_m)) H : ℝ)) / ((k n).factorial : ℝ)
        = gnmExp n M' (fun H => Z_tame H (k n) (Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)) (2 * (k n : ℝ) / q_m)) := by
      intro M'; unfold Z_tame tameColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
    rw [hdiv_eq M, hdiv_eq m] at h2
    have hT_le_all : gnmExp n M (fun H => Z_tame H (k n) (Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)) (2 * (k n : ℝ) / q_m))
        ≤ gnmExp n M (fun H => Z_all H (k n)) := by
      unfold gnmExp Z_tame Z_all Y_all tameColoringCount
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => div_le_div_of_nonneg_right ?_ hfac_pos.le) (Nat.cast_nonneg _)
      rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
    have hall_le_Tm : gnmExp n m (fun H => Z_all H (k n))
        ≤ (1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)))
          * gnmExp n m (fun H => Z_tame H (k n) (Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)) (2 * (k n : ℝ) / q_m)) := by
      have := (div_le_iff₀ hEtm_pos).mp htm_gap; linarith only [this]
    have hlog1 := Real.log_le_log (mul_pos (Real.exp_pos _) hEtm_pos) (le_trans h2 hT_le_all)
    rw [Real.log_mul (Real.exp_pos _).ne' hEtm_pos.ne', Real.log_exp] at hlog1
    have hlog2 := Real.log_le_log hEall_m_pos hall_le_Tm
    rw [Real.log_mul (by positivity) hEtm_pos.ne'] at hlog2
    dsimp only [L_shift]; linarith only [hlog1, hlog2, hlog_1p]
  have hhi_bound : Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
      ≤ L_shift + E_lin + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) := by
    set q_M := -Real.log (1 - (M : ℝ) / (N : ℝ))
    have hqM_ge : (1 / 2 : ℝ) * p n ≤ q_M := by
      have h1 : (M : ℝ) / (N : ℝ) ≤ q_M := by
        dsimp only [q_M]; linarith only [log_one_sub_le (show (M : ℝ) / (N : ℝ) < 1 from (div_lt_one hN_pos).mpr (by exact_mod_cast hM_lt))]
      exact le_trans hpM_ge h1
    have h1 := hsum_cmp m M q_M hqM_ge (Or.inr ⟨rfl, rfl⟩)
    dsimp only at h1
    have h2 := div_le_div_of_nonneg_right h1 hfac_pos.le
    rw [mul_div_assoc] at h2
    have hdiv_eq : ∀ M', gnmExp n M' (fun H => (coloringSubsetCount (tameColorings n (k n)
          (Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_M)) (2 * (k n : ℝ) / q_M)) H : ℝ)) / ((k n).factorial : ℝ)
        = gnmExp n M' (fun H => Z_tame H (k n) (Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_M)) (2 * (k n : ℝ) / q_M)) := by
      intro M'; unfold Z_tame tameColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
    rw [hdiv_eq m, hdiv_eq M] at h2
    have hT_le_all : gnmExp n m (fun H => Z_tame H (k n) (Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_M)) (2 * (k n : ℝ) / q_M))
        ≤ gnmExp n m (fun H => Z_all H (k n)) := by
      unfold gnmExp Z_tame Z_all Y_all tameColoringCount
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => div_le_div_of_nonneg_right ?_ hfac_pos.le) (Nat.cast_nonneg _)
      rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
    have hall_le_TM : gnmExp n M (fun H => Z_all H (k n))
        ≤ (1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)))
          * gnmExp n M (fun H => Z_tame H (k n) (Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_M)) (2 * (k n : ℝ) / q_M)) := by
      have := (div_le_iff₀ hEtM_pos).mp htM_gap; linarith only [this]
    have hlog1 := Real.log_le_log (mul_pos (Real.exp_pos _) hEtM_pos) (le_trans h2 hT_le_all)
    rw [Real.log_mul (Real.exp_pos _).ne' hEtM_pos.ne', Real.log_exp] at hlog1
    have hlog2 := Real.log_le_log hEall_M_pos hall_le_TM
    rw [Real.log_mul (by positivity) hEtM_pos.ne'] at hlog2
    dsimp only [L_shift]; linarith only [hlog1, hlog2, hlog_1p]
  rw [abs_le]; constructor <;>
    linarith only [hlo_bound, hhi_bound, show (0 : ℝ) ≤ (k n : ℝ) ^ (-(ε / 32 : ℝ)) by positivity]

set_option maxHeartbeats 400000 in
/-- **THEOREM 1.5(1) — LOG-NORMAL CLT & UNCONDITIONAL LLN FAILURE IN `G(n, p)`:**
Across the full density range `n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n`, for any
`ω(n) → ∞` with `ω(n) ≤ log n` and any near-threshold `k(n)`
(`K(n, M_plus) + 1 ≤ k n ≤ K(n, M_minus) + K(n, M_minus) / (1000 log n)`):
1. `σ_edge(n, p(n), k(n)) / ((n / k(n)) * √(p(n)) / √2) → 1` and `σ_edge → ∞`.
2. **Log-Normal CLT:** for every `t : ℝ`,
   `P_{G(n, p(n))}(0 < Z_all(G, k n) ∧ (log Z_all(G, k n) - log E_{G(n, m n)}[Z_all(·, k n)]) / σ_edge ≤ t) → stdNormalCDF t`.
3. **Unconditional LLN failure:** for every `δ > 0`,
   `P_{G(n, p(n))}(Z_all(G, k n) / E_{G(n, p(n))}[Z_all(·, k n)] ≤ exp(-(1/2 - δ) * σ_edge²)) → 1`. -/
theorem main_thm_1_5_1_lognormal_clt_and_uncond_failure_gnp {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ) (k : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ => sigma_edge n (p n) (k n) / (((n : ℝ) / (k n : ℝ)) * Real.sqrt (p n) / Real.sqrt 2)) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => sigma_edge n (p n) (k n)) atTop atTop ∧
    (∀ t : ℝ, Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      gnpProb n (p n) (fun G =>
        0 < Z_all G (k n) ∧
        (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n))))
          / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        Z_all G (k n) / gnpExp n (p n) (fun H => Z_all H (k n))
          ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1)) := by
  let ω₀ : ℕ → ℝ := fun n => min (ω n) (Real.log (Real.log (n : ℝ)))
  have hloglog_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_nat_atTop
  have hω₀_top : Tendsto ω₀ atTop atTop := Filter.tendsto_atTop.mpr fun b => by
    filter_upwards [hω_top.eventually_ge_atTop b, hloglog_top.eventually_ge_atTop b] with n h1 h2
    exact le_min h1 h2
  have hω₀_le_ω : ∀ n, ω₀ n ≤ ω n := fun n => min_le_left _ _
  have hω₀_div_log : Tendsto (fun n : ℕ => ω₀ n / Real.log (n : ℝ)) atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_nat_atTop).congr
        fun n => by simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hω₀_top.eventually_ge_atTop 0, tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h1 h2
      exact div_nonneg h1 (by linarith)
    · filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h2
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, hlog_big] with n hn hlo hlog
    have hlog12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have : 0 < Real.log (n : ℝ) := by linarith only [hlog12]
    exact lt_of_lt_of_le (by positivity) hlo
  have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
    filter_upwards [hp_hi, hlog_big] with n hhi hlog
    have hlog12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / (10 : ℝ) ^ 12 :=
      le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlog12]))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog12)
    linarith only [hhi, h1]
  have hvar_top : Tendsto (fun n : ℕ => p n * (1 - p n) * (n.choose 2 : ℝ)) atTop atTop := by
    have hlo : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 3)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono' atTop ?_ hlo
    filter_upwards [eventually_ge_atTop 100, hp_lo, hp_hi, hlog_big] with n hn hplo hphi hlog
    have hlog12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [choose_two_cast]
      have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    have hp_half : p n ≤ 1 / 2 := by
      have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith only [hlog12]) (by norm_num)]; linarith only [hlog12, hε0]
      linarith only [hphi, h1]
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
    have hlog2_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog12]
    have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ p n := by nlinarith only [hplo, hlog2_ge1, Real.rpow_pos_of_pos hn_pos (-(2 / 3 : ℝ))]
    have h2 := mul_le_mul h1 hN_ge (by positivity) (lt_of_lt_of_le (by positivity) h1).le
    rw [show (n : ℝ) ^ (-(2 / 3 : ℝ)) * ((n : ℝ) ^ 2 / 4) = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) by ring, hsp] at h2
    nlinarith only [h2, hp_half, Real.rpow_pos_of_pos hn_pos (4 / 3 : ℝ)]
  have hstruct := log_Z_all_unit_edge_linearization hε0 hε2 p ω ω₀ k hp_lo hp_hi hω_top hω_ub hω₀_top hω₀_le_ω hk_lo hk_hi
  -- Common helper: whp event `Good_G := {e(G) ∈ 𝓜_{ω₀} ∧ |Z_all(G) / E[Z_all | e(G)] - 1| < 1/2}` has probability → 1!
  have hGood_tendsto_one : Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ∧
        |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1| < 1 / 2)) atTop (nhds 1) := by
    have hwin₀ := tendsto_gnpProb_edgeCard_window p ω₀ hp0 hp1 hω₀_top
    have hunif := main_thm_1_5_1_lln_uniform_gnm (δ := 1 / 2) hε0 hε2 (by norm_num) p ω hp_lo hp_hi hω_top hω_ub
    rw [Metric.tendsto_atTop]
    intro η hη
    have hu' := hunif (η / 2) (by positivity)
    have hw' : ∀ᶠ n : ℕ in atTop,
        1 - η / 2 < gnpProb n (p n) (fun G =>
          |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))) :=
      hwin₀.eventually (Ioi_mem_nhds (by linarith))
    have hall : ∀ᶠ n : ℕ in atTop,
        dist (gnpProb n (p n) (fun G =>
          |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ∧
          |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1| < 1 / 2)) 1 < η := by
      filter_upwards [eventually_ge_atTop 10, hp0, hp1, hω_top.eventually_ge_atTop 4, hlog_big,
        hk_lo, hk_hi, hu', hw'] with n hn hp_pos hp_lt1 hω4 hlog hkl hkh hun hwn
      set W₀ : SimpleGraph (Fin n) → Prop := fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
      set Good : SimpleGraph (Fin n) → Prop := fun G =>
        W₀ G ∧ |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1| < 1 / 2
      have hle1 : gnpProb n (p n) Good ≤ 1 := gnpProb_le_one hp_pos.le hp_lt1.le _
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
      -- Lower bound `gnpProb n (p n) Good ≥ (1 - η / 2) * gnpProb n (p n) W₀`:
      have hge : (1 - η / 2) * gnpProb n (p n) W₀ ≤ gnpProb n (p n) Good := by
        rw [gnpProb_eq_sum_gnmProb n (p n) Good, gnpProb_eq_sum_gnmProb n (p n) W₀, Finset.mul_sum]
        refine Finset.sum_le_sum fun M hM => ?_
        have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
        have hwt_nn : 0 ≤ gnpProb n (p n) (fun G => G.edgeFinset.card = M) := gnpProb_nonneg hp_pos.le hp_lt1.le _
        by_cases hMW₀ : |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
        · have hMW : |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) :=
            le_trans hMW₀ (mul_le_mul_of_nonneg_right (hω₀_le_ω n) (Real.sqrt_nonneg _))
          have hM_ab := abs_le.mp hMW
          have hMlo : M_minus n (p n) (ω n) ≤ M := by
            unfold M_minus
            by_cases hneg : p n * (n.choose 2 : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ 0
            · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
            · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
          have hMhi : M ≤ M_plus n (p n) (ω n) := by
            unfold M_plus
            exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (n.choose 2 : ℝ) + ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
          have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
          have hMplus_le : M_plus n (p n) (ω n) ≤ n.choose 2 := min_le_right _ _
          have hK1 := K_gnm_monotone_m (by omega) hMlo hM_le hη1
          have hK2 := K_gnm_monotone_m (by omega) hMhi hMplus_le hη1
          have hlog12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
          have hbad_le := ((hun M hM_le hMW).1 (k n) (by omega)
            (le_trans (by exact_mod_cast (show k n - K_gnm n M (1 / ω n) ≤ k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
              (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1) (by positivity))))).2.2.1
          have hW₀_1 : gnmProb n M W₀ = 1 := by
            rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
            refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
            ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            exact and_iff_left_of_imp fun hc => by dsimp only [W₀]; rwa [hc]
          have hGood_eq : gnmProb n M Good = 1 - gnmProb n M (fun G => (1 / 2 : ℝ) ≤ |Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n)) - 1|) := by
            rw [← gnmProb_compl hM_le]; unfold gnmProb; congr 1
            refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
            ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hc, hG⟩; refine ⟨hc, ?_⟩; dsimp only [Good] at hG; rw [hc] at hG; linarith [hG.2]
            · rintro ⟨hc, hG⟩; refine ⟨hc, ?_⟩; dsimp only [Good, W₀]; rw [hc]; exact ⟨hMW₀, not_le.mp hG⟩
          rw [hW₀_1, mul_one, hGood_eq]
          have h1 : 1 - η / 2 ≤ 1 - gnmProb n M (fun G => (1 / 2 : ℝ) ≤ |Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n)) - 1|) := by
            linarith only [hbad_le]
          have h2 := mul_le_mul_of_nonneg_left h1 hwt_nn
          linarith only [h2, show (1 - η / 2) * gnpProb n (p n) (fun G => G.edgeFinset.card = M)
            = gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (1 - η / 2) by ring]
        · have hW₀_0 : gnmProb n M W₀ = 0 := by
            rw [gnmProb_eq_exp_indicator]; unfold gnmExp; rw [div_eq_zero_iff]; left
            refine Finset.sum_eq_zero fun G hG => ?_
            have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
            have hnot : ¬ W₀ G := by dsimp only [W₀]; rwa [hc]
            simp [hnot]
          rw [hW₀_0, mul_zero, mul_zero]
          exact mul_nonneg hwt_nn (gnmProb_nonneg n M _)
      have hW_le1 : gnpProb n (p n) W₀ ≤ 1 := gnpProb_le_one hp_pos.le hp_lt1.le _
      have hW_nn : 0 ≤ gnpProb n (p n) W₀ := gnpProb_nonneg hp_pos.le hp_lt1.le _
      nlinarith only [hge, hwn, hW_le1, hW_nn, hη]
    exact Filter.eventually_atTop.mp hall
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1a) `sigma_edge / (s * √p / √2) → 1`:
    rw [Metric.tendsto_atTop]
    intro η hη
    have hlog_η : ∀ᶠ n : ℕ in atTop, 10 / Real.log (n : ℝ) < η :=
      (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop).eventually (Iio_mem_nhds hη)
    have hall : ∀ᶠ n : ℕ in atTop,
        dist (sigma_edge n (p n) (k n) / (((n : ℝ) / (k n : ℝ)) * Real.sqrt (p n) / Real.sqrt 2)) 1 < η := by
      filter_upwards [hstruct, hlog_η] with n hs hηn
      rw [Real.dist_eq]; exact lt_of_le_of_lt hs.2.2.2.2.2.2.2.2.1 hηn
    exact Filter.eventually_atTop.mp hall
  · -- (1b) `sigma_edge → ∞`:
    have hlo : Tendsto (fun n : ℕ => (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_log_nat_atTop)
    refine tendsto_atTop_mono' atTop ?_ hlo
    filter_upwards [hstruct] with n hs; exact hs.2.2.2.2.2.2.2.1
  · -- (2) **LOG-NORMAL CLT:** Slutsky combining `hGood_tendsto_one`, `hstruct`, and `binomial_clt_gnp`!
    intro t
    rw [Metric.tendsto_atTop]
    intro η hη
    set δ_sl : ℝ := min (η / 8) (1 / 4)
    have hδ_pos : 0 < δ_sl := lt_min (by positivity) (by norm_num)
    have hclt_lo := (binomial_clt_gnp p hp0 hp1 hvar_top (-(t - δ_sl))).eventually (Metric.ball_mem_nhds _ (show 0 < η / 4 by positivity))
    have hclt_hi := (binomial_clt_gnp p hp0 hp1 hvar_top (-(t + 2 * δ_sl))).eventually (Metric.ball_mem_nhds _ (show 0 < η / 4 by positivity))
    have hgood_ev := hGood_tendsto_one.eventually (Ioi_mem_nhds (show 1 - η / 4 < 1 by linarith))
    have herr_ev : ∀ᶠ n : ℕ in atTop,
        1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) ≤ 1 := by
      have hω₀2_div : Tendsto (fun n : ℕ => (ω₀ n) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
        have hhi : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) :=
          ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_log_nat_atTop).congr
            fun n => by simp
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
        · filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h2; positivity
        · filter_upwards [hω₀_top.eventually_ge_atTop 0, tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h1 h2
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 (min_le_right _ _) 2) (by linarith)
      have hsum : Tendsto (fun n : ℕ => 1000 * (ω₀ n / Real.log (n : ℝ)) + 1000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ))) atTop (nhds 0) := by
        simpa using (hω₀_div_log.const_mul 1000).add (hω₀2_div.const_mul 1000)
      filter_upwards [hsum.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
      linarith only [hn, show 1000 * (ω₀ n / Real.log (n : ℝ)) = 1000 * ω₀ n / Real.log (n : ℝ) by ring,
        show 1000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) = 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) by ring]
    have hσ_big : ∀ᶠ n : ℕ in atTop, 30 / δ_sl ≤ sigma_edge n (p n) (k n) ∧ 30 / δ_sl ≤ Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
      have h1 : ∀ᶠ n : ℕ in atTop, 30 / δ_sl ≤ (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) :=
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 10)
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_log_nat_atTop)).eventually_ge_atTop _
      have h2 := hvar_top.eventually_ge_atTop ((30 / δ_sl) ^ 2)
      filter_upwards [hstruct, h1, h2] with n hs h1n h2n
      exact ⟨le_trans h1n hs.2.2.2.2.2.2.2.1, Real.le_sqrt_of_sq_le h2n⟩
    have hall : ∀ᶠ n : ℕ in atTop,
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        dist (gnpProb n (p n) (fun G =>
          0 < Z_all G (k n) ∧
          (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n))))
            / sigma_edge n (p n) (k n) ≤ t)) (stdNormalCDF t) < η := by
      filter_upwards [hp0, hp1, hstruct, hclt_lo, hclt_hi, hgood_ev, herr_ev, hσ_big] with
        n hp_pos hp_lt1 hs hlo hhi hgood herr hσb
      set N := n.choose 2
      set m := Nat.floor (p n * (N : ℝ))
      set σ_e := sigma_edge n (p n) (k n)
      set σ_bin := Real.sqrt (p n * (1 - p n) * (N : ℝ))
      set F_bal := equitableMonoPairs n (k n)
      have hσe_pos : 0 < σ_e := lt_of_lt_of_le (by positivity) hσb.1
      have hσb_pos : 0 < σ_bin := lt_of_lt_of_le (by positivity) hσb.2
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by have := hs.1; omega))
      have h1p : 0 < 1 - p n := by linarith
      have hF_pos : 0 < (F_bal : ℝ) := by
        -- From `σ_e > 0` and `sigma_edge = F_bal * √(...)`:
        by_contra hle; push Not at hle
        have h0 : (F_bal : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        have : σ_e = 0 := by dsimp only [σ_e, sigma_edge]; rw [h0, zero_mul]
        linarith only [hσe_pos, this]
      -- Exact identity `(F_bal / ((1 - p) N)) / σ_e = 1 / σ_bin`!
      have hscale : ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) / σ_e = 1 / σ_bin := by
        dsimp only [σ_e, sigma_edge, σ_bin, F_bal, N]
        have hNpos' : (0 : ℝ) < (n.choose 2 : ℝ) := hN_pos
        rw [Real.sqrt_div hp_pos.le, mul_assoc (p n), Real.sqrt_mul hp_pos.le]
        have hsq : Real.sqrt ((1 - p n) * (n.choose 2 : ℝ)) ^ 2 = (1 - p n) * (n.choose 2 : ℝ) :=
          Real.sq_sqrt (by positivity)
        field_simp [hF_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr (show 0 < (1 - p n) * (n.choose 2 : ℝ) by positivity)).ne']
        rw [hsq]
        exact mul_div_cancel_left₀ _ hF_pos.ne'
      -- On `Good G`: `0 < Z_all G` and `|(log Z_all G - log E_m) / σ_e + ((e(G) - p N) / σ_bin)| < δ_sl`!
      set Good : SimpleGraph (Fin n) → Prop := fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin ∧
        |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1| < 1 / 2
      have hGood_approx : ∀ G, Good G →
          0 < Z_all G (k n) ∧
          |(Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n)))) / σ_e
            + ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin| < δ_sl := by
        intro G hG
        set M := G.edgeFinset.card
        have hM_le : M ≤ N := card_edgeFinset_le_choose_two G
        have hlin := hs.2.2.2.2.2.2.2.2.2 M hM_le hG.1
        have hEZ_pos : 0 < gnmExp n M (fun H => Z_all H (k n)) := by
          by_contra hle; push Not at hle
          have h0 : gnmExp n M (fun H => Z_all H (k n)) = 0 :=
            le_antisymm hle (div_nonneg (Finset.sum_nonneg fun H _ => Z_all_nonneg H (k n)) (Nat.cast_nonneg _))
          have h2 := hG.2; rw [h0, div_zero, zero_sub, abs_neg, abs_one] at h2; linarith
        have hZ_lo : (1 / 2 : ℝ) * gnmExp n M (fun H => Z_all H (k n)) < Z_all G (k n) := by
          have := (abs_lt.mp hG.2).1
          have := (lt_div_iff₀ hEZ_pos).mp (by linarith : (1 / 2 : ℝ) < Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n)))
          linarith
        have hZ_hi : Z_all G (k n) < (3 / 2 : ℝ) * gnmExp n M (fun H => Z_all H (k n)) := by
          have := (abs_lt.mp hG.2).2
          have := (div_lt_iff₀ hEZ_pos).mp (by linarith : Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n)) < 3 / 2)
          linarith
        have hZ_pos : 0 < Z_all G (k n) := lt_trans (by positivity) hZ_lo
        refine ⟨hZ_pos, ?_⟩
        have hlog_ratio : |Real.log (Z_all G (k n)) - Real.log (gnmExp n M (fun H => Z_all H (k n)))| ≤ 1 := by
          rw [← Real.log_div hZ_pos.ne' hEZ_pos.ne', abs_le]; constructor
          · have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n))) :=
              Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (by rw [le_div_iff₀ hEZ_pos]; linarith only [hZ_lo])
            have h2 : -1 ≤ Real.log (1 / 2 : ℝ) := by
              rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
            linarith only [h1, h2]
          · have h1 : Real.log (Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n))) ≤ Real.log (3 / 2 : ℝ) :=
              Real.log_le_log (div_pos hZ_pos hEZ_pos) (by rw [div_le_iff₀ hEZ_pos]; linarith only [hZ_hi])
            have h2 : Real.log (3 / 2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
            linarith only [h1, h2]
        have hlin2 : |Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
            + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ 17 := by
          have hk1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hs.2.1
          have hkp : (k n : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (by positivity), inv_le_one₀ (Real.rpow_pos_of_pos (by positivity) _)]
            exact Real.one_le_rpow hk1 (by positivity)
          linarith only [hlin, herr, hkp]
        have hm_pN : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor
          · linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
          · linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]
        have hid : (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n)))) / σ_e
              + ((M : ℝ) - p n * (N : ℝ)) / σ_bin
            = (Real.log (Z_all G (k n)) - Real.log (gnmExp n M (fun H => Z_all H (k n)))) / σ_e
              + (Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
                + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e
              + ((m : ℝ) - p n * (N : ℝ)) / σ_bin := by
          rw [show ((M : ℝ) - p n * (N : ℝ)) / σ_bin = ((M : ℝ) - p n * (N : ℝ)) * (1 / σ_bin) by ring,
            show ((m : ℝ) - p n * (N : ℝ)) / σ_bin = ((m : ℝ) - p n * (N : ℝ)) * (1 / σ_bin) by ring, ← hscale]
          field_simp [hσe_pos.ne']; ring
        rw [hid]
        have htri : |(Real.log (Z_all G (k n)) - Real.log (gnmExp n M (fun H => Z_all H (k n)))) / σ_e
              + (Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
                + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e
              + ((m : ℝ) - p n * (N : ℝ)) / σ_bin|
            ≤ 1 / σ_e + 17 / σ_e + 1 / σ_bin := by
          have ha : |(Real.log (Z_all G (k n)) - Real.log (gnmExp n M (fun H => Z_all H (k n)))) / σ_e| ≤ 1 / σ_e := by
            rw [abs_div, abs_of_pos hσe_pos]; exact div_le_div_of_nonneg_right hlog_ratio hσe_pos.le
          have hb : |(Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
                + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e| ≤ 17 / σ_e := by
            rw [abs_div, abs_of_pos hσe_pos]; exact div_le_div_of_nonneg_right hlin2 hσe_pos.le
          have hc : |((m : ℝ) - p n * (N : ℝ)) / σ_bin| ≤ 1 / σ_bin := by
            rw [abs_div, abs_of_pos hσb_pos]; exact div_le_div_of_nonneg_right hm_pN hσb_pos.le
          have h1 := abs_add_le ((Real.log (Z_all G (k n)) - Real.log (gnmExp n M (fun H => Z_all H (k n)))) / σ_e
              + (Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
                + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e) (((m : ℝ) - p n * (N : ℝ)) / σ_bin)
          have h2 := abs_add_le ((Real.log (Z_all G (k n)) - Real.log (gnmExp n M (fun H => Z_all H (k n)))) / σ_e)
            ((Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
              + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e)
          linarith only [h1, h2, ha, hb, hc]
        have h1 : 18 / σ_e ≤ (18 / 30 : ℝ) * δ_sl := by
          have := (div_le_iff₀ hδ_pos).mp hσb.1
          rw [div_le_iff₀ hσe_pos]; nlinarith only [this, hδ_pos]
        have h2 : 1 / σ_bin ≤ (1 / 30 : ℝ) * δ_sl := by
          have := (div_le_iff₀ hδ_pos).mp hσb.2
          rw [div_le_iff₀ hσb_pos]; nlinarith only [this, hδ_pos]
        linarith only [htri, h1, h2, hδ_pos, show 1 / σ_e + 17 / σ_e = 18 / σ_e by ring]
      set Ev : SimpleGraph (Fin n) → Prop := fun G =>
        0 < Z_all G (k n) ∧ (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n)))) / σ_e ≤ t
      -- Upper bound on `P(Ev)`: `Ev ⊆ {X > -(t + 2 δ_sl)} ∪ ¬Good`:
      have hP_ub : gnpProb n (p n) Ev ≤ 1 - gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t + 2 * δ_sl))
          + (1 - gnpProb n (p n) Good) := by
        have hmono : gnpProb n (p n) Ev ≤ gnpProb n (p n) (fun G => ¬ (((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t + 2 * δ_sl)) ∨ ¬ Good G) := by
          refine gnpProb_mono hp_pos.le hp_lt1.le fun G hE => ?_
          by_contra hnot; push Not at hnot
          have hG := (hGood_approx G hnot.2).2
          linarith only [(abs_lt.mp hG).1, hE.2, hnot.1, hδ_pos]
        have hu := gnpProb_union_le hp_pos.le hp_lt1.le
          (fun G => ¬ (((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t + 2 * δ_sl))) (fun G => ¬ Good G)
        rw [gnpProb_compl, gnpProb_compl] at hu
        linarith only [hmono, hu]
      -- Lower bound on `P(Ev)`: `{X > -(t - δ_sl)} ∩ Good ⊆ Ev`:
      have hP_lb : 1 - gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t - δ_sl))
          - (1 - gnpProb n (p n) Good) ≤ gnpProb n (p n) Ev := by
        have hmono : gnpProb n (p n) (fun G => ¬ Ev G)
            ≤ gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t - δ_sl) ∨ ¬ Good G) := by
          refine gnpProb_mono hp_pos.le hp_lt1.le fun G hnotE => ?_
          by_contra hnot; push Not at hnot
          apply hnotE
          have hG := hGood_approx G hnot.2
          exact ⟨hG.1, by linarith only [(abs_lt.mp hG.2).2, hnot.1]⟩
        have hu := gnpProb_union_le hp_pos.le hp_lt1.le
          (fun G => ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t - δ_sl)) (fun G => ¬ Good G)
        rw [gnpProb_compl] at hu
        have hc := gnpProb_compl (n := n) (p n) Ev
        linarith only [hmono, hu, hc]
      rw [Real.dist_eq] at hlo hhi
      have hsym_lo := stdNormalCDF_symm (t - δ_sl)
      have hsym_hi := stdNormalCDF_symm (t + 2 * δ_sl)
      have hlip_lo := stdNormalCDF_sub_le_abs (t - δ_sl) t
      have hlip_hi := stdNormalCDF_sub_le_abs (t + 2 * δ_sl) t
      rw [show t - δ_sl - t = -δ_sl by ring, abs_neg, abs_of_pos hδ_pos] at hlip_lo
      rw [show t + 2 * δ_sl - t = 2 * δ_sl by ring, abs_of_pos (show 0 < 2 * δ_sl by linarith only [hδ_pos])] at hlip_hi
      have hδ_le : δ_sl ≤ η / 8 := min_le_left _ _
      change dist (gnpProb n (p n) Ev) (stdNormalCDF t) < η
      rw [Real.dist_eq, abs_lt]; constructor
      · linarith only [hP_lb, (abs_lt.mp hlo).2, hgood, hsym_lo, (abs_le.mp hlip_lo).1, hδ_le, hη]
      · linarith only [hP_ub, (abs_lt.mp hhi).1, hgood, hsym_hi, (abs_le.mp hlip_hi).2, hδ_le, hη]
    exact Filter.eventually_atTop.mp hall
  · -- (3) **UNCONDITIONAL LLN FAILURE** via `hypergeom_le_exp_neg_sq_mul_gnp`!
    intro δ hδ
    have hlog_big' : ∀ᶠ n : ℕ in atTop, max (10000 / δ ^ 2) 10000 ≤ Real.log (n : ℝ) :=
      tendsto_log_nat_atTop.eventually_ge_atTop _
    have herr_ev : ∀ᶠ n : ℕ in atTop,
        1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) ≤ 1 := by
      have hω₀2_div : Tendsto (fun n : ℕ => (ω₀ n) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
        have hhi : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) :=
          ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_log_nat_atTop).congr
            fun n => by simp
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
        · filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h2; positivity
        · filter_upwards [hω₀_top.eventually_ge_atTop 0, tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h1 h2
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 (min_le_right _ _) 2) (by linarith)
      have hsum : Tendsto (fun n : ℕ => 1000 * (ω₀ n / Real.log (n : ℝ)) + 1000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ))) atTop (nhds 0) := by
        simpa using (hω₀_div_log.const_mul 1000).add (hω₀2_div.const_mul 1000)
      filter_upwards [hsum.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
      linarith only [hn, show 1000 * (ω₀ n / Real.log (n : ℝ)) = 1000 * ω₀ n / Real.log (n : ℝ) by ring,
        show 1000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) = 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) by ring]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hGood_tendsto_one tendsto_const_nhds ?_ ?_
    · filter_upwards [hp0, hp1, hlog_big, hn001_ev, hlog2_ev, hp_lo, hp_hi, hω_top.eventually_ge_atTop 4,
        hω_ub, hω₀_top.eventually_ge_atTop 4, hk_lo, hk_hi, hstruct, herr_ev, hlog_big'] with
        n hp_pos hp_lt1 hlog hn001 hlog2r hplo hphi hω4 hωhi hω₀4 hkl hkh hs herr hbig
      refine gnpProb_mono hp_pos.le hp_lt1.le fun G hG => ?_
      set N := n.choose 2
      set m := Nat.floor (p n * (N : ℝ))
      set M := G.edgeFinset.card
      set σ_e := sigma_edge n (p n) (k n)
      set σ_bin := Real.sqrt (p n * (1 - p n) * (N : ℝ))
      set F_bal := equitableMonoPairs n (k n)
      have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hs.1; omega)
      have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs.1
        nlinarith only [hnR]
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
      have hp_le2 : p n ≤ 2 / Real.log (n : ℝ) := le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
      have hp_le14 : p n ≤ 1 / 4 := le_trans hp_le2 (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
      have h1p : (3 / 4 : ℝ) ≤ 1 - p n := by linarith only [hp_le14]
      have hσe_lo : (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ σ_e := hs.2.2.2.2.2.2.2.1
      have hσe_pos : 0 < σ_e := lt_of_lt_of_le (by positivity) hσe_lo
      have hM_le : M ≤ N := card_edgeFinset_le_choose_two G
      have hm_le : m ≤ N := Nat.floor_le_of_le (by nlinarith only [hp_le14, hN_pos])
      -- Step A: `E_{G(n, m)}[Z_all] ≤ 2 * exp(-(1/2) σ_e² + 3) * E_{G(n, p)}[Z_all]` via `hypergeom_le_exp_neg_sq_mul_gnp` on `T_m`!
      set q_m := -Real.log (1 - (m : ℝ) / (N : ℝ))
      set t_m := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
      set L2_m := 2 * (k n : ℝ) / q_m
      set T_m := tameColorings n (k n) t_m L2_m
      have hfac_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hE_gnp_pos : 0 < gnpExp n (p n) (fun H => Z_all H (k n)) := by
        unfold Z_all Y_all gnpExp
        simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]; refine div_pos ?_ hfac_pos
        have hbot : (0 : ℝ) < gnpWeight n (p n) (⊥ : SimpleGraph (Fin n)) * (Fintype.card ((⊥ : SimpleGraph (Fin n)).Coloring (Fin (k n))) : ℝ) := by
          have hw : 0 < gnpWeight n (p n) ⊥ := by
            unfold gnpWeight
            exact mul_pos (pow_pos hp_pos _) (pow_pos (by linarith only [hp_lt1]) _)
          have hc : 0 < Fintype.card ((⊥ : SimpleGraph (Fin n)).Coloring (Fin (k n))) := by
            rw [Fintype.card_pos_iff]
            exact ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, hs.2.1⟩) (fun {u v} h => by simp at h)⟩
          exact mul_pos hw (Nat.cast_pos.mpr hc)
        exact lt_of_lt_of_le hbot (Finset.single_le_sum (f := fun H => gnpWeight n (p n) H * (Fintype.card (H.Coloring (Fin (k n))) : ℝ))
          (fun H _ => mul_nonneg (gnpWeight_nonneg hp_pos.le hp_lt1.le H) (Nat.cast_nonneg _)) (Finset.mem_univ ⊥))
      have hEm_le_Ep : gnmExp n m (fun H => Z_all H (k n)) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => Z_all H (k n)) := by
        -- Apply `tame_mass_half_of_qs_close` at `m`:
        have hm1 : 1 ≤ m := by
          have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) ≤ p n * (N : ℝ) :=
            mul_le_mul hplo hN_ge (by positivity) hp_pos.le
          have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
          have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
          have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
          rw [hrw] at h1
          exact Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ p n * (N : ℝ) by norm_num; nlinarith only [h1, h43, hlogn12])
        have hm_lt : m < N := by
          have h1 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
          exact_mod_cast (show (m : ℝ) < (N : ℝ) by linarith only [h1, hN_pos])
        have hpm_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) / (N : ℝ) := by
          have h1 : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
          have h2 : (10 : ℝ) ≤ p n * (N : ℝ) := by
            have ha := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
            have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
              rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
            have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
            have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
            rw [hrw] at ha; nlinarith only [ha, h43, hlogn12]
          rw [le_div_iff₀ hN_pos]; nlinarith only [h1, h2, hplo, hN_pos]
        have hpm_hi : (m : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
          have h1 : (m : ℝ) / (N : ℝ) ≤ p n := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
          have h2 : (2 - ε) / Real.log (n : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
          linarith only [h1, hphi, h2]
        have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
        have hpN_ge10 : (10 : ℝ) ≤ p n * (N : ℝ) := by
          have ha := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
          have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
          have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
          have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
          rw [hrw] at ha; nlinarith only [ha, h43, hlogn12]
        have hσ_ge1 : 1 ≤ σ_bin := by
          dsimp only [σ_bin]; rw [Real.le_sqrt (by norm_num) (by positivity)]
          have h2' := mul_le_mul hpN_ge10 h1p (by norm_num) (by positivity)
          have hrw2 : p n * (N : ℝ) * (1 - p n) = p n * (1 - p n) * (N : ℝ) := by ring
          nlinarith only [h2', hrw2]
        have hm_win : |(m : ℝ) - p n * (N : ℝ)| ≤ ω n * σ_bin := by
          have h1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))], by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
          nlinarith only [h1, hσ_ge1, hω4]
        have hMlo : M_minus n (p n) (ω n) ≤ m := by
          unfold M_minus
          by_cases hneg : p n * (N : ℝ) - ω n * σ_bin ≤ 0
          · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
          · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [(abs_le.mp hm_win).1])
        have hMhi : m ≤ M_plus n (p n) (ω n) := by
          unfold M_plus
          exact le_min (by exact_mod_cast le_trans (show (m : ℝ) ≤ p n * (N : ℝ) + ω n * σ_bin by linarith only [(abs_le.mp hm_win).2]) (Nat.le_ceil _)) hm_le
        have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
        have hMplus_le : M_plus n (p n) (ω n) ≤ n.choose 2 := min_le_right _ _
        have hK1 := K_gnm_monotone_m (by have := hs.1; omega) hMlo hm_le hη1
        have hK2 := K_gnm_monotone_m (by have := hs.1; omega) hMhi hMplus_le hη1
        have hsm_m := near_threshold_second_moment_single (k := k n) hε0 hε2 hs.1 hm1 hm_lt hlog hn001 hlog2 hpm_lo hpm_hi hω4 hωhi
          (by omega) (le_trans (by exact_mod_cast (show k n - K_gnm n m (1 / ω n) ≤ k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
            (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1) (by positivity))))
        dsimp only at hsm_m
        have htm := tame_mass_half_of_qs_close hε0 hε2 hs.1 hs.2.1 hs.2.2.1 hm1 hm_lt hlog hn001 hpm_lo hpm_hi hsm_m.1
        dsimp only at htm
        -- `Z_all_gnm n m (k n) ≤ 2 * E_m[Y_{T_m}] / k!`:
        have hZall_le_2T : gnmExp n m (fun H => Z_all H (k n))
            ≤ 2 * (gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ)) := by
          rw [gnmExp_Z_all_eq]
          change Z_all_gnm n m (k n) ≤ 2 * (gnmExp n m (fun H => (tameColoringCount H (k n) t_m L2_m : ℝ)) / ((k n).factorial : ℝ))
          dsimp only [t_m, L2_m, q_m, N]
          linarith only [htm.2.2]
        -- Compare `E_m[Y_{T_m}]` vs `E_p[Y_{T_m}]` term by term via `hypergeom_le_exp_neg_sq_mul_gnp`!
        have hTm_cmp : gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ))
            ≤ Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => (coloringSubsetCount T_m H : ℝ)) := by
          rw [gnmExp_coloringSubsetCount, gnpExp_coloringSubsetCount, Finset.mul_sum]
          refine Finset.sum_le_sum fun σ_col hσ_mem => ?_
          have hF_ge : F_bal ≤ (monoEdges σ_col).card := equitableMonoPairs_le_card_monoEdges hs.2.1 σ_col
          have hF_le_N8 : ((monoEdges σ_col).card : ℝ) ≤ (N : ℝ) / 8 := by
            have hq_ge : (1 / 2 : ℝ) * p n ≤ q_m := by
              have h1 : (m : ℝ) / (N : ℝ) ≤ q_m := by dsimp only [q_m]; linarith only [log_one_sub_le (show (m : ℝ) / (N : ℝ) < 1 from (div_lt_one hN_pos).mpr (by exact_mod_cast hm_lt))]
              have h2 : (1 / 2 : ℝ) * p n ≤ (m : ℝ) / (N : ℝ) := by
                have ha : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
                rw [le_div_iff₀ hN_pos]; linarith only [ha, hpN_ge10]
              exact le_trans h2 h1
            have hq_pos : 0 < q_m := lt_of_lt_of_le (by positivity) hq_ge
            have hL2 := (Finset.mem_filter.mp hσ_mem).2.2
            dsimp only [L2_m] at hL2
            have h1 : ((monoEdges σ_col).card : ℝ) ≤ (F_bal : ℝ) + (k n : ℝ) / q_m := by
              have := monoEdges_card_sub_equitable_le_half_L2 hs.2.1 σ_col; rw [Nat.cast_sub hF_ge] at this
              linarith only [this, hL2, show (1 / 2 : ℝ) * (2 * (k n : ℝ) / q_m) = (k n : ℝ) / q_m by ring]
            have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
            have hk_ge32 : (32 : ℝ) ≤ (k n : ℝ) :=
              le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)))) hs.2.2.2.1
            have hkn_le : (k n : ℝ) / (n : ℝ) ≤ 4 * p n / Real.log (n : ℝ) := by
              rw [div_le_div_iff₀ hn_pos hlogn_pos]
              have h1' := (div_le_iff₀ (by positivity : 0 < 2 * p n)).mp hs.2.2.2.2.2.1
              have h2' := mul_le_mul_of_nonneg_right h1' hk_pos.le
              have hrw : (n : ℝ) / (k n : ℝ) * (2 * p n) * (k n : ℝ) = (n : ℝ) * (2 * p n) := by field_simp [hk_pos.ne']
              rw [hrw] at h2'; linarith only [h2']
            have hsq : ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ 16 * p n ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
              calc ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ (4 * p n / Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hkn_le 2
                _ = 16 * p n ^ 2 / (Real.log (n : ℝ)) ^ 2 := by ring
            have hkq : (k n : ℝ) / q_m ≤ (n : ℝ) * ((n : ℝ) / (k n : ℝ)) / 4 := by
              have hrat : (k n : ℝ) / q_m / ((n : ℝ) * ((n : ℝ) / (k n : ℝ))) ≤ 1 / 4 := by
                have hid : (k n : ℝ) / q_m / ((n : ℝ) * ((n : ℝ) / (k n : ℝ))) = ((k n : ℝ) / (n : ℝ)) ^ 2 / q_m := by
                  field_simp [hk_pos.ne', hn_pos.ne', hq_pos.ne']
                rw [hid]
                have h1' := div_le_div₀ (by positivity) hsq (by positivity : 0 < (1 / 2 : ℝ) * p n) hq_ge
                have hrw : 16 * p n ^ 2 / Real.log (n : ℝ) ^ 2 / ((1 / 2 : ℝ) * p n) = 32 * p n / (Real.log (n : ℝ)) ^ 2 := by
                  field_simp [hp_pos.ne', hlogn_pos.ne']; ring
                have h2' : 32 * p n / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 4 := by
                  rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by norm_num)]; nlinarith only [hp_le14, hlogn12]
                linarith only [h1', hrw, h2']
              exact (div_le_iff₀ (by positivity)).mp hrat |> fun h => by linarith only [h]
            have hFeq_hi := equitableMonoPairs_le_ns_half (n := n) hs.2.1
            have h1s : (n : ℝ) * ((n : ℝ) / (k n : ℝ) + 1) / 2 ≤ (3 / 4 : ℝ) * ((n : ℝ) * ((n : ℝ) / (k n : ℝ))) := by
              have h2_le : (2 : ℝ) ≤ (n : ℝ) / (k n : ℝ) := by nlinarith only [hs.2.2.2.2.1, hlogn12]
              nlinarith only [h2_le, hn_pos]
            have hns : (n : ℝ) * ((n : ℝ) / (k n : ℝ)) ≤ (n : ℝ) ^ 2 / 32 := by
              rw [show (n : ℝ) * ((n : ℝ) / (k n : ℝ)) = (n : ℝ) ^ 2 / (k n : ℝ) by ring]
              exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hk_ge32
            linarith only [h1, hFeq_hi, hkq, h1s, hns, hN_ge]
          have h2F : 2 * (monoEdges σ_col).card ≤ N := by
            exact_mod_cast (show ((2 * (monoEdges σ_col).card : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_le_N8, hN_pos])
          have hFm_lt : (monoEdges σ_col).card + m < N := by
            have hmN4 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
            exact_mod_cast (show (((monoEdges σ_col).card + m : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith only [hF_le_N8, hmN4, hN_pos])
          have hhyp := hypergeom_le_exp_neg_sq_mul_gnp (N := n.choose 2) (F := (monoEdges σ_col).card) (m := m) (p := p n)
            hp_pos.le hp_lt1 (by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]) h2F hFm_lt
          rw [← card_monoEdges σ_col]
          refine le_trans hhyp (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg (by linarith only [hp_lt1]) _))
          have hσe_sq : σ_e ^ 2 = (F_bal : ℝ) ^ 2 * (p n / ((1 - p n) * (N : ℝ))) := by
            dsimp only [σ_e, sigma_edge]; rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hF_geR : (F_bal : ℝ) ≤ ((monoEdges σ_col).card : ℝ) := by exact_mod_cast hF_ge
          have hsq_ge : (F_bal : ℝ) ^ 2 - (F_bal : ℝ) ≤ ((monoEdges σ_col).card : ℝ) * (((monoEdges σ_col).card : ℝ) - 1) := by
            rcases Nat.eq_zero_or_pos (monoEdges σ_col).card with h0 | hpos
            · have hF0 : F_bal = 0 := by omega
              rw [h0, hF0]; norm_num
            · have h1 : (1 : ℝ) ≤ ((monoEdges σ_col).card : ℝ) := by exact_mod_cast hpos
              nlinarith only [hF_geR, Nat.cast_nonneg (α := ℝ) F_bal, h1]
          have hterm1 : (1 / 2 : ℝ) * σ_e ^ 2 - 1 ≤ p n * ((monoEdges σ_col).card : ℝ) * (((monoEdges σ_col).card : ℝ) - 1) / (2 * (1 - p n) * (N : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hsq_ge (show 0 ≤ p n / (2 * (1 - p n) * (N : ℝ)) by positivity)
            have hrw1 : p n / (2 * (1 - p n) * (N : ℝ)) * (((monoEdges σ_col).card : ℝ) * (((monoEdges σ_col).card : ℝ) - 1))
                = p n * ((monoEdges σ_col).card : ℝ) * (((monoEdges σ_col).card : ℝ) - 1) / (2 * (1 - p n) * (N : ℝ)) := by ring
            have hrw2 : p n / (2 * (1 - p n) * (N : ℝ)) * ((F_bal : ℝ) ^ 2 - (F_bal : ℝ))
                = (1 / 2 : ℝ) * σ_e ^ 2 - p n * (F_bal : ℝ) / (2 * (1 - p n) * (N : ℝ)) := by
              rw [hσe_sq]; field_simp [hN_pos.ne', (show 1 - p n ≠ 0 by linarith only [h1p])]
            have hFbal_le : (F_bal : ℝ) ≤ (N : ℝ) := le_trans hF_geR (by linarith only [hF_le_N8, hN_pos])
            have hlin_sm : p n * (F_bal : ℝ) / (2 * (1 - p n) * (N : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]; nlinarith only [hFbal_le, hp_le14, h1p, hN_pos]
            linarith only [h1, hrw1, hrw2, hlin_sm]
          have hterm2 : 2 * ((monoEdges σ_col).card : ℝ) / ((1 - p n) * (N : ℝ)) ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith only [hF_le_N8, h1p, hN_pos]
          linarith only [hterm1, hterm2]
        have hTm_le_Ep : gnpExp n (p n) (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ)
            ≤ gnpExp n (p n) (fun H => Z_all H (k n)) := by
          unfold Z_all Y_all gnpExp; simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ =>
            mul_le_mul_of_nonneg_left ?_ (gnpWeight_nonneg hp_pos.le hp_lt1.le H)) hfac_pos.le
          rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
        have hdiv := div_le_div_of_nonneg_right hTm_cmp hfac_pos.le
        rw [mul_div_assoc] at hdiv
        have h1 := le_trans hdiv (mul_le_mul_of_nonneg_left hTm_le_Ep (Real.exp_pos _).le)
        linarith only [hZall_le_2T, mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)]
      -- Step B: On `Good G`, `Z_all G ≤ 2 * E_M[Z_all] ≤ 2 * exp((ω₀ + 1) σ_e + 18) * E_m[Z_all]`!
      have hEZM_pos : 0 < gnmExp n M (fun H => Z_all H (k n)) := by
        by_contra hle; push Not at hle
        have h0 : gnmExp n M (fun H => Z_all H (k n)) = 0 :=
          le_antisymm hle (div_nonneg (Finset.sum_nonneg fun H _ => Z_all_nonneg H (k n)) (Nat.cast_nonneg _))
        have h2 := hG.2; rw [h0, div_zero, zero_sub, abs_neg, abs_one] at h2; linarith
      have hZG_le : Z_all G (k n) ≤ 2 * gnmExp n M (fun H => Z_all H (k n)) := by
        have h1 := (div_lt_iff₀ hEZM_pos).mp (by linarith only [(abs_lt.mp hG.2).2] : Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n)) < 3 / 2)
        linarith only [h1, hEZM_pos]
      have hlin := hs.2.2.2.2.2.2.2.2.2 M hM_le hG.1
      have hEZm_pos : 0 < gnmExp n m (fun H => Z_all H (k n)) := by
        rw [gnmExp_Z_all_eq]
        have hFm : equitableMonoPairs n (k n) + m ≤ N := by
          have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
          have hk_ge32 : (32 : ℝ) ≤ (k n : ℝ) :=
            le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)))) hs.2.2.2.1
          have hFeq := equitableMonoPairs_le_ns_half (n := n) hs.2.1
          have h1 : (equitableMonoPairs n (k n) : ℝ) ≤ (N : ℝ) / 2 := by
            have hns : (n : ℝ) * ((n : ℝ) / (k n : ℝ)) ≤ (n : ℝ) ^ 2 / 32 := by
              rw [show (n : ℝ) * ((n : ℝ) / (k n : ℝ)) = (n : ℝ) ^ 2 / (k n : ℝ) by ring]
              exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hk_ge32
            have h2_le : (2 : ℝ) ≤ (n : ℝ) / (k n : ℝ) := by nlinarith only [hs.2.2.2.2.1, hlogn12]
            nlinarith only [hFeq, hns, hN_ge, hn_pos, h2_le]
          have hmN4 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
          exact_mod_cast (show ((equitableMonoPairs n (k n) + m : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [h1, hmN4, hN_pos])
        exact (Z_eq_and_all_gnm_pos hs.2.1 hFm).2
      have hEM_le_Em : gnmExp n M (fun H => Z_all H (k n)) ≤ Real.exp ((ω₀ n + 1) * σ_e + 18) * gnmExp n m (fun H => Z_all H (k n)) := by
        have h1 := (abs_le.mp hlin).2
        have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
        have hkp1 : (k n : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg hk_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hk_pos _)]
          exact Real.one_le_rpow (by exact_mod_cast hs.2.1) (by positivity)
        have hshift_le : -((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ)) ≤ (ω₀ n + 1) * σ_e := by
          have hσb_ge1 : 1 ≤ σ_bin := by
            dsimp only [σ_bin]; rw [Real.le_sqrt (by norm_num) (by positivity)]
            have ha := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
            have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
              rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
            have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
            have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
            rw [hrw] at ha
            have h1' : (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by nlinarith only [ha, h43, sq_nonneg (Real.log (n : ℝ))]
            have h2' := mul_le_mul h1' h1p (by norm_num) (by positivity)
            have hrw2 : p n * (N : ℝ) * (1 - p n) = p n * (1 - p n) * (N : ℝ) := by ring
            nlinarith only [h2', hrw2, hlogn12]
          have hMm : |(M : ℝ) - (m : ℝ)| ≤ (ω₀ n + 1) * σ_bin := by
            have h1' := abs_sub ((M : ℝ) - p n * (N : ℝ)) ((m : ℝ) - p n * (N : ℝ))
            have hrw : (M : ℝ) - p n * (N : ℝ) - ((m : ℝ) - p n * (N : ℝ)) = (M : ℝ) - (m : ℝ) := by ring
            rw [hrw] at h1'
            have hm1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))], by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
            nlinarith only [h1', hG.1, hm1, hσb_ge1]
          have hF_σ : ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * σ_bin = σ_e := by
            dsimp only [σ_e, sigma_edge, σ_bin, F_bal, N]
            have hNpos' : (0 : ℝ) < (n.choose 2 : ℝ) := hN_pos
            rw [Real.sqrt_div hp_pos.le, mul_assoc (p n), Real.sqrt_mul hp_pos.le]
            have hsq : Real.sqrt ((1 - p n) * (n.choose 2 : ℝ)) ^ 2 = (1 - p n) * (n.choose 2 : ℝ) :=
              Real.sq_sqrt (by positivity)
            field_simp [(Real.sqrt_pos.mpr (show 0 < (1 - p n) * (n.choose 2 : ℝ) by positivity)).ne']
            rw [hsq]; ring
          have habs : -((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ)) ≤ ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * |(M : ℝ) - (m : ℝ)| := by
            have hnn : 0 ≤ (F_bal : ℝ) / ((1 - p n) * (N : ℝ)) := by positivity
            have hneg : -((M : ℝ) - (m : ℝ)) ≤ |(M : ℝ) - (m : ℝ)| := neg_le_abs _
            have hm := mul_le_mul_of_nonneg_left hneg hnn
            linarith only [hm]
          have hm := mul_le_mul_of_nonneg_left hMm (show 0 ≤ (F_bal : ℝ) / ((1 - p n) * (N : ℝ)) by positivity)
          rw [show (F_bal : ℝ) / ((1 - p n) * (N : ℝ)) * ((ω₀ n + 1) * σ_bin) = (ω₀ n + 1) * ((F_bal : ℝ) / ((1 - p n) * (N : ℝ)) * σ_bin) by ring, hF_σ] at hm
          linarith only [habs, hm]
        have hlog_ub : Real.log (gnmExp n M (fun H => Z_all H (k n))) ≤ (ω₀ n + 1) * σ_e + 18 + Real.log (gnmExp n m (fun H => Z_all H (k n))) := by
          linarith only [h1, herr, hkp1, hshift_le]
        have hexp := Real.exp_le_exp.mpr hlog_ub
        rwa [Real.exp_add, Real.exp_log hEZM_pos, Real.exp_log hEZm_pos] at hexp
      -- Combine Steps A and B:
      rw [div_le_iff₀ hE_gnp_pos]
      have hcomb : Z_all G (k n) ≤ 4 * Real.exp ((ω₀ n + 1) * σ_e + 21 - (1 / 2 : ℝ) * σ_e ^ 2) * gnpExp n (p n) (fun H => Z_all H (k n)) := by
        have h1 := le_trans hZG_le (mul_le_mul_of_nonneg_left (le_trans hEM_le_Em (mul_le_mul_of_nonneg_left hEm_le_Ep (Real.exp_pos _).le)) (by norm_num : (0 : ℝ) ≤ 2))
        refine le_trans h1 (le_of_eq ?_)
        rw [show 2 * (Real.exp ((ω₀ n + 1) * σ_e + 18) * (2 * Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => Z_all H (k n))))
            = 4 * (Real.exp ((ω₀ n + 1) * σ_e + 18) * Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3)) * gnpExp n (p n) (fun H => Z_all H (k n)) by ring,
          ← Real.exp_add]
        congr 3; ring
      refine le_trans hcomb (mul_le_mul_of_nonneg_right ?_ hE_gnp_pos.le)
      have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h; linarith
      have hprod : 4 * Real.exp ((ω₀ n + 1) * σ_e + 21 - (1 / 2 : ℝ) * σ_e ^ 2)
          ≤ Real.exp ((ω₀ n + 1) * σ_e + 23 - (1 / 2 : ℝ) * σ_e ^ 2) := by
        have hm := mul_le_mul_of_nonneg_right h4_le (Real.exp_pos ((ω₀ n + 1) * σ_e + 21 - (1 / 2 : ℝ) * σ_e ^ 2)).le
        rw [← Real.exp_add] at hm; convert hm using 2; ring
      refine le_trans hprod (Real.exp_le_exp.mpr ?_)
      -- Need `(ω₀ n + 1) * σ_e + 23 ≤ δ * σ_e ^ 2`!
      -- Since `ω₀ n ≤ log n` and `σ_e ≥ (1/10) (log n)^{3/2}`, `(log n)^3 ≤ 100 σ_e^2` and `hbig` gives `1000 (log n)^2 + 1000 / δ^2 ≤ (log n)^3`!
      have hσe_sq_ge : (1 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤ σ_e ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hσe_lo 2
        rw [mul_pow, ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hlogn_pos.le] at h1
        norm_num at h1; exact h1
      have hω1_le : ω₀ n + 1 ≤ 2 * Real.log (n : ℝ) := by
        have : ω₀ n ≤ Real.log (n : ℝ) := le_trans (hω₀_le_ω n) hωhi
        linarith only [this, hlogn12]
      have hδσ : 2 * Real.log (n : ℝ) ≤ (δ / 2) * σ_e := by
        have hsq : (2 * Real.log (n : ℝ)) ^ 2 ≤ ((δ / 2) * σ_e) ^ 2 := by
          have h1 : 10000 / δ ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hbig
          have h2 : 10000 ≤ δ ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hδ)).mp h1]
          have h3 : 4 * (Real.log (n : ℝ)) ^ 2 ≤ (δ ^ 2 / 400) * (Real.log (n : ℝ)) ^ 3 := by
            have hm := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.log (n : ℝ)))
            have hrw : (Real.log (n : ℝ)) ^ 2 * (δ ^ 2 * Real.log (n : ℝ)) = δ ^ 2 * (Real.log (n : ℝ)) ^ 3 := by ring
            rw [hrw] at hm; nlinarith only [hm, sq_nonneg (Real.log (n : ℝ))]
          rw [mul_pow, mul_pow]; nlinarith only [h3, hσe_sq_ge, sq_nonneg δ]
        have hpos : 0 ≤ (δ / 2) * σ_e := by positivity
        nlinarith only [hsq, hlogn_pos, hpos]
      have h23 : (23 : ℝ) ≤ (δ / 2) * σ_e ^ 2 := by
        have h1 : 10000 / δ ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hbig
        have h2 : 10000 ≤ δ ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hδ)).mp h1]
        have hlog3_ge : (10 : ℝ) ^ 36 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn12, sq_nonneg (Real.log (n : ℝ))]
        have hσ_lo1 : (10000 : ℝ) ≤ σ_e ^ 2 := by linarith only [hσe_sq_ge, hlog3_ge]
        by_cases hδ1 : δ ≤ 1
        · have h3 : 10000 ≤ δ * Real.log (n : ℝ) := by nlinarith only [h2, hδ, hδ1, hlogn_pos]
          have h4 : 100 ≤ δ * σ_e ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left hσe_sq_ge hδ.le
            have hlog2_ge : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
            have hrw : (Real.log (n : ℝ)) ^ 3 = (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) := by ring
            rw [hrw] at hm
            nlinarith only [hm, h3, hlog2_ge, hlogn_pos]
          linarith only [h4]
        · push Not at hδ1; nlinarith only [hδ1, hσ_lo1]
      nlinarith only [hω1_le, hδσ, h23, hσe_pos]
    · filter_upwards [hp0, hp1] with n hp_pos hp_lt1
      exact gnpProb_le_one hp_pos.le hp_lt1.le _

end ChiGnpE2E
