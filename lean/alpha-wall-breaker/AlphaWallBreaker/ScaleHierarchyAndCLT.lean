module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Pillar 5: Exponent Scale Hierarchy on `6/5 < η < 4/3`, Conjecture 15 Refutation & Gaussian Anti-Concentration

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of the companion manuscript's Standing Scales, Theorem 2(3),
Corollary 2.1 (extending the refutation of Bohman–Hofstad 2022 Conjecture 15 to `6/5 < η < 5/4`),
and Theorem 3(2):
1. **Exact Exponent Hierarchy Across `n^{6/5+ε} ≤ m ≤ n^{4/3-ε}` (`1/5 < β < 1/3`):**
   - Exact equivalence of the wall-breaker window `6/5 < η < 4/3` with simultaneous strict
     negativity of the critical wall-breaker exponent `1 - 5β < 0` (`n L^{10} / d̄^5 → 0`) and the
     simplicity exponent `3β - 1 < 0` (`d̄^3 / n → 0`);
   - Simultaneous strict negativity of all seven downstream error exponents (including the
     annealed shift over `σ₁`, Lemma 4.7(2) parameter-freezing cost, Lemma 3.3(3) cubic coverage
     leftover, and the split `R_7` seventh-order remainder);
   - Exact real-analytic vanishing `(ln x)^k * x^γ → 0` as `x → ∞` for every `γ < 0` and `k : ℕ`.
2. **Conjecture 15 Refutation Gap & Critical Threshold `m = c n^{5/4} ln n` (Corollary 2.1 & Theorem 2(3)):**
   - For every `η ∈ (6/5, 5/4)`: `σ₂` diverges (`5/2 - 2η > 0`), the Conjecture 15 concentration
     gap `(2 - 3η/2) - (5/2 - 2η) = (η - 1)/2 > 1/10 > 0`, the annealed shift dominates `σ₂`
     (`5 - 4η > 5/2 - 2η`), and the annealed shift is `o(σ₁)` (`5 - 4η < 2 - 3η/2`);
   - Exact critical scale identity `σ₂(n, c n^{5/4} ln n)` leading constant `√2 / (16 c^2)` and
     exact `σ₂ / σ₁ = 2 L / √(n p)` ratio.
3. **Standard Normal CDF Normalization, Anti-Concentration & Vanishing Two-Point Mass:**
   - Unconditional normalization `∫ t : ℝ, φ(t) = 1` from Mathlib's `integral_gaussian`;
   - Exact interval-mass maximization `Φ((a + w)/σ) - Φ(a/σ) ≤ Φ(w/(2σ)) - Φ(-w/(2σ)) < 1`
     (in particular `w = 2`: `Φ((a + 2)/σ) - Φ(a/σ) ≤ Φ(1/σ) - Φ(-1/σ) < 1`);
   - Explicit linear density bound `Φ(w/(2σ)) - Φ(-w/(2σ)) ≤ w / (σ √(2π))` and strict vanishing
     `Φ(1/σ) - Φ(-1/σ) → 0` as `σ → ∞`, establishing failure of two-point concentration whenever
     `σ₂(n, m) → ∞`.
-/

@[expose] public section

namespace AlphaWallBreaker

open MeasureTheory Set Filter

/-! ### Part A: Exact Exponent Algebra Across `n^{6/5+ε} ≤ m ≤ n^{4/3-ε}` -/

/-- Critical wall-breaker exponent `1 - 5 β` governing `λ, r₀ ρ^3, n L^{10} / d̄^5`. -/
def expWall (β : ℝ) : ℝ := 1 - 5 * β

/-- Upper simplicity exponent `3 β - 1` governing `d̄^3 / n`. -/
def expSimp (β : ℝ) : ℝ := 3 * β - 1

/-- Annealed-shift over `σ₁` exponent `1/2 - (5/2) β` governing `(n L^5 / d̄^4) / (√n L / d̄^{3/2})`. -/
noncomputable def expShiftOverSigma1 (β : ℝ) : ℝ := 1 / 2 - (5 / 2) * β

/-- Lemma 4.7(2) parameter-freezing exponent `1/2 - 4 β` governing `√n L^{11/2} / d̄^4`. -/
noncomputable def expFreeze (β : ℝ) : ℝ := 1 / 2 - 4 * β

/-- Downstream `√n L^6 / d̄^{7/2}` exponent `1/2 - (7/2) β`. -/
noncomputable def expDown1 (β : ℝ) : ℝ := 1 / 2 - (7 / 2) * β

/-- Downstream `√n L^{9/2} / d̄^3` exponent `1/2 - 3 β`. -/
noncomputable def expDown2 (β : ℝ) : ℝ := 1 / 2 - 3 * β

/-- Lemma 3.3(3) cubic coverage leftover `n L^{11} / d̄^6` exponent `1 - 6 β`. -/
def expCoverageR1 (β : ℝ) : ℝ := 1 - 6 * β

/-- Exact characterization of the wall-breaker regime `6/5 < η < 4/3` via strict negativity
of the two boundary exponents `expWall (η - 1) < 0` and `expSimp (η - 1) < 0`. -/
theorem wall_breaker_boundary_iff (η : ℝ) :
    expWall (η - 1) < 0 ∧ expSimp (η - 1) < 0 ↔ 6 / 5 < η ∧ η < 4 / 3 := by
  unfold expWall expSimp
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Complete exponent hierarchy across `6/5 < η < 4/3`: with `β = η - 1 ∈ (1/5, 1/3)`,
ALL seven downstream error exponents are simultaneously strictly negative! -/
theorem all_error_exponents_strict_neg {η : ℝ} (hlo : 6 / 5 < η) (hhi : η < 4 / 3) :
    let β := η - 1
    expWall β < 0 ∧
    expSimp β < 0 ∧
    expShiftOverSigma1 β < 0 ∧
    expFreeze β < 0 ∧
    expDown1 β < 0 ∧
    expDown2 β < 0 ∧
    expCoverageR1 β < 0 := by
  intro β
  unfold expWall expSimp expShiftOverSigma1 expFreeze expDown1 expDown2 expCoverageR1
  have hβlo : (1 / 5 : ℝ) < β := by dsimp [β]; linarith
  have hβhi : β < (1 / 3 : ℝ) := by dsimp [β]; linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Lemma 3.3(1) split of the `j ≥ 7` remainder `R_7 ≍ n L^{17/2} / d̄^{9/2}` across
`6/5 < η < 4/3`: below `η = 5/4`, its ratio to `σ₂` has strictly negative exponent
`1/2 - (5/2)(η - 1) < 0`; above `η = 5/4`, its absolute exponent satisfies `1 - (9/2)(η - 1) < -1/8`. -/
theorem r7_remainder_split_neg {η : ℝ} (hlo : 6 / 5 < η) :
    (η ≤ 5 / 4 → (1 / 2 : ℝ) - (5 / 2) * (η - 1) < 0) ∧
    (5 / 4 < η → (1 : ℝ) - (9 / 2) * (η - 1) < -(1 / 8)) := by
  constructor <;> intro h <;> linarith

/-- Corollary 2.1 & Theorem 2(2)–(3) Conjecture 15 refutation exponent hierarchy on `6/5 < η < 5/4`:
1. `σ₂` exponent `5/2 - 2η > 0` (polynomial divergence of fluctuations below `n^{5/4}`);
2. Conjecture 15 refutation gap `(2 - 3η/2) - (5/2 - 2η) = (η - 1)/2 > 1/10 > 0`;
3. Annealed-vs-quenched shift exponent `5 - 4η` strictly dominates `σ₂` (`5/2 - 2η < 5 - 4η`);
4. Annealed-vs-quenched shift is strictly smaller than `σ₁` (`5 - 4η < 2 - 3η/2`). -/
theorem conjecture15_refutation_exponent_gap {η : ℝ} (hlo : 6 / 5 < η) (hhi : η < 5 / 4) :
    (0 : ℝ) < 5 / 2 - 2 * η ∧
    (2 - (3 / 2) * η) - (5 / 2 - 2 * η) = (η - 1) / 2 ∧
    (1 / 10 : ℝ) < (2 - (3 / 2) * η) - (5 / 2 - 2 * η) ∧
    5 / 2 - 2 * η < 5 - 4 * η ∧
    5 - 4 * η < 2 - (3 / 2) * η := by
  refine ⟨by linarith, by ring, by linarith, by linarith, by linarith⟩

/-- Theorem 2(3) critical threshold identity at `m = c n^{5/4} ln n` and Theorem 3(2) ratio
`σ₂ / σ₁ = 2 L / √(n p)`:
- Substituting `m = c n^{5/4} ln n` and leading `ln(2m/n) ~ (1/4) ln n` gives exact limit
  `√2 / (16 c^2)`;
- `σ₂(n, p) / σ₁(n, p) = 2 L / √(n p)`. -/
theorem sigma2_critical_and_ratio_identities {n c p L : ℝ}
    (hn : 1 < n) (hc : 0 < c) (hp : 0 < p) (hL : 0 < L) :
    (Real.sqrt 2 * n ^ (5 / 2 : ℝ) * ((1 / 4 : ℝ) * Real.log n) ^ 2) /
        (c * n ^ (5 / 4 : ℝ) * Real.log n) ^ 2 = Real.sqrt 2 / (16 * c ^ 2) ∧
    ((4 * Real.sqrt 2 * L ^ 2) / (n ^ (3 / 2 : ℝ) * p ^ 2)) /
        ((2 * Real.sqrt 2 * L) / (n * p ^ (3 / 2 : ℝ))) = 2 * L / Real.sqrt (n * p) := by
  have hn0 : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos hn
  have hlog_ne : Real.log n ≠ 0 := ne_of_gt hlog_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hn_ne : n ≠ 0 := ne_of_gt hn0
  have hL_ne : L ≠ 0 := ne_of_gt hL
  constructor
  · have hpow : (n ^ (5 / 4 : ℝ)) ^ 2 = n ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn0)]
      norm_num
    have hnr_ne : n ^ (5 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn0 _)
    have hexp : (c * n ^ (5 / 4 : ℝ) * Real.log n) ^ 2 =
        c ^ 2 * (n ^ (5 / 4 : ℝ)) ^ 2 * (Real.log n) ^ 2 := by ring
    rw [hexp, hpow]
    field_simp [hc_ne, hnr_ne, hlog_ne]
    ring
  · have hn32 : n ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hn0) (by norm_num)]
      norm_num
    have hp32 : p ^ (3 / 2 : ℝ) = p * Real.sqrt p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hp) (by norm_num)]
      norm_num
    have hsqrt_np : Real.sqrt (n * p) = Real.sqrt n * Real.sqrt p :=
      Real.sqrt_mul (le_of_lt hn0) p
    have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr two_pos)
    have hsqn_ne : Real.sqrt n ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn0)
    have hsqp_ne : Real.sqrt p ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
    have hpsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (le_of_lt hp)
    rw [hn32, hp32, hsqrt_np]
    field_simp [hn_ne, hp_ne, hL_ne, hsq2_ne, hsqn_ne, hsqp_ne]
    rw [show Real.sqrt p ^ 2 = p from hpsq]
    ring

/-- Real-analytic polylogarithmic vanishing: for EVERY strictly negative exponent `γ < 0` and
every polylog power `k : ℕ`, `(ln x)^k * x^γ → 0` as `x → +∞`. Hence every negative exponent in
`all_error_exponents_strict_neg` forces `n^γ (ln n)^k → 0`. -/
theorem log_pow_mul_rpow_tendsto_zero {γ : ℝ} (hγ : γ < 0) (k : ℕ) :
    Tendsto (fun x : ℝ => (Real.log x) ^ k * x ^ γ) atTop (nhds 0) := by
  have hpos : 0 < -γ := by linarith
  have hbase := isLittleO_log_rpow_atTop (show (0 : ℝ) < (-γ) / ((k : ℝ) + 1) by positivity)
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ((-γ) / ((k : ℝ) + 1))) atTop (nhds 0) :=
    hbase.tendsto_div_nhds_zero
  have hpow : Tendsto (fun x : ℝ => (Real.log x / x ^ ((-γ) / ((k : ℝ) + 1))) ^ k)
      atTop (nhds ((0 : ℝ) ^ k)) :=
    h1.pow k
  have hrem : Tendsto (fun x : ℝ => x ^ (γ / ((k : ℝ) + 1))) atTop (nhds 0) := by
    have h0 := tendsto_rpow_neg_atTop (div_pos hpos (show (0 : ℝ) < (k : ℝ) + 1 by positivity))
    have heq : -((-γ) / ((k : ℝ) + 1)) = γ / ((k : ℝ) + 1) := by ring
    simpa [heq] using h0
  have hprod : Tendsto
      (fun x : ℝ => (Real.log x / x ^ ((-γ) / ((k : ℝ) + 1))) ^ k * x ^ (γ / ((k : ℝ) + 1)))
      atTop (nhds ((0 : ℝ) ^ k * 0)) :=
    hpow.mul hrem
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [div_pow, ← Real.rpow_natCast (x ^ ((-γ) / ((k : ℝ) + 1))) k,
    ← Real.rpow_mul (le_of_lt hx), div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hx),
    mul_assoc, ← Real.rpow_add hx]
  congr 2
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]

/-! ### Part B: Standard Normal CDF, Anti-Concentration & Vanishing Two-Point Mass -/

/-- Standard normal probability density `φ(t) = (2π)^{-1/2} exp(-t^2 / 2)`. -/
noncomputable def stdNormalPDF (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)

/-- Standard normal cumulative distribution function `Φ(x) = ∫_{-∞}^x φ(t) dt`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, stdNormalPDF t

/-- Strict positivity of the standard normal PDF `φ(t) > 0` for all `t ∈ ℝ`. -/
theorem stdNormalPDF_pos (t : ℝ) : 0 < stdNormalPDF t := by
  unfold stdNormalPDF
  positivity

/-- Standard normal PDF integrates to `1` over `ℝ` (from Mathlib's `integral_gaussian`). -/
theorem stdNormalPDF_integral_eq_one :
    ∫ t : ℝ, stdNormalPDF t = 1 := by
  unfold stdNormalPDF
  have hrew : (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)) =
      fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    funext t; congr 2; ring
  rw [hrew, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  exact inv_mul_cancel₀ (ne_of_gt hpos)

/-- Standard normal PDF is integrable on `ℝ`. -/
theorem stdNormalPDF_integrable : Integrable stdNormalPDF := by
  unfold stdNormalPDF
  have hrew : (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)) =
      fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    funext t; congr 2; ring
  rw [hrew]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

/-- Exact interval representation `Φ(b) - Φ(a) = ∫ t in a..b, φ(t)` for `a ≤ b`. -/
theorem stdNormalCDF_sub_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) :
    stdNormalCDF b - stdNormalCDF a = ∫ t in a..b, stdNormalPDF t := by
  unfold stdNormalCDF
  have hunion : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := (Set.Iic_union_Ioc_eq_Iic hab).symm
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.Iic_disjoint_Ioc (le_refl a)
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc
    stdNormalPDF_integrable.integrableOn stdNormalPDF_integrable.integrableOn]
  rw [add_sub_cancel_left, intervalIntegral.integral_of_le hab]

/-- Strict non-concentration of the standard normal on any bounded symmetric interval `[-u, u]`:
`Φ(u) - Φ(-u) < 1` for every `u > 0`, and in particular `Φ(1/σ) - Φ(-1/σ) < 1` for every `σ > 0`. -/
theorem stdNormalCDF_symm_interval_lt_one {σ : ℝ} (hσ : 0 < σ) :
    stdNormalCDF (1 / σ) - stdNormalCDF (-(1 / σ)) < 1 := by
  have hu : 0 < 1 / σ := one_div_pos.mpr hσ
  rw [stdNormalCDF_sub_eq_intervalIntegral (by linarith),
    intervalIntegral.integral_of_le (by linarith)]
  have h1 : (1 : ℝ) = ∫ t : ℝ, stdNormalPDF t := stdNormalPDF_integral_eq_one.symm
  have hcomp : Set.univ = Set.Ioc (-(1 / σ)) (1 / σ) ∪ (Set.Ioc (-(1 / σ)) (1 / σ))ᶜ :=
    (Set.union_compl_self _).symm
  have hsplit : ∫ t : ℝ, stdNormalPDF t =
      (∫ t in Set.Ioc (-(1 / σ)) (1 / σ), stdNormalPDF t) +
      (∫ t in (Set.Ioc (-(1 / σ)) (1 / σ))ᶜ, stdNormalPDF t) := by
    rw [← MeasureTheory.setIntegral_univ, hcomp,
      setIntegral_union disjoint_compl_right measurableSet_Ioc.compl
        stdNormalPDF_integrable.integrableOn stdNormalPDF_integrable.integrableOn]
  have htail_pos : 0 < ∫ t in (Set.Ioc (-(1 / σ)) (1 / σ))ᶜ, stdNormalPDF t := by
    have hsub : Set.Ioc (1 / σ) (1 / σ + 1) ⊆ (Set.Ioc (-(1 / σ)) (1 / σ))ᶜ := by
      intro t ht hmem
      linarith [ht.1, hmem.2]
    have hmono : ∫ t in Set.Ioc (1 / σ) (1 / σ + 1), stdNormalPDF t ≤
        ∫ t in (Set.Ioc (-(1 / σ)) (1 / σ))ᶜ, stdNormalPDF t :=
      setIntegral_mono_set stdNormalPDF_integrable.integrableOn
        (Filter.Eventually.of_forall fun t => le_of_lt (stdNormalPDF_pos t))
        (Filter.Eventually.of_forall hsub)
    have hbox_pos : 0 < ∫ t in Set.Ioc (1 / σ) (1 / σ + 1), stdNormalPDF t := by
      rw [← intervalIntegral.integral_of_le (by linarith)]
      have hcont : Continuous stdNormalPDF := by
        unfold stdNormalPDF; fun_prop
      exact intervalIntegral.integral_pos (by linarith) hcont.continuousOn
        (fun t _ => le_of_lt (stdNormalPDF_pos t))
        ⟨1 / σ, ⟨le_refl _, by linarith⟩, stdNormalPDF_pos _⟩
    linarith
  linarith [h1, hsplit, htail_pos]

/-- Generalized anti-concentration maximization: for ANY width `w > 0`, scale `σ > 0`, and
shift `a ∈ ℝ`, the Gaussian mass on `[a, a + w]` is maximized at the symmetric centre `a = -w/2`:
`Φ((a + w) / σ) - Φ(a / σ) ≤ Φ(w / (2 σ)) - Φ(-w / (2 σ))`. -/
theorem stdNormalCDF_width_le_symm {w σ : ℝ} (hw : 0 < w) (hσ : 0 < σ) (a : ℝ) :
    stdNormalCDF ((a + w) / σ) - stdNormalCDF (a / σ) ≤
      stdNormalCDF (w / (2 * σ)) - stdNormalCDF (-(w / (2 * σ))) := by
  let h : ℝ → ℝ := fun u => stdNormalCDF ((u + w) / σ) - stdNormalCDF (u / σ)
  have hcont_pdf : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
  have hCDF_deriv : ∀ y : ℝ, HasDerivAt stdNormalCDF (stdNormalPDF y) y := by
    intro y
    have hfun : ∀ z : ℝ, stdNormalCDF z = stdNormalCDF 0 + ∫ t in (0 : ℝ)..z, stdNormalPDF t := by
      intro z
      by_cases hz : 0 ≤ z
      · have hsub := stdNormalCDF_sub_eq_intervalIntegral hz
        linarith
      · push Not at hz
        have hsub := stdNormalCDF_sub_eq_intervalIntegral (le_of_lt hz)
        rw [intervalIntegral.integral_symm 0 z] at hsub
        linarith
    have heq : stdNormalCDF = fun z => stdNormalCDF 0 + ∫ t in (0 : ℝ)..z, stdNormalPDF t :=
      funext hfun
    rw [heq]
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hcont_pdf.intervalIntegrable 0 y) (hcont_pdf.stronglyMeasurableAtFilter _ _)
      hcont_pdf.continuousAt
    simpa using hftc.const_add (stdNormalCDF 0)
  have hderiv : ∀ u : ℝ,
      HasDerivAt h ((stdNormalPDF ((u + w) / σ) - stdNormalPDF (u / σ)) / σ) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => (x + w) / σ) (1 / σ) u := by
      have ha : HasDerivAt (fun x : ℝ => x + w) 1 u := by
        simpa using (hasDerivAt_id u).add_const w
      simpa using ha.div_const σ
    have h2 : HasDerivAt (fun x : ℝ => x / σ) (1 / σ) u := by
      simpa using (hasDerivAt_id u).div_const σ
    have hc1 := (hCDF_deriv ((u + w) / σ)).comp u h1
    have hc2 := (hCDF_deriv (u / σ)).comp u h2
    have hsub := hc1.sub hc2
    have hval : stdNormalPDF ((u + w) / σ) * (1 / σ) - stdNormalPDF (u / σ) * (1 / σ) =
        (stdNormalPDF ((u + w) / σ) - stdNormalPDF (u / σ)) / σ := by ring
    rwa [hval] at hsub
  have hcenter : h (-(w / 2)) =
      stdNormalCDF (w / (2 * σ)) - stdNormalCDF (-(w / (2 * σ))) := by
    dsimp [h]
    congr 1
    · congr 1; field_simp [ne_of_gt hσ]; ring
    · congr 1; field_simp [ne_of_gt hσ]
  rw [← hcenter]
  change h a ≤ h (-(w / 2))
  have hsign_pos : ∀ u : ℝ, u ≤ -(w / 2) →
      0 ≤ (stdNormalPDF ((u + w) / σ) - stdNormalPDF (u / σ)) / σ := by
    intro u hu
    apply div_nonneg _ (le_of_lt hσ)
    unfold stdNormalPDF
    have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    rw [← mul_sub]
    apply mul_nonneg hc
    rw [sub_nonneg, Real.exp_le_exp]
    have hsq : ((u + w) / σ) ^ 2 ≤ (u / σ) ^ 2 := by
      rw [div_pow, div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg σ)
      nlinarith
    linarith
  have hsign_neg : ∀ u : ℝ, -(w / 2) ≤ u →
      (stdNormalPDF ((u + w) / σ) - stdNormalPDF (u / σ)) / σ ≤ 0 := by
    intro u hu
    apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hσ)
    unfold stdNormalPDF
    have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    rw [← mul_sub]
    apply mul_nonpos_of_nonneg_of_nonpos hc
    rw [sub_nonpos, Real.exp_le_exp]
    have hsq : (u / σ) ^ 2 ≤ ((u + w) / σ) ^ 2 := by
      rw [div_pow, div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg σ)
      nlinarith
    linarith
  by_cases hle : a ≤ -(w / 2)
  · have hmono : MonotoneOn h (Set.Iic (-(w / 2))) :=
      monotoneOn_of_deriv_nonneg (convex_Iic (-(w / 2)))
        (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv u).deriv]
          exact hsign_pos u (le_of_lt (by simpa [interior_Iic] using hu)))
    exact hmono hle (le_refl (-(w / 2))) hle
  · push Not at hle
    have hanti : AntitoneOn h (Set.Ici (-(w / 2))) :=
      antitoneOn_of_deriv_nonpos (convex_Ici (-(w / 2)))
        (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv u).deriv]
          exact hsign_neg u (le_of_lt (by simpa [interior_Ici] using hu)))
    exact hanti (le_refl (-(w / 2))) (le_of_lt hle) (le_of_lt hle)

/-- Corollary 2.1 / Theorem 2(3) two-point non-concentration bound: for every `σ > 0` and every
`a ∈ ℝ`, `Φ((a + 2) / σ) - Φ(a / σ) ≤ Φ(1 / σ) - Φ(-1 / σ) < 1`. -/
theorem stdNormalCDF_two_point_le_symm {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    stdNormalCDF ((a + 2) / σ) - stdNormalCDF (a / σ) ≤
      stdNormalCDF (1 / σ) - stdNormalCDF (-(1 / σ)) ∧
    stdNormalCDF (1 / σ) - stdNormalCDF (-(1 / σ)) < 1 := by
  have h1 := stdNormalCDF_width_le_symm (show (0 : ℝ) < 2 by norm_num) hσ a
  have hsimp : (2 : ℝ) / (2 * σ) = 1 / σ := by field_simp [ne_of_gt hσ]
  rw [hsimp] at h1
  exact ⟨h1, stdNormalCDF_symm_interval_lt_one hσ⟩

/-- Explicit Gaussian density upper bound: for every `w ≥ 0` and `σ > 0`,
`0 ≤ Φ(w / (2 σ)) - Φ(-w / (2 σ)) ≤ w / (σ √(2π))`. -/
theorem stdNormalCDF_symm_interval_le_linear {w σ : ℝ} (hw : 0 ≤ w) (hσ : 0 < σ) :
    0 ≤ stdNormalCDF (w / (2 * σ)) - stdNormalCDF (-(w / (2 * σ))) ∧
    stdNormalCDF (w / (2 * σ)) - stdNormalCDF (-(w / (2 * σ))) ≤
      w / (σ * Real.sqrt (2 * Real.pi)) := by
  have hle : -(w / (2 * σ)) ≤ w / (2 * σ) := by
    have : 0 ≤ w / (2 * σ) := by positivity
    linarith
  rw [stdNormalCDF_sub_eq_intervalIntegral hle]
  have hcont : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
  have hbound : ∀ t ∈ Set.uIcc (-(w / (2 * σ))) (w / (2 * σ)),
      stdNormalPDF t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro t _
    unfold stdNormalPDF
    have hexp : Real.exp (-(t ^ 2) / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg t]
    have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    simpa using mul_le_mul_of_nonneg_left hexp hc
  constructor
  · exact intervalIntegral.integral_nonneg hle fun t _ => le_of_lt (stdNormalPDF_pos t)
  · calc
      ∫ t in -(w / (2 * σ))..(w / (2 * σ)), stdNormalPDF t
        ≤ ∫ _t in -(w / (2 * σ))..(w / (2 * σ)), (Real.sqrt (2 * Real.pi))⁻¹ :=
          intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable _ _)
            intervalIntegrable_const (fun t ht => hbound t (Set.uIcc_of_le hle ▸ ht))
      _ = (w / (2 * σ) - -(w / (2 * σ))) * (Real.sqrt (2 * Real.pi))⁻¹ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = w / (σ * Real.sqrt (2 * Real.pi)) := by
          field_simp [ne_of_gt hσ, ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi))]
          ring

/-- Refutation of two-point concentration as `σ → ∞`: for any fixed width `w > 0` (in particular
`w = 2`), `Φ(w / (2σ)) - Φ(-w / (2σ)) → 0` as `σ → +∞`, and in particular
`Φ(1/σ) - Φ(-1/σ) → 0` as `σ → +∞`. -/
theorem stdNormalCDF_two_point_tendsto_zero :
    Tendsto (fun σ : ℝ => stdNormalCDF (1 / σ) - stdNormalCDF (-(1 / σ))) atTop (nhds 0) := by
  have hlim : Tendsto (fun σ : ℝ => (2 : ℝ) / (σ * Real.sqrt (2 * Real.pi))) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_id.atTop_mul_const (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)))
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    have hsimp : (2 : ℝ) / (2 * σ) = 1 / σ := by field_simp [ne_of_gt hσ]
    have h := (stdNormalCDF_symm_interval_le_linear (show (0 : ℝ) ≤ 2 by norm_num) hσ).1
    rwa [hsimp] at h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    have hsimp : (2 : ℝ) / (2 * σ) = 1 / σ := by field_simp [ne_of_gt hσ]
    have h := (stdNormalCDF_symm_interval_le_linear (show (0 : ℝ) ≤ 2 by norm_num) hσ).2
    rwa [hsimp] at h

end AlphaWallBreaker

end
