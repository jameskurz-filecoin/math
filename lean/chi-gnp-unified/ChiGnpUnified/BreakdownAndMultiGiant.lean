module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Sharp Phase-Transition Breakdown Engines and Multi-Giant Cauchy–Schwarz Inequalities

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Finite-probability and analytic inequalities powering both the sharp breakdown above `p* = 2 / ln n`
and the Region II / Region III multi-giant suppression below `2 / ln n`:

1. `universal_second_moment_explosion_cauchy_schwarz`: finite-space conditional Cauchy–Schwarz
   explosion `E[Z^2] / E[Z]^2 ≥ η^2 / P(B)` whenever `E[Z · 1_B] ≥ η * E[Z]`.
2. `single_shared_class_cauchy_schwarz_explosion`: exact single-shared-class Cauchy–Schwarz
   explosion over an arbitrary finite family of distinguished colour classes `{E_i, Z_sub_i}`,
   yielding `E[Z^2] / E[Z]^2 ≥ c₀^2 / (4 * M₀^2 * ∑_i P(E_i))` with zero division-by-zero edge cases.
3. `harris_fkg_covariance_variance_lower_bound` (and `fkg_indicator_cov_lower_bound`): finite-space
   covariance–variance lower bound `Var(Z) / E[Z]^2 ≥ c₁^2 * N_α^2 / Var(I)` from
   `Cov(Z, I) ≥ c₁ * E[Z] * N_α`, plus the exact FKG indicator-decomposition lower bound.
4. `subregion_IIB_cauchy_schwarz_amgm_general`, `subregion_IIB_cauchy_schwarz_amgm_exact`,
   `subregion_IIB_cauchy_schwarz_amgm`, and `subregion_IIB_profile_cs_sum`: generic AM–GM bound
   `-A * r₃ * n + n * sqrt((q / 2) * r₃) ≤ (q / (8 * A)) * n` for every `A > 0`, specialized
   to both the paper's `A = 0.054` (`q / 0.432`) and `A = 0.07` (`q / 0.56`).
5. `region_III_multigiant_cauchy_schwarz`, `region_III_regime_G1_margin`, and
   `region_III_regime_G2_margin`: exact multi-giant overshoot bound
   `∑ t_q ≤ min(r * t_cap, sqrt(r * ∑ t_q^2))` and both Regime G1 / G2 negative margins.
-/

@[expose] public section

namespace ChiGnpUnified

open Finset
open scoped Classical

/-- Finite-space expectation `E_P[f] = ∑ ω, P ω * f ω`. -/
def finExpect {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, P ω * f ω

/-- Finite-space event probability `P(B) = ∑_{ω ∈ B} P ω`. -/
noncomputable def finProb {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (B : Ω → Prop) : ℝ :=
  ∑ ω ∈ univ.filter B, P ω

/-- Finite-space covariance `Cov_P(f, g) = E_P[(f - E_P[f]) * (g - E_P[g])]`. -/
def finCov {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  finExpect P (fun ω => (f ω - finExpect P f) * (g ω - finExpect P g))

/-- Finite-space variance `Var_P(f) = Cov_P(f, f)`. -/
def finVar {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  finCov P f f

/-- **Theorem 10a (Universal Conditional Cauchy–Schwarz Second-Moment Explosion):**
Over any finite probability space `(Ω, P)`, if `Z ≥ 0`, `E[Z] > 0`, `P(B) > 0`, and
`E[Z · 1_B] ≥ η * E[Z]` (`η ≥ 0`), then `E[Z^2] / E[Z]^2 ≥ η^2 / P(B)`. -/
theorem universal_second_moment_explosion_cauchy_schwarz {Ω : Type*} [Fintype Ω]
    (P Z : Ω → ℝ) (B : Ω → Prop) (η : ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hEZ_pos : 0 < finExpect P Z)
    (hPB_pos : 0 < finProb P B)
    (hη_nonneg : 0 ≤ η)
    (hret : η * finExpect P Z ≤ ∑ ω ∈ univ.filter B, P ω * Z ω) :
    η ^ 2 / finProb P B
      ≤ finExpect P (fun ω => Z ω ^ 2) / (finExpect P Z) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ.filter B)
    (fun ω => Real.sqrt (P ω) * Z ω) (fun ω => Real.sqrt (P ω))
  have hlhs : ∑ ω ∈ univ.filter B, (Real.sqrt (P ω) * Z ω) * Real.sqrt (P ω)
      = ∑ ω ∈ univ.filter B, P ω * Z ω := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hsq : Real.sqrt (P ω) * Real.sqrt (P ω) = P ω := Real.mul_self_sqrt (hP_nonneg ω)
    calc
      Real.sqrt (P ω) * Z ω * Real.sqrt (P ω)
          = (Real.sqrt (P ω) * Real.sqrt (P ω)) * Z ω := by ring
      _ = P ω * Z ω := by rw [hsq]
  have hrhs1 : ∑ ω ∈ univ.filter B, (Real.sqrt (P ω) * Z ω) ^ 2
      ≤ finExpect P (fun ω => Z ω ^ 2) := by
    have heq : ∑ ω ∈ univ.filter B, (Real.sqrt (P ω) * Z ω) ^ 2
        = ∑ ω ∈ univ.filter B, P ω * Z ω ^ 2 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_pow, Real.sq_sqrt (hP_nonneg ω)]
    rw [heq]
    exact Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hP_nonneg ω) (sq_nonneg (Z ω))
  have hrhs2 : ∑ ω ∈ univ.filter B, Real.sqrt (P ω) ^ 2 = finProb P B := by
    unfold finProb
    refine Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (hP_nonneg ω)
  rw [hlhs, hrhs2] at hcs
  have hmain : (η * finExpect P Z) ^ 2 ≤ finExpect P (fun ω => Z ω ^ 2) * finProb P B := by
    have hsq_le : (η * finExpect P Z) ^ 2 ≤ (∑ ω ∈ univ.filter B, P ω * Z ω) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hη_nonneg hEZ_pos.le) hret 2
    exact le_trans hsq_le (le_trans hcs (mul_le_mul_of_nonneg_right hrhs1 hPB_pos.le))
  rw [div_le_div_iff₀ hPB_pos (pow_pos hEZ_pos 2)]
  nlinarith

/-- **Theorem 10b (Single-Shared-Class Cauchy–Schwarz Explosion):**
Over any finite probability space `(Ω, P)` and finite class index `ι` (e.g. all `a_*`-subsets),
if `S(ω) = ∑_{i : ι} 1_{E_i}(ω) * Z_sub_i(ω)` satisfies `S(ω) ≤ M₀ * Z(ω)` pointwise,
`E[S] ≥ (c₀ / 2) * Z_all_mean`, `0 < E[Z] ≤ Z_all_mean`, and `E_I := ∑_i P(E_i) > 0`, then
`E[Z^2] / E[Z]^2 ≥ c₀^2 / (4 * M₀^2 * E_I)`. -/
theorem single_shared_class_cauchy_schwarz_explosion {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P Z : Ω → ℝ) (E : ι → Ω → Prop) (Z_sub : ι → Ω → ℝ)
    (M₀ c₀ Z_all_mean : ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hZsub_nonneg : ∀ i ω, 0 ≤ Z_sub i ω)
    (hM₀_pos : 0 < M₀)
    (hc₀_nonneg : 0 ≤ c₀)
    (hEZ_pos : 0 < finExpect P Z)
    (hEZ_le : finExpect P Z ≤ Z_all_mean)
    (hEI_pos : 0 < ∑ i : ι, finProb P (E i))
    (hS_le : ∀ ω, (∑ i : ι, if E i ω then Z_sub i ω else 0) ≤ M₀ * Z ω)
    (hES_ge : (c₀ / 2) * Z_all_mean
      ≤ finExpect P (fun ω => ∑ i : ι, if E i ω then Z_sub i ω else 0)) :
    c₀ ^ 2 / (4 * M₀ ^ 2 * ∑ i : ι, finProb P (E i))
      ≤ finExpect P (fun ω => Z ω ^ 2) / (finExpect P Z) ^ 2 := by
  let f : ι × Ω → ℝ := fun p => if E p.1 p.2 then Real.sqrt (P p.2) * Z_sub p.1 p.2 else 0
  let g : ι × Ω → ℝ := fun p => if E p.1 p.2 then Real.sqrt (P p.2) else 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × Ω)) f g
  have hlhs : ∑ p : ι × Ω, f p * g p
      = finExpect P (fun ω => ∑ i : ι, if E i ω then Z_sub i ω else 0) := by
    rw [Fintype.sum_prod_type_right]
    unfold finExpect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hE : E i ω
    · simp only [f, g, hE, ↓reduceIte]
      have hsq : Real.sqrt (P ω) * Real.sqrt (P ω) = P ω := Real.mul_self_sqrt (hP_nonneg ω)
      calc
        Real.sqrt (P ω) * Z_sub i ω * Real.sqrt (P ω)
            = (Real.sqrt (P ω) * Real.sqrt (P ω)) * Z_sub i ω := by ring
        _ = P ω * Z_sub i ω := by rw [hsq]
    · simp [f, g, hE]
  have hrhs_g : ∑ p : ι × Ω, g p ^ 2 = ∑ i : ι, finProb P (E i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold finProb
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hE : E i ω
    · simp [g, hE, Real.sq_sqrt (hP_nonneg ω)]
    · simp [g, hE]
  have hrhs_f : ∑ p : ι × Ω, f p ^ 2 ≤ M₀ ^ 2 * finExpect P (fun ω => Z ω ^ 2) := by
    rw [Fintype.sum_prod_type_right]
    unfold finExpect
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hstep1 : ∑ i : ι, f (i, ω) ^ 2
        = P ω * ∑ i : ι, (if E i ω then Z_sub i ω else 0) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hE : E i ω
      · simp [f, hE, mul_pow, Real.sq_sqrt (hP_nonneg ω)]
      · simp [f, hE]
    have hstep2 : ∑ i : ι, (if E i ω then Z_sub i ω else 0) ^ 2
        ≤ (∑ i : ι, if E i ω then Z_sub i ω else 0) ^ 2 := by
      have hnonneg : ∀ i ∈ (univ : Finset ι), 0 ≤ if E i ω then Z_sub i ω else 0 := by
        intro i _
        split_ifs
        · exact hZsub_nonneg i ω
        · exact le_rfl
      exact Finset.sum_sq_le_sq_sum_of_nonneg hnonneg
    have hstep3 : (∑ i : ι, if E i ω then Z_sub i ω else 0) ^ 2 ≤ (M₀ * Z ω) ^ 2 := by
      have hs_nn : 0 ≤ ∑ i : ι, if E i ω then Z_sub i ω else 0 :=
        Finset.sum_nonneg fun i _ => by split_ifs; exacts [hZsub_nonneg i ω, le_rfl]
      exact pow_le_pow_left₀ hs_nn (hS_le ω) 2
    rw [hstep1]
    calc
      P ω * ∑ i : ι, (if E i ω then Z_sub i ω else 0) ^ 2
          ≤ P ω * (M₀ * Z ω) ^ 2 := mul_le_mul_of_nonneg_left (le_trans hstep2 hstep3) (hP_nonneg ω)
      _ = M₀ ^ 2 * (P ω * Z ω ^ 2) := by ring
  rw [hlhs, hrhs_g] at hcs
  have hZall_pos : 0 < Z_all_mean := lt_of_lt_of_le hEZ_pos hEZ_le
  have hsq : ((c₀ / 2) * Z_all_mean) ^ 2
      ≤ M₀ ^ 2 * finExpect P (fun ω => Z ω ^ 2) * (∑ i : ι, finProb P (E i)) := by
    have h1 : ((c₀ / 2) * Z_all_mean) ^ 2
        ≤ (finExpect P (fun ω => ∑ i : ι, if E i ω then Z_sub i ω else 0)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hES_ge 2
    exact le_trans h1 (le_trans hcs (mul_le_mul_of_nonneg_right hrhs_f hEI_pos.le))
  have hsq2 : (c₀ * finExpect P Z) ^ 2
      ≤ (4 * M₀ ^ 2 * ∑ i : ι, finProb P (E i)) * finExpect P (fun ω => Z ω ^ 2) := by
    have hle : c₀ * finExpect P Z ≤ c₀ * Z_all_mean :=
      mul_le_mul_of_nonneg_left hEZ_le hc₀_nonneg
    have hle2 : (c₀ * finExpect P Z) ^ 2 ≤ (c₀ * Z_all_mean) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    nlinarith
  have hden_pos : 0 < 4 * M₀ ^ 2 * ∑ i : ι, finProb P (E i) := by positivity
  rw [div_le_div_iff₀ hden_pos (pow_pos hEZ_pos 2)]
  nlinarith

/-- Finite-space Cauchy–Schwarz for covariance: `Cov(Z, I)^2 ≤ Var(Z) * Var(I)`. -/
theorem finCov_sq_le_var_mul_var {Ω : Type*} [Fintype Ω] (P Z I : Ω → ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω) :
    (finCov P Z I) ^ 2 ≤ finVar P Z * finVar P I := by
  set μZ := finExpect P Z
  set μI := finExpect P I
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Ω)
    (fun ω => Real.sqrt (P ω) * (Z ω - μZ))
    (fun ω => Real.sqrt (P ω) * (I ω - μI))
  have hlhs : ∑ ω : Ω, (Real.sqrt (P ω) * (Z ω - μZ)) * (Real.sqrt (P ω) * (I ω - μI))
      = finCov P Z I := by
    unfold finCov finExpect
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hsq : Real.sqrt (P ω) * Real.sqrt (P ω) = P ω := Real.mul_self_sqrt (hP_nonneg ω)
    calc
      Real.sqrt (P ω) * (Z ω - μZ) * (Real.sqrt (P ω) * (I ω - μI))
          = (Real.sqrt (P ω) * Real.sqrt (P ω)) * ((Z ω - μZ) * (I ω - μI)) := by ring
      _ = P ω * ((Z ω - μZ) * (I ω - μI)) := by rw [hsq]
  have hrhs1 : ∑ ω : Ω, (Real.sqrt (P ω) * (Z ω - μZ)) ^ 2 = finVar P Z := by
    unfold finVar finCov finExpect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hP_nonneg ω)]
    dsimp only [μZ, finExpect]
    ring
  have hrhs2 : ∑ ω : Ω, (Real.sqrt (P ω) * (I ω - μI)) ^ 2 = finVar P I := by
    unfold finVar finCov finExpect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hP_nonneg ω)]
    dsimp only [μI, finExpect]
    ring
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- **Theorem 11 (Harris–FKG Covariance-to-Variance Lower Bound):**
Over any finite probability space `(Ω, P)`, if `Cov(Z, I) ≥ c₁ * E[Z] * N_α` with
`E[Z] > 0`, `Var(I) > 0`, `c₁ ≥ 0`, `N_α ≥ 0`, then
`Var(Z) / E[Z]^2 ≥ c₁^2 * N_α^2 / Var(I)`. -/
theorem harris_fkg_covariance_variance_lower_bound {Ω : Type*} [Fintype Ω]
    (P Z I : Ω → ℝ) (c₁ N_α : ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hEZ_pos : 0 < finExpect P Z)
    (hVarI_pos : 0 < finVar P I)
    (hc₁_nonneg : 0 ≤ c₁)
    (hN_nonneg : 0 ≤ N_α)
    (hcov : c₁ * finExpect P Z * N_α ≤ finCov P Z I) :
    c₁ ^ 2 * N_α ^ 2 / finVar P I ≤ finVar P Z / (finExpect P Z) ^ 2 := by
  have hcs := finCov_sq_le_var_mul_var P Z I hP_nonneg
  have hsq : (c₁ * finExpect P Z * N_α) ^ 2 ≤ (finCov P Z I) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcov 2
  have hmain : (c₁ * finExpect P Z * N_α) ^ 2 ≤ finVar P Z * finVar P I :=
    le_trans hsq hcs
  rw [div_le_div_iff₀ hVarI_pos (pow_pos hEZ_pos 2)]
  nlinarith

/-- Indicator-decomposition covariance lower bound (used with Harris/FKG):
if `Z = 1_E * Z_in + Z_out` and `Cov(Z_out, 1_E) ≥ 0` (FKG for decreasing events), then
`Cov(Z, 1_E) ≥ (1 - P(E)) * E[1_E * Z_in]`. -/
theorem fkg_indicator_cov_lower_bound {Ω : Type*} [Fintype Ω]
    (P Z Z_in Z_out : Ω → ℝ) (E : Ω → Prop)
    (hP_sum : ∑ ω : Ω, P ω = 1)
    (hdecomp : ∀ ω, Z ω = (if E ω then Z_in ω else 0) + Z_out ω)
    (hfkg : 0 ≤ finCov P Z_out (fun ω => if E ω then (1 : ℝ) else 0)) :
    (1 - finProb P E) * finExpect P (fun ω => if E ω then Z_in ω else 0)
      ≤ finCov P Z (fun ω => if E ω then (1 : ℝ) else 0) := by
  let ind : Ω → ℝ := fun ω => if E ω then (1 : ℝ) else 0
  let ZinE : Ω → ℝ := fun ω => if E ω then Z_in ω else 0
  have hE_ind : finExpect P ind = finProb P E := by
    unfold finExpect finProb ind
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  have hcov_add : finCov P Z ind = finCov P ZinE ind + finCov P Z_out ind := by
    set μ1 := finExpect P ZinE
    set μ2 := finExpect P Z_out
    set μI := finExpect P ind
    have hEZ : finExpect P Z = μ1 + μ2 := by
      dsimp only [μ1, μ2]
      unfold finExpect ZinE
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => by rw [hdecomp ω]; ring
    have h1 : finCov P Z ind = ∑ ω : Ω, P ω * ((Z ω - (μ1 + μ2)) * (ind ω - μI)) := by
      unfold finCov
      rw [hEZ]
      rfl
    have h2 : finCov P ZinE ind = ∑ ω : Ω, P ω * ((ZinE ω - μ1) * (ind ω - μI)) := rfl
    have h3 : finCov P Z_out ind = ∑ ω : Ω, P ω * ((Z_out ω - μ2) * (ind ω - μI)) := rfl
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => by
      have hd := hdecomp ω
      dsimp only [ZinE]
      rw [hd]
      ring
  have hcov_in : finCov P ZinE ind = (1 - finProb P E) * finExpect P ZinE := by
    have hprod : finExpect P (fun ω => ZinE ω * ind ω) = finExpect P ZinE := by
      unfold finExpect ZinE ind
      refine Finset.sum_congr rfl fun ω _ => by
        by_cases hE : E ω <;> simp [hE]
    have hexpand : finCov P ZinE ind
        = finExpect P (fun ω => ZinE ω * ind ω) - finExpect P ZinE * finExpect P ind := by
      unfold finCov finExpect
      have hsub : ∀ ω : Ω,
          P ω * ((ZinE ω - ∑ x, P x * ZinE x) * (ind ω - ∑ x, P x * ind x))
            = P ω * (ZinE ω * ind ω)
              - (∑ x, P x * ind x) * (P ω * ZinE ω)
              - (∑ x, P x * ZinE x) * (P ω * ind ω)
              + ((∑ x, P x * ZinE x) * (∑ x, P x * ind x)) * P ω := by
        intro ω; ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP_sum]
      ring
    rw [hexpand, hprod, hE_ind]
    ring
  linarith [hcov_add, hcov_in, hfkg]

/-- **Theorem 12a' (Generic Parameterized AM–GM Bound):**
For all `A > 0`, `r₃ ≥ 0`, `q ≥ 0`, `n ≥ 0`,
`-A * r₃ * n + n * sqrt((q / 2) * r₃) ≤ (q / (8 * A)) * n`. -/
theorem subregion_IIB_cauchy_schwarz_amgm_general {A r₃ q n : ℝ}
    (hA : 0 < A) (hr : 0 ≤ r₃) (hq : 0 ≤ q) (hn : 0 ≤ n) :
    -A * r₃ * n + n * Real.sqrt (q / 2 * r₃) ≤ q / (8 * A) * n := by
  have h1 : 0 ≤ (Real.sqrt (A * r₃) - Real.sqrt (q / (8 * A))) ^ 2 := sq_nonneg _
  have hsq1 : Real.sqrt (A * r₃) ^ 2 = A * r₃ := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (q / (8 * A)) ^ 2 = q / (8 * A) := Real.sq_sqrt (by positivity)
  have hcross : 2 * Real.sqrt (A * r₃) * Real.sqrt (q / (8 * A)) = Real.sqrt (q / 2 * r₃) := by
    have hmul : Real.sqrt (A * r₃) * Real.sqrt (q / (8 * A))
        = Real.sqrt ((A * r₃) * (q / (8 * A))) := (Real.sqrt_mul (by positivity) _).symm
    have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
    have hA_ne : A ≠ 0 := ne_of_gt hA
    calc
      2 * Real.sqrt (A * r₃) * Real.sqrt (q / (8 * A))
          = Real.sqrt 4 * Real.sqrt ((A * r₃) * (q / (8 * A))) := by
            rw [mul_assoc, hmul, ← h4]
      _ = Real.sqrt (4 * ((A * r₃) * (q / (8 * A)))) :=
            (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (q / 2 * r₃) := by congr 1; field_simp [hA_ne]; ring
  have hunit : -A * r₃ + Real.sqrt (q / 2 * r₃) ≤ q / (8 * A) := by
    nlinarith [h1, hsq1, hsq2, hcross]
  have hmul := mul_le_mul_of_nonneg_right hunit hn
  linarith

/-- **Theorem 12a'' (Paper Subregion II-B(ii) Exact AM–GM Specialization):**
Specializing `A = 0.054` (`8 * A = 0.432`) yields
`-0.054 * r₃ * n + n * sqrt((q / 2) * r₃) ≤ (q / 0.432) * n`. -/
theorem subregion_IIB_cauchy_schwarz_amgm_exact {r₃ q n : ℝ}
    (hr : 0 ≤ r₃) (hq : 0 ≤ q) (hn : 0 ≤ n) :
    -(54 / 1000 : ℝ) * r₃ * n + n * Real.sqrt (q / 2 * r₃)
      ≤ q / (432 / 1000 : ℝ) * n := by
  have h := subregion_IIB_cauchy_schwarz_amgm_general (A := (54 / 1000 : ℝ))
    (by norm_num) hr hq hn
  have h8 : (8 : ℝ) * (54 / 1000 : ℝ) = (432 / 1000 : ℝ) := by norm_num
  rw [h8] at h
  exact h

/-- **Theorem 12a (Subregion II-B(ii) AM–GM Bound at `A = 0.07`):**
For all `r₃ ≥ 0`, `q ≥ 0`, `n ≥ 0`,
`-0.07 * r₃ * n + n * sqrt((q / 2) * r₃) ≤ (q / 0.56) * n`. -/
theorem subregion_IIB_cauchy_schwarz_amgm {r₃ q n : ℝ}
    (hr : 0 ≤ r₃) (hq : 0 ≤ q) (hn : 0 ≤ n) :
    -(7 / 100 : ℝ) * r₃ * n + n * Real.sqrt (q / 2 * r₃) ≤ q / (56 / 100 : ℝ) * n := by
  have h1 : 0 ≤ (Real.sqrt ((7 / 100 : ℝ) * r₃)
      - Real.sqrt (q / (56 / 100 : ℝ))) ^ 2 := sq_nonneg _
  have hsq1 : Real.sqrt ((7 / 100 : ℝ) * r₃) ^ 2 = (7 / 100 : ℝ) * r₃ :=
    Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (q / (56 / 100 : ℝ)) ^ 2 = q / (56 / 100 : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hcross : 2 * Real.sqrt ((7 / 100 : ℝ) * r₃) * Real.sqrt (q / (56 / 100 : ℝ))
      = Real.sqrt (q / 2 * r₃) := by
    have hmul : Real.sqrt ((7 / 100 : ℝ) * r₃) * Real.sqrt (q / (56 / 100 : ℝ))
        = Real.sqrt (((7 / 100 : ℝ) * r₃) * (q / (56 / 100 : ℝ))) :=
      (Real.sqrt_mul (by positivity) _).symm
    have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
    calc
      2 * Real.sqrt ((7 / 100 : ℝ) * r₃) * Real.sqrt (q / (56 / 100 : ℝ))
          = Real.sqrt 4 * Real.sqrt (((7 / 100 : ℝ) * r₃) * (q / (56 / 100 : ℝ))) := by
            rw [mul_assoc, hmul, ← h4]
      _ = Real.sqrt (4 * (((7 / 100 : ℝ) * r₃) * (q / (56 / 100 : ℝ)))) :=
            (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (q / 2 * r₃) := by congr 1; ring
  have hunit : -(7 / 100 : ℝ) * r₃ + Real.sqrt (q / 2 * r₃) ≤ q / (56 / 100 : ℝ) := by
    nlinarith [h1, hsq1, hsq2, hcross]
  have hmul := mul_le_mul_of_nonneg_right hunit hn
  linarith

/-- **Theorem 12b (Subregion II-B(ii) Cauchy–Schwarz Profile Sum):**
Under the L² budget `∑_{j : Fin k} (s - b j)^2 ≤ 2 * k / q`, for any subset `I₃ ⊆ Fin k`
and mover counts `0 ≤ e j ≤ s_max`,
`∑_{j ∈ I₃} (q * max (s - b j) 0 / 2) * e j ≤ (q * s_max / 2) * sqrt(I₃.card * (2 * k / q))`. -/
theorem subregion_IIB_profile_cs_sum {k : ℕ} {q s s_max : ℝ} (hq : 0 < q) (hs_max : 0 ≤ s_max)
    (b e : Fin k → ℝ) (I₃ : Finset (Fin k))
    (he_nonneg : ∀ j ∈ I₃, 0 ≤ e j)
    (he_le : ∀ j ∈ I₃, e j ≤ s_max)
    (hl2 : ∑ j : Fin k, (s - b j) ^ 2 ≤ 2 * (k : ℝ) / q) :
    ∑ j ∈ I₃, (q * max (s - b j) 0 / 2) * e j
      ≤ (q * s_max / 2) * Real.sqrt ((I₃.card : ℝ) * (2 * (k : ℝ) / q)) := by
  have hstep1 : ∑ j ∈ I₃, (q * max (s - b j) 0 / 2) * e j
      ≤ (q * s_max / 2) * ∑ j ∈ I₃, max (s - b j) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hmax_nn : 0 ≤ max (s - b j) 0 := le_max_right _ _
    have _ := he_nonneg j hj
    have hej := he_le j hj
    have h1 : (q * max (s - b j) 0 / 2) * e j ≤ (q * max (s - b j) 0 / 2) * s_max :=
      mul_le_mul_of_nonneg_left hej (by positivity)
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I₃ (fun _ => (1 : ℝ)) (fun j => max (s - b j) 0)
  have hones : ∑ _j ∈ I₃, (1 : ℝ) ^ 2 = (I₃.card : ℝ) := by simp
  have hsum_eq : ∑ j ∈ I₃, (1 : ℝ) * max (s - b j) 0 = ∑ j ∈ I₃, max (s - b j) 0 := by simp
  have hsq_le : ∑ j ∈ I₃, (max (s - b j) 0) ^ 2 ≤ 2 * (k : ℝ) / q := by
    calc
      ∑ j ∈ I₃, (max (s - b j) 0) ^ 2
          ≤ ∑ j ∈ I₃, (s - b j) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rcases le_or_gt 0 (s - b j) with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h.le]; simp [sq_nonneg]
      _ ≤ ∑ j : Fin k, (s - b j) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
      _ ≤ 2 * (k : ℝ) / q := hl2
  rw [hones, hsum_eq] at hcs
  have hsqrt : ∑ j ∈ I₃, max (s - b j) 0
      ≤ Real.sqrt ((I₃.card : ℝ) * (2 * (k : ℝ) / q)) := by
    apply Real.le_sqrt_of_sq_le
    exact le_trans hcs (mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _))
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left hsqrt (by positivity))

/-- **Theorem 13a (Region III Multi-Giant Overshoot Cauchy–Schwarz Bound):**
For any `r` non-negative giant overshoots `0 ≤ t_q ≤ t_cap`,
`∑_{q : Fin r} t_q ≤ min(r * t_cap, sqrt(r * ∑_{q : Fin r} t_q^2))`. -/
theorem region_III_multigiant_cauchy_schwarz {r : ℕ} (t : Fin r → ℝ) (t_cap : ℝ)
    (ht_le : ∀ q : Fin r, t q ≤ t_cap) :
    ∑ q : Fin r, t q
      ≤ min ((r : ℝ) * t_cap) (Real.sqrt ((r : ℝ) * ∑ q : Fin r, (t q) ^ 2)) := by
  refine le_min ?_ ?_
  · calc
      ∑ q : Fin r, t q ≤ ∑ _q : Fin r, t_cap := Finset.sum_le_sum fun q _ => ht_le q
      _ = (r : ℝ) * t_cap := by simp
  · apply Real.le_sqrt_of_sq_le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin r))
      (fun _ => (1 : ℝ)) t
    simpa using hcs

/-- **Theorem 13b (Region III Regime G1 Margin):**
If `q * t_cap / 2 ≤ 1 - η₀` with `0 < η₀ ≤ 85 / 100`, `s ≥ 0`, then:
- Every oversized giant (`h ≥ s`, `0 ≤ t_pos ≤ t_cap`) pays `-h + (q * t_pos / 2) * s ≤ -η₀ * s`.
- Every undersized giant (`h ≥ (85 / 100) * s`, `t_pos = 0`) pays `-h + (q * t_pos / 2) * s ≤ -η₀ * s`. -/
theorem region_III_regime_G1_margin {q t_cap η₀ s h t_pos : ℝ}
    (hq : 0 ≤ q) (hs : 0 ≤ s) (hgap : q * t_cap / 2 ≤ 1 - η₀) (hη : η₀ ≤ 85 / 100)
    (hcase : (s ≤ h ∧ t_pos ≤ t_cap) ∨ ((85 / 100 : ℝ) * s ≤ h ∧ t_pos = 0)) :
    -h + (q * t_pos / 2) * s ≤ -η₀ * s := by
  rcases hcase with ⟨hh, ht⟩ | ⟨hh, ht⟩
  · have h1 : q * t_pos / 2 ≤ q * t_cap / 2 := by
      have := mul_le_mul_of_nonneg_left ht hq
      linarith
    have h2 : (q * t_pos / 2) * s ≤ (1 - η₀) * s :=
      mul_le_mul_of_nonneg_right (le_trans h1 hgap) hs
    linarith
  · rw [ht]
    nlinarith

/-- **Theorem 13c (Region III Regime G2 Margin):**
When `r / k ≥ 9 / L`, `q * L ≤ 2` (`q > 0`, `L > 0`, `k > 0`, `r > 0`, `s ≥ 0`), and the giant
overshoots satisfy the L² budget `∑_{q : Fin r} t_q^2 ≤ 2 * k / q`, we have
`(q * s / 2) * ∑ t_q ≤ (1 / 3) * r * s` and hence
`-(4385 / 10000) * r * s + (q * s / 2) * ∑ t_q ≤ -(1 / 10) * r * s`. -/
theorem region_III_regime_G2_margin {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {q L s : ℝ} (hq : 0 < q) (hL : 0 < L) (hs : 0 ≤ s)
    (t : Fin r → ℝ) (ht_nonneg : ∀ i : Fin r, 0 ≤ t i)
    (hl2 : ∑ i : Fin r, (t i) ^ 2 ≤ 2 * (k : ℝ) / q)
    (hrk : 9 / L ≤ (r : ℝ) / (k : ℝ))
    (hqL : q * L ≤ 2) :
    (q * s / 2) * ∑ i : Fin r, t i ≤ (1 / 3 : ℝ) * (r : ℝ) * s
    ∧ -(4385 / 10000 : ℝ) * (r : ℝ) * s + (q * s / 2) * ∑ i : Fin r, t i
        ≤ -(1 / 10 : ℝ) * (r : ℝ) * s := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin r)) (fun _ => (1 : ℝ)) t
  have hsum_sq : (∑ i : Fin r, t i) ^ 2 ≤ (r : ℝ) * (2 * (k : ℝ) / q) := by
    have h1 : (∑ i : Fin r, t i) ^ 2 ≤ (r : ℝ) * ∑ i : Fin r, (t i) ^ 2 := by simpa using hcs
    exact le_trans h1 (mul_le_mul_of_nonneg_left hl2 hr_pos.le)
  have hqk : 9 * q * (k : ℝ) ≤ 2 * (r : ℝ) := by
    have h1 : 9 * (k : ℝ) ≤ (r : ℝ) * L := by
      have := (div_le_div_iff₀ hL hk_pos).mp hrk
      linarith
    have h2 : 9 * q * (k : ℝ) ≤ q * ((r : ℝ) * L) := by
      have := mul_le_mul_of_nonneg_left h1 hq.le
      linarith
    have h3 : q * ((r : ℝ) * L) = (r : ℝ) * (q * L) := by ring
    nlinarith
  have hsum_le : (q / 2) * ∑ i : Fin r, t i ≤ (1 / 3 : ℝ) * (r : ℝ) := by
    have hsum_nn : 0 ≤ ∑ i : Fin r, t i := Finset.sum_nonneg fun i _ => ht_nonneg i
    have hsq_bound : ((q / 2) * ∑ i : Fin r, t i) ^ 2 ≤ ((1 / 3 : ℝ) * (r : ℝ)) ^ 2 := by
      calc
        ((q / 2) * ∑ i : Fin r, t i) ^ 2
            = (q ^ 2 / 4) * (∑ i : Fin r, t i) ^ 2 := by ring
        _ ≤ (q ^ 2 / 4) * ((r : ℝ) * (2 * (k : ℝ) / q)) :=
            mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        _ = (r : ℝ) * (q * (k : ℝ)) / 2 := by field_simp [ne_of_gt hq]; ring
        _ ≤ ((1 / 3 : ℝ) * (r : ℝ)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((1 / 3 : ℝ) * (r : ℝ) - (q / 2) * ∑ i : Fin r, t i)]
  have hpart1 : (q * s / 2) * ∑ i : Fin r, t i ≤ (1 / 3 : ℝ) * (r : ℝ) * s := by
    have h := mul_le_mul_of_nonneg_right hsum_le hs
    linarith
  refine ⟨hpart1, ?_⟩
  nlinarith

end ChiGnpUnified

end
