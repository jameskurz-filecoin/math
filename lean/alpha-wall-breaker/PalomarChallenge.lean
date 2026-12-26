module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concentration, Gaussian Limit Laws, and Non-Concentration of the Independence Number of G(n, m) and G(n, p) Below m = n^{5/4} — Palomar Challenge

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Standalone Mathlib-only Challenge stating 26 finite combinatorial, algebraic, and real-analytic
Lean 4.37.0 theorems across all five proof-engine pillars (selected from 80 verified public
theorems across 5 core modules in `AlphaWallBreaker`):

- **Pillar 1 (`AvoidanceAndTaylor` — 5 theorems):**
  `abs_inv_one_add_sub_geom_le`, `abs_log_one_add_sub_taylor4_le`, `matchingAvg_center_eq_one`,
  `matchingAvg_zero_gradient`, `avoidancePotential_center_eq_zero`.
- **Pillar 2 (`TiltAndConcavity` — 5 theorems):**
  `avoidanceExp_deriv_DT_DP`, `avoidanceExp_exact_hessian`, `avoidance_quad_young_absorption`,
  `bernstein_exponents_gD_dominance`, `psiSmModel_strictConcaveOn_Icc`.
- **Pillar 3 (`AnnealedCancellation` — 5 theorems):**
  `trial_point_fifth_order_cancellation`, `annealed_shift_conversion_identity`,
  `deltaT_cubic_cumulant_identity`, `coupled_r_coverage_cancellation`,
  `poisson_ld_quadratic_profile_two_sided`.
- **Pillar 4 (`SwitchingAndRigidity` — 5 theorems):**
  `finset_switching_double_counting`, `rigidity_u_eq_one_impossible`,
  `rpow_div_le_exp_div_e`, `typeV_binomial_exp_bound_81_div_4`,
  `matching_sum_cauchy_schwarz_reduction`.
- **Pillar 5 (`ScaleHierarchyAndCLT` — 6 theorems):**
  `all_error_exponents_strict_neg`, `conjecture15_refutation_exponent_gap`,
  `sigma2_critical_and_ratio_identities`, `log_pow_mul_rpow_tendsto_zero`,
  `stdNormalCDF_two_point_le_symm`, `stdNormalCDF_two_point_tendsto_zero`.

This file intentionally contains 26 `sorry` placeholders by design as the unproved Palomar
challenge statement stub; every single statement is discharged verbatim in `PalomarSolution.lean`
with zero `sorry`, zero `by`, zero `private`, zero `native_decide`, and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace PalomarAlphaWallBreaker

open Finset MeasureTheory Set Filter

/-! ### Self-Contained Definitions -/

def geomAltSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range k, (-x) ^ m

noncomputable def logTaylor4 (x : ℝ) : ℝ :=
  x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4

noncomputable def wUU (τ π : ℝ) : ℝ :=
  (1 - 2 * τ - π) ^ 2 / ((1 - 2 * τ) * (1 - τ - π) ^ 2)

noncomputable def wTU (τ π : ℝ) : ℝ :=
  1 / (1 - τ - π)

noncomputable def wPU (τ π : ℝ) : ℝ :=
  (1 - 2 * τ - π) / ((1 - 2 * τ) * (1 - τ - π))

noncomputable def wPP (τ _π : ℝ) : ℝ :=
  1 / (1 - 2 * τ)

noncomputable def matchingAvg (pu pv qu qv τ π : ℝ) : ℝ :=
  (1 - pu - qu) * (1 - pv - qv) * wUU τ π +
    (pu * (1 - pv - qv) + pv * (1 - pu - qu)) * wTU τ π +
    (qu * (1 - pv - qv) + qv * (1 - pu - qu)) * wPU τ π +
    qu * qv * wPP τ π

noncomputable def entropyG (u x : ℝ) : ℝ :=
  u * Real.log u - (u - x) * Real.log (u - x) - x

noncomputable def avoidancePotential (m1 m4 DT2 DP2 x2 y2 beta gamma : ℝ) : ℝ :=
  let u2 := m1 - x2 - y2
  let u3 := m1 - beta - gamma
  let x4 := DT2 - x2 - beta
  let y4 := DP2 - y2 - gamma
  let u4 := m4 - x4 - y4
  let DU2 := 2 * m1 + m4 - DT2 - DP2
  entropyG u3 x2 + entropyG u2 beta - entropyG m1 (x2 + beta) +
    entropyG u4 x4 - (1 / 2) * entropyG m4 (2 * x4) -
    (entropyG DU2 DT2 - (1 / 2) * entropyG (2 * m1 + m4) (2 * DT2))

noncomputable def avoidanceExp (M DT DP : ℝ) : ℝ :=
  entropyG (M - DT - DP) DT - (1 / 2) * entropyG M (2 * DT)

noncomputable def thetaTStar (αT αP : ℝ) : ℝ :=
  Real.log (((1 - αT - αP) * (1 - 2 * αT)) / (1 - 2 * αT - αP) ^ 2)

noncomputable def thetaPStar (αT αP : ℝ) : ℝ :=
  Real.log ((1 - αT - αP) / (1 - 2 * αT - αP))

noncomputable def bernsteinExp (V A y : ℝ) : ℝ :=
  y ^ 2 / (2 * V + (2 / 3) * A * y)

noncomputable def psiSmModel (rEff k a r : ℝ) : ℝ :=
  r * (Real.log rEff + 1 - Real.log r) - (1 / 2) * Real.log (2 * r * (k - r)) +
    (3 * a / (2 * k)) * r ^ 2

noncomputable def poissonKL (M y : ℝ) : ℝ :=
  (M + y) * Real.log (1 + y / M) - y

def IsExtIndepConfig {α : Type*} [DecidableEq α]
    (V : Finset α) (adj : α → α → Prop) [DecidableRel adj]
    (T P : Finset α) (m : α → α) : Prop :=
  T ⊆ V ∧ P ⊆ V ∧ Disjoint T P ∧
  (∀ u ∈ T, ∀ v ∈ T, ¬ adj u v) ∧
  (∀ u ∈ T, ∀ v ∈ P, ¬ adj u v) ∧
  (∀ v ∈ P, m v ∈ P ∧ m v ≠ v ∧ m (m v) = v ∧ adj v (m v)) ∧
  (∀ w ∈ V \ (T ∪ P), 2 ≤ (T.filter (adj w)).card)

def expWall (β : ℝ) : ℝ := 1 - 5 * β

def expSimp (β : ℝ) : ℝ := 3 * β - 1

noncomputable def expShiftOverSigma1 (β : ℝ) : ℝ := 1 / 2 - (5 / 2) * β

noncomputable def expFreeze (β : ℝ) : ℝ := 1 / 2 - 4 * β

noncomputable def expDown1 (β : ℝ) : ℝ := 1 / 2 - (7 / 2) * β

noncomputable def expDown2 (β : ℝ) : ℝ := 1 / 2 - 3 * β

def expCoverageR1 (β : ℝ) : ℝ := 1 - 6 * β

noncomputable def stdNormalPDF (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)

noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, stdNormalPDF t

/-! ### Pillar 1: Exact Finite Taylor Remainders & Matching Avoidance Identity (5 Theorems) -/

theorem abs_inv_one_add_sub_geom_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(1 + x)⁻¹ - geomAltSum k x| ≤ x ^ k := by
  sorry

theorem abs_log_one_add_sub_taylor4_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - logTaylor4 x| ≤ x ^ 5 / 5 := by
  sorry

theorem matchingAvg_center_eq_one {τ π : ℝ}
    (h1 : 1 - 2 * τ ≠ 0) (h2 : 1 - τ - π ≠ 0) :
    matchingAvg τ τ π π τ π = 1 := by
  sorry

theorem matchingAvg_zero_gradient {τ π : ℝ}
    (h1 : 1 - 2 * τ ≠ 0) (h2 : 1 - τ - π ≠ 0) :
    HasDerivAt (fun pu => matchingAvg pu τ π π τ π) 0 τ ∧
    HasDerivAt (fun pv => matchingAvg τ pv π π τ π) 0 τ ∧
    HasDerivAt (fun qu => matchingAvg τ τ qu π τ π) 0 π ∧
    HasDerivAt (fun qv => matchingAvg τ τ π qv τ π) 0 π := by
  sorry

theorem avoidancePotential_center_eq_zero {m1 m4 τ2 π2 : ℝ}
    (hm1 : 0 < m1) (hm4 : 0 < m4) (hτ : 0 < τ2) (hπ : 0 ≤ π2) (hsum : 2 * τ2 + π2 < 1) :
    let M := 2 * m1 + m4
    avoidancePotential m1 m4 (τ2 * M) (π2 * M) (τ2 * m1) (π2 * m1) (τ2 * m1) (π2 * m1) = 0 := by
  sorry

/-! ### Pillar 2: Tilt Stationarity, `1/(4m)` Expansion, Bernstein Margins & `[1, r_C]` Concavity (5 Theorems) -/

theorem avoidanceExp_deriv_DT_DP {M DT DP : ℝ}
    (hM : 0 < M) (h1 : 0 < M - DT - DP) (h2 : 0 < M - 2 * DT - DP) (h3 : 0 < M - 2 * DT) :
    HasDerivAt (fun t => avoidanceExp M t DP) (-thetaTStar (DT / M) (DP / M)) DT ∧
    HasDerivAt (fun p => avoidanceExp M DT p) (-thetaPStar (DT / M) (DP / M)) DP := by
  sorry

theorem avoidanceExp_exact_hessian {m DT DP : ℝ}
    (hm : 0 < m)
    (h1 : 0 < 1 - DT / (2 * m) - DP / (2 * m))
    (h2 : 0 < 1 - 2 * (DT / (2 * m)) - DP / (2 * m))
    (h3 : 0 < 1 - 2 * (DT / (2 * m))) :
    let αT := DT / (2 * m)
    let αP := DP / (2 * m)
    HasDerivAt (fun t => -thetaTStar (t / (2 * m)) αP)
      ((1 / (2 * m)) * (1 / (1 - αT - αP) + 2 / (1 - 2 * αT) - 4 / (1 - 2 * αT - αP))) DT ∧
    HasDerivAt (fun t => -thetaPStar (t / (2 * m)) αP)
      ((1 / (2 * m)) * (1 / (1 - αT - αP) - 2 / (1 - 2 * αT - αP))) DT ∧
    HasDerivAt (fun p => -thetaPStar αT (p / (2 * m)))
      (-αT / (2 * m * (1 - αT - αP) * (1 - 2 * αT - αP))) DP := by
  sorry

theorem avoidance_quad_young_absorption {m αT x y n r dbar : ℝ}
    (hm : 0 < m) (hαT : 0 ≤ αT) (hn : 0 < n) (hd : 0 < dbar) (hr : 0 < r)
    (h2m : 2 * m = n * dbar) (hrn : 65 * r < n) :
    -(x ^ 2 / (4 * m)) - x * y / (2 * m) - αT * y ^ 2 / (4 * m) =
      -((x + y) ^ 2) / (4 * m) + (1 - αT) * y ^ 2 / (4 * m) ∧
    -(x ^ 2 / (4 * m)) - x * y / (2 * m) - αT * y ^ 2 / (4 * m) ≤ y ^ 2 / (4 * m) ∧
    (1 / (4 * m)) / (1 / (130 * r * dbar)) = 65 * r / n ∧
    (1 / (4 * m)) / (1 / (130 * r * dbar)) < 1 := by
  sorry

theorem bernstein_exponents_gD_dominance {t r dbar L : ℝ}
    (ht : 0 < t) (hr : 0 ≤ r) (hd : 0 < dbar) (hL : 0 < L)
    (htL3 : 64 * L ^ 3 ≤ t) (htL4 : 400 * L ^ 4 ≤ t) :
    bernsteinExp (33 * t * dbar) (4 * Real.sqrt (dbar * L)) (20 * L * Real.sqrt (t * dbar)) ≥
        5 * L ^ 2 ∧
    bernsteinExp (63 * r * dbar) (4 * Real.sqrt (dbar * L))
        (25 * L * Real.sqrt (r * dbar) + 60 * L ^ 2 * Real.sqrt (dbar * L)) >
        4.96 * L ^ 2 ∧
    bernsteinExp (33 * t * dbar ^ 2) (16 * dbar * L) (20 * L * Real.sqrt t * dbar) ≥
        5 * L ^ 2 ∧
    bernsteinExp (63 * r * dbar ^ 2) (16 * dbar * L)
        (20 * L * Real.sqrt r * dbar + 60 * L ^ 3 * dbar) >
        3.17 * L ^ 2 := by
  sorry

theorem psiSmModel_strictConcaveOn_Icc {rEff k a L rC : ℝ}
    (ha : 0 ≤ a) (hL : 2 ≤ L) (hk : 4 * rC ≤ k) (hrC_k : rC ≤ k / L ^ 3)
    (haL : 3 * a / L ^ 3 ≤ 1 / 4) :
    StrictConcaveOn ℝ (Set.Icc 1 rC) (psiSmModel rEff k a) := by
  sorry

/-! ### Pillar 3: Annealed Cancellation, Fourth Cumulant & Poisson LD Profile (5 Theorems) -/

theorem trial_point_fifth_order_cancellation (ρ dbar : ℝ) :
    (1 / 2) * dbar * ρ ^ 4 +
      (-(1 / 2) * ρ ^ 2 * (1 + 2 * ρ) * (dbar * ρ ^ 2 + (1 / 2) * dbar ^ 2 * ρ ^ 4)) +
      (1 / 3) * ρ ^ 3 * (3 * dbar * ρ ^ 2) =
      -(1 / 4) * ρ ^ 6 * dbar ^ 2 - (1 / 2) * ρ ^ 7 * dbar ^ 2 := by
  sorry

theorem annealed_shift_conversion_identity {n k dbar Lk : ℝ}
    (hn : 0 < n) (hLk : Lk ≠ 0) :
    let ρ := k / n
    let c2 := k ^ 3 / (2 * n ^ 3 * Lk)
    let σ2 := c2 * (Real.sqrt (2 * n) * dbar)
    (1 / 4) * ρ ^ 6 * n * dbar ^ 2 = (1 / 2) * Lk ^ 2 * σ2 ^ 2 ∧
    ((1 / 4) * ρ ^ 6 * n * dbar ^ 2) / Lk = (1 / 2) * Lk * σ2 ^ 2 := by
  sorry

theorem deltaT_cubic_cumulant_identity {ι : Type*} (V : Finset ι) (δ : ι → ℝ)
    {ρ θ n : ℝ} (hn : n ≠ 0) (hzero : ∑ v ∈ V, δ v = 0) :
    let S2 := ∑ v ∈ V, δ v ^ 2
    let S3 := ∑ v ∈ V, δ v ^ 3
    let S4 := ∑ v ∈ V, δ v ^ 4
    let η := -((1 - 2 * ρ) / 2) * θ ^ 2 * (S2 / n)
    (∑ v ∈ V,
      ((ρ * (1 - ρ) * (1 - 2 * ρ) / 2) * (θ * δ v - η) ^ 2 * δ v -
        (ρ * (1 - ρ) * (1 - 6 * ρ + 6 * ρ ^ 2) / 6) * (θ * δ v) ^ 3 * δ v)) =
      (ρ * (1 - ρ) * (1 - 2 * ρ) / 2) * θ ^ 2 * S3 -
      (ρ * (1 - ρ) / 6) * θ ^ 3 *
        ((1 - 6 * ρ + 6 * ρ ^ 2) * (S4 - 3 * S2 ^ 2 / n) - 6 * ρ * (1 - ρ) * (S2 ^ 2 / n)) ∧
    (-(ρ / 6) * θ ^ 3 * S4 + (ρ / 2) * θ ^ 3 * (S2 ^ 2 / n) =
      -(ρ / 6) * θ ^ 3 * (S4 - 3 * S2 ^ 2 / n)) := by
  sorry

theorem coupled_r_coverage_cancellation {n a kbar r y : ℝ} (hn : 0 < n) (ha : 0 < a) :
    -(y ^ 2 / (2 * n * a)) + (kbar + 2 * r / n) * y -
      ((1 / 2) * n * a * kbar ^ 2 + 2 * r * a * kbar + 2 * r ^ 2 * a / n) =
      -((y - (kbar * n * a + 2 * r * a)) ^ 2 / (2 * n * a)) ∧
    -(y ^ 2 / (2 * n * a)) + (kbar + 2 * r / n) * y -
      ((1 / 2) * n * a * kbar ^ 2 + 2 * r * a * kbar + 2 * r ^ 2 * a / n) ≤ 0 := by
  sorry

theorem poisson_ld_quadratic_profile_two_sided {M y : ℝ}
    (hM : 0 < M) (hy_abs : |y| ≤ M / 2) :
    |poissonKL M y - y ^ 2 / (2 * M)| ≤ |y| ^ 3 / M ^ 2 := by
  sorry

/-! ### Pillar 4: Switching Double-Counting, Rigidity `u ≠ 1`, `81/4` Bounds & Cauchy–Schwarz (5 Theorems) -/

theorem finset_switching_double_counting {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    {fMin rMax : ℕ}
    (hfwd : ∀ a ∈ A, fMin ≤ (B.filter (R a)).card)
    (hrev : ∀ b ∈ B, (A.filter (fun a => R a b)).card ≤ rMax) :
    fMin * A.card ≤ rMax * B.card ∧
    (0 < fMin → 0 < B.card → (A.card : ℝ) / (B.card : ℝ) ≤ (rMax : ℝ) / (fMin : ℝ)) := by
  sorry

theorem rigidity_u_eq_one_impossible {α : Type*} [DecidableEq α]
    {V T1 P1 T2 P2 : Finset α} {adj : α → α → Prop} [DecidableRel adj]
    {m1 m2 : α → α}
    (hsym : ∀ u v, adj u v → adj v u)
    (h1 : IsExtIndepConfig V adj T1 P1 m1)
    (h2 : IsExtIndepConfig V adj T2 P2 m2) :
    (T1 \ T2).card ≠ 1 := by
  sorry

theorem rpow_div_le_exp_div_e {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    (u / a) ^ a ≤ Real.exp (u / Real.exp 1) := by
  sorry

theorem typeV_binomial_exp_bound_81_div_4 (r1 : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ q2 ∈ Finset.range (r1 + 1), (r1.choose q2 : ℝ) * ((81 / 4 : ℝ) * x) ^ q2 ≤
      Real.exp ((81 / 4 : ℝ) * (r1 : ℝ) * x) := by
  sorry

theorem matching_sum_cauchy_schwarz_reduction {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (P1 : Finset α) (M1 : Finset ι) (u v : ι → α) (δ : α → ℝ)
    (hu_mem : ∀ e ∈ M1, u e ∈ P1)
    (hv_mem : ∀ e ∈ M1, v e ∈ P1)
    (hu_inj : Set.InjOn u M1)
    (hv_inj : Set.InjOn v M1)
    (hdisj : ∀ e₁ ∈ M1, ∀ e₂ ∈ M1, u e₁ ≠ v e₂) :
    ∑ e ∈ M1, |δ (u e) * δ (v e)| ≤ (1 / 2) * ∑ x ∈ P1, δ x ^ 2 ∧
    (∀ B : ℝ, ∑ x ∈ P1, δ x ^ 2 ≤ 70 * B → ∑ e ∈ M1, |δ (u e) * δ (v e)| ≤ 35 * B) := by
  sorry

/-! ### Pillar 5: Scale Hierarchy on `6/5 < η < 4/3`, Conjecture 15 Refutation & Gaussian Anti-Concentration (6 Theorems) -/

theorem all_error_exponents_strict_neg {η : ℝ} (hlo : 6 / 5 < η) (hhi : η < 4 / 3) :
    let β := η - 1
    expWall β < 0 ∧
    expSimp β < 0 ∧
    expShiftOverSigma1 β < 0 ∧
    expFreeze β < 0 ∧
    expDown1 β < 0 ∧
    expDown2 β < 0 ∧
    expCoverageR1 β < 0 := by
  sorry

theorem conjecture15_refutation_exponent_gap {η : ℝ} (hlo : 6 / 5 < η) (hhi : η < 5 / 4) :
    (0 : ℝ) < 5 / 2 - 2 * η ∧
    (2 - (3 / 2) * η) - (5 / 2 - 2 * η) = (η - 1) / 2 ∧
    (1 / 10 : ℝ) < (2 - (3 / 2) * η) - (5 / 2 - 2 * η) ∧
    5 / 2 - 2 * η < 5 - 4 * η ∧
    5 - 4 * η < 2 - (3 / 2) * η := by
  sorry

theorem sigma2_critical_and_ratio_identities {n c p L : ℝ}
    (hn : 1 < n) (hc : 0 < c) (hp : 0 < p) (hL : 0 < L) :
    (Real.sqrt 2 * n ^ (5 / 2 : ℝ) * ((1 / 4 : ℝ) * Real.log n) ^ 2) /
        (c * n ^ (5 / 4 : ℝ) * Real.log n) ^ 2 = Real.sqrt 2 / (16 * c ^ 2) ∧
    ((4 * Real.sqrt 2 * L ^ 2) / (n ^ (3 / 2 : ℝ) * p ^ 2)) /
        ((2 * Real.sqrt 2 * L) / (n * p ^ (3 / 2 : ℝ))) = 2 * L / Real.sqrt (n * p) := by
  sorry

theorem log_pow_mul_rpow_tendsto_zero {γ : ℝ} (hγ : γ < 0) (k : ℕ) :
    Tendsto (fun x : ℝ => (Real.log x) ^ k * x ^ γ) atTop (nhds 0) := by
  sorry

theorem stdNormalCDF_two_point_le_symm {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    stdNormalCDF ((a + 2) / σ) - stdNormalCDF (a / σ) ≤
      stdNormalCDF (1 / σ) - stdNormalCDF (-(1 / σ)) ∧
    stdNormalCDF (1 / σ) - stdNormalCDF (-(1 / σ)) < 1 := by
  sorry

theorem stdNormalCDF_two_point_tendsto_zero :
    Tendsto (fun σ : ℝ => stdNormalCDF (1 / σ) - stdNormalCDF (-(1 / σ))) atTop (nhds 0) := by
  sorry

end PalomarAlphaWallBreaker

end
