module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Pillar 5: 2D Regime B Algebraic Identity and Discrete-Gaussian Scale `σ_edge`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of Section 7 (eqs. (7.4)–(7.6)) and Section 8
(Theorem B(2) exact `σ_edge(p; κ)` / `σ_edge(p, c)` algebra and Corollary non-concentration)
from *Sharp Concentration and Discrete-Gaussian Dichotomy for the Hadwiger Number of Dense
Random Graphs*:

- **Section 7 Exact 2D Regime B Identity (eqs. (7.4)–(7.5)):**
  * `G(x₀, x₁) = -x₀(1 - x₀)λ₀₀ - x₁(1 - x₁)λ₁₁ - A x₀(1 - x₁) - B x₁(1 - x₀) - x₀ x₁ F_full`;
  * `G_tot(x₀, x₁) = G(x₀, x₁) + x₀(1 - x₁)S²_eff ≤ 0` on `[0, 1]^2` whenever all 5 coefficients
    are non-negative (`A ≥ S²_eff`), and strictly `< 0` on `[0, 1]^2 \ {(0, 0)}` whenever
    `A > S²_eff`, `B > 0`, `F_full > 0`;
  * Quantitative grid-point barrier and Regime B cross-match absorption (eq. (7.6)).
- **Section 8 Exact `σ_edge(p; κ)` & `σ_edge(p, c)` Algebra (Theorem B(2)):**
  * `σ_edge(p; κ) = (1 / (1 + κ)) √(2p / (1 - p))`, matching `(1 / c) √(2p / (1 - p))` for
    `c = 1 + κ` and yielding exact `σ_edge(p, 1) = (1 / 2) √(2p / (1 - p))` at `κ = 1`;
  * Exact algebraic reduction of the finite-`s₀` sensitivity ratio eq. (8.2) across the bulk
    (`c > 1`), transition window (`κ ∈ [0, 1)`), and exact jump (`c = 1`).
- **Theorem B Corollary (Discrete-Gaussian Non-Concentration):**
  * Unconditional standard normal PDF normalization `∫ t : ℝ, φ(t) = 1` via Mathlib's
    `integral_gaussian`;
  * Exact maximization of the two-point mass `Φ((x + 2)/σ) - Φ(x/σ)` at `x = -1` and strict
    non-concentration `Φ((x + 2)/σ) - Φ(x/σ) ≤ Φ(1/σ) - Φ(-1/σ) < 1` for every `σ > 0`
    and every `x ∈ ℝ`!
-/

@[expose] public section

namespace HadwigerGnp

open MeasureTheory Set

/-! ### Part A: Section 7 Exact 2D Regime B Algebraic Identity (Eqs. (7.4)–(7.6)) -/

/-- Unshifted 2D matched-block exponent `G(x₀, x₁)` from Section 7, eq. (7.4). -/
def regimeBG (lnN₀ lnN₁ lam₀₀ lam₁₁ lam₀₁ x₀ x₁ : ℝ) : ℝ :=
  -x₀ * lnN₀ - x₁ * lnN₁ + x₀ ^ 2 * lam₀₀ + x₁ ^ 2 * lam₁₁ + x₀ * x₁ * lam₀₁

/-- Complete 2D Regime B exponent `G_tot(x₀, x₁)` from Section 7, eq. (7.5). -/
def regimeBGtot (lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁ : ℝ) : ℝ :=
  -x₀ * (1 - x₀) * lam₀₀ - x₁ * (1 - x₁) * lam₁₁ -
    (A - S2_eff) * x₀ * (1 - x₁) - B * x₁ * (1 - x₀) - x₀ * x₁ * F_full

/-- Section 7, eq. (7.4): Exact 2D matched-block algebraic identity. -/
theorem regimeBG_exact_identity (lam₀₀ lam₁₁ A B F_full x₀ x₁ : ℝ) :
    regimeBG (lam₀₀ + A) (lam₁₁ + B) lam₀₀ lam₁₁ (A + B - F_full) x₀ x₁ =
      -x₀ * (1 - x₀) * lam₀₀ - x₁ * (1 - x₁) * lam₁₁ -
        A * x₀ * (1 - x₁) - B * x₁ * (1 - x₀) - x₀ * x₁ * F_full := by
  unfold regimeBG
  ring

/-- Section 7, eq. (7.5): Adding the `+x₀(1 - x₁) S²_eff` full-cell vs. `c = 1` term gives
`G_tot(x₀, x₁)` identically. -/
theorem regimeBGtot_exact_identity (lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁ : ℝ) :
    regimeBG (lam₀₀ + A) (lam₁₁ + B) lam₀₀ lam₁₁ (A + B - F_full) x₀ x₁ +
      x₀ * (1 - x₁) * S2_eff =
      regimeBGtot lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁ := by
  unfold regimeBG regimeBGtot
  ring

/-- Section 7 non-positivity of `G_tot(x₀, x₁)` on `[0, 1]^2` whenever all 5 coefficients
are non-negative (`A ≥ S²_eff`). -/
theorem regimeBGtot_nonpos {lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁ : ℝ}
    (hlam₀₀ : 0 ≤ lam₀₀) (hlam₁₁ : 0 ≤ lam₁₁) (hAS : S2_eff ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F_full)
    (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ ≤ 1) (hx₁0 : 0 ≤ x₁) (hx₁1 : x₁ ≤ 1) :
    regimeBGtot lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁ ≤ 0 := by
  unfold regimeBGtot
  have t1 : 0 ≤ x₀ * (1 - x₀) * lam₀₀ := mul_nonneg (mul_nonneg hx₀0 (by linarith)) hlam₀₀
  have t2 : 0 ≤ x₁ * (1 - x₁) * lam₁₁ := mul_nonneg (mul_nonneg hx₁0 (by linarith)) hlam₁₁
  have t3 : 0 ≤ (A - S2_eff) * x₀ * (1 - x₁) :=
    mul_nonneg (mul_nonneg (by linarith) hx₀0) (by linarith)
  have t4 : 0 ≤ B * x₁ * (1 - x₀) := mul_nonneg (mul_nonneg hB hx₁0) (by linarith)
  have t5 : 0 ≤ x₀ * x₁ * F_full := mul_nonneg (mul_nonneg hx₀0 hx₁0) hF
  linarith

/-- Section 7 strict negativity of `G_tot(x₀, x₁)` on `[0, 1]^2 \ {(0, 0)}` whenever
`lam₀₀ ≥ 0`, `lam₁₁ ≥ 0`, `A > S²_eff`, `B > 0`, and `F_full > 0`. -/
theorem regimeBGtot_strict_neg {lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁ : ℝ}
    (hlam₀₀ : 0 ≤ lam₀₀) (hlam₁₁ : 0 ≤ lam₁₁) (hAS : S2_eff < A) (hB : 0 < B) (hF : 0 < F_full)
    (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ ≤ 1) (hx₁0 : 0 ≤ x₁) (hx₁1 : x₁ ≤ 1)
    (hne : x₀ ≠ 0 ∨ x₁ ≠ 0) :
    regimeBGtot lam₀₀ lam₁₁ A B F_full S2_eff x₀ x₁ < 0 := by
  unfold regimeBGtot
  have t1 : 0 ≤ x₀ * (1 - x₀) * lam₀₀ := mul_nonneg (mul_nonneg hx₀0 (by linarith)) hlam₀₀
  have t2 : 0 ≤ x₁ * (1 - x₁) * lam₁₁ := mul_nonneg (mul_nonneg hx₁0 (by linarith)) hlam₁₁
  have t3 : 0 ≤ (A - S2_eff) * x₀ * (1 - x₁) :=
    mul_nonneg (mul_nonneg (by linarith) hx₀0) (by linarith)
  have t4 : 0 ≤ B * x₁ * (1 - x₀) := mul_nonneg (mul_nonneg (le_of_lt hB) hx₁0) (by linarith)
  have t5 : 0 ≤ x₀ * x₁ * F_full := mul_nonneg (mul_nonneg hx₀0 hx₁0) (le_of_lt hF)
  by_cases h11 : x₀ = 1 ∧ x₁ = 1
  · rcases h11 with ⟨rfl, rfl⟩
    linarith
  · rcases hne with hx₀ne | hx₁ne
    · have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀0 (Ne.symm hx₀ne)
      by_cases hx₁eq1 : x₁ = 1
      · subst hx₁eq1
        have hx₀_lt1 : x₀ < 1 := lt_of_le_of_ne hx₀1 (fun h => h11 ⟨h, rfl⟩)
        have ht4 : 0 < B * 1 * (1 - x₀) := by nlinarith
        linarith
      · have hx₁_lt1 : x₁ < 1 := lt_of_le_of_ne hx₁1 hx₁eq1
        have ht3 : 0 < (A - S2_eff) * x₀ * (1 - x₁) :=
          mul_pos (mul_pos (by linarith) hx₀_pos) (by linarith)
        linarith
    · have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁0 (Ne.symm hx₁ne)
      by_cases hx₀eq1 : x₀ = 1
      · subst hx₀eq1
        have hx₁_lt1 : x₁ < 1 := lt_of_le_of_ne hx₁1 (fun h => h11 ⟨rfl, h⟩)
        have ht3 : 0 < (A - S2_eff) * 1 * (1 - x₁) := by nlinarith
        linarith
      · have hx₀_lt1 : x₀ < 1 := lt_of_le_of_ne hx₀1 hx₀eq1
        have ht4 : 0 < B * x₁ * (1 - x₀) := mul_pos (mul_pos hB hx₁_pos) (by linarith)
        linarith

/-- Quantitative grid-point barrier for `G_tot`: on EVERY non-zero discrete grid point
`(k₀ / m₀, k₁ / m₁)` (`k₀ ≤ m₀`, `k₁ ≤ m₁`, `k₀ ≠ 0 ∨ k₁ ≠ 0`), if `A - S2_eff ≥ m₀ * M`,
`B ≥ m₁ * M`, `F_full ≥ M`, `lam₀₀ ≥ 0`, `lam₁₁ ≥ 0`, and `M ≥ 0`, then `G_tot ≤ -M`. -/
theorem regimeBGtot_grid_barrier {lam₀₀ lam₁₁ A B F_full S2_eff M : ℝ}
    {m₀ m₁ k₀ k₁ : ℕ} (hm₀ : 1 ≤ m₀) (hm₁ : 1 ≤ m₁)
    (hk₀ : k₀ ≤ m₀) (hk₁ : k₁ ≤ m₁) (hne : k₀ ≠ 0 ∨ k₁ ≠ 0)
    (hlam₀₀ : 0 ≤ lam₀₀) (hlam₁₁ : 0 ≤ lam₁₁) (hM : 0 ≤ M)
    (hAS : (m₀ : ℝ) * M ≤ A - S2_eff) (hB : (m₁ : ℝ) * M ≤ B) (hF : M ≤ F_full) :
    regimeBGtot lam₀₀ lam₁₁ A B F_full S2_eff ((k₀ : ℝ) / (m₀ : ℝ)) ((k₁ : ℝ) / (m₁ : ℝ)) ≤ -M := by
  set x₀ : ℝ := (k₀ : ℝ) / (m₀ : ℝ)
  set x₁ : ℝ := (k₁ : ℝ) / (m₁ : ℝ)
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
  have hx₀0 : 0 ≤ x₀ := div_nonneg (Nat.cast_nonneg k₀) (le_of_lt hm₀_pos)
  have hx₀1 : x₀ ≤ 1 := (div_le_one hm₀_pos).mpr (by exact_mod_cast hk₀)
  have hx₁0 : 0 ≤ x₁ := div_nonneg (Nat.cast_nonneg k₁) (le_of_lt hm₁_pos)
  have hx₁1 : x₁ ≤ 1 := (div_le_one hm₁_pos).mpr (by exact_mod_cast hk₁)
  unfold regimeBGtot
  have t1 : 0 ≤ x₀ * (1 - x₀) * lam₀₀ := mul_nonneg (mul_nonneg hx₀0 (by linarith)) hlam₀₀
  have t2 : 0 ≤ x₁ * (1 - x₁) * lam₁₁ := mul_nonneg (mul_nonneg hx₁0 (by linarith)) hlam₁₁
  have t3 : 0 ≤ (A - S2_eff) * x₀ * (1 - x₁) :=
    mul_nonneg (mul_nonneg (le_trans (mul_nonneg (le_of_lt hm₀_pos) hM) hAS) hx₀0) (by linarith)
  have t4 : 0 ≤ B * x₁ * (1 - x₀) :=
    mul_nonneg (mul_nonneg (le_trans (mul_nonneg (le_of_lt hm₁_pos) hM) hB) hx₁0) (by linarith)
  have t5 : 0 ≤ x₀ * x₁ * F_full := mul_nonneg (mul_nonneg hx₀0 hx₁0) (le_trans hM hF)
  by_cases h0 : k₀ = 0
  · have hk₁_ge1 : 1 ≤ k₁ := by omega
    have hx₀eq : x₀ = 0 := by simp [x₀, h0]
    have hx₁_ge : 1 / (m₁ : ℝ) ≤ x₁ :=
      div_le_div_of_nonneg_right (by exact_mod_cast hk₁_ge1) (le_of_lt hm₁_pos)
    have h4 : M ≤ B * x₁ * (1 - x₀) := by
      rw [hx₀eq, sub_zero, mul_one]
      calc
        M = ((m₁ : ℝ) * M) * (1 / (m₁ : ℝ)) := by field_simp [ne_of_gt hm₁_pos]
        _ ≤ B * x₁ := mul_le_mul hB hx₁_ge (by positivity)
            (le_trans (mul_nonneg (le_of_lt hm₁_pos) hM) hB)
    linarith
  · by_cases h1 : k₁ = 0
    · have hk₀_ge1 : 1 ≤ k₀ := by omega
      have hx₁eq : x₁ = 0 := by simp [x₁, h1]
      have hx₀_ge : 1 / (m₀ : ℝ) ≤ x₀ :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk₀_ge1) (le_of_lt hm₀_pos)
      have h3 : M ≤ (A - S2_eff) * x₀ * (1 - x₁) := by
        rw [hx₁eq, sub_zero, mul_one]
        calc
          M = ((m₀ : ℝ) * M) * (1 / (m₀ : ℝ)) := by field_simp [ne_of_gt hm₀_pos]
          _ ≤ (A - S2_eff) * x₀ := mul_le_mul hAS hx₀_ge (by positivity)
              (le_trans (mul_nonneg (le_of_lt hm₀_pos) hM) hAS)
      linarith
    · -- Both k₀ ≥ 1 and k₁ ≥ 1:
      -- (A - S2) x₀ (1 - x₁) ≥ M (1 - x₁), B x₁ (1 - x₀) ≥ M (1 - x₀), and x₀ x₁ F_full ≥ x₀ x₁ M!
      -- Wait: M (1 - x₁) + M (1 - x₀) + M x₀ x₁ = M (1 + (1 - x₀)(1 - x₁)) ≥ M!
      have hk₀_ge1 : 1 ≤ k₀ := by omega
      have hk₁_ge1 : 1 ≤ k₁ := by omega
      have hx₀_ge : 1 / (m₀ : ℝ) ≤ x₀ :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk₀_ge1) (le_of_lt hm₀_pos)
      have hx₁_ge : 1 / (m₁ : ℝ) ≤ x₁ :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk₁_ge1) (le_of_lt hm₁_pos)
      have hAS_x₀ : M ≤ (A - S2_eff) * x₀ := by
        calc
          M = ((m₀ : ℝ) * M) * (1 / (m₀ : ℝ)) := by field_simp [ne_of_gt hm₀_pos]
          _ ≤ (A - S2_eff) * x₀ := mul_le_mul hAS hx₀_ge (by positivity)
              (le_trans (mul_nonneg (le_of_lt hm₀_pos) hM) hAS)
      have hB_x₁ : M ≤ B * x₁ := by
        calc
          M = ((m₁ : ℝ) * M) * (1 / (m₁ : ℝ)) := by field_simp [ne_of_gt hm₁_pos]
          _ ≤ B * x₁ := mul_le_mul hB hx₁_ge (by positivity)
              (le_trans (mul_nonneg (le_of_lt hm₁_pos) hM) hB)
      have h3 : M * (1 - x₁) ≤ (A - S2_eff) * x₀ * (1 - x₁) :=
        mul_le_mul_of_nonneg_right hAS_x₀ (by linarith)
      have h4 : M * (1 - x₀) ≤ B * x₁ * (1 - x₀) :=
        mul_le_mul_of_nonneg_right hB_x₁ (by linarith)
      have h5 : M * (x₀ * x₁) ≤ x₀ * x₁ * F_full := by
        nlinarith [mul_nonneg hx₀0 hx₁0]
      have hkey : M ≤ M * (1 - x₁) + M * (1 - x₀) + M * (x₀ * x₁) := by
        have hnn : 0 ≤ M * ((1 - x₀) * (1 - x₁)) :=
          mul_nonneg hM (mul_nonneg (by linarith) (by linarith))
        linarith
      linarith

/-- Section 7, eq. (7.6): Regime B cross-match absorption into `-B x₁ (1 - x₀)`. -/
theorem regimeB_cross_match_absorption {r_near x₀ x₁ m₀ s₀ L B : ℝ}
    (hr : r_near ≤ 2 * (1 - x₀) * m₀) (hx₀1 : x₀ ≤ 1) (hx₁0 : 0 ≤ x₁)
    (hs₀ : 0 ≤ s₀) (hL : 0 ≤ L) (hB : 8 * m₀ * s₀ * L ≤ B) :
    r_near * x₁ * (2 * s₀ * L) ≤ (1 / 2) * B * x₁ * (1 - x₀) := by
  have h1 : r_near * x₁ * (2 * s₀ * L) ≤ (2 * (1 - x₀) * m₀) * x₁ * (2 * s₀ * L) := by
    have hnn : 0 ≤ x₁ * (2 * s₀ * L) := mul_nonneg hx₁0 (by positivity)
    nlinarith
  have h2 : (2 * (1 - x₀) * m₀) * x₁ * (2 * s₀ * L) = 4 * m₀ * s₀ * L * (x₁ * (1 - x₀)) := by
    ring
  have h3 : 4 * m₀ * s₀ * L * (x₁ * (1 - x₀)) ≤ (1 / 2) * B * (x₁ * (1 - x₀)) := by
    have hnn : 0 ≤ x₁ * (1 - x₀) := mul_nonneg hx₁0 (by linarith)
    nlinarith
  linarith

/-! ### Part B: Section 8 Exact `σ_edge(p; κ)` and `σ_edge(p, c)` Algebra -/

/-- Critical-subsequence discrete-Gaussian standard deviation `σ_edge(p, c) = (1/c) √(2p/(1-p))`. -/
noncomputable def sigmaEdge (p c : ℝ) : ℝ :=
  (1 / c) * Real.sqrt (2 * p / (1 - p))

/-- Transition-window standard deviation `σ_edge(p; κ) = (1/(1 + κ)) √(2p/(1 - p))`. -/
noncomputable def sigmaEdgeWindow (p κ : ℝ) : ℝ :=
  (1 / (1 + κ)) * Real.sqrt (2 * p / (1 - p))

/-- Finite-`s₀` sensitivity ratio from Section 8, eq. (8.2). -/
noncomputable def dtSensitivity (p β s₀ L negLogOneMinusβ : ℝ) : ℝ :=
  (β * s₀ * (s₀ - 1) * L) / ((s₀ + 1) * ((s₀ - 1) * L + s₀ * negLogOneMinusβ)) *
    Real.sqrt (2 * p / (1 - p))

/-- Exact bridge identity `σ_edge(p; κ) = σ_edge(p, 1 + κ)`. -/
theorem sigmaEdgeWindow_eq_sigmaEdge (p κ : ℝ) :
    sigmaEdgeWindow p κ = sigmaEdge p (1 + κ) := rfl

/-- Exact `κ = 0` and `κ = 1` (clipped half-Gaussian at `c = 1`) formulas. -/
theorem sigmaEdgeWindow_endpoints (p : ℝ) :
    sigmaEdgeWindow p 0 = Real.sqrt (2 * p / (1 - p)) ∧
    sigmaEdgeWindow p 1 = (1 / 2) * Real.sqrt (2 * p / (1 - p)) := by
  unfold sigmaEdgeWindow
  constructor <;> ring_nf

/-- Positivity and strict monotonicity of `σ_edge(p, c)` for `p ∈ (0, 1)` and `c > 0`. -/
theorem sigmaEdge_pos_and_strictAnti {p c₁ c₂ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hc₁ : 0 < c₁) (hcc : c₁ < c₂) :
    0 < sigmaEdge p c₁ ∧ sigmaEdge p c₂ < sigmaEdge p c₁ := by
  unfold sigmaEdge
  have hrad : 0 < 2 * p / (1 - p) := div_pos (by linarith) (by linarith)
  have hsqrt : 0 < Real.sqrt (2 * p / (1 - p)) := Real.sqrt_pos.mpr hrad
  refine ⟨mul_pos (one_div_pos.mpr hc₁) hsqrt, ?_⟩
  have hinv : 1 / c₂ < 1 / c₁ := one_div_lt_one_div_of_lt hc₁ hcc
  exact mul_lt_mul_of_pos_right hinv hsqrt

/-- Exact algebraic reduction of eq. (8.2) across the three regimes:
(1) bulk `β = 1/c`, `negLog = 0` gives `(s₀ / (s₀ + 1)) * σ_edge(p, c)`;
(2) transition window `β = 1`, `negLog = κ L` gives
    `((s₀ * (s₀ - 1)) / ((s₀ + 1) * ((1 + κ) * s₀ - 1))) * √(2p/(1 - p))`;
(3) exact jump `c = 1` leading slope ratio `(s₀^2 * L * √(2p/(1-p))) / (2 * s₀^2 * L) = σ_edge(p; 1)`. -/
theorem dtSensitivity_regime_identities {p c κ s₀ L : ℝ}
    (hc : c ≠ 0) (hs₀1 : s₀ - 1 ≠ 0) (hs₀p1 : s₀ + 1 ≠ 0) (hs₀ : s₀ ≠ 0) (hL : L ≠ 0) :
    dtSensitivity p (1 / c) s₀ L 0 = (s₀ / (s₀ + 1)) * sigmaEdge p c ∧
    dtSensitivity p 1 s₀ L (κ * L) =
      (s₀ * (s₀ - 1)) / ((s₀ + 1) * ((1 + κ) * s₀ - 1)) * Real.sqrt (2 * p / (1 - p)) ∧
    (s₀ ^ 2 * L * Real.sqrt (2 * p / (1 - p))) / (2 * s₀ ^ 2 * L) = sigmaEdgeWindow p 1 := by
  unfold dtSensitivity sigmaEdge sigmaEdgeWindow
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hc, hs₀1, hs₀p1, hL]
    ring
  · have hfac : (s₀ - 1) * L + s₀ * (κ * L) = ((1 + κ) * s₀ - 1) * L := by ring
    rw [hfac]
    have hmul : (1 * s₀ * (s₀ - 1) * L) / ((s₀ + 1) * (((1 + κ) * s₀ - 1) * L)) =
        (s₀ * (s₀ - 1)) / ((s₀ + 1) * ((1 + κ) * s₀ - 1)) := by
      rw [show (s₀ + 1) * (((1 + κ) * s₀ - 1) * L) = ((s₀ + 1) * ((1 + κ) * s₀ - 1)) * L by ring,
          show 1 * s₀ * (s₀ - 1) * L = (s₀ * (s₀ - 1)) * L by ring,
          mul_div_mul_right _ _ hL]
    rw [hmul]
  · have hden : 2 * s₀ ^ 2 * L ≠ 0 := by positivity
    field_simp [hs₀, hL]
    ring

/-! ### Part C: Standard Normal CDF & Theorem B Corollary (Discrete-Gaussian Non-Concentration) -/

/-- Standard normal probability density `φ(t) = (2π)^{-1/2} exp(-t^2 / 2)`. -/
noncomputable def stdNormalPDF (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)

/-- Standard normal cumulative distribution function `Φ(z) = ∫_{-∞}^{z} φ(t) dt`. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  ∫ t in Set.Iic z, stdNormalPDF t

private lemma stdNormalPDF_eq (t : ℝ) :
    stdNormalPDF t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  unfold stdNormalPDF
  congr 2; ring

private lemma stdNormalPDF_pos (t : ℝ) : 0 < stdNormalPDF t := by
  unfold stdNormalPDF
  have hpi : 0 < 2 * Real.pi := by positivity
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpi)) (Real.exp_pos _)

private lemma stdNormalPDF_continuous : Continuous stdNormalPDF := by
  unfold stdNormalPDF
  fun_prop

private lemma stdNormalPDF_integrable : Integrable stdNormalPDF volume := by
  have h : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hmul : Integrable (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
    h.const_mul _
  have heq : stdNormalPDF = fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
    funext stdNormalPDF_eq
  rw [heq]
  exact hmul

/-- Unconditional normalization of the standard normal PDF from Mathlib's `integral_gaussian`:
`∫ t : ℝ, stdNormalPDF t = 1`. -/
theorem stdNormalPDF_integral_eq_one :
    ∫ t : ℝ, stdNormalPDF t = 1 := by
  simp_rw [stdNormalPDF_eq]
  rw [MeasureTheory.integral_const_mul, integral_gaussian]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hpi))]

/-- Difference of `stdNormalCDF` equals the interval integral of `stdNormalPDF`:
`Φ(b) - Φ(a) = ∫ t in a..b, φ(t)` for all `a ≤ b`. -/
theorem stdNormalCDF_sub_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) :
    stdNormalCDF b - stdNormalCDF a = ∫ t in a..b, stdNormalPDF t := by
  unfold stdNormalCDF
  rw [intervalIntegral.integral_of_le hab]
  have hun : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := (Set.Iic_union_Ioc_eq_Iic hab).symm
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt.mpr ht1 ht2.1
  have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    stdNormalPDF_integrable.integrableOn stdNormalPDF_integrable.integrableOn
  rw [← hun] at hadd
  linarith

/-- Theorem B Corollary (exact non-concentration): for EVERY `σ > 0`,
`Φ(1 / σ) - Φ(-1 / σ) < 1`. -/
theorem stdNormalCDF_symm_interval_lt_one {σ : ℝ} (hσ : 0 < σ) :
    stdNormalCDF (1 / σ) - stdNormalCDF (-(1 / σ)) < 1 := by
  have hlt : -(1 / σ) < 1 / σ := by
    have hpos : 0 < 1 / σ := one_div_pos.mpr hσ
    linarith
  rw [stdNormalCDF_sub_eq_intervalIntegral (le_of_lt hlt),
      intervalIntegral.integral_of_le (le_of_lt hlt)]
  have htot := stdNormalPDF_integral_eq_one
  -- Split ℝ = Ioc (-1/σ) (1/σ) ∪ (Ioc (-1/σ) (1/σ))ᶜ and show complement has strictly positive integral
  have hcompl_eq : ∫ t : ℝ, stdNormalPDF t =
      (∫ t in Set.Ioc (-(1 / σ)) (1 / σ), stdNormalPDF t) +
      (∫ t in (Set.Ioc (-(1 / σ)) (1 / σ))ᶜ, stdNormalPDF t) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Ioc stdNormalPDF_integrable]
  have htail_pos : 0 < ∫ t in (Set.Ioc (-(1 / σ)) (1 / σ))ᶜ, stdNormalPDF t := by
    have hsub : Set.Ioo (1 / σ) (1 / σ + 1) ⊆ (Set.Ioc (-(1 / σ)) (1 / σ))ᶜ := by
      intro t ht hmem
      linarith [ht.1, hmem.2]
    have hle : ∫ t in Set.Ioo (1 / σ) (1 / σ + 1), stdNormalPDF t ≤
        ∫ t in (Set.Ioc (-(1 / σ)) (1 / σ))ᶜ, stdNormalPDF t :=
      MeasureTheory.setIntegral_mono_set stdNormalPDF_integrable.integrableOn
        (Filter.Eventually.of_forall (fun t => le_of_lt (stdNormalPDF_pos t)))
        (Filter.Eventually.of_forall hsub)
    have hpos_oo : 0 < ∫ t in Set.Ioo (1 / σ) (1 / σ + 1), stdNormalPDF t := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : 1 / σ ≤ 1 / σ + 1)]
      exact intervalIntegral.integral_pos (by linarith) stdNormalPDF_continuous.continuousOn
        (fun t _ => le_of_lt (stdNormalPDF_pos t))
        ⟨1 / σ, ⟨le_refl _, by linarith⟩, stdNormalPDF_pos _⟩
    linarith
  linarith

/-- Theorem B Corollary (exact maximization at `x = -1`): for EVERY `σ > 0` and EVERY `x : ℝ`,
`Φ((x + 2) / σ) - Φ(x / σ) ≤ Φ(1 / σ) - Φ(-1 / σ) < 1`. -/
theorem stdNormalCDF_two_point_le_symm {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    stdNormalCDF ((x + 2) / σ) - stdNormalCDF (x / σ) ≤
      stdNormalCDF (1 / σ) - stdNormalCDF (-(1 / σ)) := by
  let h : ℝ → ℝ := fun u => ∫ t in (u / σ)..((u + 2) / σ), stdNormalPDF t
  have hh_eq : ∀ u : ℝ, stdNormalCDF ((u + 2) / σ) - stdNormalCDF (u / σ) = h u := by
    intro u
    exact stdNormalCDF_sub_eq_intervalIntegral
      (div_le_div_of_nonneg_right (by linarith) (le_of_lt hσ))
  have hh_neg1 : h (-1) = stdNormalCDF (1 / σ) - stdNormalCDF (-(1 / σ)) := by
    have h1 := hh_eq (-1)
    have h2 : (-1 + 2 : ℝ) / σ = 1 / σ := by ring
    have h3 : (-1 : ℝ) / σ = -(1 / σ) := by ring
    rw [h2, h3] at h1
    exact h1.symm
  rw [hh_eq x, ← hh_neg1]
  -- Derivative of h(u) = (1/σ) * (φ((u+2)/σ) - φ(u/σ))
  have hderiv : ∀ u : ℝ, HasDerivAt h ((stdNormalPDF ((u + 2) / σ) - stdNormalPDF (u / σ)) / σ) u := by
    intro u
    have hsplit : h = fun v => (∫ t in (0 : ℝ)..((v + 2) / σ), stdNormalPDF t) -
        (∫ t in (0 : ℝ)..(v / σ), stdNormalPDF t) := by
      funext v
      have hint1 : IntervalIntegrable stdNormalPDF volume 0 ((v + 2) / σ) :=
        stdNormalPDF_continuous.intervalIntegrable _ _
      have hint2 : IntervalIntegrable stdNormalPDF volume 0 (v / σ) :=
        stdNormalPDF_continuous.intervalIntegrable _ _
      have hint3 : IntervalIntegrable stdNormalPDF volume (v / σ) ((v + 2) / σ) :=
        stdNormalPDF_continuous.intervalIntegrable _ _
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint2 hint3
      linarith
    rw [hsplit]
    have hd1 : HasDerivAt (fun v : ℝ => ∫ t in (0 : ℝ)..((v + 2) / σ), stdNormalPDF t)
        (stdNormalPDF ((u + 2) / σ) * (1 / σ)) u := by
      have hF : HasDerivAt (fun z : ℝ => ∫ t in (0 : ℝ)..z, stdNormalPDF t)
          (stdNormalPDF ((u + 2) / σ)) ((u + 2) / σ) :=
        intervalIntegral.integral_hasDerivAt_right
          (stdNormalPDF_continuous.intervalIntegrable _ _)
          (stdNormalPDF_continuous.stronglyMeasurableAtFilter _ _)
          stdNormalPDF_continuous.continuousAt
      have hg : HasDerivAt (fun v : ℝ => (v + 2) / σ) (1 / σ) u := by
        simpa using ((hasDerivAt_id u).add_const (2 : ℝ)).div_const σ
      exact hF.comp u hg
    have hd2 : HasDerivAt (fun v : ℝ => ∫ t in (0 : ℝ)..(v / σ), stdNormalPDF t)
        (stdNormalPDF (u / σ) * (1 / σ)) u := by
      have hF : HasDerivAt (fun z : ℝ => ∫ t in (0 : ℝ)..z, stdNormalPDF t)
          (stdNormalPDF (u / σ)) (u / σ) :=
        intervalIntegral.integral_hasDerivAt_right
          (stdNormalPDF_continuous.intervalIntegrable _ _)
          (stdNormalPDF_continuous.stronglyMeasurableAtFilter _ _)
          stdNormalPDF_continuous.continuousAt
      have hg : HasDerivAt (fun v : ℝ => v / σ) (1 / σ) u := by
        simpa using (hasDerivAt_id u).div_const σ
      exact hF.comp u hg
    have hsub := hd1.sub hd2
    convert hsub using 1
    ring
  have hsign_pos : ∀ u : ℝ, u ≤ -1 → 0 ≤ (stdNormalPDF ((u + 2) / σ) - stdNormalPDF (u / σ)) / σ := by
    intro u hu
    apply div_nonneg _ (le_of_lt hσ)
    unfold stdNormalPDF
    have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    rw [← mul_sub]
    apply mul_nonneg hc
    rw [sub_nonneg, Real.exp_le_exp]
    have hsq : ((u + 2) / σ) ^ 2 ≤ (u / σ) ^ 2 := by
      rw [div_pow, div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg σ)
      nlinarith
    linarith
  have hsign_neg : ∀ u : ℝ, -1 ≤ u → (stdNormalPDF ((u + 2) / σ) - stdNormalPDF (u / σ)) / σ ≤ 0 := by
    intro u hu
    apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hσ)
    unfold stdNormalPDF
    have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    rw [← mul_sub]
    apply mul_nonpos_of_nonneg_of_nonpos hc
    rw [sub_nonpos, Real.exp_le_exp]
    have hsq : (u / σ) ^ 2 ≤ ((u + 2) / σ) ^ 2 := by
      rw [div_pow, div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg σ)
      nlinarith
    linarith
  by_cases hle : x ≤ -1
  · have hmono : MonotoneOn h (Set.Iic (-1)) :=
      monotoneOn_of_deriv_nonneg (convex_Iic (-1))
        (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv u).deriv]
          exact hsign_pos u (le_of_lt (by simpa [interior_Iic] using hu)))
    exact hmono hle (le_refl (-1)) hle
  · push Not at hle
    have hanti : AntitoneOn h (Set.Ici (-1)) :=
      antitoneOn_of_deriv_nonpos (convex_Ici (-1))
        (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv u).deriv]
          exact hsign_neg u (le_of_lt (by simpa [interior_Ici] using hu)))
    exact hanti (le_refl (-1)) (le_of_lt hle) (le_of_lt hle)

end HadwigerGnp
