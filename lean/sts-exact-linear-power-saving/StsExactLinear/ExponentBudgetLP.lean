module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Pillar 4: Exact Rational LP Exponent Budget (`22/23`, `24/25`, and `0.9995` Fallback)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Rational certificates for Proposition 8.6 and Table 3.

1. **Exact LP duality lower bound** (`lp_optimum_22_23_lower_bound`): using exact dual multipliers
   `(1/23, 2/23, 20/23)`, proves that for all rational `(α, σ)`,
   `max(2α, 1 + 2σ - α, 1 - σ/5) ≥ 22/23`.
2. **Sharp `22/23 + ε` family** (`lp_optimum_22_23_witness`): for every rational `0 < ε ≤ 1/100`,
   the explicit parameter choice `α = 11/23 + ε/3`, `σ = 5/23 + ε/10`, `δ = 3/20`, `ξ = 1/23`,
   `β = 2/23`, `γ = 1/4` certifies all `13` budget exponents `≤ 22/23 + 2ε/3 < 22/23 + ε`,
   all `5` cycle-comparison exponents strictly below `2α` with polynomial gap `≥ ε/50`
   (used with the paper estimate (8.4)), and the listed parameter side conditions.
3. **Wide-margin concrete `24/25` corollary** (`concrete_24_25_budget_certified`): for
   `H ≍ n^{0.4794}` (`α = 2397/5000`, `σ = 53/250`, `δ = 3/20`, `ξ = 41/1000`, `β = 21/250`,
   `γ = 1/4`), certifies all `13` exponents `≤ 959/1000 < 24/25` and cycle-comparison margin
   `2α - max(cycle) = 3/2500 = 0.0012` (tripling the `0.0004` margin of `0.479`).
4. **Conservative `0.9995` fallback** (`fallback_09995_budget_certified`): with four deliberately weakened numerical bounds, certifies all fallback exponents `≤ 999/1000 < 9995/10000` at `α = 4995/10000`.
-/

@[expose] public section

namespace StsExactLinear

/-- Rational exponents governing Paper 18:
    `H ≍ N^α`, `s ≍ N^σ`, `D ≍ N^δ`, `m_0 = ⌈N^{1-ξ}⌉`, `η = N^{-β}`, `u = N^γ`. -/
structure BudgetParams where
  α : ℚ
  σ : ℚ
  δ : ℚ
  ξ : ℚ
  β : ℚ
  γ : ℚ

/-- All 13 error-term exponents in the sharp Paper 18 proof (up to fixed polylogarithms). -/
def BudgetParams.reserveExp (p : BudgetParams) : ℚ := 2 * p.α
def BudgetParams.denseExp (p : BudgetParams) : ℚ := 1 / 2 + 5 * p.β
def BudgetParams.sparseHExp (p : BudgetParams) : ℚ := 1 - p.α / 10
def BudgetParams.sparsePExp (p : BudgetParams) : ℚ := 1 - p.β / 2
def BudgetParams.endPinExp (p : BudgetParams) : ℚ := 1 - p.ξ
def BudgetParams.midPin1Exp (p : BudgetParams) : ℚ := 3 / 2 + 3 * p.ξ - 3 * p.α / 2
def BudgetParams.midPin2Exp (p : BudgetParams) : ℚ := 1 + 11 * p.ξ / 4 - p.α / 2
def BudgetParams.midPin3Exp (p : BudgetParams) : ℚ := 13 * p.ξ / 4 + 3 * p.α / 2
def BudgetParams.twoGroupExp (p : BudgetParams) : ℚ := 1 + 2 * p.σ - p.α
def BudgetParams.midMatch1Exp (p : BudgetParams) : ℚ := 1 - p.σ / 5
def BudgetParams.midMatch2Exp (p : BudgetParams) : ℚ := 9 * p.α / 5
def BudgetParams.cutLowerExp (p : BudgetParams) : ℚ := 1 - p.δ / 2
def BudgetParams.factorChargeExp (p : BudgetParams) : ℚ := 1 + p.δ + p.γ - p.α

/-- Exact LP duality theorem: the three binding constraints `(2α, 1 + 2σ - α, 1 - σ/5)` have
    exact minimax optimum `22/23` via dual weights `(1/23, 2/23, 20/23)`. -/
theorem lp_optimum_22_23_lower_bound (α σ t : ℚ)
    (h1 : 2 * α ≤ t)
    (h2 : 1 + 2 * σ - α ≤ t)
    (h3 : 1 - σ / 5 ≤ t) :
    (22 / 23 : ℚ) ≤ t := by
  linarith

/-- Explicit LP-optimal parameter family parametrized by `ε ∈ (0, 1/100]`. -/
def lpFamilyParams (ε : ℚ) : BudgetParams where
  α := 11 / 23 + ε / 3
  σ := 5 / 23 + ε / 10
  δ := 3 / 20
  ξ := 1 / 23
  β := 2 / 23
  γ := 1 / 4

/-- Full certification of the `22/23 + ε` family: every error exponent is `≤ 22/23 + 2ε/3`,
    every cycle-comparison exponent is `≤ 2α - ε/50`, and the listed side conditions hold. -/
theorem lp_optimum_22_23_witness (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    let p := lpFamilyParams ε
    let B := (22 / 23 : ℚ) + 2 * ε / 3
    -- All 13 error exponents ≤ 22/23 + 2ε/3 < 22/23 + ε
    (p.reserveExp ≤ B ∧ p.denseExp ≤ B ∧ p.sparseHExp ≤ B ∧ p.sparsePExp ≤ B ∧
     p.endPinExp ≤ B ∧ p.midPin1Exp ≤ B ∧ p.midPin2Exp ≤ B ∧ p.midPin3Exp ≤ B ∧
     p.twoGroupExp ≤ B ∧ p.midMatch1Exp ≤ B ∧ p.midMatch2Exp ≤ B ∧
     p.cutLowerExp ≤ B ∧ p.factorChargeExp ≤ B) ∧
    -- All 5 cycle-comparison exponents strictly below 2α with explicit gap ≥ ε/50
    (p.twoGroupExp ≤ 2 * p.α - ε / 50 ∧
     p.midMatch1Exp ≤ 2 * p.α - ε / 50 ∧
     p.midMatch2Exp ≤ 2 * p.α - ε / 50 ∧
     p.cutLowerExp ≤ 2 * p.α - ε / 50 ∧
     p.factorChargeExp ≤ 2 * p.α - ε / 50) ∧
    -- Parameter side conditions (s ≪ H, D ≪ H, D ≥ N^{0.14}, ξ < α/2, H ≪ ηN, H ≤ √N)
    (p.σ < p.α ∧ p.δ < p.α ∧ (7 / 50 : ℚ) ≤ p.δ ∧ p.ξ < p.α / 2 ∧
     p.α < 1 - p.β ∧ p.α < 1 / 2) := by
  dsimp only [lpFamilyParams, BudgetParams.reserveExp, BudgetParams.denseExp,
    BudgetParams.sparseHExp, BudgetParams.sparsePExp, BudgetParams.endPinExp,
    BudgetParams.midPin1Exp, BudgetParams.midPin2Exp, BudgetParams.midPin3Exp,
    BudgetParams.twoGroupExp, BudgetParams.midMatch1Exp, BudgetParams.midMatch2Exp,
    BudgetParams.cutLowerExp, BudgetParams.factorChargeExp]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> linarith

/-- Concrete wide-margin parameter vector for `O(n^{24/25})` with `H ≍ n^{0.4794}`. -/
def concrete2425Params : BudgetParams where
  α := 2397 / 5000
  σ := 53 / 250
  δ := 3 / 20
  ξ := 41 / 1000
  β := 21 / 250
  γ := 1 / 4

/-- Full certification of the concrete `O(n^{24/25})` corollary with tripled cycle-comparison margin
    `3/2500 = 0.0012` (every error exponent `≤ 959/1000 < 24/25`). -/
theorem concrete_24_25_budget_certified :
    let p := concrete2425Params
    (p.reserveExp ≤ 959 / 1000 ∧ p.denseExp ≤ 959 / 1000 ∧ p.sparseHExp ≤ 959 / 1000 ∧
     p.sparsePExp ≤ 959 / 1000 ∧ p.endPinExp ≤ 959 / 1000 ∧ p.midPin1Exp ≤ 959 / 1000 ∧
     p.midPin2Exp ≤ 959 / 1000 ∧ p.midPin3Exp ≤ 959 / 1000 ∧ p.twoGroupExp ≤ 959 / 1000 ∧
     p.midMatch1Exp ≤ 959 / 1000 ∧ p.midMatch2Exp ≤ 959 / 1000 ∧
     p.cutLowerExp ≤ 959 / 1000 ∧ p.factorChargeExp ≤ 959 / 1000) ∧
    (959 / 1000 : ℚ) < 24 / 25 ∧
    (p.twoGroupExp ≤ 2 * p.α - 3 / 2500 ∧
     p.midMatch1Exp ≤ 2 * p.α - 3 / 2500 ∧
     p.midMatch2Exp ≤ 2 * p.α - 3 / 2500 ∧
     p.cutLowerExp ≤ 2 * p.α - 3 / 2500 ∧
     p.factorChargeExp ≤ 2 * p.α - 3 / 2500) := by
  dsimp only [concrete2425Params, BudgetParams.reserveExp, BudgetParams.denseExp,
    BudgetParams.sparseHExp, BudgetParams.sparsePExp, BudgetParams.endPinExp,
    BudgetParams.midPin1Exp, BudgetParams.midPin2Exp, BudgetParams.midPin3Exp,
    BudgetParams.twoGroupExp, BudgetParams.midMatch1Exp, BudgetParams.midMatch2Exp,
    BudgetParams.cutLowerExp, BudgetParams.factorChargeExp]
  norm_num

/-- Conservative fallback parameters (`H ≍ n^{0.4995}`) using weaker numerical bounds, giving `Õ(n^{0.999}) = O(n^{0.9995})`. -/
def fallbackParams : BudgetParams where
  α := 4995 / 10000
  σ := 53 / 250
  δ := 3 / 20
  ξ := 41 / 1000
  β := 21 / 250
  γ := 1 / 4

/-- Full certification of the conservative `O(n^{0.9995})` fallback budget (true log exponent
    `≤ 999/1000`, with cycle-comparison exponent `≤ 9985/10000 < 2α = 999/1000`). -/
theorem fallback_09995_budget_certified :
    let p := fallbackParams
    let sparseP_old := 1 - p.β / 4
    let midMatch1_old := 1 - p.σ / 9
    let midMatch2_old := 17 * p.α / 9
    let cutLower_old := 1 - p.δ / 100
    (p.reserveExp ≤ 999 / 1000 ∧ p.denseExp ≤ 999 / 1000 ∧ p.sparseHExp ≤ 999 / 1000 ∧
     sparseP_old ≤ 999 / 1000 ∧ p.endPinExp ≤ 999 / 1000 ∧ p.midPin1Exp ≤ 999 / 1000 ∧
     p.midPin2Exp ≤ 999 / 1000 ∧ p.midPin3Exp ≤ 999 / 1000 ∧ p.twoGroupExp ≤ 999 / 1000 ∧
     midMatch1_old ≤ 999 / 1000 ∧ midMatch2_old ≤ 999 / 1000 ∧
     cutLower_old ≤ 999 / 1000 ∧ p.factorChargeExp ≤ 999 / 1000) ∧
    (999 / 1000 : ℚ) < 9995 / 10000 ∧
    (p.twoGroupExp ≤ 2 * p.α - 1 / 2000 ∧
     midMatch1_old ≤ 2 * p.α - 1 / 2000 ∧
     midMatch2_old ≤ 2 * p.α - 1 / 2000 ∧
     cutLower_old ≤ 2 * p.α - 1 / 2000 ∧
     p.factorChargeExp ≤ 2 * p.α - 1 / 2000) := by
  dsimp only [fallbackParams, BudgetParams.reserveExp, BudgetParams.denseExp,
    BudgetParams.sparseHExp, BudgetParams.endPinExp, BudgetParams.midPin1Exp,
    BudgetParams.midPin2Exp, BudgetParams.midPin3Exp, BudgetParams.twoGroupExp,
    BudgetParams.factorChargeExp]
  norm_num

/-- A positive cycle margin excludes attainment at the relaxed optimum. -/
theorem lp_strict_cycle_gap (α σ : ℚ)
    (h₉ : 1 + 2 * σ - α < 2 * α) (h₁₀ : 1 - σ / 5 < 2 * α) :
    (22 / 23 : ℚ) < 2 * α := by
  linarith

/-- The exact affine function in row 13 of the exponent table. -/
theorem lp_factor_charge_identity (ε : ℚ) :
    (lpFamilyParams ε).factorChargeExp = 106 / 115 - ε / 3 := by
  dsimp only [BudgetParams.factorChargeExp, lpFamilyParams]
  linarith

end StsExactLinear
