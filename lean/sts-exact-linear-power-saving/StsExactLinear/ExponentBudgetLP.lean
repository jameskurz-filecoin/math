module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Pillar 4: Exact Rational LP Exponent Budget (`6/7 + ε`, Concrete `43/50`, and Conditional `10/11 + ε` Budget)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Rational certificates for Proposition 8.7 and Table 3 of the companion manuscript, with constant cycle
weight `u = e` (`log u = 1`):

1. **Exact LP duality lower bound `6/7`** (`lp_optimum_6_7_lower_bound`): using exact dual
   multipliers `(1/7, 2/7, 4/7)`, proves that for all rational `(α, σ)`,
   `max(2α, 1 + 2σ - α, 1 - σ) ≥ 6/7`.
2. **Strict nonattainment at `6/7`** (`lp_strict_cycle_gap_6_7`): positive cycle slack on rows 9
   and 10 forces `2α > 6/7` strictly.
3. **Sharp `6/7 + ε` family** (`lp_optimum_6_7_witness`): for every rational `0 < ε ≤ 1/100`,
   `α = 3/7 + ε/3`, `σ = 1/7 + ε/10`, `δ = 3/14`, `ξ = 3/14 - 1/1000`, `β = 1/6` certifies all
   `13` budget exponents `≤ 6/7 + 2ε/3`, all `5` cycle-comparison exponents `≤ 2α - 23ε/30`,
   and every parameter and per-pin side condition.
4. **Wide-margin concrete `43/50` corollary** (`concrete_43_50_budget_certified`): for
   `H ≍ n^{0.4295}` (`α = 859/2000`, `σ = 57/400`, `δ = 107/500`, `ξ = 21/100`, `β = 1667/10000`),
   certifies all `13` exponents `≤ 859/1000 < 43/50` (headroom `1/1000`), cycle margin
   `3/2000 = 0.0015`, and all parameter and per-pin side conditions.
5. **Conditional cluster-expansion-free `10/11 + ε` LP budget** (`lp_optimum_10_11_lower_bound`,
   `lp_strict_cycle_gap_10_11`, `fallback_10_11_witness`): exact dual `(1/11, 2/11, 8/11)` and
   full rational witness with cycle margin `43ε/60` and fallback side conditions `7/50 < δ`,
   `2δ < α`.
-/

@[expose] public section

namespace StsExactLinear

/-- Rational exponents governing the parameter budget (constant cycle weight `u = e`):
    `H ≍ N^α`, `s ≍ N^σ`, `D ≍ N^δ`, `m_0 = ⌈N^{1-ξ}⌉`, `η = N^{-β}`. -/
structure BudgetParams where
  α : ℚ
  σ : ℚ
  δ : ℚ
  ξ : ℚ
  β : ℚ

/-- All 13 error-term exponents in Table 3 (up to fixed polylogarithms). -/
def BudgetParams.reserveExp (p : BudgetParams) : ℚ := 2 * p.α
def BudgetParams.denseExp (p : BudgetParams) : ℚ := 1 / 2 + 2 * p.β
def BudgetParams.sparseHExp (p : BudgetParams) : ℚ := 1 - p.α / 2
def BudgetParams.sparsePExp (p : BudgetParams) : ℚ := 1 - p.β
def BudgetParams.endPinExp (p : BudgetParams) : ℚ := 1 - p.ξ
def BudgetParams.midPin1Exp (p : BudgetParams) : ℚ := 1 - p.α / 2
def BudgetParams.midPin2Exp (p : BudgetParams) : ℚ := 1 / 2 + p.α / 2
def BudgetParams.midPin3Exp (p : BudgetParams) : ℚ := 3 * p.α / 2
def BudgetParams.twoGroupExp (p : BudgetParams) : ℚ := 1 + 2 * p.σ - p.α
def BudgetParams.midMatch1Exp (p : BudgetParams) : ℚ := 1 - p.σ
def BudgetParams.midMatch2Exp (p : BudgetParams) : ℚ := 1 - p.α
def BudgetParams.peelLowerExp (p : BudgetParams) : ℚ := 1 - p.δ
def BudgetParams.factorChargeExp (p : BudgetParams) : ℚ := 1 + p.δ - p.α

/-- Exact LP duality theorem for `6/7`: the three binding constraints `(2α, 1 + 2σ - α, 1 - σ)`
    have exact minimax optimum `6/7` via dual weights `(1/7, 2/7, 4/7)`. -/
theorem lp_optimum_6_7_lower_bound (α σ t : ℚ)
    (h1 : 2 * α ≤ t)
    (h2 : 1 + 2 * σ - α ≤ t)
    (h3 : 1 - σ ≤ t) :
    (6 / 7 : ℚ) ≤ t := by
  linarith

/-- Positive cycle slack excludes attainment at the closed `6/7` optimum. -/
theorem lp_strict_cycle_gap_6_7 (α σ : ℚ)
    (h₉ : 1 + 2 * σ - α < 2 * α) (h₁₀ : 1 - σ < 2 * α) :
    (6 / 7 : ℚ) < 2 * α := by
  linarith

/-- Explicit LP-optimal `6/7 + ε` parameter family parametrized by `ε ∈ (0, 1/100]`. -/
def lpFamilyParams (ε : ℚ) : BudgetParams where
  α := 3 / 7 + ε / 3
  σ := 1 / 7 + ε / 10
  δ := 3 / 14
  ξ := 3 / 14 - 1 / 1000
  β := 1 / 6

/-- Exact binding cycle-margin identity at row 10: `2α - (1 - σ) = 23ε/30`. -/
theorem lp_cycle_margin_6_7_exact (ε : ℚ) :
    (lpFamilyParams ε).reserveExp - (lpFamilyParams ε).midMatch1Exp = 23 * ε / 30 := by
  dsimp only [BudgetParams.reserveExp, BudgetParams.midMatch1Exp, lpFamilyParams]
  linarith

/-- Full certification of the `6/7 + ε` family: every error exponent is `≤ 6/7 + 2ε/3`,
    every cycle-comparison exponent is `≤ 2α - 23ε/30`, and every parameter and per-pin side
    condition holds. -/
theorem lp_optimum_6_7_witness (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    let p := lpFamilyParams ε
    let B := (6 / 7 : ℚ) + 2 * ε / 3
    -- All 13 error exponents ≤ 6/7 + 2ε/3 < 6/7 + ε
    (p.reserveExp ≤ B ∧ p.denseExp ≤ B ∧ p.sparseHExp ≤ B ∧ p.sparsePExp ≤ B ∧
     p.endPinExp ≤ B ∧ p.midPin1Exp ≤ B ∧ p.midPin2Exp ≤ B ∧ p.midPin3Exp ≤ B ∧
     p.twoGroupExp ≤ B ∧ p.midMatch1Exp ≤ B ∧ p.midMatch2Exp ≤ B ∧
     p.peelLowerExp ≤ B ∧ p.factorChargeExp ≤ B) ∧
    -- All 5 cycle-comparison exponents strictly below 2α with exact gap ≥ 23ε/30
    (p.twoGroupExp ≤ 2 * p.α - 23 * ε / 30 ∧
     p.midMatch1Exp ≤ 2 * p.α - 23 * ε / 30 ∧
     p.midMatch2Exp ≤ 2 * p.α - 23 * ε / 30 ∧
     p.peelLowerExp ≤ 2 * p.α - 23 * ε / 30 ∧
     p.factorChargeExp ≤ 2 * p.α - 23 * ε / 30) ∧
    -- All parameter and per-pin side conditions
    ((1 / 3 : ℚ) < p.α ∧ p.α ≤ 12 / 25 ∧ 0 < p.σ ∧ p.σ < p.α ∧
     0 < p.δ ∧ p.δ < 2 * p.α / 3 ∧ 0 < p.ξ ∧ p.ξ < p.α / 2 ∧
     0 < p.β ∧ p.β < 1 / 2 ∧ p.α + p.β < 1 ∧
     p.α + p.ξ < 1 ∧ 3 * p.α / 2 + p.ξ < 1) := by
  dsimp only [lpFamilyParams, BudgetParams.reserveExp, BudgetParams.denseExp,
    BudgetParams.sparseHExp, BudgetParams.sparsePExp, BudgetParams.endPinExp,
    BudgetParams.midPin1Exp, BudgetParams.midPin2Exp, BudgetParams.midPin3Exp,
    BudgetParams.twoGroupExp, BudgetParams.midMatch1Exp, BudgetParams.midMatch2Exp,
    BudgetParams.peelLowerExp, BudgetParams.factorChargeExp]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> linarith

/-- Concrete wide-margin parameter vector for `O(n^{43/50})` with `H ≍ n^{0.4295}`. -/
def concrete4350Params : BudgetParams where
  α := 859 / 2000
  σ := 57 / 400
  δ := 107 / 500
  ξ := 21 / 100
  β := 1667 / 10000

/-- Full certification of the concrete `O(n^{43/50})` corollary: every error exponent is
    `≤ 859/1000 < 43/50` (headroom `1/1000`), cycle margin is `3/2000 = 0.0015`, and all
    parameter and per-pin side conditions hold. -/
theorem concrete_43_50_budget_certified :
    let p := concrete4350Params
    (p.reserveExp ≤ 859 / 1000 ∧ p.denseExp ≤ 859 / 1000 ∧ p.sparseHExp ≤ 859 / 1000 ∧
     p.sparsePExp ≤ 859 / 1000 ∧ p.endPinExp ≤ 859 / 1000 ∧ p.midPin1Exp ≤ 859 / 1000 ∧
     p.midPin2Exp ≤ 859 / 1000 ∧ p.midPin3Exp ≤ 859 / 1000 ∧ p.twoGroupExp ≤ 859 / 1000 ∧
     p.midMatch1Exp ≤ 859 / 1000 ∧ p.midMatch2Exp ≤ 859 / 1000 ∧
     p.peelLowerExp ≤ 859 / 1000 ∧ p.factorChargeExp ≤ 859 / 1000) ∧
    (859 / 1000 : ℚ) < 43 / 50 ∧
    (p.twoGroupExp ≤ 2 * p.α - 3 / 2000 ∧
     p.midMatch1Exp ≤ 2 * p.α - 3 / 2000 ∧
     p.midMatch2Exp ≤ 2 * p.α - 3 / 2000 ∧
     p.peelLowerExp ≤ 2 * p.α - 3 / 2000 ∧
     p.factorChargeExp ≤ 2 * p.α - 3 / 2000) ∧
    ((1 / 3 : ℚ) < p.α ∧ p.α ≤ 12 / 25 ∧ 0 < p.σ ∧ p.σ < p.α ∧
     0 < p.δ ∧ p.δ < 2 * p.α / 3 ∧ 0 < p.ξ ∧ p.ξ < p.α / 2 ∧
     0 < p.β ∧ p.β < 1 / 2 ∧ p.α + p.β < 1 ∧
     p.α + p.ξ < 1 ∧ 3 * p.α / 2 + p.ξ < 1) := by
  dsimp only [concrete4350Params, BudgetParams.reserveExp, BudgetParams.denseExp,
    BudgetParams.sparseHExp, BudgetParams.sparsePExp, BudgetParams.endPinExp,
    BudgetParams.midPin1Exp, BudgetParams.midPin2Exp, BudgetParams.midPin3Exp,
    BudgetParams.twoGroupExp, BudgetParams.midMatch1Exp, BudgetParams.midMatch2Exp,
    BudgetParams.peelLowerExp, BudgetParams.factorChargeExp]
  norm_num

/-- Exact LP duality theorem for the conditional `10/11` fallback budget via `(1/11, 2/11, 8/11)`. -/
theorem lp_optimum_10_11_lower_bound (α σ t : ℚ)
    (h1 : 2 * α ≤ t)
    (h2 : 1 + 2 * σ - α ≤ t)
    (h3 : 1 - σ / 2 ≤ t) :
    (10 / 11 : ℚ) ≤ t := by
  linarith

/-- Positive cycle slack excludes attainment at the closed `10/11` conditional fallback optimum. -/
theorem lp_strict_cycle_gap_10_11 (α σ : ℚ)
    (h₉ : 1 + 2 * σ - α < 2 * α) (h₁₀ : 1 - σ / 2 < 2 * α) :
    (10 / 11 : ℚ) < 2 * α := by
  linarith

/-- Parameter family for the conditional `10/11 + ε` fallback LP budget (`ε ∈ (0, 1/100]`). -/
def fallback1011Params (ε : ℚ) : BudgetParams where
  α := 5 / 11 + ε / 3
  σ := 2 / 11 + ε / 10
  δ := 1 / 5
  ξ := 1 / 5
  β := 1 / 6

/-- Full certification of the conditional `10/11 + ε` fallback LP budget (cycle margin `43ε/60`,
    and all fallback side conditions including `7/50 < δ` and `2δ < α`). -/
theorem fallback_10_11_witness (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    let p := fallback1011Params ε
    let B := (10 / 11 : ℚ) + 2 * ε / 3
    let midMatch1_m1 := 1 - p.σ / 2
    let midMatch2_m1 := 1 - p.α / 2
    let peelLower_m1 := 1 - p.δ / 2
    (p.reserveExp ≤ B ∧ p.denseExp ≤ B ∧ p.sparseHExp ≤ B ∧ p.sparsePExp ≤ B ∧
     p.endPinExp ≤ B ∧ p.midPin1Exp ≤ B ∧ p.midPin2Exp ≤ B ∧ p.midPin3Exp ≤ B ∧
     p.twoGroupExp ≤ B ∧ midMatch1_m1 ≤ B ∧ midMatch2_m1 ≤ B ∧
     peelLower_m1 ≤ B ∧ p.factorChargeExp ≤ B) ∧
    (p.twoGroupExp ≤ 2 * p.α - 43 * ε / 60 ∧
     midMatch1_m1 ≤ 2 * p.α - 43 * ε / 60 ∧
     midMatch2_m1 ≤ 2 * p.α - 43 * ε / 60 ∧
     peelLower_m1 ≤ 2 * p.α - 43 * ε / 60 ∧
     p.factorChargeExp ≤ 2 * p.α - 43 * ε / 60) ∧
    ((1 / 3 : ℚ) < p.α ∧ p.α ≤ 12 / 25 ∧ 0 < p.σ ∧ p.σ < p.α ∧
     (7 / 50 : ℚ) < p.δ ∧ 2 * p.δ < p.α ∧ 0 < p.ξ ∧ p.ξ < p.α / 2 ∧
     0 < p.β ∧ p.β < 1 / 2 ∧ p.α + p.β < 1 ∧
     p.α + p.ξ < 1 ∧ 3 * p.α / 2 + p.ξ < 1) := by
  dsimp only [fallback1011Params, BudgetParams.reserveExp, BudgetParams.denseExp,
    BudgetParams.sparseHExp, BudgetParams.sparsePExp, BudgetParams.endPinExp,
    BudgetParams.midPin1Exp, BudgetParams.midPin2Exp, BudgetParams.midPin3Exp,
    BudgetParams.twoGroupExp, BudgetParams.factorChargeExp]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> linarith

end StsExactLinear
