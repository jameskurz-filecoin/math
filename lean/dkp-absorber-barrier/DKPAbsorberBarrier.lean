module

public import DKPAbsorberBarrier.Basic
public import DKPAbsorberBarrier.TriangleBarrier
public import DKPAbsorberBarrier.UniversalBarrier
public import DKPAbsorberBarrier.ConnectivityAndSplitGrid
public import DKPAbsorberBarrier.MasterReduction
public import DKPAbsorberBarrier.MultisetTradeBase
public import DKPAbsorberBarrier.MultisetTradeQ4
public import DKPAbsorberBarrier.MultisetTradeQ5
public import DKPAbsorberBarrier.MultisetTradeQ5Close
public import DKPAbsorberBarrier.RankAndUpperBound
public import DKPAbsorberBarrier.DAbsEndToEnd
public import DKPAbsorberBarrier.IntegralDecomp
public import DKPAbsorberBarrier.InitialAbsorber
public import DKPAbsorberBarrier.UpperBase
public import DKPAbsorberBarrier.CylinderQ3
public import DKPAbsorberBarrier.StarTransformer
public import DKPAbsorberBarrier.AntiCliqueGe4
public import DKPAbsorberBarrier.UpperBoundAllQ
public import DKPAbsorberBarrier.TradeTrailsAndRank
public import DKPAbsorberBarrier.ResidualDischargingQGe7
public import DKPAbsorberBarrier.ResidualQ6
public import DKPAbsorberBarrier.BlockCutsQ6
public import DKPAbsorberBarrier.MixedTradeWitnesses
public import DKPAbsorberBarrier.DAbsAllQ

/-!
# Root Library: Complete Unconditional End-to-End Resolution of DKP Conjecture 11.3 (`∀ q ≥ 3, d_abs(K_q) = q`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Imports all twenty-four zero-`sorry` Lean 4.37.0 modules establishing the complete unconditional
theorem `DKPAbsorberBarrier.DAbsAllQ.dAbs_eq_all_q : ∀ q ≥ 3, dAbs q = (q : ℝ)` together with
strict non-attainment (`Admissible q r → q < r`), sharp extremal stability for `q ≥ 6`
(including the strict `q ≥ 8` mixed-trade gap `2qv + q ≤ 2e` and `qv + q ≤ e` for odd `q ≥ 9`),
and the explicit parametric mixed-trade sharpness witness family for all `q ≥ 4` (`q = 6, 7, 8, 9`).
-/
