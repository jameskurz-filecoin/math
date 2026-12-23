module

public import Vizing.Upgrade
public import Vizing.Round10
public import Mathlib.Combinatorics.SimpleGraph.Prod

@[expose] public section

/-!
# Mathlib Bridge for Vizing's Conjecture

Connects `Vizing.boxProd` directly to Mathlib's `SimpleGraph.boxProd` (`G □ H`) so external
auditors can verify the top-level theorem statement directly against standard Mathlib definitions.
-/

namespace Vizing

open SimpleGraph

/-- Helper: `gamma` depends only on the `SimpleGraph`, not on its `DecidableRel` instance. -/
lemma gamma_congr {α : Type*} [Fintype α] [DecidableEq α]
    {G₁ G₂ : SimpleGraph α} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁ = G₂) : gamma G₁ = gamma G₂ := by
  subst h
  congr 1

/-- Our `Vizing.boxProd G H` is equal (as a `SimpleGraph`) to Mathlib's
`SimpleGraph.boxProd G H`. -/
theorem boxProd_eq_mathlib {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    Vizing.boxProd G H = SimpleGraph.boxProd G H := by
  ext p q
  simp only [Vizing.boxProd, SimpleGraph.boxProd_adj]
  tauto

/-- **Main Theorem (Mathlib `SimpleGraph.boxProd`, Universal Weak Form):**
For ALL finite simple graphs `G` and `H`:
`7 * γ(G) * γ(H) ≤ 10 * γ(G □ H)`. -/
theorem vizing_seven_tenths_mathlib {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (SimpleGraph.boxProd G H).Adj] :
    7 * gamma G * gamma H ≤ 10 * gamma (SimpleGraph.boxProd G H) := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  exact vizing_seven_tenths G H

/-- **Main Theorem (Mathlib `SimpleGraph.boxProd`, Strict Form for Nonempty Graphs):**
For ALL finite simple graphs `G` and `H` with `γ(G) > 0` and `γ(H) > 0`:
`7 * γ(G) * γ(H) < 10 * γ(G □ H)`. -/
theorem vizing_seven_tenths_mathlib_strict {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (SimpleGraph.boxProd G H).Adj]
    (hm : 0 < gamma G) (hn : 0 < gamma H) :
    7 * gamma G * gamma H < 10 * gamma (SimpleGraph.boxProd G H) := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  exact vizing_seven_tenths_strict G H hm hn

/-- **Main Theorem (Mathlib `SimpleGraph.boxProd`, Universal Weak Form):**
For ALL finite simple graphs `G` and `H`:
`3503 * γ(G) * γ(H) ≤ 5000 * γ(G □ H)`. -/
theorem vizing_07006_mathlib {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (SimpleGraph.boxProd G H).Adj] :
    3503 * gamma G * gamma H ≤ 5000 * gamma (SimpleGraph.boxProd G H) := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  exact vizing_07006 G H

/-- **Main Theorem (Mathlib `SimpleGraph.boxProd`, Strict Form for Nonempty Graphs):**
For ALL finite simple graphs `G` and `H` with `γ(G) > 0` and `γ(H) > 0`:
`3503 * γ(G) * γ(H) < 5000 * γ(G □ H)`. -/
theorem vizing_07006_mathlib_strict {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (SimpleGraph.boxProd G H).Adj]
    (hm : 0 < gamma G) (hn : 0 < gamma H) :
    3503 * gamma G * gamma H < 5000 * gamma (SimpleGraph.boxProd G H) := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  exact vizing_07006_strict G H hm hn

/-- Round 10. A capacity-two bound on the second factor gives three quarters. -/
theorem vizing_three_quarters_mathlib {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (SimpleGraph.boxProd G H).Adj]
    (h : 200 * rho2 H ≤ 129 * gamma H) :
    3 * gamma G * gamma H ≤ 4 * gamma (SimpleGraph.boxProd G H) := by
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  exact vizing_three_quarters G H h

end Vizing

#print axioms Vizing.vizing_seven_tenths_mathlib
#print axioms Vizing.vizing_seven_tenths_mathlib_strict
#print axioms Vizing.vizing_07006_mathlib
#print axioms Vizing.vizing_07006_mathlib_strict
#print axioms Vizing.vizing_three_quarters_mathlib
