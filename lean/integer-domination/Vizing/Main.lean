module
public import Vizing.PriceBands
public import Vizing.SoloSmall

/-! The integer-domination product bound at demand three and above. -/
@[expose] public section
namespace Vizing
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Threshold proved here. No assertion of failure at smaller demands. -/
def k_min : ℕ := 3

theorem bhk_k_ge_min (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (k : ℕ) (hk : k_min ≤ k) :
    gamma G * gamma H ≤ gamma_k (G □ H) k :=
  three_of_prices G H (fun _ _ _ h => h.notSmall) (fun _ _ _ h => h.notSmall)
    parallelSquare sliverBands k hk

theorem bhk_three (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    gamma G * gamma H ≤ gamma_k (G □ H) 3 :=
  bhk_k_ge_min G H 3 le_rfl
end Vizing
