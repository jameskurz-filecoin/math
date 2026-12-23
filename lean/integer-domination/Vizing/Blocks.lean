module

public import Vizing.Swap

/-! Capacity 60 permits every residual packing used in peeling. When both
factors have large packings, force an ordinary packing into the row cover. -/

@[expose] public section
namespace Vizing
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {w : W → ℕ}

lemma projection (hf : Good G H F) (hw : Cap H w) (g : V) :
    4 * ∑ h, w h ≤ 60 * ∑ u ∈ closedNbhd G g, mass F u := by
  have aux (u : V) : ∑ v, w v * (∑ y ∈ closedNbhd H v, F (u,y)) ≤
      60 * mass F u := by
    simp only [mass,mul_sum]
    rw [transposeSum H (fun v y => w v * F (u,y))]
    apply sum_le_sum
    intro y _
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ (hw y)
  rw [mul_comm, sum_mul]
  calc
    _ ≤ ∑ h, w h * (∑ u ∈ closedNbhd G g, ∑ y ∈ closedNbhd H h, F (u,y)) :=
      sum_le_sum fun h _ => Nat.mul_le_mul_left _ (hf.rectangle g h)
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun u _ => by simpa only [mul_sum] using aux u

lemma rectangle60 (hf : Good G H F) {z : V → ℕ} (hz : Cap G z) (hw : Cap H w) :
    4 * (∑ u, z u) * (∑ v, w v) ≤ 3600 * ∑ x, F x := by
  have hh := sum_le_sum (s := univ) (fun g _ => Nat.mul_le_mul_left (z g) (projection hf hw g))
  rw [← sum_mul] at hh
  have hd : ∑ g, z g * (60 * ∑ u ∈ closedNbhd G g, mass F u) ≤
      3600 * ∑ u, mass F u := by
    simp only [mul_sum]
    rw [transposeSum G (fun g u => z g * (60 * mass F u))]
    apply sum_le_sum
    intro u _
    rw [← sum_mul]
    nlinarith [Nat.mul_le_mul_right (60*mass F u) (hz u)]
  rw [Fintype.sum_prod_type]
  unfold mass at *
  linarith

end
end Vizing
