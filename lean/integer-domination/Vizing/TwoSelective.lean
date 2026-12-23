module
public import Vizing.TwoWide

/-! Algebra of the two directional prices. The graph-to-cell estimates
and the finite choice of prices in Round 11 are external inputs here. -/
@[expose] public section
namespace Vizing.Selective
open Finset
set_option maxHeartbeats 4000000

/-- The two nested miss sets save one unit on each packed support
position and two on each marked parent. Counts are unnormalized. -/
theorem outsidePacked {W : Type*} [DecidableEq W]
    {U V R K Z : Finset W} {a b : ℕ}
    (hK : K ⊆ R) (hZ : Z ⊆ R) (dis : Disjoint K Z)
    (first : Disjoint U (K ∪ Z)) (second : Disjoint V Z)
    (ha : a ≤ U.card) (hb : b ≤ V.card) :
    a + b + K.card + 2*Z.card ≤ (U \ R).card + (V \ R).card + 2*R.card := by
  have step (X T : Finset W) (s : T ⊆ R) (e : Disjoint X T) :
      X.card + T.card ≤ (X \ R).card + R.card := by
    have eq := card_sdiff_add_card_inter X R
    have cover : (X ∩ R) ∪ T ⊆ R := union_subset inter_subset_right s
    have h := card_le_card cover
    rw [card_union_of_disjoint (e.mono_left inter_subset_left)] at h
    omega
  have h := step U (K ∪ Z) (union_subset hK hZ) first
  rw [card_union_of_disjoint dis] at h
  have := step V Z hZ second
  omega

/-- Symmetrized cells in the order PP, PB, PW, BB, BW, WW.
The two off-diagonal prices share an upper bound S. -/
theorem sevenEighthsOfCells
    {a b c d e f x y L r D S u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : 0 < D) (hv : 0 ≤ v)
    (hcount : 4*((x+y)/2) - 3*x*y ≤ 3*a + 4*b + 4*c + d + e)
    (hprice : 2 - 3*((x+y)/2) + x*y ≤
      b + c + (1+L)*d + (1+L+S-r)*e + D*f +
      u*(a+2*b+2*c+d/2+e-(x+y-x*y)))
    (haa : 3*v+u ≤ D) (hbc : 1+4*v+2*u ≤ 2*D)
    (hdd : 1+L+v+u/2 ≤ D) (hee : 1+L+S-r+v+u ≤ 2*D)
    (box : 7/8*D ≤ 2 + (u+2*v-3/2)*(x+y) + (1-3*v-u)*x*y) :
    7/8 ≤ a+2*b+2*c+d+2*e+f := by
  apply le_of_mul_le_mul_right _ hp
  linarith only [box,hprice,mul_le_mul_of_nonneg_left hcount hv,
    mul_le_mul_of_nonneg_right haa ha,mul_le_mul_of_nonneg_right hbc hb,
    mul_le_mul_of_nonneg_right hbc hc,mul_le_mul_of_nonneg_right hdd hd,
    mul_le_mul_of_nonneg_right hee he]

end Vizing.Selective
