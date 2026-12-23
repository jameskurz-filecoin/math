module

public import Vizing.Feedback

/-! Deleting the first unit in columns carrying a positive packing weight.
The cost of the newly missed columns controls the packing profit on this row. -/

@[expose] public section
namespace Vizing
open Finset
noncomputable section
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {w : W → ℕ} {s : ℕ}

def trimmedCols (F : V × W → ℕ) (w : W → ℕ) (g : V) :=
  univ.filter fun h => flag w h < F (g,h)

lemma trimMiss (hf : Star G H (s+1) F)
    (hw : ∀ h, ∑ v ∈ closedNbhd H h, w v ≤ s) (g : V) {h : W}
    (hh : h ∈ misses H (trimmedCols F w g)) :
    1 ≤ ∑ u ∈ (closedNbhd G g).erase g, F (u,h) := by
  have small : (∑ v ∈ closedNbhd H h, F (g,v)) ≤ s := by
    apply le_trans _ (hw h)
    apply sum_le_sum
    intro v hv
    have a : F (g,v) ≤ flag w v := by
      by_contra! hpos
      exact (mem_sdiff.mp hh).2 (mem_closedNbhdSet.mpr
        ⟨v,mem_filter.mpr ⟨mem_univ _,hpos⟩,mem_closedNbhd_comm.mp hv⟩)
    unfold flag at a
    split at a <;> omega
  specialize hf g h
  rw [sum_product, ← add_sum_erase _ _ (self_mem_closedNbhd G g)] at hf
  simp only [true_or, ite_true] at hf
  have he : (∑ u ∈ (closedNbhd G g).erase g, ∑ v ∈ closedNbhd H h,
      if u = g ∨ v = h then F (u,v) else 0) ≤
      ∑ u ∈ (closedNbhd G g).erase g, F (u,h) := by
    apply sum_le_sum
    intro u hu
    simp [(mem_erase.mp hu).1,self_mem_closedNbhd]
  omega

lemma trimCount (hf : Star G H (s+1) F)
    (hw : ∀ h, ∑ v ∈ closedNbhd H h, w v ≤ s) (g : V) :
    s*(misses H (supp F g)).card + (misses H (trimmedCols F w g)).card ≤
    ∑ u ∈ (closedNbhd G g).erase g, mass F u := by
  let A := misses H (supp F g)
  let B := misses H (trimmedCols F w g)
  have count (T : Finset W) : T.card = ∑ h, if h ∈ T then 1 else 0 := by simp
  change s*A.card + B.card ≤ _
  rw [count A, count B, mul_sum, ← sum_add_distrib]
  unfold mass
  rw [sum_comm (s := (closedNbhd G g).erase g)]
  apply sum_le_sum
  intro h _
  by_cases ha : h ∈ A
  · have := hf.miss ha
    rw [ite_eq_left ha]; split <;> omega
  rw [ite_eq_right ha, mul_zero, zero_add]
  split
  · exact trimMiss hf hw g (by assumption)
  · exact Nat.zero_le _

omit [Fintype V] [DecidableEq V] in
lemma trimBudget (F : V × W → ℕ) (hs : 0 < s)
    (hw : ∀ h, ∑ v ∈ closedNbhd H h, w v ≤ s) (g : V) :
    s*(s*(supp F g).card + (trimmedCols F w g).card) +
      (∑ h, w h * F (g,h)) ≤ s*(s+1)*mass F g := by
    unfold supp trimmedCols mass
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib, mul_sum,
        ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro h _
    have hle : w h ≤ s := (single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (self_mem_closedNbhd H h)).trans (hw h)
    have hh := Nat.mul_le_mul_right (F (g,h)) hle
    unfold flag
    by_cases hw0 : w h = 0
    · simp only [hw0,ite_true,zero_mul]
      split
      · next hp => nlinarith [Nat.mul_le_mul_left (s*(s+1)) (show 1 ≤ F (g,h) from hp)]
      · simp
    rw [ite_eq_right hw0]
    by_cases hz : F (g,h) = 0
    · simp [hz]
    rw [ite_eq_left (Nat.pos_of_ne_zero hz)]
    by_cases hl : 1 < F (g,h)
    · rw [ite_eq_left hl]
      nlinarith [Nat.mul_le_mul_left (s*s) (show 2 ≤ F (g,h) from hl)]
    rw [ite_eq_right hl,show F (g,h) = 1 by omega]
    nlinarith

/-- A packing chosen separately for each row can be used here. The inequality
is in raw units and allows arbitrary affine lower bounds on misses. -/
theorem packedLayer (hf : Star G H (s+1) F) (hs : 0 < s)
    (hw : ∀ h, ∑ v ∈ closedNbhd H h, w v ≤ s) (g : V)
    {A j d : ℕ} (layer : ∀ C : Finset W, A ≤ j*C.card + d*(misses H C).card) :
    s*(s+1)*A + j*(∑ h, w h * F (g,h)) ≤
      s*(s+1)*j*mass F g + s*d*(∑ u ∈ (closedNbhd G g).erase g, mass F u) := by
  have cost := trimBudget F hs hw g
  have a := Nat.mul_le_mul_left (s*s) (layer (supp F g))
  have b := Nat.mul_le_mul_left s (layer (trimmedCols F w g))
  have c := Nat.mul_le_mul_left j cost
  have e := Nat.mul_le_mul_left (s*d) (trimCount hf hw g)
  linarith only [a,b,c,e]

/-- Extract a packing from the columns missed by this particular row.
Every open witness row can price the same packing in its own maximum. -/
theorem openProfit (hf : Star G H 3 F) {P : V → ℕ}
    (maximal : ∀ u w, IsTwoPacking H w → ∑ h, w h * F (u,h) ≤ P u) (g : V) :
    9 * gamma H ≤ 9 * mass F g +
      ∑ u ∈ (closedNbhd G g).erase g, (mass F u + P u) := by
  let M := misses H (supp F g)
  let N := (closedNbhd G g).erase g
  obtain ⟨w,hw,he⟩ := twoMax H M
  have hm : 3*M.card ≤ ∑ u ∈ N, mass F u := by
    calc
      _ = ∑ _h ∈ M, 3 := by simp [mul_comm]
      _ ≤ ∑ h ∈ M, ∑ u ∈ N, F (u,h) := sum_le_sum fun _ h => hf.miss h
      _ ≤ _ := by
        rw [sum_comm]
        exact sum_le_sum fun _ _ => sum_le_sum_of_subset (subset_univ _)
  have hp : 3*rho2Set H M ≤ ∑ u ∈ N, P u := by
    rw [← he, mul_comm, sum_mul]
    calc
      _ ≤ ∑ h, w h * ∑ u ∈ N, F (u,h) := by
        apply sum_le_sum
        intro h _
        by_cases ht : h ∈ M
        · exact Nat.mul_le_mul_left _ (hf.miss ht)
        · simp [hw.2 h ht]
      _ ≤ _ := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_le_sum fun u _ => maximal u w hw.1
  rw [sum_add_distrib]
  change 9 * gamma H ≤ 9 * mass F g + ((∑ u ∈ N, mass F u) + ∑ u ∈ N, P u)
  have hcov : gamma H ≤ (supp F g).card + gammaSet H M := extend H _
  linarith only [hcov, mass_ge F g,three_mul_gammaSet_le H M,hp,hm]
end
end Vizing
