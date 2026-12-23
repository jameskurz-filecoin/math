module
public import Vizing.RectResidual

/-! Nested layers and profit on a target rectangle. -/
@[expose] public section
namespace Vizing
open Finset
noncomputable section
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {w : W → ℕ}


variable {X : Finset V} {Y : Finset W}
def missedTargets (H : SimpleGraph W) [DecidableRel H.Adj] (Y C : Finset W) :=
  Y \ closedNbhdSet H C

lemma missedTargets.sub {C : Finset W} (h : C ⊆ Y) {w : W → ℕ}
    (hw : IsTwoPackingOn H C w) : IsTwoPackingOn H Y w :=
  ⟨hw.1,fun i hi => hw.2 i (fun a => hi (h a))⟩

lemma extendTargetCard (H : SimpleGraph W) [DecidableRel H.Adj] (Y C : Finset W) :
    gammaSet H Y ≤ C.card + gammaSet H (missedTargets H Y C) := by
  unfold missedTargets
  have := extendTargets H Y C
  omega

lemma missedTargets.orig {h : W} {C : Finset W} (hh : h ∈ missedTargets H Y C) :
    h ∈ misses H C := mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hh).2⟩
lemma rectCutOpen (hf : RectThree G H F X Y) {s : ℕ}
    (hw : ∀ h, ∑ v ∈ closedNbhd H h, w v ≤ s) {g : V} (hg : g ∈ X) {h : W}
    (hh : h ∈ missedTargets H Y (cutCols F w g)) :
    3 ≤ s + ∑ u ∈ (closedNbhd G g).erase g, F (u,h) := by
  have small : (∑ v ∈ closedNbhd H h, F (g,v)) ≤ s := by
    apply le_trans _ (hw h)
    apply sum_le_sum
    intro v hv
    by_contra! hpos
    exact (mem_sdiff.mp hh).2 (mem_closedNbhdSet.mpr
      ⟨v,mem_filter.mpr ⟨mem_univ _,hpos⟩,mem_closedNbhd_comm.mp hv⟩)
  specialize hf g hg h (mem_sdiff.mp hh).1
  exact hf.trans (Nat.add_le_add_right small _)

private lemma rectCell (hf : RectThree G H F X Y) (hw : IsTwoPacking H w) {g : V} (hg : g ∈ X) (h : W) :
    (if h ∈ missedTargets H Y (supp F g) then 1 else 0) +
    (if h ∈ missedTargets H Y (cutCols F (fun h => w h / 2) g) then 1 else 0) +
    (if h ∈ missedTargets H Y (cutCols F w g) then 1 else 0) ≤
      ∑ u ∈ (closedNbhd G g).erase g, F (u,h) := by
  have half (h : W) : ∑ v ∈ closedNbhd H h, w v / 2 ≤ 1 := by
    have l : 2 * (∑ v ∈ closedNbhd H h, w v / 2) ≤ 2 := by
      rw [mul_sum]
      exact (sum_le_sum fun v _ => show 2 * (w v / 2) ≤ w v by omega).trans (hw h)
    omega
  split
  · next hh => have := hf.miss hg (mem_sdiff.mp hh).1 (missedTargets.orig hh); split <;> split <;> omega
  split
  · next hh => have := rectCutOpen hf half hg hh; split <;> omega
  split
  · next hh => have := rectCutOpen hf hw hg hh; omega
  · simp

lemma rectCount (hf : RectThree G H F X Y) (hw : IsTwoPacking H w) {g : V} (hg : g ∈ X) :
    (missedTargets H Y (supp F g)).card + (missedTargets H Y (cutCols F (fun h => w h / 2) g)).card +
    (missedTargets H Y (cutCols F w g)).card ≤ ∑ u ∈ (closedNbhd G g).erase g, mass F u := by
  have count (T : Finset W) : T.card = ∑ h, if h ∈ T then 1 else 0 := by simp
  rw [count, count, count, ← sum_add_distrib, ← sum_add_distrib]
  unfold mass
  rw [sum_comm (s := (closedNbhd G g).erase g)]
  apply sum_le_sum
  intro h _
  exact rectCell hf hw hg h

/-- The full capacity-two profit enters with coefficient j in raw units,
equivalently twice j after normalizing profit by twice the domination number. -/
theorem RectThree.nestedLayer (hf : RectThree G H F X Y) (hw : IsTwoPacking H w) {g : V} (hg : g ∈ X)
    {A j d : ℕ} (layer : ∀ C : Finset W, A ≤ j*C.card + d*(missedTargets H Y C).card) :
    3*A + j*(∑ h, w h * F (g,h)) ≤
      3*j*mass F g + d*(∑ u ∈ (closedNbhd G g).erase g, mass F u) := by
  have budget := Nat.mul_le_mul_left j (nestedBudget F hw g)
  have count := Nat.mul_le_mul_left d (rectCount hf hw hg)
  linarith only [budget,count,layer (supp F g),layer (cutCols F (fun h => w h / 2) g),
    layer (cutCols F w g)]

/-- Use a single packing on the largest set of misses to price all three layers. -/
theorem RectThree.nestedOpenProfit (hf : RectThree G H F X Y) (hw : IsTwoPacking H w) {P : V → ℕ}
    (maximal : ∀ u z, IsTwoPackingOn H Y z → ∑ h, z h * F (u,h) ≤ P u) {g : V} (hg : g ∈ X) :
    27 * gammaSet H Y + 9*(∑ h, w h * F (g,h)) ≤ 27 * mass F g +
      7 * (∑ u ∈ (closedNbhd G g).erase g, mass F u) +
      ∑ u ∈ (closedNbhd G g).erase g, P u := by
  let A := missedTargets H Y (supp F g)
  let M := missedTargets H Y (cutCols F (fun h => w h / 2) g)
  let K := missedTargets H Y (cutCols F w g)
  let N := (closedNbhd G g).erase g
  obtain ⟨z,hz,he⟩ := twoMax H K
  have sub (h : W) (hh : h ∉ K) : h ∉ A ∧ h ∉ M := by
    by_cases hy : h ∈ Y
    · have mem : h ∈ closedNbhdSet H (cutCols F w g) := by
        by_contra hn
        exact hh (mem_sdiff.mpr ⟨hy,hn⟩)
      obtain ⟨v,hv,hv'⟩ := mem_closedNbhdSet.mp mem
      have m := (mem_filter.mp hv).2
      constructor <;> intro a <;> apply (mem_sdiff.mp a).2
      · exact mem_closedNbhdSet.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,by omega⟩,hv'⟩
      · have h2 : w v / 2 < F (g,v) := by omega
        exact mem_closedNbhdSet.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h2⟩,hv'⟩
    · exact ⟨fun h => hy (mem_sdiff.mp h).1,fun h => hy (mem_sdiff.mp h).1⟩
  have paid : 2*(A.card+M.card+K.card) + 3*rho2Set H K ≤ 6*K.card + ∑ u ∈ N, P u := by
    have count (T : Finset W) : T.card = ∑ h, if h ∈ T then 1 else 0 := by simp
    apply le_trans _ (Nat.add_le_add_left (sum_le_sum (s := N) (fun u _ => maximal u z (missedTargets.sub (sdiff_subset (s := Y)) hz))) _)
    rw [← he,count A,count M,count K,← sum_add_distrib,← sum_add_distrib,
        mul_sum,mul_sum,mul_sum,sum_comm (s := N),← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro h _
    rw [← mul_sum]
    by_cases hk : h ∈ K
    · have hc : (if h ∈ A then 1 else 0) + (if h ∈ M then 1 else 0) +
          (if h ∈ K then 1 else 0) ≤ ∑ u ∈ N, F (u,h) := rectCell hf hw hg h
      have z2 := hz.1.le_two h
      have cases : z h = 0 ∨ z h = 1 ∨ z h = 2 := by omega
      rcases cases with e|e|e <;> rw [e] <;> split_ifs at * <;> omega
    · simp [hk,(sub h hk).1,(sub h hk).2,hz.2 h hk]
  have count : A.card+M.card+K.card ≤ ∑ u ∈ N, mass F u := rectCount hf hw hg
  have a : gammaSet H Y ≤ (supp F g).card + A.card :=
    (extendTargetCard H Y _).trans (Nat.add_le_add_left (gammaSet_le_card (covers_self H A)) _)
  have m : gammaSet H Y ≤ (cutCols F (fun h => w h / 2) g).card + M.card :=
    (extendTargetCard H Y _).trans (Nat.add_le_add_left (gammaSet_le_card (covers_self H M)) _)
  have k : gammaSet H Y ≤ (cutCols F w g).card + gammaSet H K := extendTargetCard H Y _
  have q := three_mul_gammaSet_le H K
  have cost := nestedBudget F hw g
  change _ ≤ 27 * mass F g + 7 * (∑ u ∈ N, mass F u) + ∑ u ∈ N, P u
  omega
theorem RectThree.openSupport (hf : RectThree G H F X Y) {P : V → ℕ}
    (maximal : ∀ u w, IsTwoPackingOn H Y w → ∑ h, w h * F (u,h) ≤ P u) {g : V} (hg : g ∈ X) :
    9 * gammaSet H Y ≤ 9 * (supp F g).card +
      ∑ u ∈ (closedNbhd G g).erase g, (mass F u + P u) := by
  let M := missedTargets H Y (supp F g)
  let N := (closedNbhd G g).erase g
  obtain ⟨w,hw,he⟩ := twoMax H M
  have hm : 3*M.card ≤ ∑ u ∈ N, mass F u := by
    calc
      _ = ∑ _h ∈ M, 3 := by simp [mul_comm]
      _ ≤ ∑ h ∈ M, ∑ u ∈ N, F (u,h) := sum_le_sum fun _ h => hf.miss hg (mem_sdiff.mp h).1 (missedTargets.orig h)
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
        · exact Nat.mul_le_mul_left _ (hf.miss hg (mem_sdiff.mp ht).1 (missedTargets.orig ht))
        · simp [hw.2 h ht]
      _ ≤ _ := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_le_sum fun u _ => maximal u w (missedTargets.sub (sdiff_subset (s := Y)) hw)
  rw [sum_add_distrib]
  change 9 * gammaSet H Y ≤ 9 * (supp F g).card + ((∑ u ∈ N, mass F u) + ∑ u ∈ N, P u)
  have hcov : gammaSet H Y ≤ (supp F g).card + gammaSet H M := extendTargetCard H Y _
  linarith only [hcov,three_mul_gammaSet_le H M,hp,hm]

theorem RectThree.openProfit (hf : RectThree G H F X Y) {P : V → ℕ}
    (maximal : ∀ u w, IsTwoPackingOn H Y w → ∑ h, w h * F (u,h) ≤ P u) {g : V} (hg : g ∈ X) :
    9 * gammaSet H Y ≤ 9 * mass F g +
      ∑ u ∈ (closedNbhd G g).erase g, (mass F u + P u) := by
  linarith only [hf.openSupport maximal hg, mass_ge F g]
end
end Vizing
