module
public import Vizing.PackedLayer

/-! Two nested trims at demand three. Weight two allows removing one unit
on the middle layer and two units on the last layer. -/
@[expose] public section
namespace Vizing
open Finset
noncomputable section
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {w : W → ℕ}

def cutCols (F : V × W → ℕ) (w : W → ℕ) (g : V) :=
  univ.filter fun h => w h < F (g,h)

private lemma cutOpen (hf : Star G H 3 F) {s : ℕ}
    (hw : ∀ h, ∑ v ∈ closedNbhd H h, w v ≤ s) (g : V) {h : W}
    (hh : h ∈ misses H (cutCols F w g)) :
    3 ≤ s + ∑ u ∈ (closedNbhd G g).erase g, F (u,h) := by
  have small : (∑ v ∈ closedNbhd H h, F (g,v)) ≤ s := by
    apply le_trans _ (hw h)
    apply sum_le_sum
    intro v hv
    by_contra! hpos
    exact (mem_sdiff.mp hh).2 (mem_closedNbhdSet.mpr
      ⟨v,mem_filter.mpr ⟨mem_univ _,hpos⟩,mem_closedNbhd_comm.mp hv⟩)
  specialize hf g h
  rw [sum_product, ← add_sum_erase _ _ (self_mem_closedNbhd G g)] at hf
  simp only [true_or, ite_true] at hf
  apply hf.trans
  apply Nat.add_le_add small
  apply sum_le_sum
  intro u hu
  simp [(mem_erase.mp hu).1,self_mem_closedNbhd]

private lemma nestedCell (hf : Star G H 3 F) (hw : IsTwoPacking H w) (g : V) (h : W) :
    (if h ∈ misses H (supp F g) then 1 else 0) +
    (if h ∈ misses H (cutCols F (fun h => w h / 2) g) then 1 else 0) +
    (if h ∈ misses H (cutCols F w g) then 1 else 0) ≤
      ∑ u ∈ (closedNbhd G g).erase g, F (u,h) := by
  have half (h : W) : ∑ v ∈ closedNbhd H h, w v / 2 ≤ 1 := by
    have l : 2 * (∑ v ∈ closedNbhd H h, w v / 2) ≤ 2 := by
      rw [mul_sum]
      exact (sum_le_sum fun v _ => show 2 * (w v / 2) ≤ w v by omega).trans (hw h)
    omega
  split
  · next hh => have := hf.miss hh; split <;> split <;> omega
  split
  · next hh => have := cutOpen hf half g hh; split <;> omega
  split
  · next hh => have := cutOpen hf hw g hh; omega
  · simp

lemma nestedCount (hf : Star G H 3 F) (hw : IsTwoPacking H w) (g : V) :
    (misses H (supp F g)).card + (misses H (cutCols F (fun h => w h / 2) g)).card +
    (misses H (cutCols F w g)).card ≤ ∑ u ∈ (closedNbhd G g).erase g, mass F u := by
  have count (T : Finset W) : T.card = ∑ h, if h ∈ T then 1 else 0 := by simp
  rw [count, count, count, ← sum_add_distrib, ← sum_add_distrib]
  unfold mass
  rw [sum_comm (s := (closedNbhd G g).erase g)]
  apply sum_le_sum
  intro h _
  exact nestedCell hf hw g h

omit [Fintype V] [DecidableEq V] in
lemma nestedBudget (F : V × W → ℕ) (hw : IsTwoPacking H w) (g : V) :
    (supp F g).card + (cutCols F (fun h => w h / 2) g).card +
    (cutCols F w g).card + (∑ h, w h * F (g,h)) ≤ 3 * mass F g := by
  unfold supp cutCols mass
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro h _
  have := hw.le_two h
  have ha : w h = 0 ∨ w h = 1 ∨ w h = 2 := by omega
  rcases ha with he|he|he <;> simp only [he] <;> split_ifs <;> omega

/-- The full capacity-two profit enters with coefficient j in raw units,
equivalently twice j after normalizing profit by twice the domination number. -/
theorem nestedLayer (hf : Star G H 3 F) (hw : IsTwoPacking H w) (g : V)
    {A j d : ℕ} (layer : ∀ C : Finset W, A ≤ j*C.card + d*(misses H C).card) :
    3*A + j*(∑ h, w h * F (g,h)) ≤
      3*j*mass F g + d*(∑ u ∈ (closedNbhd G g).erase g, mass F u) := by
  have budget := Nat.mul_le_mul_left j (nestedBudget F hw g)
  have count := Nat.mul_le_mul_left d (nestedCount hf hw g)
  linarith only [budget,count,layer (supp F g),layer (cutCols F (fun h => w h / 2) g),
    layer (cutCols F w g)]

/-- Use a single packing on the largest set of misses to price all three layers. -/
theorem nestedOpenProfit (hf : Star G H 3 F) (hw : IsTwoPacking H w) {P : V → ℕ}
    (maximal : ∀ u z, IsTwoPacking H z → ∑ h, z h * F (u,h) ≤ P u) (g : V) :
    27 * gamma H + 9*(∑ h, w h * F (g,h)) ≤ 27 * mass F g +
      7 * (∑ u ∈ (closedNbhd G g).erase g, mass F u) +
      ∑ u ∈ (closedNbhd G g).erase g, P u := by
  let A := misses H (supp F g)
  let M := misses H (cutCols F (fun h => w h / 2) g)
  let K := misses H (cutCols F w g)
  let N := (closedNbhd G g).erase g
  obtain ⟨z,hz,he⟩ := twoMax H K
  have sub (h : W) (hh : h ∉ K) : h ∉ A ∧ h ∉ M := by
    have mem : h ∈ closedNbhdSet H (cutCols F w g) := by
      by_contra hn
      exact hh (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    obtain ⟨v,hv,hv'⟩ := mem_closedNbhdSet.mp mem
    have m := (mem_filter.mp hv).2
    constructor <;> intro a <;> apply (mem_sdiff.mp a).2
    · exact mem_closedNbhdSet.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,by omega⟩,hv'⟩
    · have h2 : w v / 2 < F (g,v) := by omega
      exact mem_closedNbhdSet.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h2⟩,hv'⟩
  have paid : 2*(A.card+M.card+K.card) + 3*rho2Set H K ≤ 6*K.card + ∑ u ∈ N, P u := by
    have count (T : Finset W) : T.card = ∑ h, if h ∈ T then 1 else 0 := by simp
    apply le_trans _ (Nat.add_le_add_left (sum_le_sum (s := N) (fun u _ => maximal u z hz.1)) _)
    rw [← he,count A,count M,count K,← sum_add_distrib,← sum_add_distrib,
        mul_sum,mul_sum,mul_sum,sum_comm (s := N),← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro h _
    rw [← mul_sum]
    by_cases hk : h ∈ K
    · have hc : (if h ∈ A then 1 else 0) + (if h ∈ M then 1 else 0) +
          (if h ∈ K then 1 else 0) ≤ ∑ u ∈ N, F (u,h) := nestedCell hf hw g h
      have z2 := hz.1.le_two h
      have cases : z h = 0 ∨ z h = 1 ∨ z h = 2 := by omega
      rcases cases with e|e|e <;> rw [e] <;> split_ifs at * <;> omega
    · simp [hk,(sub h hk).1,(sub h hk).2,hz.2 h hk]
  have count : A.card+M.card+K.card ≤ ∑ u ∈ N, mass F u := nestedCount hf hw g
  have a : gamma H ≤ (supp F g).card + A.card :=
    (extend H _).trans (Nat.add_le_add_left (gammaSet_le_card (covers_self H A)) _)
  have m : gamma H ≤ (cutCols F (fun h => w h / 2) g).card + M.card :=
    (extend H _).trans (Nat.add_le_add_left (gammaSet_le_card (covers_self H M)) _)
  have k : gamma H ≤ (cutCols F w g).card + gammaSet H K := extend H _
  have q := three_mul_gammaSet_le H K
  have cost := nestedBudget F hw g
  change _ ≤ 27 * mass F g + 7 * (∑ u ∈ N, mass F u) + ∑ u ∈ N, P u
  omega
end
end Vizing
