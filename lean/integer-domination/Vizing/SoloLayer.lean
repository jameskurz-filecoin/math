module
public import Vizing.SoloChord

/-! Support and singleton versions of the miss inequalities for small packing ratios. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 4000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {X : Finset V} {Y : Finset W} {i : V}

def smCard (H : SimpleGraph W) [DecidableRel H.Adj] (Y C : Finset W) :=
  (C.card : ℝ) / gammaSet H Y

def smSupp (F : V × W → ℕ) (x : V × W) : ℕ := if 0 < F x then 1 else 0
def smSing (F : V × W → ℕ) (x : V × W) : ℕ := if F x = 1 then 1 else 0

lemma TightThree.smLayer (h : TightThree G H F X Y) (small : ratio60 H Y ≤ 0.381)
    (C : Finset W) :
    SoloLayer (smCard H Y C) (smCard H Y (missedTargets H Y C)) := by
  have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast h.pos.2
  obtain ⟨a,b,c,d,e,f,g⟩ := targetLayer H Y (show missedTargets H Y C ⊆ Y from sdiff_subset)
  have j := extendTargetCard H Y C
  have k := capMax_two H Y
  rify at a b c d e f g j k
  unfold ratio60 at small
  rw [div_le_iff₀ (by positivity)] at small
  unfold SoloLayer smCard
  split_ands <;> field_simp <;> linarith

lemma SoloLayer.avg {a b c u v w t B : ℝ}
    (h : SoloLayer a u) (j : SoloLayer b v) (k : SoloLayer c w)
    (s : a+b+c ≤ 3*t) (m : u+v+w ≤ B) : SoloLayer t (B/3) := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := h
  obtain ⟨b1,b2,b3,b4,b5,b6,b7⟩ := j
  obtain ⟨c1,c2,c3,c4,c5,c6,c7⟩ := k
  unfold SoloLayer
  split_ands
  · linarith only [m,s,a1,b1,c1]
  · linarith only [m,s,a2,b2,c2]
  · linarith only [m,s,a3,b3,c3]
  · linarith only [m,s,a4,b4,c4]
  · linarith only [m,s,a5,b5,c5]
  · linarith only [m,s,a6,b6,c6]
  · linarith only [m,s,a7,b7,c7]

lemma TightThree.smAvg (h : TightThree G H F X Y) (small : ratio60 H Y ≤ 0.381)
    (hi : i ∈ X) {z : W → ℕ} (hz : IsTwoPacking H z) {a b : ℕ}
    (cost : (supp F i).card + (cutCols F (fun h => z h / 2) i).card +
      (cutCols F z i).card + b ≤ 3*a) :
    SoloLayer ((a:ℝ)/gammaSet H Y-2*((b:ℝ)/(2*gammaSet H Y))/3)
      (openRate G (axisMass H Y F) i / 3) := by
  have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast h.pos.2
  have cnt := rectCount h.rect hz hi
  rify at cost cnt
  apply SoloLayer.avg (h.smLayer small (supp F i))
    (h.smLayer small (cutCols F (fun j => z j / 2) i)) (h.smLayer small (cutCols F z i))
  · unfold smCard
    field_simp
    linarith only [cost]
  unfold smCard openRate axisMass
  rw [← sum_div]
  field_simp
  linarith only [cnt]

lemma TightThree.smFull (h : TightThree G H F X Y) (small : ratio60 H Y ≤ 0.381)
    (hi : i ∈ X) :
    SoloLayer (axisMass H Y F i-2*axisProfit H Y F i/3)
      (openRate G (axisMass H Y F) i / 3) := by
  obtain ⟨z,hz,e⟩ := (bestOn_spec H Y F i).1
  have c := nestedBudget F hz.1 i
  rw [e] at c
  exact h.smAvg small hi hz.1 c

lemma TightThree.smPacked (h : TightThree G H F X Y) (small : ratio60 H Y ≤ 0.381)
    (hi : i ∈ X) :
    SoloLayer (smCard H Y (supp F i)-2*axisProfit H Y (smSing F) i/3)
      (openRate G (axisMass H Y F) i / 3) := by
  obtain ⟨z,hz,e⟩ := (bestOn_spec H Y (smSing F) i).1
  apply h.smAvg small hi hz.1
  rw [← e]
  unfold supp cutCols smSing
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  have := hz.1.le_two j
  have cases : z j = 0 ∨ z j = 1 ∨ z j = 2 := by omega
  rcases cases with ej|ej|ej <;> simp only [ej] <;> split_ifs <;> omega

lemma TightThree.smBasic (h : TightThree G H F X Y) (i : V) :
    let a := smCard H Y (supp F i)
    let t := axisMass H Y F i
    let p := axisProfit H Y F i
    let c := axisProfit H Y (smSupp F) i
    let s := axisProfit H Y (smSing F) i
    0 ≤ s ∧ s ≤ c ∧ c ≤ a ∧ a ≤ t ∧ t ≤ 1 ∧ c ≤ s+(t-a) ∧ p ≤ c+(t-a) := by
  have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast h.pos.2
  obtain ⟨v,hv,ev⟩ := (bestOn_spec H Y (smSing F) i).1
  obtain ⟨w,hw,ew⟩ := (bestOn_spec H Y (smSupp F) i).1
  obtain ⟨z,hz,ez⟩ := (bestOn_spec H Y F i).1
  have ma : mass (smSupp F) i = (supp F i).card := by unfold mass smSupp supp; rw [card_filter]
  have h1 : bestOn H Y (smSing F) i ≤ bestOn H Y (smSupp F) i := by
    rw [← ev]
    apply le_trans _ ((bestOn_spec H Y (smSupp F) i).2.1 v hv)
    exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (by unfold smSing smSupp; split_ifs <;> omega)
  have h2 := (bestOn_spec H Y (smSupp F) i).2.2
  rw [ma] at h2
  have h3 := mass_ge F i
  have h4 := h.rowCap i
  have h5 : bestOn H Y (smSupp F) i+2*(supp F i).card ≤ bestOn H Y (smSing F) i+2*mass F i := by
    rw [← ew]
    apply le_trans _ (Nat.add_le_add_right ((bestOn_spec H Y (smSing F) i).2.1 w hw) _)
    unfold supp mass smSupp smSing
    rw [card_filter,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have := hw.1.le_two j
    split_ifs <;> simp <;> omega
  have h6 : bestOn H Y F i+2*(supp F i).card ≤ bestOn H Y (smSupp F) i+2*mass F i := by
    rw [← ez]
    apply le_trans _ (Nat.add_le_add_right ((bestOn_spec H Y (smSupp F) i).2.1 z hz) _)
    unfold supp mass smSupp
    rw [card_filter,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have := hz.1.le_two j
    interval_cases z j <;> norm_num <;> split_ifs <;> omega
  rify at h1 h2 h3 h4 h5 h6
  dsimp only [smCard,axisMass,axisProfit]
  refine ⟨by positivity,?_⟩
  split_ands <;> field_simp <;> linarith

lemma TightThree.smProfit (h : TightThree G H F X Y) (hi : i ∈ X) :
    9*(1-smCard H Y (supp F i)) ≤
      openRate G (axisMass H Y F) i + 2*openRate G (axisProfit H Y F) i := by
  have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast h.pos.2
  have e := h.rect.openSupport (fun u => (bestOn_spec H Y F u).2.1) hi
  rw [sum_add_distrib] at e
  rify at e
  unfold smCard axisMass axisProfit openRate
  rw [← sum_div,← sum_div]
  field_simp
  linarith

lemma TightThree.smBoost (h : TightThree G H F X Y) (hi : i ∈ X)
    {j : V} (hj : j ∈ (closedNbhd G i).erase i) :
    1.5*(1-smCard H Y (supp F i)+smCard H Y (missedTargets H Y (supp F i))) ≤
    openRate G (axisMass H Y F) i-smCard H Y (supp F j)+axisProfit H Y (smSupp F) j := by
  let M := missedTargets H Y (supp F i)
  let N := (closedNbhd G i).erase i
  obtain ⟨z,hz,he⟩ := twoMax H M
  have c : 4*M.card+rho2Set H M+2*(supp F j).card ≤
      2*(∑ u ∈ N, mass F u)+bestOn H Y (smSupp F) j := by
    apply le_trans _ (Nat.add_le_add_left
      ((bestOn_spec H Y (smSupp F) j).2.1 z (missedTargets.sub sdiff_subset hz)) _)
    have cnt : M.card = ∑ k, if k ∈ M then 1 else 0 := by simp
    unfold supp mass smSupp
    rw [cnt,← he,card_filter,sum_comm (s := N),mul_sum,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have b : F (j,k) ≤ ∑ u ∈ N, F (u,k) := single_le_sum (f := fun u => F (u,k)) (by simp) hj
    by_cases hk : k ∈ M
    · have q : 3 ≤ ∑ u ∈ N, F (u,k) :=
        h.rect.miss hi (mem_sdiff.mp hk).1 (missedTargets.orig hk)
      have := hz.1.le_two k
      simp only [hk,ite_true]
      split <;> simp <;> omega
    · simp [hk,hz.2 k hk]
      split <;> omega
  have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast h.pos.2
  have a : gammaSet H Y ≤ (supp F i).card + gammaSet H M := extendTargetCard H Y _
  have b := three_mul_gammaSet_le H M
  rify at a b c
  unfold smCard openRate axisProfit axisMass
  rw [← sum_div]
  field_simp
  unfold N M at *
  linarith only [a,b,c]
end
end Vizing
