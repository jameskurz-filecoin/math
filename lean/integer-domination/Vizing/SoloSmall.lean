module
public import Vizing.SoloNeighbors

/-! The low-ratio cover on arbitrary rectangles. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 8000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {X : Finset V} {Y : Finset W}

lemma SoloLayer.mono {a t M : ℝ} (h : SoloLayer a M) (ha : a ≤ t) : SoloLayer t M := by
  obtain ⟨b,c,d,e,f,g,j⟩ := h
  unfold SoloLayer
  split_ands <;> linarith

theorem TightThree.notSmall (h : TightThree G H F X Y) : 0.381 < ratio60 H Y := by
  by_contra! small
  obtain ⟨w,hw,opt⟩ := twoMax G (smHeavy H X Y F)
  choose P sub trim surv using h.project hw.1
  let t := axisMass H Y F
  let p := axisProfit H Y F
  let a := fun i => smCard H Y (supp F i)
  let s := axisProfit H Y (smSing F)
  let c := axisProfit H Y (smSupp F)
  let r := fun i => smRate (w i) (t i) (a i) (c i)
  let o := fun i => smOffer (w i) (p i)
  let f := fun i => smF (w i)
  let g := fun i => smG (w i)
  let v := smPrice H X Y w P
  have rn (i) : 0 ≤ r i := by
    obtain ⟨hs,hc,ha,ht,_⟩ := h.smBasic i
    change 0 ≤ smRate (w i) (t i) (a i) (c i)
    have cn : 0 ≤ c i := hs.trans hc
    have tn : 0 ≤ t i := cn.trans (ha.trans ht)
    have un : 0 ≤ t i-a i := sub_nonneg.mpr ht
    unfold smRate
    split_ifs <;> first | exact tn | exact add_nonneg (le_max_left _ _) un | positivity
  apply h.smEnd small hw opt sub surv r o f g rn
  intro i
  let A := openRate G r i
  let B := openRate G t i
  let O := openRate G o i
  let L := openRate G f i
  let E := openRate G g i
  change SmLocal (w i) (t i) (smRate (w i) (t i) (a i) (c i)) (smRest H Y F w i)
    (v i) A (smOffer (w i) (p i)) O L E (smF (w i)) (smG (w i))
  have an : 0 ≤ A := sum_nonneg fun j _ => rn j
  have on' : 0 ≤ O := by
    apply sum_nonneg
    intro j _
    have pn : 0 ≤ p j := (axisBounds H Y F j).1
    unfold o smOffer
    split_ifs <;> first | exact pn | exact le_max_left _ _ | exact le_rfl
  have basic : 0 ≤ s i ∧ s i ≤ c i ∧ c i ≤ a i ∧ a i ≤ t i ∧ t i ≤ 1 ∧
      c i ≤ s i+(t i-a i) ∧ p i ≤ c i+(t i-a i) := h.smBasic i
  obtain ⟨sn,sc,ca,at',tu,cs,pc⟩ := basic
  have pp : 0 ≤ p i ∧ p i ≤ t i := axisBounds H Y F i
  have units (u : ∀ j ∈ (closedNbhd G i).erase i, w j ≤ 1) :
      B ≤ A+0.2543*(2-(w i:ℝ)) ∧ openRate G p i ≤ O+0.2543*(2-(w i:ℝ)) ∧
      L ≤ 0.03184*(2-(w i:ℝ)) ∧ E ≤ 0.0504*(2-(w i:ℝ)) ∧
      0 ≤ L ∧ 0 ≤ E := by
    obtain ⟨b,q,lf,eg,bd⟩ := smUnitNeighbors hw.1 u t a p c
    have nn : 0 ≤ openRate G (fun j => (w j:ℝ)) i := sum_nonneg fun _ _ => by positivity
    refine ⟨b,q,?_⟩
    change L = _ at lf
    change E = _ at eg
    rw [lf,eg]
    split_ands <;> first | exact mul_le_mul_of_nonneg_left bd (by norm_num) | positivity
  have re := rest_eq F w i
  by_cases wi : w i = 0
  · have ur : smRest H Y F w i = t i := by
      simp only [wi,ite_true,add_zero] at re
      simp only [smRest,t,axisMass,re]
    rw [wi,ur]
    simp only [smRate,smF,smG,smOffer,ite_true]
    by_cases ix : i ∈ X
    · have ve : v i = min (3.19635/3) (7*smCard H Y (P i)) := by simp [v,smPrice,ix,wi]
      have vn : 0 ≤ v i := by rw [ve]; unfold smCard; positivity
      have vh : v i ≤ 3.19635/3 := ve.trans_le (min_le_left _ _)
      have vl : v i ≤ 7*smCard H Y (P i) := ve.trans_le (min_le_right _ _)
      have ub : smCard H Y (P i) ≤ a i :=
        div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (sub i)) (by positivity)
      have vt : v i ≤ 7*t i := by linarith only [vl,ub,at']
      have lay : SoloLayer (t i-2*p i/3) (B/3) := h.smFull small ix
      by_cases unit : ∀ j ∈ (closedNbhd G i).erase i, w j ≤ 1
      · obtain ⟨b,_,l,e,_⟩ := units unit
        rw [wi,Nat.cast_zero] at b l e
        exact smLocalZero pp.1 pp.2 tu an lay vn vh vt (by linarith) (by linarith) (by linarith)
      push Not at unit
      obtain ⟨j,hj,wj⟩ := unit
      have two : w j = 2 := by have := hw.1.le_two j; omega
      obtain ⟨_,near',lf,eg,eq⟩ := smDoubleNeighbor hw.1 hj two t a c
      change L = _ at lf
      change E = _ at eg
      change A = B-a j+0.547*c j at eq
      rw [lf,eg]
      have tp : smCard H Y (P i) ≤ 1.5*t i-p i := trim i near'
      let M := smCard H Y (missedTargets H Y (supp F i))
      have boost : 1.5*(1-a i+M) ≤ B-a j+c j := h.smBoost ix hj
      obtain ⟨ns,sj,_,aj,jt,_⟩ := h.smBasic j
      have ab : a j ≤ B :=
        aj.trans (single_le_sum (f := t) (fun k _ => (axisBounds H Y F k).1.trans
          (axisBounds H Y F k).2) hj)
      exact smLocalDouble pp.1 pp.2 tu an lay vn vh vt (by linarith only [vl,tp])
        ((h.smLayer small (supp F i)).mono at') (aj.trans jt) (ns.trans sj) ab
        (by linarith only [boost,at']) eq
    · have ve : v i = 0 := by simp [v,smPrice,ix]
      rw [ve]
      apply smLocalOutside pp.1 pp.2
      all_goals
        by_cases unit : ∀ j ∈ (closedNbhd G i).erase i, w j ≤ 1
        · obtain ⟨_,_,l,e,_⟩ := units unit
          rw [wi,Nat.cast_zero] at l e
          linarith only [l,e]
        push Not at unit
        obtain ⟨j,hj,wj⟩ := unit
        have two : w j = 2 := by have := hw.1.le_two j; omega
        obtain ⟨_,_,lf,eg,_⟩ := smDoubleNeighbor hw.1 hj two t a c
        first | exact lf.le | exact eg.le
  have heavy : i ∈ smHeavy H X Y F := by_contra fun hn => wi (hw.2 i hn)
  obtain ⟨ix,floorA⟩ := mem_filter.mp heavy
  have ve : v i = 3.19635/3 := by simp [v,smPrice,ix,wi]
  have ur : smRest H Y F w i = t i-a i := by
    rw [ite_eq_right wi] at re
    unfold smRest t a axisMass smCard
    rw [← re,Nat.cast_add,add_div]
    ring
  rw [ve,ur]
  have unit : ∀ j ∈ (closedNbhd G i).erase i, w j ≤ 1 := by
    intro j hj
    have m := hw.1 i
    rw [← sum_erase_add _ _ (self_mem_closedNbhd G i),← sum_erase_add _ _ hj] at m
    omega
  obtain ⟨b,q,l,e,ln,en⟩ := units unit
  have lay : SoloLayer (a i-2*s i/3) (B/3) := h.smPacked small ix
  have profit : 9*(1-a i) ≤ B+2*openRate G p i := h.smProfit ix
  have cases : w i = 1 ∨ w i = 2 := by have := hw.1.le_two i; omega
  rcases cases with k|k
  · rw [k]
    rw [k,Nat.cast_one] at b q l e
    exact smLocalOne sn (sc.trans ca) (at'.trans tu) at' (by linarith only [cs,pc])
      an on' lay floorA (by linarith only [b]) (by linarith only [b,q,profit])
      (by linarith only [l]) (by linarith only [e])
  rw [k,Nat.cast_ofNat] at b q l e
  rw [k,show L=0 by linarith only [ln,l],show E=0 by linarith only [en,e]]
  exact smLocalTwo sn sc ca cs (at'.trans tu) at' an on' lay floorA
    (by linarith only [b]) (by linarith only [b,q,profit])
end
end Vizing
