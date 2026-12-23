module
public import Vizing.ProfitThreshold

/-! Reduce a counterexample to one of largest additive deficit on the
fixed pair of ambient graphs. Use 60 level sets on each axis. -/
@[expose] public section
namespace Vizing
open Finset
noncomputable section
set_option maxHeartbeats 3000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {X : Finset V} {Y : Finset W}

structure TightThree (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (F : V × W → ℕ)
    (X : Finset V) (Y : Finset W) : Prop where
  rect : RectThree G H F X Y
  short : ∑ x, F x < gammaSet G X * gammaSet H Y
  worst : ∀ A B M, RectThree G H M A B →
    gammaSet G A * gammaSet H B + (∑ x, F x) ≤
      (∑ x, M x) + gammaSet G X * gammaSet H Y

theorem tightThreeExists (hf : RectThree G H F X Y)
    (hlt : ∑ x, F x < gammaSet G X * gammaSet H Y) :
    ∃ A B M, TightThree G H M A B := by
  let D := {d : ℕ | ∃ A B M, RectThree G H M A B ∧
    d = gammaSet G A * gammaSet H B - ∑ x, M x}
  have bd : BddAbove D := by
    refine ⟨Fintype.card V * Fintype.card W,?_⟩
    rintro _ ⟨A,B,M,_,rfl⟩
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul
      ((gammaSet_le_card (covers_self G A)).trans (card_le_univ _))
      ((gammaSet_le_card (covers_self H B)).trans (card_le_univ _)))
  have hD : gammaSet G X * gammaSet H Y - ∑ x, F x ∈ D := ⟨X,Y,F,hf,rfl⟩
  have lo := le_csSup bd hD
  obtain ⟨A,B,M,h,e⟩ := Nat.sSup_mem (s := D) ⟨_,hD⟩ bd
  refine ⟨A,B,M,h,by omega,?_⟩
  intro U T N hn
  have := le_csSup bd (show gammaSet G U * gammaSet H T - ∑ x, N x ∈ D from
    ⟨U,T,N,hn,rfl⟩)
  omega

lemma extendTargets (G : SimpleGraph V) [DecidableRel G.Adj] (X A : Finset V) :
    gammaSet G X - A.card ≤ gammaSet G (X \ closedNbhdSet G A) := by
  obtain ⟨T,ht,he⟩ := exists_min_cover G (X \ closedNbhdSet G A)
  have h : Covers G (A ∪ T) X := by
    intro i hi
    by_cases ha : i ∈ closedNbhdSet G A
    · obtain ⟨v,hv,h⟩ := mem_closedNbhdSet.mp ha
      exact mem_closedNbhdSet.mpr ⟨v,mem_union_left _ hv,h⟩
    obtain ⟨v,hv,h⟩ := mem_closedNbhdSet.mp (ht (mem_sdiff.mpr ⟨hi,ha⟩))
    exact mem_closedNbhdSet.mpr ⟨v,mem_union_right _ hv,h⟩
  have := (gammaSet_le_card h).trans (card_union_le _ _)
  omega

lemma TightThree.delete (h : TightThree G H F X Y) (A : Finset V) (B : Finset W) :
    (gammaSet G X - A.card) * (gammaSet H Y - B.card) + (∑ x, F x) ≤
      (∑ x, if x.1 ∈ A ∨ x.2 ∈ B then 0 else F x) + gammaSet G X * gammaSet H Y := by
  apply le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul (extendTargets G X A) (extendTargets H Y B)) _)
  apply h.worst
  intro g hg v hv
  obtain ⟨gx,ga⟩ := mem_sdiff.mp hg
  obtain ⟨vy,vb⟩ := mem_sdiff.mp hv
  have an (i) (hi : i ∈ closedNbhd G g) : i ∉ A := fun hm =>
    ga (mem_closedNbhdSet.mpr ⟨i,hm,mem_closedNbhd_comm.mp hi⟩)
  have bn (j) (hj : j ∈ closedNbhd H v) : j ∉ B := fun hm =>
    vb (mem_closedNbhdSet.mpr ⟨j,hm,mem_closedNbhd_comm.mp hj⟩)
  apply (h.rect g gx v vy).trans_eq
  congr 1
  · exact sum_congr rfl fun j hj => by simp [an g (self_mem_closedNbhd G g),bn j hj]
  · exact sum_congr rfl fun i hi => by simp [an i (mem_erase.mp hi).2,bn v (self_mem_closedNbhd H v)]

lemma TightThree.rowCap (h : TightThree G H F X Y) (g : V) : mass F g ≤ gammaSet H Y := by
  have d := h.delete {g} ∅
  have p : 1 ≤ gammaSet G X := by
    by_contra! hn
    have := h.short
    rw [show gammaSet G X = 0 by omega,zero_mul] at this
    omega
  rw [card_singleton,card_empty,Nat.sub_zero,Fintype.sum_prod_type,
    Fintype.sum_prod_type,← add_sum_erase _ _ (mem_univ g)] at d
  have e : (∑ x, ∑ y, if (x,y).1 ∈ ({g} : Finset V) ∨ (x,y).2 ∈ (∅ : Finset W)
      then 0 else F (x,y)) = ∑ x ∈ univ.erase g, ∑ y, F (x,y) := by
    rw [← add_sum_erase _ _ (mem_univ g)]
    simp only [mem_singleton,notMem_empty,or_false,ite_true,sum_const_zero,zero_add]
    exact sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
  rw [e] at d
  have eq := congrArg (fun a => a * gammaSet H Y) (Nat.sub_add_cancel p)
  simp only [add_mul,one_mul] at eq
  unfold mass
  omega

def level60 (z : V → ℕ) (k : ℕ) := univ.filter fun i => k < z i

lemma Cap.le {z : V → ℕ} (hz : Cap G z) (i : V) : z i ≤ 60 :=
  (single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (self_mem_closedNbhd G i)).trans (hz i)

lemma Cap.levels {z : V → ℕ} (hz : Cap G z) (i : V) :
    (∑ k ∈ range 60, if i ∈ level60 z k then 1 else 0) = z i := by
  rw [← card_filter,show (range 60).filter (fun k => i ∈ level60 z k) = range (z i) by
    ext k; have := hz.le i; simp [level60]; omega,card_range]

lemma Cap.loads {z : V → ℕ} (hz : Cap G z) (X : Finset V) :
    60*gammaSet G X ≤ (∑ i, z i) + ∑ k ∈ range 60, (gammaSet G X - (level60 z k).card) := by
  have e : (∑ i, z i) = ∑ k ∈ range 60, (level60 z k).card := by
    have a (k) : (level60 z k).card = ∑ i, if i ∈ level60 z k then 1 else 0 := by simp
    simp only [a]
    rw [sum_comm (s := range 60)]
    simp only [hz.levels]
  rw [e,← sum_add_distrib,← card_range 60,← smul_eq_mul,← sum_const]
  simp only [card_range]
  exact sum_le_sum fun _ _ => by omega

variable {z : V → ℕ} {w : W → ℕ}

lemma Cap.levelsOff (hz : Cap G z) (i : V) :
    (∑ k ∈ range 60, if i ∈ level60 z k then 0 else 1) = 60-z i := by
  have h : (∑ k ∈ range 60, if i ∈ level60 z k then 0 else 1) +
      (∑ k ∈ range 60, if i ∈ level60 z k then 1 else 0) = 60 := by
    rw [← sum_add_distrib]
    simp [ite_add_ite]
  rw [hz.levels] at h
  omega

theorem TightThree.retained (h : TightThree G H F X Y) (hz : Cap G z) (hw : Cap H w) :
    (60*gammaSet G X - ∑ i, z i) * (60*gammaSet H Y - ∑ j, w j) +
      3600 * (∑ x, F x) ≤ (∑ x, F x * ((60-z x.1)*(60-w x.2))) +
      3600 * (gammaSet G X * gammaSet H Y) := by
  let I := range 60
  have d := sum_le_sum (s := I) (fun i _ => sum_le_sum (s := I) (fun j _ =>
    h.delete (level60 z i) (level60 w j)))
  have e : (∑ i ∈ I, ∑ j ∈ I, ∑ x, if x.1 ∈ level60 z i ∨ x.2 ∈ level60 w j then 0 else F x)
        = ∑ x, F x * ((60-z x.1)*(60-w x.2)) := by
    simp_rw [sum_comm (s := I) (t := (univ : Finset (V × W)))]
    apply sum_congr rfl
    intro x _
    rw [← hz.levelsOff,← hw.levelsOff,sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [ite_or]
    split_ifs <;> simp_all only [mul_zero,mul_one]
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_const,smul_eq_mul, I,card_range] at d
  unfold I at e
  rw [e] at d
  have l : 60*gammaSet G X - ∑ i, z i ≤ ∑ k ∈ range 60, (gammaSet G X - (level60 z k).card) := by
    have := hz.loads X
    omega
  have r : 60*gammaSet H Y - ∑ i, w i ≤ ∑ k ∈ range 60, (gammaSet H Y - (level60 w k).card) := by
    have := hw.loads Y
    omega
  have t := Nat.mul_le_mul l r
  linarith only [t,d]

lemma RectThree.arms (hf : RectThree G H F X Y)
    (hz : Cap G z) (hw : Cap H w) (hx : ∀ i ∉ X, z i = 0) (hy : ∀ j ∉ Y, w j = 0) :
    3 * (∑ g, z g) * (∑ h, w h) + ∑ x, F x * (z x.1 * w x.2) ≤
      ∑ x, F x * (60 * (z x.1 + w x.2)) := by
  let M := fun u => ∑ v, w v * F (u,v)
  have a : (∑ i, z i) * (3 * ∑ h, w h) + ∑ i, z i*M i ≤
      (∑ i, z i * (60*mass F i)) + ∑ i, z i * ∑ j ∈ closedNbhd G i, M j := by
    rw [sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ X
    · rw [← mul_add,← mul_add,← add_sum_erase _ _ (self_mem_closedNbhd G i)]
      apply Nat.mul_le_mul_left
      change _ ≤ 60*mass F i + (M i + ∑ j ∈ (closedNbhd G i).erase i, M j)
      have b : 3 * ∑ h, w h ≤ 60 * mass F i + ∑ j ∈ (closedNbhd G i).erase i, M j :=
        hf.arm hw hy hi
      omega
    simp [hx i hi]
  have b : ∑ i, z i * (∑ j ∈ closedNbhd G i, M j) ≤ ∑ i, 60 * M i := by
    simp only [mul_sum]
    rw [transposeSum G (fun i j => z i * M j)]
    apply sum_le_sum
    intro j _
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ (hz j)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [show 3 * (∑ i, z i) * (∑ j, w j) = (∑ i, z i)*(3*∑ j, w j) by ring]
  have p := a.trans (Nat.add_le_add_left b _)
  simp only [M,mass,mul_sum] at p
  convert p using 2
  · simp only [mul_sum]
  · apply sum_congr rfl
    intro g _
    exact sum_congr rfl fun j _ => by ring
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring

lemma Cap.total (hz : Cap G z) (hx : ∀ i ∉ X, z i = 0) :
    ∑ i, z i ≤ 60*gammaSet G X := by
  obtain ⟨A,ha,e⟩ := exists_min_cover G X
  have b : ∑ i, z i = ∑ i ∈ closedNbhdSet G A, z i :=
    (sum_subset (subset_univ _) (fun i _ hi => hx i fun hi' => hi (ha hi'))).symm
  rw [b,← e,mul_comm,← smul_eq_mul,← sum_const]
  clear b ha e
  unfold closedNbhdSet
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have h := sum_union_inter (s₁ := closedNbhd G i) (s₂ := A.biUnion (closedNbhd G)) (f := z)
    have := hz i
    omega

theorem TightThree.curve (h : TightThree G H F X Y)
    (hz : Cap G z) (hw : Cap H w) (hx : ∀ i ∉ X, z i = 0) (hy : ∀ j ∉ Y, w j = 0) :
    4 * (∑ i, z i) * (∑ j, w j) ≤
      60 * gammaSet G X * (∑ j, w j) + 60 * gammaSet H Y * (∑ i, z i) := by
  have a := h.retained hz hw
  have b := h.rect.arms hz hw hx hy
  have e : (∑ x, F x * ((60-z x.1)*(60-w x.2))) +
      (∑ x, F x * (60 * (z x.1 + w x.2))) =
      3600 * (∑ x, F x) + ∑ x, F x * (z x.1*w x.2) := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have hz' := Nat.sub_add_cancel (hz.le x.1)
    have hw' := Nat.sub_add_cancel (hw.le x.2)
    generalize 60-z x.1 = s at *
    generalize 60-w x.2 = t at *
    rw [← mul_add,mul_comm 3600,← mul_add]
    apply congrArg
    have k : (s+z x.1)*(t+w x.2) = 3600 := by rw [hz',hw']
    nlinarith [congrArg (fun q => q*w x.2) hz',congrArg (fun q => q*z x.1) hw']
  have pos (m n u v : ℕ) (hu : u ≤ m) (hv : v ≤ n) :
      m*n+u*v = (m-u)*(n-v)+m*v+n*u := by
    have l := Nat.sub_add_cancel hu
    have r := Nat.sub_add_cancel hv
    generalize m-u = a at *
    generalize n-v = b at *
    rw [← l,← r]
    ring
  linarith only [a,b,e,pos _ _ _ _ (hz.total hx) (hw.total hy)]

theorem RectThree.flip (hf : RectThree G H F X Y) :
    RectThree H G (fun x => F x.swap) Y X := by
  intro h hh g hg
  have a := hf g hg h hh
  rw [← add_sum_erase _ _ (self_mem_closedNbhd H h)] at a
  rw [← add_sum_erase _ _ (self_mem_closedNbhd G g)]
  simp only [Prod.swap_prod_mk]
  omega

theorem TightThree.flip (h : TightThree G H F X Y) :
    TightThree H G (fun x => F x.swap) Y X := by
  refine ⟨h.rect.flip,?_,?_⟩
  · rw [totalFlip,mul_comm]
    exact h.short
  intro A B M hm
  have hh := h.worst _ _ _ hm.flip
  rw [totalFlip,mul_comm (gammaSet G B),mul_comm (gammaSet G X)] at hh
  rw [totalFlip]
  exact hh

/-- It suffices to eliminate maximum-deficit rectangles. -/
theorem three_of_no_tight (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (closed : ∀ F X Y, ¬ TightThree G H F X Y) (k : ℕ) (hk : 3 ≤ k) :
    gamma G * gamma H ≤ gamma_k (G □ H) k := by
  obtain ⟨F,hf,_,he⟩ := attain (G □ H) k
  rw [← he]
  have a : Star G H 3 F := fun g h => hk.trans (toStar G H hf g h)
  by_contra! hn
  obtain ⟨X,Y,M,h⟩ := tightThreeExists (a.rectThree (X := univ) (Y := univ)) hn
  exact closed M X Y h
end
end Vizing
