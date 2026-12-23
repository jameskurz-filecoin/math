module
public import Vizing.TrimGroups
public import Vizing.RectLayer

/-! Packing ratios, normalized masses, and their linear constraints
on target rectangles. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 3000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {X : Finset V} {Y : Finset W}

def capMax (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℕ :=
  sSup {n | ∃ z, Cap G z ∧ (∀ i ∉ X, z i = 0) ∧ ∑ i, z i = n}

lemma capMax_spec (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (∃ z, Cap G z ∧ (∀ i ∉ X, z i = 0) ∧ ∑ i, z i = capMax G X) ∧
    (∀ z, Cap G z → (∀ i ∉ X, z i = 0) → ∑ i, z i ≤ capMax G X) ∧
    capMax G X ≤ 60*gammaSet G X := by
  let D := {n | ∃ z, Cap G z ∧ (∀ i ∉ X, z i = 0) ∧ ∑ i, z i = n}
  have bd : BddAbove D := by
    refine ⟨60*gammaSet G X,?_⟩
    rintro _ ⟨z,hz,hx,rfl⟩
    exact hz.total hx
  have ne : D.Nonempty := ⟨0,fun _ => 0,fun _ => by simp,by simp,by simp⟩
  have mem : capMax G X ∈ D := Nat.sSup_mem ne bd
  refine ⟨mem,fun z h j => le_csSup (s := D) bd ⟨z,h,j,rfl⟩,?_⟩
  obtain ⟨z,h,k,e⟩ := mem
  rw [← e]
  exact h.total k

lemma capMax_two (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    30 * rho2Set G X ≤ capMax G X := by
  obtain ⟨w,hw,e⟩ := twoMax G X
  rw [← e,mul_sum]
  apply (capMax_spec G X).2.1
  · intro v
    rw [← mul_sum]
    have := hw.1 v
    omega
  · intro v hv
    simp [hw.2 v hv]

lemma boundSparseOn {T : Finset V} {k : ℕ} (s : T ⊆ X) (a : Sparse G T k)
    {c : ℕ} (e : c*k = 60) : c*T.card ≤ capMax G X := by
  let z (i : V) := if i ∈ T then c else 0
  have hz : Cap G z := by
    intro i
    unfold z
    rw [← sum_filter,show (closedNbhd G i).filter (· ∈ T) = closedNbhd G i ∩ T by ext; simp,
        sum_const,smul_eq_mul,mul_comm]
    exact (Nat.mul_le_mul_left c (a i)).trans e.le
  have hs : ∀ i ∉ X, z i = 0 := fun i hi => ite_eq_right (fun h => hi (s h))
  simpa [z,← sum_filter,mul_comm] using (capMax_spec G X).2.1 z hz hs

lemma targetLayer (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    {T : Finset V} (s : T ⊆ X) :
    let g := gammaSet G T
    let n := T.card
    let c := capMax G X
    let u := rho2Set G X
    g ≤ n ∧ 4*g ≤ 2*n+u ∧ 3*g ≤ n+u ∧
    720*g ≤ 180*n+11*c ∧ 3600*g ≤ 720*n+67*c ∧
    3600*g ≤ 600*n+77*c ∧ 25200*g ≤ 3600*n+599*c := by
  have a3 (S : Finset V) (h : S ⊆ X) :
      3*gammaSet G S ≤ S.card + rho2Set G X :=
    (three_mul_gammaSet_le G S).trans (Nat.add_le_add_left (rho2Set_mono G h) _)
  have a4 (S : Finset V) (h : S ⊆ X) :
      720*gammaSet G S ≤ 180*S.card + 11*capMax G X := by
    obtain ⟨D,ds,d,e⟩ := peel G 3 S
    have sub := ds.trans h
    linarith only [e,boundSparseOn sub d (by decide : 20*3=60),a3 D sub,capMax_two G X]
  have a5 (S : Finset V) (h : S ⊆ X) :
      3600*gammaSet G S ≤ 720*S.card + 67*capMax G X := by
    obtain ⟨D,ds,d,e⟩ := peel G 4 S
    have sub := ds.trans h
    linarith only [e,boundSparseOn sub d (by decide : 15*4=60),a4 D sub]
  have a6 (S : Finset V) (h : S ⊆ X) :
      3600*gammaSet G S ≤ 600*S.card + 77*capMax G X := by
    obtain ⟨D,ds,d,e⟩ := peel G 5 S
    have sub := ds.trans h
    linarith only [e,boundSparseOn sub d (by decide : 12*5=60),a5 D sub]
  have h1 := gammaSet_le_card (covers_self G T)
  refine ⟨h1,by linarith only [a3 T s,h1],a3 T s,a4 T s,a5 T s,a6 T s,?_⟩
  obtain ⟨D,ds,d,e⟩ := peel G 6 T
  have sub := ds.trans s
  linarith only [e,boundSparseOn sub d (by decide : 10*6=60),a6 D sub]

def bestOn (H : SimpleGraph W) [DecidableRel H.Adj] (Y : Finset W)
    (F : V × W → ℕ) (i : V) : ℕ :=
  sSup {p | ∃ w, IsTwoPackingOn H Y w ∧ ∑ h, w h * F (i,h) = p}

omit [Fintype V] [DecidableEq V] in
lemma bestOn_spec (H : SimpleGraph W) [DecidableRel H.Adj] (Y : Finset W)
    (F : V × W → ℕ) (i : V) :
    (∃ w, IsTwoPackingOn H Y w ∧ ∑ h, w h * F (i,h) = bestOn H Y F i) ∧
    (∀ w, IsTwoPackingOn H Y w → ∑ h, w h * F (i,h) ≤ bestOn H Y F i) ∧
    bestOn H Y F i ≤ 2 * mass F i := by
  let D := {p | ∃ w, IsTwoPackingOn H Y w ∧ ∑ h, w h * F (i,h) = p}
  have ne : D.Nonempty := ⟨0,fun _ => 0,⟨fun _ => by simp,by simp⟩,by simp⟩
  have bd : ∀ p ∈ D, p ≤ 2 * mass F i := by
    rintro _ ⟨z,h,rfl⟩
    rw [mass,mul_sum]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (h.1.le_two j)
  have a : bestOn H Y F i ∈ D := Nat.sSup_mem ne ⟨_,bd⟩
  exact ⟨a,fun w hw => le_csSup (s := D) ⟨_,bd⟩ ⟨w,hw,rfl⟩,bd _ a⟩

def ratio60 (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℝ :=
  (capMax G X:ℝ)/(60*gammaSet G X)

def ratio2 (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℝ :=
  (rho2Set G X:ℝ)/(2*gammaSet G X)

def axisMass (H : SimpleGraph W) [DecidableRel H.Adj] (Y : Finset W)
    (F : V × W → ℕ) (i : V) : ℝ := (mass F i:ℝ)/gammaSet H Y

def axisProfit (H : SimpleGraph W) [DecidableRel H.Adj] (Y : Finset W)
    (F : V × W → ℕ) (i : V) : ℝ := (bestOn H Y F i:ℝ)/(2*gammaSet H Y)

def TargetFeedback (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (a e : ℝ) :=
  ∀ S : Finset V, a*gammaSet G X ≤ S.card + e*(missedTargets G X S).card

def RowBounds (x y t p b q : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ t ∧ t ≤ 1 ∧ 0 ≤ q ∧ q ≤ b ∧
  9*(1-t) ≤ b+2*q ∧ 27*(1-t)+18*p ≤ 7*b+2*q ∧
  3*x ≤ t+b ∧ 9*x ≤ 3*t+b+2*q ∧ 3*y ≤ t+q ∧
  3 ≤ 3*t-2*p+b ∧ 6-3*y ≤ 2*(3*t-2*p)+b ∧
  9-6*y ≤ 3*(3*t-2*p)+b ∧
  12-11*x ≤ 4*(3*t-2*p)+b ∧ 15-67/4*x ≤ 5*(3*t-2*p)+b ∧
  18-231/10*x ≤ 6*(3*t-2*p)+b ∧ 21-599/20*x ≤ 7*(3*t-2*p)+b

lemma TightThree.pos (h : TightThree G H F X Y) : 0 < gammaSet G X ∧ 0 < gammaSet H Y :=
  by have a := h.short; exact ⟨Nat.pos_of_ne_zero (by intro e; simp [e] at a), Nat.pos_of_ne_zero (by intro e; simp [e] at a)⟩

lemma TightThree.rowBounds (h : TightThree G H F X Y) {i : V} (hi : i ∈ X) :
    RowBounds (ratio60 H Y) (ratio2 H Y) (axisMass H Y F i) (axisProfit H Y F i)
      (openRate G (axisMass H Y F) i) (openRate G (axisProfit H Y F) i) := by
  have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast h.pos.2
  let N := (closedNbhd G i).erase i
  have opt (u : V) := (bestOn_spec H Y F u).2.1
  have bound (u : V) := (bestOn_spec H Y F u).2.2
  obtain ⟨w,hw,eq⟩ := (bestOn_spec H Y F i).1
  have b := h.rect.openProfit opt hi
  rw [sum_add_distrib] at b
  have c := h.rect.nestedOpenProfit hw.1 opt hi
  rw [eq] at c
  obtain ⟨z,hz,hs,hz'⟩ := (capMax_spec H Y).1
  have d := h.rect.roundedFloor opt hz hs hi
  rw [hz',sum_add_distrib] at d
  obtain ⟨v,hv,ev⟩ := twoMax H Y
  have e := h.rect.profitFloor opt hv hi
  rw [ev] at e
  have hp := bound i
  have hb := sum_le_sum (s := N) (fun u _ => bound u)
  rw [← mul_sum] at hb
  have ht := h.rowCap i
  have layer (j k f a : ℕ) (hs : ∀ C : Finset W,
      a ≤ j*C.card + k*(missedTargets H Y C).card + f) :
      3*a+j*bestOn H Y F i ≤
        3*j*mass F i+k*(∑ u ∈ N, mass F u)+3*f := by
    have q := h.rect.nestedLayer hw.1 hi (A := a-f) (j := j) (d := k) (fun C => by
      have := hs C
      omega)
    rw [eq] at q
    unfold N
    omega
  have l (C : Finset W) := targetLayer H Y (show missedTargets H Y C ⊆ Y from sdiff_subset)
  have a1 := layer 1 1 0 (gammaSet H Y) (fun C => by
    linarith only [extendTargetCard H Y C,(l C).1])
  have a2 := layer 4 2 (rho2Set H Y) (4*gammaSet H Y) (fun C => by
    linarith only [extendTargetCard H Y C,(l C).2.1])
  have a3 := layer 3 1 (rho2Set H Y) (3*gammaSet H Y) (fun C => by
    linarith only [extendTargetCard H Y C,(l C).2.2.1])
  have a4 := layer 720 180 (11*capMax H Y) (720*gammaSet H Y) (fun C => by
    linarith only [extendTargetCard H Y C,(l C).2.2.2.1])
  have a5 := layer 3600 720 (67*capMax H Y) (3600*gammaSet H Y) (fun C => by
    linarith only [extendTargetCard H Y C,(l C).2.2.2.2.1])
  have a6 := layer 3600 600 (77*capMax H Y) (3600*gammaSet H Y) (fun C => by
    linarith only [extendTargetCard H Y C,(l C).2.2.2.2.2.1])
  have a7 := layer 25200 3600 (599*capMax H Y) (25200*gammaSet H Y) (fun C => by
    linarith only [extendTargetCard H Y C,(l C).2.2.2.2.2.2])
  unfold N at *
  rify at b c d e hp hb ht a1 a2 a3 a4 a5 a6 a7
  unfold RowBounds ratio60 ratio2 openRate axisProfit axisMass
  simp only [← sum_div]
  split_ands
  · positivity
  · field_simp; linarith only [hp]
  · field_simp; linarith only [ht]
  · positivity
  · field_simp; linarith only [hb]
  · field_simp; linarith only [b]
  · field_simp; linarith only [c]
  · field_simp; linarith only [d,hb]
  · field_simp; linarith only [d]
  · field_simp; linarith only [e]
  · field_simp; linarith only [a1]
  · field_simp; linarith only [a2]
  · field_simp; linarith only [a3]
  · field_simp; linarith only [a4]
  · field_simp; linarith only [a5]
  · field_simp; linarith only [a6]
  · field_simp; linarith only [a7]

lemma TightThree.rowFeedback (h : TightThree G H F X Y) {i : V} (hi : i ∈ X)
    {a e : ℝ} (he : 0 ≤ e) (fd : TargetFeedback H Y a e) :
    3*a ≤ 3*axisMass H Y F i-2*axisProfit H Y F i+e*openRate G (axisMass H Y F) i := by
  obtain ⟨w,hw,eq⟩ := (bestOn_spec H Y F i).1
  have m := rectCount h.rect hw.1 hi
  have c := nestedBudget F hw.1 i
  rw [eq] at c
  rify at c m
  have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast h.pos.2
  unfold axisMass axisProfit openRate
  simp only [← sum_div]
  field_simp
  linarith only [c,mul_le_mul_of_nonneg_left m he,fd (supp F i),
    fd (cutCols F (fun h => w h / 2) i),fd (cutCols F w i)]

lemma TightThree.sumMass (h : TightThree G H F X Y) :
    ∑ i, axisMass H Y F i < gammaSet G X := by
  have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast h.pos.2
  unfold axisMass mass
  rw [← sum_div,div_lt_iff₀ pn]
  have a := h.short
  rw [Fintype.sum_prod_type] at a
  exact_mod_cast a

lemma TightThree.sumProfit (h : TightThree G H F X Y) :
    (3*ratio2 H Y-1)/2 * gammaSet G X ≤ ∑ i, axisProfit H Y F i := by
  have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast h.pos.2
  obtain ⟨w,hw,e⟩ := twoMax H Y
  have a := h.rect.flip.profitBonus (P' := bestOn H Y F) hw
    (fun i => (bestOn_spec H Y F i).2.1 w hw)
  rw [totalFlip,e] at a
  have c := h.short
  rify at a c
  unfold ratio2 axisProfit
  rw [← sum_div]
  field_simp
  linarith

lemma TightThree.sumBudget (h : TightThree G H F X Y)
    {C b D l : ℝ} (hc : 0 < C) (hb : 0 ≤ b) (hl : l ≤ ratio2 H Y)
    (hd : C ≤ D+b*(3*l-1)/2) :
    (∑ i, (C*axisMass H Y F i - b*axisProfit H Y F i)) < D*gammaSet G X := by
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  have g := Nat.cast_nonneg (α := ℝ) (gammaSet G X)
  linarith only [mul_lt_mul_of_pos_left h.sumMass hc,mul_le_mul_of_nonneg_right hd g,
    mul_le_mul_of_nonneg_left h.sumProfit hb,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hb) g]

omit [Fintype V] [DecidableEq V] in
lemma axisBounds (H : SimpleGraph W) [DecidableRel H.Adj] (Y : Finset W)
    (F : V × W → ℕ) (i : V) : 0 ≤ axisProfit H Y F i ∧ axisProfit H Y F i ≤ axisMass H Y F i := by
  unfold axisMass axisProfit
  refine ⟨by positivity,?_⟩
  by_cases h : gammaSet H Y = 0
  · simp [h]
  have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast Nat.pos_of_ne_zero h
  have a := (bestOn_spec H Y F i).2.2
  rify at a
  field_simp
  linarith

lemma axisThreshold (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] (Y : Finset W) (F : V × W → ℕ)
    {i j : V} (hj : j ∈ (closedNbhd G i).erase i) :
    axisMass H Y F j - axisProfit H Y F j ≤
      openRate G (axisMass H Y F) i - openRate G (axisProfit H Y F) i := by
  unfold openRate axisMass axisProfit
  simp only [← sum_div]
  by_cases h : gammaSet H Y = 0
  · simp [h]
  have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast Nat.pos_of_ne_zero h
  have a := profitThreshold (P := bestOn H Y F) (F := F)
    (fun i => (bestOn_spec H Y F i).2.2) hj
  rify at a
  field_simp
  linarith

lemma TightThree.ratios (h : TightThree G H F X Y) :
    0 ≤ ratio2 G X ∧ ratio2 G X ≤ ratio60 G X ∧ ratio60 G X ≤ 1 ∧
    4*ratio60 G X*ratio60 H Y ≤ ratio60 G X+ratio60 H Y := by
  obtain ⟨⟨z,hz,hx,ez⟩,_,m⟩ := capMax_spec G X
  obtain ⟨⟨w,hw,hy,ew⟩,_,_⟩ := capMax_spec H Y
  have a := h.curve hz hw hx hy
  rw [ez,ew] at a
  have u := capMax_two G X
  have pm : (0:ℝ) < gammaSet G X := by exact_mod_cast h.pos.1
  have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast h.pos.2
  rify at a u m
  unfold ratio2 ratio60
  refine ⟨by positivity,?_,?_,?_⟩ <;> field_simp <;> linarith
end
end Vizing
