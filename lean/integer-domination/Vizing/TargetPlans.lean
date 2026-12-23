module
public import Vizing.TargetPrices

/-! Turning local real inequalities into feedback and residual stages. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 3000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {X : Finset V} {Y : Finset W}
variable {L R C e : ℝ}

def twoRate (L R t p : ℝ) := L*t+(R-L)*p

def rowRate (H : SimpleGraph W) [DecidableRel H.Adj] (Y : Finset W)
    (F : V × W → ℕ) (L R : ℝ) (i : V) :=
  twoRate L R (axisMass H Y F i) (axisProfit H Y F i)

lemma rowRate_open (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] (Y : Finset W) (F : V × W → ℕ) (L R : ℝ) (i : V) :
    openRate G (rowRate H Y F L R) i =
    twoRate L R (openRate G (axisMass H Y F) i) (openRate G (axisProfit H Y F) i) := by
  simp only [openRate,rowRate,twoRate,sum_add_distrib,← mul_sum]

omit [Fintype V] [DecidableEq V] in
lemma twoRateBounds (H : SimpleGraph W) [DecidableRel H.Adj] (Y : Finset W) (F : V × W → ℕ)
    (hL : 0 ≤ L) (hR : L ≤ R) (i : V) :
    0 ≤ rowRate H Y F L R i ∧ 1-exp (-rowRate H Y F L R i) ≤ R*axisMass H Y F i := by
  obtain ⟨hp,ht⟩ := axisBounds H Y F i
  have hm := hp.trans ht
  have h := sub_nonneg.mpr hR
  unfold rowRate twoRate
  refine ⟨by positivity,?_⟩
  have a := add_one_le_exp (-(L*axisMass H Y F i+(R-L)*axisProfit H Y F i))
  linarith only [a,mul_le_mul_of_nonneg_left ht h]

def PlainAt (L R t p b q d : ℝ) :=
  1-exp (-twoRate L R t p)+exp (-(twoRate L R t p+twoRate L R b q-d))

def PairTest (x y L R C e : ℝ) : Prop :=
  0 < L ∧ L ≤ R ∧ R ≤ C ∧ 0 ≤ e ∧
  ∀ t p b q : ℝ, RowBounds x y t p b q →
    C*t+e < PlainAt L R t p b q 0 →
    let r := twoRate L R t p
    let o := twoRate L R b q
    let w := exp (-(r+o))
    w ≤ 0.5 ∧ 1-exp (-r)+0.19 ≤ C*t+e ∧ 1-exp (-r)+0.71*w+0.055 ≤ C*t+e ∧
    ∃ d : ℝ, 0 ≤ d ∧ 1-exp (-max 0 (r-d))+exp (-(max 0 (r-d)+o)) ≤ C*t+e ∧
      ∀ a j u v, RowBounds x y a j u v → a-j ≤ b-q → PlainAt L R a j u v d ≤ C*a+e

theorem TightThree.pairFeedback (h : TightThree G H F X Y)
    (test : PairTest (ratio60 H Y) (ratio2 H Y) L R C e) :
    TargetFeedback G X (1-C) e := by
  obtain ⟨hL,hR,hC,he,price⟩ := test
  let t := axisMass H Y F
  let p := axisProfit H Y F
  let r := rowRate H Y F L R
  intro A
  let U := missedTargets G X A
  let budget := fun i => C*t i + if i ∈ U then e else 0
  have tot : ∑ i, budget i < C*gammaSet G X + e*U.card := by
    have sm : ∑ i, t i < gammaSet G X := h.sumMass
    have c : 0 < C := by linarith
    simp only [budget,sum_add_distrib,← mul_sum,← sum_filter,
      show univ.filter (· ∈ U) = U by ext; simp,sum_const,nsmul_eq_mul]
    linarith only [mul_lt_mul_of_pos_left sm c]
  have sel (i) : 1-exp (-r i) ≤ budget i := by
    have ht : 0 ≤ t i := by unfold t axisMass; positivity
    apply (twoRateBounds H Y F hL.le hR i).2.trans
    unfold budget
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hC ht) (by split <;> linarith)
  apply CoversAtCost.full (B := C*gammaSet G X + e*U.card)
    (A := A) (X := X) _ (by unfold U missedTargets; linarith)
  apply pairCover G U r budget tot (fun i => (twoRateBounds H Y F hL.le hR i).1) sel
  intro i hi
  have ix := (mem_sdiff.mp hi).1
  simp only [budget,hi,ite_true,missedBy_eq,r,rowRate_open]
  intro costly
  obtain ⟨v1,v2,v3,d,hd,own,nb⟩ := price _ _ _ _ (h.rowBounds ix)
    (by unfold PlainAt; rw [sub_zero]; exact costly)
  refine ⟨v1,v2,v3,d,hd,own,?_⟩
  intro j hj ju
  have jx := (mem_sdiff.mp ju).1
  rw [ite_eq_left ju]
  exact nb _ _ _ _ (h.rowBounds jx)
    (axisThreshold G H Y F hj)

/-- Simultaneously certify a feedback pass with miss fee j and a stage
with residual coefficient k. Taking d = 0 permits plain single corrections. -/
structure BlockTest (x y a e L R C h D l d b cut j k : ℝ) : Prop where
  pos : 0 < L
  rates : L ≤ R
  fee : 0 ≤ h
  price : R+h ≤ C
  floor : l ≤ y
  limit : C ≤ D+h*(3*l-1)/2
  trim : 0 ≤ d
  center : b < 1
  light : 0 ≤ j
  penalty : 0 ≤ k
  miss : 0 ≤ e
  rows : ∀ t p B Q : ℝ, RowBounds x y t p B Q → 3*a ≤ 3*t-2*p+e*B →
    let r := twoRate L R t p
    let o := twoRate L R B Q
    let w := exp (-(r+o-9*d))
    (t < cut → 1-exp (-r)+w ≤ C*t-h*p+j ∧ 1-exp (-r)+k*t*w ≤ C*t-h*p) ∧
    (cut ≤ t → TenPrice r o (C*t-h*p) d b)

variable {a h D l d b cut j k : ℝ}

theorem TightThree.blockPass (hf : TightThree G H F X Y)
    (fd : TargetFeedback H Y a e)
    (test : BlockTest (ratio60 H Y) (ratio2 H Y) a e L R C h D l d b cut j k) :
    TargetFeedback G X (1-D) j ∧ TargetStage G H F X Y D k := by
  let t := axisMass H Y F
  let p := axisProfit H Y F
  let r := rowRate H Y F L R
  let c := fun i => C*t i-h*p i
  have tot : ∑ i, c i < D*gammaSet G X :=
    hf.sumBudget (by linarith [test.pos,test.rates,test.price,test.fee]) test.fee test.floor test.limit
  have nn (i) : 0 ≤ r i := (twoRateBounds H Y F test.pos.le test.rates i).1
  have sel (i) : 1-exp (-r i) ≤ c i := by
    have bp : 0 ≤ p i ∧ p i ≤ t i := axisBounds H Y F i
    have bt := bp.1.trans bp.2
    have s : 1-exp (-r i) ≤ R*t i := (twoRateBounds H Y F test.pos.le test.rates i).2
    unfold c
    linarith only [s,mul_le_mul_of_nonneg_right test.price bt,
      mul_le_mul_of_nonneg_left bp.2 test.fee]
  have row (i) (hi : i ∈ X) :
      (t i < cut → 1-exp (-r i)+exp (-(r i+openRate G r i-9*d)) ≤ c i+j ∧
        1-exp (-r i)+k*t i*exp (-(r i+openRate G r i-9*d)) ≤ c i) ∧
      (cut ≤ t i → TenPrice (r i) (openRate G r i) (c i) d b) := by
    simp only [r,rowRate_open]
    exact test.rows _ _ _ _ (hf.rowBounds hi) (hf.rowFeedback hi test.miss fd)
  constructor
  · intro A
    let U := missedTargets G X A
    let M := U.filter fun i => t i < cut
    let v := fun i => c i + if i ∈ M then j else 0
    have sum : ∑ i, v i < D*gammaSet G X+j*U.card := by
      have hc : (M.card:ℝ) ≤ U.card := by exact_mod_cast card_le_card (show M ⊆ U from filter_subset _ _)
      simp only [v,sum_add_distrib,← sum_filter,show univ.filter (· ∈ M) = M by ext; simp,
        sum_const,nsmul_eq_mul]
      linarith only [tot,mul_le_mul_of_nonneg_left hc test.light]
    apply CoversAtCost.full (B := D*gammaSet G X+j*U.card)
      (A := A) (X := X) _ (by unfold U missedTargets; linarith)
    apply tenCover G U M (filter_subset _ _) r _ v test.trim test.center sum nn
    · intro i
      exact (sel i).trans (le_add_of_nonneg_right (by split <;> first | exact test.light | exact le_rfl))
    · intro i hi
      obtain ⟨iu,it⟩ := mem_filter.mp hi
      simp only [v,hi,ite_true,one_mul]
      exact ⟨by norm_num,((row i (mem_sdiff.mp iu).1).1 it).1⟩
    · intro i hi
      obtain ⟨iu,im⟩ := mem_sdiff.mp hi
      simp only [v,im,ite_false,add_zero]
      exact (row i (mem_sdiff.mp iu).1).2 (le_of_not_gt fun a => im (mem_filter.mpr ⟨iu,a⟩))
  · apply CoversAtCost.stage _ hf.pos.2 test.penalty
    let M := X.filter fun i => t i < cut
    apply tenCover G X M (filter_subset _ _) r _ c test.trim test.center tot nn sel
    · intro i hi
      obtain ⟨ix,it⟩ := mem_filter.mp hi
      have nn' : 0 ≤ t i := (axisBounds H Y F i).1.trans (axisBounds H Y F i).2
      exact ⟨mul_nonneg test.penalty nn',((row i ix).1 it).2⟩
    · intro i hi
      obtain ⟨ix,im⟩ := mem_sdiff.mp hi
      exact (row i ix).2 (le_of_not_gt fun a => im (mem_filter.mpr ⟨ix,a⟩))

/-- A usual residual stage without any common-center corrections. -/
def ReturnTest (x y a e L R C k : ℝ) : Prop :=
  0 < L ∧ L ≤ R ∧ R ≤ C ∧ 0 ≤ e ∧ 0 < k ∧
  ∀ t p B Q : ℝ, RowBounds x y t p B Q → 3*a ≤ 3*t-2*p+e*B →
    let r := twoRate L R t p
    let o := twoRate L R B Q
    1-exp (-r)+min 1 (k*t)*exp (-(r+o)) ≤ C*t

lemma ReturnTest.block {x y : ℝ} (test : ReturnTest x y a e L R C k) :
    BlockTest x y a e L R C 0 C y 0 0 (1/k) 1 k := by
  obtain ⟨hl,hr,hc,he,hk,price⟩ := test
  refine ⟨hl,hr,by norm_num,by linarith,le_rfl,by simp,le_rfl,by norm_num,
    by norm_num,hk.le,he,?_⟩
  intro t p B Q info layer
  have h := price _ _ _ _ info layer
  dsimp at h ⊢
  simp only [mul_zero,zero_mul,sub_zero]
  constructor
  · intro ht
    rw [min_eq_right (show k*t ≤ 1 by rw [mul_comm]; exact ((lt_div_iff₀ hk).mp ht).le)] at h
    refine ⟨?_,h⟩
    obtain ⟨hp,pt,_,hq,qb,_⟩ := info
    have e1 := sub_nonneg.mpr hr
    have e2 := hp.trans pt
    have e3 := hq.trans qb
    have s : 1-exp (-twoRate L R t p) ≤ C*t := by
      have m := add_one_le_exp (-twoRate L R t p)
      unfold twoRate at *
      linarith only [m,mul_le_mul_of_nonneg_left pt e1,mul_le_mul_of_nonneg_right hc e2]
    exact add_le_add s (exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold twoRate; positivity)))
  · intro ht
    have z := (div_le_iff₀ hk).mp ht
    rw [min_eq_left (show 1 ≤ k*t by linarith),one_mul] at h
    exact Or.inl (by simpa using h)

/-- The three successive passes used above the symmetric window. -/
def ThreePass (x u y v : ℝ) : Prop :=
  ∃ L R C e M S A h D l d b z j k L' R' C' k',
    PairTest y v L R C e ∧
    BlockTest x u (1-C) e M S A h D l d b z j k ∧
    ReturnTest y v (1-D) j L' R' C' k' ∧
    D < 1 ∧ C' < 1 ∧ 0 < k ∧ 1 ≤ k'*(1-D) ∧ 1 ≤ k*(1-C')

theorem TightThree.noThreePass (hf : TightThree G H F X Y)
    (plan : ThreePass (ratio60 G X) (ratio2 G X) (ratio60 H Y) (ratio2 H Y)) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pair,block,last,dl,cl,kp,one,two⟩ := plan
  have first := hf.pairFeedback pair
  obtain ⟨second,right⟩ := hf.flip.blockPass first block
  have left := (hf.blockPass second last.block).2
  exact hf.rect.impossible hf.pos.1 hf.pos.2 cl dl last.2.2.2.2.1 kp one two left right

def ParallelPass (x u y v : ℝ) : Prop :=
  ∃ L R C e M S A j L' R' C' k' M' S' A' k,
    PairTest y v L R C e ∧ PairTest x u M S A j ∧
    ReturnTest y v (1-A) j L' R' C' k' ∧ ReturnTest x u (1-C) e M' S' A' k ∧
    C' < 1 ∧ A' < 1 ∧ 1 ≤ k'*(1-A') ∧ 1 ≤ k*(1-C')

theorem TightThree.noParallelPass (hf : TightThree G H F X Y)
    (plan : ParallelPass (ratio60 G X) (ratio2 G X) (ratio60 H Y) (ratio2 H Y)) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,q,r,s,cl,al,one,two⟩ := plan
  have left := (hf.blockPass (hf.flip.pairFeedback q) r.block).2
  have right := (hf.flip.blockPass (hf.pairFeedback p) s.block).2
  exact hf.rect.impossible hf.pos.1 hf.pos.2 cl al r.2.2.2.2.1 s.2.2.2.2.1 one two left right

/-- Separates low-ratio solo coverage from the two sets of purely real price tests. -/
theorem three_of_prices (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (small : ∀ F X Y, TightThree G H F X Y → 0.381 < ratio60 H Y)
    (small' : ∀ F X Y, TightThree H G F Y X → 0.381 < ratio60 G X)
    (square : ∀ x u y v : ℝ, 0 ≤ u → u ≤ x → 0 ≤ v → v ≤ y →
      0.381 < y → y ≤ x → x ≤ 0.51 → ParallelPass x u y v)
    (bands : ∀ x u y v : ℝ, 0 ≤ u → u ≤ x → 0 ≤ v → v ≤ y →
      0.381 < y → y ≤ x → 0.51 < x → 4*x*y ≤ x+y → ThreePass x u y v)
    (k : ℕ) (hk : 3 ≤ k) : gamma G * gamma H ≤ gamma_k (G □ H) k := by
  apply three_of_no_tight G H _ k hk
  intro F X Y h
  obtain ⟨a,b,_,g⟩ := h.ratios
  obtain ⟨c,d,_,i⟩ := h.flip.ratios
  rcases le_total (ratio60 H Y) (ratio60 G X) with l|l
  · rcases le_or_gt (ratio60 G X) 0.51 with t|t
    · exact h.noParallelPass (square _ _ _ _ a b c d (small F X Y h) l t)
    exact h.noThreePass (bands _ _ _ _ a b c d (small F X Y h) l t g)
  rcases le_or_gt (ratio60 H Y) 0.51 with t|t
  · exact h.flip.noParallelPass (square _ _ _ _ c d a b (small' _ X Y h.flip) l t)
  exact h.flip.noThreePass (bands _ _ _ _ c d a b (small' _ X Y h.flip) l t i)
end
end Vizing
