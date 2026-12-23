module
public import Vizing.PackedLayer
public import Vizing.PackedPrice

/-! Exact demand three in the symmetric packing window. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 4000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ}

def Window (G : SimpleGraph V) [DecidableRel G.Adj] :=
  Bound G 510 ∧ ∃ w, Cap G w ∧ 27 * gamma G ≤ ∑ h, w h

def profit (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ) (g : V) :=
  sSup {z : ℕ | ∃ w, IsTwoPacking H w ∧ ∑ h, w h * F (g,h) = z}

omit [Fintype V] [DecidableEq V] in
lemma profitFacts (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ) (g : V) :
    (∃ w, IsTwoPacking H w ∧ ∑ h, w h * F (g,h) = profit H F g) ∧
    (∀ w, IsTwoPacking H w → ∑ h, w h * F (g,h) ≤ profit H F g) ∧
    profit H F g ≤ 2*mass F g := by
  let A := {z : ℕ | ∃ w, IsTwoPacking H w ∧ ∑ h, w h * F (g,h) = z}
  have ne : A.Nonempty := ⟨0,fun _ => 0,fun _ => by simp,by simp⟩
  have bd : ∀ z ∈ A, z ≤ 2*mass F g := by
    rintro _ ⟨w,hw,rfl⟩
    rw [mass,mul_sum]
    exact sum_le_sum fun h _ => Nat.mul_le_mul_right _ (hw.le_two h)
  have best : profit H F g ∈ A := Nat.sSup_mem ne ⟨_,bd⟩
  exact ⟨best,fun w hw => le_csSup (s := A) ⟨_,bd⟩ ⟨w,hw,rfl⟩,bd _ best⟩

private lemma floor3 (hf : Star G H 3 F) (hh : Window H) (g : V) :
    81 * gamma H ≤ 60 * ∑ u ∈ closedNbhd G g, mass F u := by
  obtain ⟨w,hw,lo⟩ := hh.2
  have aux (u : V) : ∑ v, w v * (∑ y ∈ closedNbhd H v, F (u,y)) ≤
      60 * mass F u := by
    simp only [mass,mul_sum]
    rw [transposeSum H (fun v y => w v * F (u,y))]
    apply sum_le_sum
    intro y _
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ (hw y)
  calc
    _ ≤ (∑ h, w h)*3 := by omega
    _ ≤ ∑ h, w h * (∑ u ∈ closedNbhd G g, ∑ y ∈ closedNbhd H h, F (u,y)) := by
      rw [sum_mul]
      apply sum_le_sum
      intro h _
      apply Nat.mul_le_mul_left
      apply (hf g h).trans
      rw [sum_product]
      exact sum_le_sum fun u _ => sum_le_sum fun y _ => by split <;> simp
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun u _ => by simpa only [mul_sum] using aux u

def spend (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ) (L E : ℝ) (i : V) :=
  L * frac H (mass F i) + E * (frac H (profit H F i)/2)

private lemma packedInfo (hf : Star G H 3 F) (hh : Window H) (hn : 0 < gamma H) (i : V) :
    let N := (closedNbhd G i).erase i
    let t := frac H (mass F i)
    let p := frac H (profit H F i)/2
    let b := frac H (∑ u ∈ N, mass F u)
    let q := frac H (∑ u ∈ N, profit H F u)/2
    0 ≤ p ∧ p ≤ t ∧ 0 ≤ q ∧ BandLayer 510 (t-p/3) (b/3) ∧
    1.35 ≤ t+b ∧ 9*(1-t) ≤ b+2*q ∧
    (Feedback H 0.078 0.015 → 0.078 ≤ t-p/3 + 0.015*(b/3)) := by
  obtain ⟨⟨w,hw,eq⟩,_,hp⟩ := profitFacts H F i
  have hc := trimBudget F (by decide : 0 < 2) hw i
  rw [eq] at hc
  have hm := trimCount hf hw i
  have ho := openProfit hf (P := profit H F) (fun u => (profitFacts H F u).2.1) i
  rw [sum_add_distrib] at ho
  have hy := floor3 hf hh i
  rw [← add_sum_erase _ _ (self_mem_closedNbhd G i)] at hy
  have pos : 0 < (gamma H:ℝ) := by exact_mod_cast hn
  have a := atBand hh.1 hn (supp F i)
  have d := atBand hh.1 hn (trimmedCols F w i)
  unfold BandLayer at a d
  rify at hc hm ho hy hp
  have av : 2*frac H (supp F i).card + frac H (trimmedCols F w i).card +
      frac H (profit H F i)/2 ≤ 3*frac H (mass F i) := by
    unfold frac; field_simp; linarith only [hc]
  have am : 2*frac H (misses H (supp F i)).card + frac H (misses H (trimmedCols F w i)).card ≤
      frac H (∑ u ∈ (closedNbhd G i).erase i, mass F u) := by
    unfold frac; field_simp; push_cast; linarith only [hm]
  dsimp only
  refine ⟨by unfold frac; positivity, ?_, by unfold frac; positivity, ?_, ?_, ?_, ?_⟩
  · unfold frac; field_simp; linarith only [hp]
  · unfold BandLayer
    split_ands <;> linarith only [a,d,av,am]
  · unfold frac; field_simp; push_cast; linarith only [hy]
  · unfold frac; field_simp; push_cast; linarith only [ho]
  · intro fd
    have u := fd (supp F i)
    have v := fd (trimmedCols F w i)
    unfold frac
    field_simp
    push_cast
    linarith only [hc,hm,u,v]

private lemma spendSum (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V) (L E : ℝ) :
    let N := (closedNbhd G g).erase g
    ∑ u ∈ closedNbhd G g, spend H F L E u =
      spend H F L E g + L*frac H (∑ u ∈ N, mass F u) + E*(frac H (∑ u ∈ N, profit H F u)/2) := by
  rw [← add_sum_erase _ _ (self_mem_closedNbhd G g)]
  simp only [spend,frac,sum_add_distrib,← mul_sum,← sum_div,Nat.cast_sum,add_assoc]

private lemma packedSample {C : ℝ} (hn : 0 < gamma H) (ht : (∑ x, F x : ℕ) < 1*(gamma G:ℝ)*gamma H)
    (t : V → ℝ) (nn : ∀ i, 0 ≤ t i) (hc : 0 < C) (v j : V → ℝ)
    (cost : ∀ g, 1-exp (-(t g)) +
      v g*exp (-(∑ u ∈ closedNbhd G g, t u)) ≤ C*frac H (mass F g)+j g) :
    ∃ R : Finset V, (R.card:ℝ) +
      (∑ g, if Disjoint R (closedNbhd G g) then v g else 0) < C*1*gamma G + ∑ i, j i := by
  let S : V ⊕ V → Finset V := Sum.elim (fun i => {i}) (closedNbhd G)
  let c : V ⊕ V → ℝ := Sum.elim (fun _ => -1) v
  by_contra! no
  have det (R : Finset V) : C*1*gamma G + (∑ i, j i) - Fintype.card V ≤
      ∑ i, if Disjoint R (S i) then c i else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [S,c,Sum.elim_inl,Sum.elim_inr,disjoint_singleton_right]
    rw [← sum_filter,show univ.filter (· ∉ R) = Rᶜ by ext; simp, sum_const, nsmul_eq_mul]
    have hr : ((Rᶜ).card:ℝ) + R.card = Fintype.card V := by exact_mod_cast card_compl_add_card R
    linarith! [no R]
  have av := average 1 (by norm_num) t nn S c _ det
  rw [Fintype.sum_sum_type] at av
  simp only [S,c,Sum.elim_inl,Sum.elim_inr,sum_singleton,neg_mul,one_mul,sum_neg_distrib] at av
  have h := sum_le_sum (s := univ) fun g _ => cost g
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,sum_add_distrib,← mul_sum] at h
  have tot : 1*(gamma G:ℝ) ≤ ∑ g, frac H (mass F g) := by
    apply le_of_mul_le_mul_left _ hc
    linarith
  unfold frac mass at tot
  rw [← sum_div,le_div_iff₀ (by exact_mod_cast hn : 0 < (gamma H:ℝ))] at tot
  rw [Fintype.sum_prod_type] at ht
  exact ht.not_ge (by simpa using tot)

private lemma packedFeedback (hf : Star G H 3 F) (hn : 0 < gamma H) (hh : Window H)
    (ht : (∑ x, F x : ℕ) < 1*(gamma G:ℝ)*gamma H)
    : Feedback G 0.078 0.015 := by
  intro A
  let U := misses G A
  let v := fun i => if i ∈ U then (1:ℝ) else 0
  let j := fun i => if i ∈ U then (0.015:ℝ) else 0
  let r := spend H F 0.627 0.29
  have cost (g : V) : 1-exp (-(r g)) + v g*exp (-(∑ u ∈ closedNbhd G g, r u)) ≤
      0.922*frac H (mass F g)+j g := by
    obtain ⟨hp,hm,hq,hl,hy,hw,_⟩ := packedInfo hf hh hn g
    by_cases h : g ∈ U
    · simp only [v,j,h,ite_true,one_mul,r,spendSum H F G g]
      exact firstPackedPrice _ _ _ _ hp hm hq hl hy hw
    simp only [v,j,h,ite_false,zero_mul,add_zero]
    have := Real.add_one_le_exp (-(r g))
    unfold r spend at this ⊢
    linarith
  obtain ⟨R,hr⟩ := packedSample (G := G) hn ht r (fun i => by unfold r spend frac; positivity)
    (by norm_num : (0:ℝ)<0.922) v j cost
  let X := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ g ∈ U
  have dom : IsDomSet G (A ∪ R ∪ X) := by
    intro g _
    by_cases h : g ∈ closedNbhdSet G A
    · obtain ⟨i,hi,gi⟩ := mem_closedNbhdSet.mp h
      exact mem_closedNbhdSet.mpr ⟨i,mem_union_left _ (mem_union_left _ hi),gi⟩
    by_cases d : Disjoint R (closedNbhd G g)
    · exact mem_closedNbhdSet.mpr ⟨g,mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,d,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩),self_mem_closedNbhd G g⟩
    obtain ⟨i,hi,gi⟩ := not_disjoint_iff.mp d
    exact mem_closedNbhdSet.mpr ⟨i,mem_union_left _ (mem_union_right _ hi),mem_closedNbhd_comm.mp gi⟩
  have size : (gamma G:ℝ) ≤ A.card + (R.card:ℝ) + X.card := by
    exact_mod_cast (gammaSet_le_card dom).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le A R) _))
  have sx : (∑ g, if Disjoint R (closedNbhd G g) then v g else 0) = (X.card:ℝ) := by
    simp [v,X,card_filter,ite_and]
  have sj : (∑ i, j i) = 0.015*U.card := by simp [j,mul_comm]
  rw [sj,sx] at hr
  unfold U at hr
  linarith

private lemma packedStage (hf : Star G H 3 F) (hn : 0 < gamma H) (hh : Window H)
    (ht : (∑ x, F x : ℕ) < 1*(gamma G:ℝ)*gamma H)
    (fd : Feedback H 0.078 0.015) : Stage G H F 0.997 1000 := by
  let a := fun g => frac H (mass F g)
  let v := fun g => if a g < 0.001 then 1000*a g else 1
  let r := spend H F 0.74 0.134
  have pos : 0 < (gamma H:ℝ) := by exact_mod_cast hn
  have cost (g : V) : 1-exp (-(r g)) + v g*exp (-(∑ u ∈ closedNbhd G g, r u)) ≤
      0.997*frac H (mass F g)+0 := by
    obtain ⟨hp,hm,hq,hl,hy,hw,hd⟩ := packedInfo hf hh hn g
    simp only [add_zero,r,spendSum H F G g]
    exact secondPackedPrice _ _ _ _ hp hm hq hl hy hw (hd fd)
  obtain ⟨R,hr⟩ := packedSample (G := G) hn ht r (fun i => by unfold r spend frac; positivity)
    (by norm_num : (0:ℝ)<0.997) v (fun _ => 0) cost
  let X := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ a g < 0.001
  let Y := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ 0.001 ≤ a g
  have cov : Covers G (R ∪ Y) Xᶜ := by
    intro g hg
    by_cases d : Disjoint R (closedNbhd G g)
    · have h : 0.001 ≤ a g := le_of_not_gt fun h => mem_compl.mp hg (mem_filter.mpr ⟨mem_univ _,d,h⟩)
      exact mem_closedNbhdSet.mpr ⟨g,mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,d,h⟩),self_mem_closedNbhd G g⟩
    obtain ⟨i,hi,gi⟩ := not_disjoint_iff.mp d
    exact mem_closedNbhdSet.mpr ⟨i,mem_union_left _ hi,mem_closedNbhd_comm.mp gi⟩
  have sum : (∑ g, if Disjoint R (closedNbhd G g) then v g else 0) =
      1000*(∑ g ∈ X, a g) + (Y.card:ℝ) := by
    rw [mul_sum,← mul_one (Y.card:ℝ),← nsmul_eq_mul,← sum_const]
    unfold X Y
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    unfold v
    by_cases h : Disjoint R (closedNbhd G g) <;> by_cases k : a g < 0.001 <;>
      simp [h,k,le_of_not_gt,not_le.mpr]
  have sw : ∑ g ∈ X, a g = ((∑ i ∈ X, mass F i : ℕ):ℝ)/gamma H := by simp [a,frac,← sum_div]
  have smaller : (weight F X:ℝ) ≤ ((∑ i ∈ X, mass F i : ℕ):ℝ) := by
    exact_mod_cast (show weight F X ≤ ∑ i ∈ X, mass F i from sum_le_sum fun i _ => mass_ge F i)
  rw [sum,sw,sum_const_zero,add_zero] at hr
  refine ⟨_,_,cov,?_⟩
  have union : ((R ∪ Y).card:ℝ) ≤ R.card + (Y.card:ℝ) := by exact_mod_cast card_union_le R Y
  field_simp at hr
  linarith [mul_le_mul_of_nonneg_right union pos.le]

/-- The exact coefficient in the window [0.45,0.51] for the two normalized
capacity-60 packing numbers. -/
theorem three_of_window (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hg : Window G) (hh : Window H) : gamma G * gamma H ≤ gamma_k (G □ H) 3 := by
  obtain ⟨F,hf,_,he⟩ := attain (G □ H) 3
  rw [← he]
  by_cases hm : gamma G = 0
  · simp [hm]
  by_cases hn : gamma H = 0
  · simp [hn]
  replace hm := Nat.pos_of_ne_zero hm
  replace hn := Nat.pos_of_ne_zero hn
  by_contra! lt
  have ht : (∑ x, F x : ℕ) < 1*(gamma G:ℝ)*gamma H := by
    rw [one_mul]; exact_mod_cast lt
  have ht' : (∑ x : W × V, F x.swap : ℕ) < 1*(gamma H:ℝ)*gamma G := by
    rw [totalFlip]; linarith
  have s := toStar G H hf
  have a := packedFeedback s hn hh ht
  have b := packedFeedback s.flip hm hg ht'
  exact impossibleAt (by norm_num) s hm hn (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (packedStage s hn hh ht b) (packedStage s.flip hm hg ht' a)
end
end Vizing
