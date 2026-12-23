module
public import Vizing.Four
public import Vizing.Rung

/-! Partial domination with a price per uncovered vertex. A bound on that
price in one orientation gives an extra affine layer in the other. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 2000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {k f : ℕ} {L C b z e T : ℝ}

/-- The capacity-three cover, with the packing kept inside the heavy target. -/
theorem threeCover (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∃ w : V → ℕ, (∀ v, ∑ u ∈ closedNbhd G v, w u ≤ 3) ∧
      (∀ u ∉ U, w u = 0) ∧ 7*gammaSet G U ≤ 2*(U.card + ∑ u, w u) := by
  obtain ⟨S,w,hs,hw,h⟩ := Rung.certificate (B := closedNbhd G) (U := U)
    (fun i _ => ⟨i,self_mem_closedNbhd G i⟩)
  refine ⟨fun i => if i ∈ U then w i else 0, ?_, fun i hi => ite_eq_right hi, ?_⟩
  · intro v
    rw [← sum_filter, show (closedNbhd G v).filter (· ∈ U) = U ∩ closedNbhd G v by
      ext; simp [and_comm]]
    exact hw v
  have cv : Covers G S U := fun _ hi => mem_closedNbhdSet.mpr (hs _ hi)
  rw [← sum_filter, show univ.filter (· ∈ U) = U by ext; simp]
  have := gammaSet_le_card cv
  omega

/-- One packing on Z works for every possible set of missed heavy rows.
Maximize the cover shortfall first, then invoke the sharp rung once. -/
theorem threeHeavy (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) :
    ∃ w : V → ℕ, (∀ v, ∑ u ∈ closedNbhd G v, w u ≤ 3) ∧
      (∀ u ∉ Z, w u = 0) ∧
      ∀ D ⊆ Z, 7 * gammaSet G D ≤ 2 * (D.card + ∑ u, w u) := by
  obtain ⟨U,hu,opt⟩ := Z.powerset.exists_max_image
    (fun D => 7 * gammaSet G D - 2 * D.card) ⟨Z,mem_powerset.mpr (Subset.refl _)⟩
  obtain ⟨w,hw,suppw,bound⟩ := threeCover G U
  refine ⟨w,hw,fun u h => suppw u (fun m => h (mem_powerset.mp hu m)),?_⟩
  intro D hd
  have := opt D (mem_powerset.mpr hd)
  omega

/-- Correct the uncovered heavy rows at the capacity-three price. -/
theorem threeStage {Z R D X : Finset V} {w : V → ℕ}
    (packing : ∀ U ⊆ Z, 7 * gammaSet G U ≤ 2 * (U.card + ∑ u, w u))
    (hd : D ⊆ Z) (cov : Covers G R (X ∪ D)ᶜ)
    (cost : (R.card + (2:ℝ)/7 * (D.card + (∑ u, w u : ℕ))) * gamma H +
      b * weight F X < C * gamma G * gamma H) :
    Stage G H F C b := by
  obtain ⟨S,hs,eq⟩ := exists_min_cover G D
  refine ⟨R ∪ S,X,?_,?_⟩
  · intro v hv
    by_cases h : v ∈ D
    · obtain ⟨u,hu,vu⟩ := mem_closedNbhdSet.mp (hs h)
      exact mem_closedNbhdSet.mpr ⟨u,mem_union_right _ hu,vu⟩
    obtain ⟨u,hu,vu⟩ := mem_closedNbhdSet.mp
      (cov (mem_compl.mpr (fun hx => (mem_union.mp hx).elim (mem_compl.mp hv) h)))
    exact mem_closedNbhdSet.mpr ⟨u,mem_union_left _ hu,vu⟩
  · have size : 7 * (R ∪ S).card ≤ 7 * R.card + 2 * (D.card + ∑ u, w u) := by
      have := packing D hd
      have := card_union_le R S
      omega
    have le : ((R ∪ S).card : ℝ) ≤ R.card + (2:ℝ)/7 * (D.card + (∑ u, w u : ℕ)) := by
      rify at size
      rw [Nat.cast_sum]
      linarith
    linarith [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) (gamma H))]

lemma rungLayer (hb : Bound H f) (S : Finset W) :
    3500*gamma H ≤ 3500*S.card + 1000*(misses H S).card + 3*f*gamma H := by
  obtain ⟨w,hw,_,h⟩ := threeCover H (misses H S)
  have cap : Cap H (fun u => 20*w u) := by
    intro v
    rw [← mul_sum]
    have := hw v
    omega
  have ew := hb _ cap
  rw [← mul_sum] at ew
  linarith [extend H S]

/-- Joint projection with the central intersection counted only once. -/
theorem weightedArms [DecidableRel (G □ H).Adj] (hf : Demand (G □ H) k F)
    {z : V → ℕ} {w : W → ℕ} (hz : Cap G z) (hw : Cap H w) :
    k * (∑ g, z g) * (∑ h, w h) + (∑ x, F x * (z x.1 * w x.2)) ≤
      ∑ x, F x * (60 * (z x.1 + w x.2)) := by
  let p := fun x : V × W => z x.1 * w x.2
  have localBound (x : V × W) :
      (∑ y ∈ closedNbhd (G □ H) x, p y) + p x ≤ 60 * (z x.1 + w x.2) := by
    obtain ⟨g,h⟩ := x
    let A := closedNbhd G g ×ˢ ({h} : Finset W)
    let B := ({g} : Finset V) ×ˢ closedNbhd H h
    have sub : closedNbhd (G □ H) (g,h) ⊆ A ∪ B := by
      rintro ⟨u,v⟩ hu
      simp only [mem_closedNbhd, Prod.mk.injEq, SimpleGraph.boxProd_adj] at hu
      simp only [A,B,mem_union,mem_product,mem_singleton,mem_closedNbhd]
      tauto
    have hi : (g,h) ∈ A ∩ B := by simp [A,B,self_mem_closedNbhd]
    apply (Nat.add_le_add (sum_le_sum_of_subset sub)
      (single_le_sum (f := p) (fun _ _ => Nat.zero_le _) hi)).trans
    rw [sum_union_inter]
    simp only [A,B,sum_product,sum_singleton,p,← sum_mul,← mul_sum]
    nlinarith [Nat.mul_le_mul_right (w h) (hz g),Nat.mul_le_mul_left (z g) (hw h)]
  have h₁ : k * (∑ g, z g) * (∑ h, w h) = ∑ x, p x * k := by
    rw [← sum_mul,Fintype.sum_prod_type]
    simp only [p,← mul_sum,← sum_mul]
    ring
  rw [h₁]
  apply (Nat.add_le_add_right (sum_le_sum (s := univ)
    (fun x _ => Nat.mul_le_mul_left (p x) (hf x))) _).trans
  simp only [mul_sum]
  rw [transposeSum (G □ H) (fun x y => p x * F y), ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_mul,mul_comm _ (F x),← mul_add]
  exact Nat.mul_le_mul_left _ (localBound x)

def Initial (k f : ℕ) (L C e : ℝ) :=
  ∀ a m y : ℝ, 0 ≤ a → BandLayer f a m → a+k*m ≤ y →
    1-exp (-(L*a))+exp (-(L*y)) ≤ C*a+e

def FinalPrice (k f : ℕ) (L C b z d e : ℝ) :=
  ∀ a m y : ℝ, 0 ≤ a → BandLayer f a m → a+k*m ≤ y → d ≤ a+e*m →
    1-exp (-(L*a))+(if a < z then b*a else 1)*exp (-(L*y)) ≤ C*a

def Feedback (G : SimpleGraph V) [DecidableRel G.Adj] (d e : ℝ) :=
  ∀ S, d*gamma G ≤ (S.card:ℝ)+e*(misses G S).card

lemma rowInfo (hf : Star G H k F) (hn : 0 < gamma H) (hb : Bound H f) (g : V) :
    let a := frac H (supp F g).card
    let m := frac H (misses H (supp F g)).card
    0 ≤ a ∧ a ≤ frac H (mass F g) ∧ BandLayer f a m ∧
      a+k*m ≤ ∑ u ∈ closedNbhd G g, frac H (mass F u) := by
  have pos : 0 < (gamma H : ℝ) := by exact_mod_cast hn
  have at' : frac H (supp F g).card ≤ frac H (mass F g) := by
    unfold frac; gcongr; exact mass_ge F g
  refine ⟨by unfold frac; positivity, at', atBand hb hn _, ?_⟩
  let U := misses H (supp F g)
  let N := (closedNbhd G g).erase g
  have miss : k*U.card ≤ ∑ u ∈ N, mass F u := by
    calc
      _ = ∑ _ ∈ U, k := by simp [mul_comm]
      _ ≤ ∑ h ∈ U, ∑ u ∈ N, F (u,h) := sum_le_sum fun _ h => hf.miss h
      _ ≤ _ := by rw [sum_comm]; exact sum_le_sum fun _ _ => sum_le_sum_of_subset (subset_univ _)
  rw [← add_sum_erase _ _ (self_mem_closedNbhd G g)]
  apply add_le_add at'
  unfold frac
  rw [← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast miss) pos.le

lemma cheapSample (hn : 0 < gamma H) (ht : (∑ x, F x : ℕ) < T*(gamma G:ℝ)*gamma H)
    (hl : 0 ≤ L) (hc : 0 < C) (v j : V → ℝ)
    (cost : ∀ g, 1-exp (-(L*frac H (mass F g))) +
      v g*exp (-(L*∑ u ∈ closedNbhd G g, frac H (mass F u))) ≤ C*frac H (mass F g)+j g) :
    ∃ R : Finset V, (R.card:ℝ) +
      (∑ g, if Disjoint R (closedNbhd G g) then v g else 0) < C*T*gamma G + ∑ i, j i := by
  let t := fun g => frac H (mass F g)
  let S : V ⊕ V → Finset V := Sum.elim (fun i => {i}) (closedNbhd G)
  let c : V ⊕ V → ℝ := Sum.elim (fun _ => -1) v
  by_contra! no
  have det (R : Finset V) : C*T*gamma G + (∑ i, j i) - Fintype.card V ≤
      ∑ i, if Disjoint R (S i) then c i else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [S,c,Sum.elim_inl,Sum.elim_inr,disjoint_singleton_right]
    rw [← sum_filter,show univ.filter (· ∉ R) = Rᶜ by ext; simp, sum_const, nsmul_eq_mul]
    have hr : ((Rᶜ).card:ℝ) + R.card = Fintype.card V := by exact_mod_cast card_compl_add_card R
    linarith! [no R]
  have av := average L hl t (fun i => by unfold t frac; positivity) S c _ det
  rw [Fintype.sum_sum_type] at av
  simp only [S,c,t,Sum.elim_inl,Sum.elim_inr,sum_singleton,neg_mul,one_mul,sum_neg_distrib] at av
  have h := sum_le_sum (s := univ) fun g _ => cost g
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,sum_add_distrib,← mul_sum] at h
  have tot : T*(gamma G:ℝ) ≤ ∑ g, frac H (mass F g) := by
    apply le_of_mul_le_mul_left _ hc
    linarith
  unfold frac mass at tot
  rw [← sum_div,le_div_iff₀ (by exact_mod_cast hn : 0 < (gamma H:ℝ))] at tot
  rw [Fintype.sum_prod_type] at ht
  exact ht.not_ge (by simpa using tot)

lemma getFeedback (hf : Star G H k F) (hn : 0 < gamma H) (hb : Bound H f)
    (ht : (∑ x, F x : ℕ) < T*(gamma G:ℝ)*gamma H)
    (hl : 0 ≤ L) (hc : 0 < C) (hs : L ≤ C) (test : Initial k f L C e) :
    Feedback G (1-C*T) e := by
  intro A
  let U := misses G A
  let v := fun i => if i ∈ U then (1:ℝ) else 0
  let j := fun i => if i ∈ U then e else 0
  have cost (g : V) : 1-exp (-(L*frac H (mass F g))) +
      v g*exp (-(L*∑ u ∈ closedNbhd G g, frac H (mass F u))) ≤ C*frac H (mass F g)+j g := by
    obtain ⟨ha,hat,hm,hy⟩ := rowInfo hf hn hb g
    have slope := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hat)
    by_cases h : g ∈ U
    · simp only [v,j,h,ite_true,one_mul]
      linarith [test _ _ _ ha hm hy, omission hl ha hat]
    simp only [v,j,h,ite_false,zero_mul]
    linarith [Real.add_one_le_exp (-(L*frac H (mass F g))),mul_le_mul_of_nonneg_right hs (ha.trans hat)]
  obtain ⟨R,hr⟩ := cheapSample (G := G) hn ht hl hc v j cost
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
  have sj : (∑ i, j i) = e*U.card := by simp [j,mul_comm]
  rw [sj,sx] at hr
  unfold U at hr
  linarith

lemma getStage {d : ℝ} (hf : Star G H k F) (hn : 0 < gamma H) (hb : Bound H f)
    (ht : (∑ x, F x : ℕ) < T*(gamma G:ℝ)*gamma H)
    (hl : 0 ≤ L) (hc : 0 < C) (hs : L ≤ C)
    (fd : Feedback H d e) (test : FinalPrice k f L C b z d e) :
    Stage G H F (C*T) b := by
  let a := fun g => frac H (supp F g).card
  let v := fun g => if a g < z then b*a g else 1
  have pos : 0 < (gamma H:ℝ) := by exact_mod_cast hn
  have cost (g : V) : 1-exp (-(L*frac H (mass F g))) +
      v g*exp (-(L*∑ u ∈ closedNbhd G g, frac H (mass F u))) ≤ C*frac H (mass F g)+0 := by
    obtain ⟨ha,hat,hm,hy⟩ := rowInfo hf hn hb g
    have layer : d ≤ a g + e*frac H (misses H (supp F g)).card := by
      unfold a frac
      field_simp
      linarith [fd (supp F g)]
    have slope := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hat)
    have h := test _ _ _ ha hm hy layer
    unfold v a
    linarith [omission hl ha hat]
  obtain ⟨R,hr⟩ := cheapSample (G := G) hn ht hl hc v (fun _ => 0) cost
  let X := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ a g < z
  let Y := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ z ≤ a g
  have cov : Covers G (R ∪ Y) Xᶜ := by
    intro g hg
    by_cases d : Disjoint R (closedNbhd G g)
    · have h : z ≤ a g := le_of_not_gt fun h => mem_compl.mp hg (mem_filter.mpr ⟨mem_univ _,d,h⟩)
      exact mem_closedNbhdSet.mpr ⟨g,mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,d,h⟩),self_mem_closedNbhd G g⟩
    obtain ⟨i,hi,gi⟩ := not_disjoint_iff.mp d
    exact mem_closedNbhdSet.mpr ⟨i,mem_union_left _ hi,mem_closedNbhd_comm.mp gi⟩
  have sum : (∑ g, if Disjoint R (closedNbhd G g) then v g else 0) =
      b*(∑ g ∈ X, a g) + (Y.card:ℝ) := by
    rw [mul_sum,← mul_one (Y.card:ℝ),← nsmul_eq_mul,← sum_const]
    unfold X Y
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    unfold v
    by_cases h : Disjoint R (closedNbhd G g) <;> by_cases k : a g < z <;>
      simp [h,k,le_of_not_gt,not_le.mpr]
  have sw : ∑ g ∈ X, a g = (weight F X:ℝ)/gamma H := by simp [weight,a,frac,← sum_div]
  rw [sum,sw,sum_const_zero,add_zero] at hr
  refine ⟨_,_,cov,?_⟩
  have union : ((R ∪ Y).card:ℝ) ≤ R.card + (Y.card:ℝ) := by exact_mod_cast card_union_le R Y
  field_simp at hr
  linarith [mul_le_mul_of_nonneg_right union pos.le]

theorem feedbackBound {L' C' : ℝ} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hg : Bound G f) (hh : Bound H f) (hk : 0 < k)
    (hl : 0 ≤ L) (hc : 0 < C) (hs : L ≤ C)
    (hl' : 0 ≤ L') (hc' : 0 < C') (hs' : L' ≤ C')
    (p : Initial k f L C e) (q : FinalPrice k f L' C' b z (1-C*T) e)
    (small : C'*T < 1) (price : 1 ≤ b*(1-C'*T)) (hb : 0 < b) :
    T*(gamma G:ℝ)*gamma H ≤ gamma_k (G □ H) k := by
  obtain ⟨F,hf,_,eq⟩ := attain (G □ H) k
  rw [← eq]
  by_cases hm : gamma G = 0
  · simp [hm]; positivity
  by_cases hn : gamma H = 0
  · simp [hn]; positivity
  replace hm := Nat.pos_of_ne_zero hm
  replace hn := Nat.pos_of_ne_zero hn
  by_contra! ht
  have ht' : (∑ x : W × V, F x.swap : ℕ) < T*(gamma H:ℝ)*gamma G := by
    rw [totalFlip]; linarith
  have s := toStar G H hf
  have a := getFeedback s hn hh ht hl hc hs p
  have d := getFeedback s.flip hm hg ht' hl hc hs p
  exact impossibleAt hk s hm hn small small hb hb price price
    (getStage s hn hh ht hl' hc' hs' d q) (getStage s.flip hm hg ht' hl' hc' hs' a q)
end
end Vizing
