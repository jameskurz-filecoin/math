module
public import Vizing.TwoSmall
public import Vizing.TwoWeightedPrice

/-! Demand two with one small capacity-60 packing ratio. -/

@[expose] public section

namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 8000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {w : V → ℕ}

namespace WeightedTwo
open LowTwo

/-- Long peeling estimates. The last line also prices the light swap. -/
lemma deep16 (h : Bound H 190) (C : Finset W) :
    891 * gamma H ≤ 1600 * C.card + 100 * (misses H C).card := by
  obtain ⟨U15,_,h15,e15⟩ := peel H 15 (misses H C)
  obtain ⟨U12,_,h12,e12⟩ := peel H 12 U15
  obtain ⟨U10,_,h10,e10⟩ := peel H 10 U12
  obtain ⟨U6,_,h6,e6⟩ := peel H 6 U10
  linarith [(higher h U6).2.2,extend H C,
    sparse_bound h h15 4 rfl,
    sparse_bound h h12 5 rfl,
    sparse_bound h h10 6 rfl,
    sparse_bound h h6 10 rfl]

lemma deep31 (h : Bound H 190) (C : Finset W) :
    1280 * gamma H ≤ 3100 * C.card + 100 * (misses H C).card := by
  obtain ⟨U30,_,h30,e30⟩ := peel H 30 (misses H C)
  obtain ⟨U20,_,h20,e20⟩ := peel H 20 U30
  obtain ⟨U15,_,h15,e15⟩ := peel H 15 U20
  obtain ⟨U12,_,h12,e12⟩ := peel H 12 U15
  obtain ⟨U10,_,h10,e10⟩ := peel H 10 U12
  obtain ⟨U6,_,h6,e6⟩ := peel H 6 U10
  linarith [(higher h U6).2.2,extend H C,
    sparse_bound h h30 2 rfl,
    sparse_bound h h20 3 rfl,
    sparse_bound h h15 4 rfl,
    sparse_bound h h12 5 rfl,
    sparse_bound h h10 6 rfl,
    sparse_bound h h6 10 rfl]

lemma deep61 (h : Bound H 190) (C : Finset W) :
    1417 * gamma H ≤ 6100 * C.card + 100 * (misses H C).card := by
  obtain ⟨U60,_,h60,e60⟩ := peel H 60 (misses H C)
  obtain ⟨U30,_,h30,e30⟩ := peel H 30 U60
  obtain ⟨U20,_,h20,e20⟩ := peel H 20 U30
  obtain ⟨U15,_,h15,e15⟩ := peel H 15 U20
  obtain ⟨U12,_,h12,e12⟩ := peel H 12 U15
  obtain ⟨U10,_,h10,e10⟩ := peel H 10 U12
  obtain ⟨U6,_,h6,e6⟩ := peel H 6 U10
  linarith [(higher h U6).2.2,extend H C,
    sparse_bound h h60 1 rfl,
    sparse_bound h h30 2 rfl,
    sparse_bound h h20 3 rfl,
    sparse_bound h h15 4 rfl,
    sparse_bound h h12 5 rfl,
    sparse_bound h h10 6 rfl,
    sparse_bound h h6 10 rfl]

def bigRows (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ) :=
  univ.filter fun g => 0.35 ≤ frac H (supp F g).card

/-- Charge each leftover singleton to a maximum-weight packing.
Each peeled pair already pays full price from its two row charges. -/
lemma weightedPacking (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z : Finset V) (a : V → ℝ) :
    ∃ P ⊆ Z, Sparse G P 1 ∧ ∀ D ⊆ Z, 14.17*(gammaSet G D:ℝ) ≤
      (∑ i ∈ D, unitPay (a i)) + ∑ i ∈ P, fee (a i) := by
  classical
  let A := Z.powerset.filter (fun T => Sparse G T 1)
  obtain ⟨P,hP,opt⟩ := A.exists_max_image (fun T => ∑ i ∈ T, fee (a i))
    (show A.Nonempty from ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Sparse]⟩⟩)
  refine ⟨P,mem_powerset.mp (mem_filter.mp hP).1,(mem_filter.mp hP).2,?_⟩
  intro D s
  obtain ⟨T,sub,t,hp⟩ := peel G 1 D
  have ho := opt T (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans s),t⟩)
  have ht := gammaSet_le_card (covers_self G T)
  have h : (∑ _i ∈ D \ T, (7.085:ℝ)) ≤ ∑ i ∈ D \ T, unitPay (a i) := by
    apply sum_le_sum
    intro i _
    unfold unitPay
    split_ifs <;> norm_num
  have he := card_sdiff_add_card_eq_card sub
  have hf : (∑ i ∈ T, fee (a i)) = T.card * (14.17:ℝ) - ∑ i ∈ T, unitPay (a i) := by
    simp [fee,sum_sub_distrib]
  rw [sum_const,nsmul_eq_mul] at h
  rw [hf] at ho
  rw [← sum_sdiff sub]
  rify at he hp ht
  linarith

variable {P : Finset V}

/-- Correct heavy misses in pairs and use residual witnesses for light misses. -/
lemma master (hf : Star G H 2 F) (hs : Bound H 190) (hn : 0 < gamma H)
    (hw : One G w) (opt : ∀ D ⊆ bigRows H F, 14.17*(gammaSet G D:ℝ) ≤
      (∑ i ∈ D, unitPay (frac H (supp F i).card)) + ∑ i ∈ P, fee (frac H (supp F i).card))
    (R : Finset V) :
    14.17*(gamma G : ℝ) ≤ 14.17*R.card + (∑ i ∈ P, fee (frac H (supp F i).card)) +
    (∑ u ∈ Rᶜ, frac H (rest F w u)) +
    ∑ g, if Disjoint R (closedNbhd G g) then pay (frac H (supp F g).card) else 0 := by
  let a := fun g => frac H (supp F g).card
  let X := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ a g < 0.35
  let D := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ 0.35 ≤ a g
  have hm : gamma G ≤ R.card + gammaSet G D + gammaSet G X := by
    obtain ⟨T,hT,ht⟩ := exists_min_cover G D
    obtain ⟨L,hL,hl⟩ := exists_min_cover G X
    have hc : IsDomSet G (R ∪ T ∪ L) := by
      intro g hg
      by_cases hr : Disjoint R (closedNbhd G g)
      · by_cases hx : a g < 0.35
        · obtain ⟨v,hv,he⟩ := mem_closedNbhdSet.mp (hL (mem_filter.mpr ⟨hg,hr,hx⟩))
          exact mem_closedNbhdSet.mpr ⟨v,mem_union_right _ hv,he⟩
        obtain ⟨v,hv,he⟩ := mem_closedNbhdSet.mp (hT (mem_filter.mpr ⟨hg,hr,le_of_not_gt hx⟩))
        exact mem_closedNbhdSet.mpr ⟨v,mem_union_left _ (mem_union_right _ hv),he⟩
      obtain ⟨v,hv,he⟩ := not_disjoint_iff.mp hr
      exact mem_closedNbhdSet.mpr ⟨v,mem_union_left _ (mem_union_left _ hv),mem_closedNbhd_comm.mp he⟩
    rw [← ht, ← hl]
    exact (gammaSet_le_card hc).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hd := opt D (fun g hg => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2.2⟩)
  have hx := LowTwo.swapCost hf hw (deep61 hs) R X (fun _ h => (mem_filter.mp h).2.1)
  have hp : 0 < (gamma H : ℝ) := by exact_mod_cast hn
  have hxr : 14.17*(gammaSet G X:ℝ) ≤ 61*(∑ g ∈ X, a g) + ∑ u ∈ Rᶜ, frac H (rest F w u) := by
    unfold a frac
    rw [← sum_div, ← sum_div]
    field_simp
    rify at hx
    linarith
  have he : (∑ g, if Disjoint R (closedNbhd G g) then pay (a g) else 0) =
      61*(∑ g ∈ X, a g) + ∑ i ∈ D, unitPay (a i) := by
    rw [mul_sum]
    unfold X D
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    unfold pay
    by_cases hr : Disjoint R (closedNbhd G g) <;> by_cases hl : a g < 0.35 <;>
      simp [hr,hl,le_of_not_gt,not_le.mpr]
  rw [he]
  rify at hm
  unfold a at *
  linarith

/-- The residual witness cost is charged only on omission. -/
lemma localBound (hf : Star G H 2 F) (hs : Bound H 190) (hn : 0 < gamma H)
    (hw : One G w) (hb : ∀ i, w i ≠ 0 → i ∈ bigRows H F) (g : V) :
    let r := fun u => frac H (rest F w u)
    let y := ∑ u ∈ closedNbhd G g, r u
    14.17*(1-exp (-(0.927*r g))) + r g * exp (-(0.927*r g)) + pay (frac H (supp F g).card)*exp (-(0.927*y)) +
      fee (frac H (supp F g).card)*w g ≤
      14.17*frac H (mass F g) := by
  let r := fun u => frac H (rest F w u)
  let y := ∑ u ∈ closedNbhd G g, r u
  let a := frac H (supp F g).card
  let m := frac H (misses H (supp F g)).card
  have hp : 0 < (gamma H:ℝ) := by exact_mod_cast hn
  have ha : 0 ≤ a := by unfold a frac; positivity
  have hr : 0 ≤ r g := by unfold r frac; positivity
  have hm := atBand hs hn (supp F g)
  unfold BandLayer at hm
  have hd : 8.91 ≤ 16*a+m := by
    have hh := deep16 hs (supp F g)
    unfold a m frac
    field_simp
    rify at hh
    linarith
  have hj : 12.8 ≤ 31*a+m := by
    have hh := deep31 hs (supp F g)
    unfold a m frac
    field_simp
    rify at hh
    linarith
  have hN := nearOne hw g
  have low (k : ℕ) (hk : k ≤ 2 - near G w g) : r g + k*m ≤ y := by
    have ht := (Nat.mul_le_mul_right _ hk).trans (LowTwo.rem_total hf w g)
    unfold y
    rw [← add_sum_erase _ _ (self_mem_closedNbhd G g)]
    apply add_le_add le_rfl
    unfold r m frac
    rw [← sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ht) hp.le
  have eq := rest_eq F w g
  have mn : 0 ≤ m := by unfold m frac; positivity
  dsimp only
  by_cases h : w g = 0
  · rw [ite_eq_left h,add_zero] at eq
    have ar : a ≤ r g := by
      unfold a r frac
      rw [eq]
      gcongr
      exact mass_ge F g
    have hh := outside ha ar mn hd hj hm (show r g + m ≤ y by simpa using low 1 (by omega))
    rw [h,Nat.cast_zero]
    have e : frac H (mass F g) = r g := by unfold r; rw [eq]
    rw [e]
    linarith
  have wh : w g = 1 := by omega
  have he : 0.35 ≤ a := (mem_filter.mp (hb g h)).2
  have hi := inside he hr mn hd hj hm (low 2 (by omega))
  rw [ite_eq_right h] at eq
  have e : frac H (mass F g) = r g + a := by
    unfold a r frac
    rw [← eq,Nat.cast_add,add_div]
  rw [e,wh,Nat.cast_one]
  linarith

lemma oriented (hf : Star G H 2 F) (hs : Bound H 190) (hn : 0 < gamma H) :
    gamma G * gamma H ≤ ∑ x, F x := by
  obtain ⟨P,sub,sp,opt⟩ := weightedPacking G (bigRows H F) (fun i => frac H (supp F i).card)
  let w := fun i => if i ∈ P then 1 else 0
  have hw : One G w := by
    intro i
    unfold w
    rw [← sum_filter, show (closedNbhd G i).filter (· ∈ P) = closedNbhd G i ∩ P by ext; simp]
    simpa using sp i
  have hb : ∀ i, w i ≠ 0 → i ∈ bigRows H F := by
    intro i hi
    exact sub (by by_contra no; simp [w,no] at hi)
  let r := fun u => frac H (rest F w u)
  let p := fun u => pay (frac H (supp F u).card)
  let S : V ⊕ V → Finset V := Sum.elim (fun g => {g}) (closedNbhd G)
  let c : V ⊕ V → ℝ := Sum.elim (fun g => r g - 14.17) p
  let B := 14.17*(gamma G:ℝ) - (∑ i ∈ P, fee (frac H (supp F i).card)) - 14.17*Fintype.card V
  have det (R : Finset V) : B ≤ ∑ i, if Disjoint R (S i) then c i else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [S,c,Sum.elim_inl,Sum.elim_inr,disjoint_singleton_right]
    rw [← sum_filter,show univ.filter (fun g => g ∉ R) = Rᶜ by ext; simp,sum_sub_distrib,sum_const,nsmul_eq_mul]
    have hR : ((Rᶜ).card:ℝ) + R.card = Fintype.card V := by exact_mod_cast card_compl_add_card R
    unfold B p r
    have hh := master hf hs hn hw opt R
    linarith!
  have av := average 0.927 (by norm_num) r (fun v => by unfold r frac; positivity) S c B det
  rw [Fintype.sum_sum_type] at av
  simp only [S,c,Sum.elim_inl,Sum.elim_inr,sum_singleton,neg_mul] at av
  have hsum := sum_le_sum (s := univ) fun g _ => localBound hf hs hn hw hb g
  dsimp only at hsum
  have ew : (∑ g, fee (frac H (supp F g).card)*(w g:ℝ)) =
      ∑ i ∈ P, fee (frac H (supp F i).card) := by simp [w]
  have hh : (gamma G : ℝ) ≤ ∑ g, frac H (mass F g) := by
    unfold B p at av
    unfold r at av
    simp only [sub_mul,sum_sub_distrib,← mul_sum] at av
    simp only [sum_add_distrib,ew] at hsum
    simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at hsum
    linarith
  unfold frac mass at hh
  rw [← sum_div, le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < gamma H)] at hh
  rw [Fintype.sum_prod_type]
  exact_mod_cast hh

end WeightedTwo

theorem two_of_bound190 (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hh : Bound H 190) : gamma G * gamma H ≤ gamma_k (G □ H) 2 := by
  obtain ⟨F,hf,_,eq⟩ := attain (G □ H) 2
  rw [← eq]
  by_cases hn : gamma H = 0
  · simp [hn]
  exact WeightedTwo.oriented (toStar G H hf) hh (Nat.pos_of_ne_zero hn)

/-- The low packing hypothesis can be on either factor. -/
theorem two_of_either_bound190 (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (h : Bound G 190 ∨ Bound H 190) : gamma G * gamma H ≤ gamma_k (G □ H) 2 := by
  rcases h with hg | hh
  · obtain ⟨F,hf,_,eq⟩ := attain (G □ H) 2
    by_cases hn : gamma G = 0
    · simp [hn]
    have bound := WeightedTwo.oriented (toStar G H hf).flip hg (Nat.pos_of_ne_zero hn)
    rwa [totalFlip,eq,mul_comm] at bound
  exact two_of_bound190 G H hh

end
end Vizing
