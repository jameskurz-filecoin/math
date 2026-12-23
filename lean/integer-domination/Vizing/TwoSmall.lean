module
public import Vizing.Four
public import Vizing.TwoPrice

/-! Demand two with one small capacity-60 packing ratio. -/

@[expose] public section

namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 4000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {w : V → ℕ}

namespace LowTwo

/-- Peel clusters of 21 and then 11 before applying the sixth layer. -/
lemma deep (h : Bound H 70) (C : Finset W) :
    1600 * gamma H ≤ 2100 * C.card + 100 * (misses H C).card := by
  obtain ⟨U,_,hu,eu⟩ := peel H 20 (misses H C)
  obtain ⟨D,_,hd,ed⟩ := peel H 10 U
  linarith [(higher h D).2.2,sparse_bound h hu 3 rfl,sparse_bound h hd 6 rfl,extend H C]

def One (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) :=
  ∀ g, (∑ u ∈ closedNbhd G g, w u) ≤ 1

lemma nearOne (hw : One G w) (g : V) : near G w g + w g ≤ 1 := by
  apply le_trans _ (hw g)
  rw [← sum_erase_add _ _ (self_mem_closedNbhd G g)]
  exact Nat.add_le_add_right (sum_le_sum fun u _ => by unfold flag; split <;> omega) _

lemma rem_miss (hf : Star G H 2 F) (w : V → ℕ) (g : V) {h : W}
    (hh : h ∈ misses H (supp F g)) :
    2 - near G w g ≤ ∑ u ∈ (closedNbhd G g).erase g, remF F w u h := by
  rw [Nat.sub_le_iff_le_add, near, ← sum_add_distrib]
  apply (hf.miss hh).trans
  exact sum_le_sum fun u _ => by unfold flag remF; omega

lemma rem_total (hf : Star G H 2 F) (w : V → ℕ) (g : V) :
    (2 - near G w g) * (misses H (supp F g)).card ≤
      ∑ u ∈ (closedNbhd G g).erase g, rest F w u := by
  calc
    _ = ∑ _h ∈ misses H (supp F g), (2 - near G w g) := by simp [Nat.mul_comm]
    _ ≤ ∑ h ∈ misses H (supp F g), ∑ u ∈ (closedNbhd G g).erase g, remF F w u h :=
      sum_le_sum fun _ hh => rem_miss hf w g hh
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun u _ => sum_le_sum_of_subset (subset_univ _)

lemma swapCost (hf : Star G H 2 F) (hw : One G w) {A j : ℕ}
    (hs : ∀ C : Finset W, A * gamma H ≤ j * C.card + 100 * (misses H C).card)
    (R X : Finset V) (hx : ∀ g ∈ X, Disjoint R (closedNbhd G g)) :
    A * gamma H * gammaSet G X ≤
    j * (∑ g ∈ X, (supp F g).card) + 100 * ∑ u ∈ Rᶜ, rest F w u := by
  obtain ⟨T,hT,hcard⟩ := exists_min_cover G X
  have assign : ∀ g, ∃ i, g ∈ X → i ∈ T ∧ g ∈ closedNbhd G i := by
    intro g
    by_cases hg : g ∈ X
    · obtain ⟨i,hi,he⟩ := mem_closedNbhdSet.mp (hT hg)
      exact ⟨i, fun _ => ⟨hi,he⟩⟩
    exact ⟨g,fun h => (hg h).elim⟩
  choose f hf' using assign
  let A (g : V) := if g ∈ T then g else f g
  have hA : ∀ g ∈ X, A g ∈ T ∧ g ∈ closedNbhd G (A g) := by
    intro g hg
    unfold A
    split
    · exact ⟨by assumption,self_mem_closedNbhd G g⟩
    exact hf' g hg
  let C (i : V) := (X.filter fun g => A g = i).biUnion (supp F)
  let U (i : V) := misses H (C i)
  have sumC : ∑ i ∈ T, (C i).card ≤ ∑ g ∈ X, (supp F g).card := by
    apply le_trans _ (sum_fiberwise_of_maps_to (g := A) (t := T)
      (fun g hg => (hA g hg).1) (fun g => (supp F g).card)).le
    exact sum_le_sum fun i _ => card_biUnion_le
  have col (h : W) : (T.filter fun i => h ∈ U i).card ≤ ∑ u ∈ Rᶜ, remF F w u h := by
    let B := T.filter fun i => h ∈ U i
    let L := (Rᶜ).filter fun u => 0 < remF F w u h
    have cov : Covers G ((T \ B) ∪ L) X := by
      intro g hg
      obtain ⟨hi,he⟩ := hA g hg
      by_cases hb : A g ∈ B
      · have hm : h ∈ misses H (supp F g) := by
          apply mem_sdiff.mpr
          refine ⟨mem_univ _,fun hh => (mem_sdiff.mp (mem_filter.mp hb).2).2 ?_⟩
          obtain ⟨v,hv,hv'⟩ := mem_closedNbhdSet.mp hh
          exact mem_closedNbhdSet.mpr ⟨v,mem_biUnion.mpr
            ⟨g,mem_filter.mpr ⟨hg,rfl⟩,hv⟩,hv'⟩
        have hp := rem_miss hf w g hm
        have hn := nearOne hw g
        have hex : ∃ u ∈ (closedNbhd G g).erase g, 0 < remF F w u h := by
          by_contra! hz
          rw [sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (hz u hu))] at hp
          omega
        obtain ⟨u,hu,hpos⟩ := hex
        have hn' := (mem_erase.mp hu).2
        exact mem_closedNbhdSet.mpr ⟨u,mem_union_right _
          (mem_filter.mpr ⟨mem_compl.mpr (fun hr => disjoint_left.mp (hx g hg) hr hn'),hpos⟩),
          mem_closedNbhd_comm.mp hn'⟩
      exact mem_closedNbhdSet.mpr ⟨A g,mem_union_left _ (mem_sdiff.mpr ⟨hi,hb⟩),he⟩
    have hb : B ⊆ T := filter_subset _ _
    have he := (gammaSet_le_card cov).trans (card_union_le _ _)
    have he' := card_sdiff_add_card_eq_card hb
    have hl : L.card ≤ ∑ u ∈ Rᶜ, remF F w u h := by
      unfold L
      rw [card_filter]
      exact sum_le_sum fun u _ => by split <;> omega
    change B.card ≤ _
    omega
  have sumU : ∑ i ∈ T, (U i).card ≤ ∑ u ∈ Rᶜ, rest F w u := by
    calc
      _ = ∑ h, (T.filter fun i => h ∈ U i).card := by
        simp only [card_filter]
        rw [sum_comm]
        simp
      _ ≤ ∑ h, ∑ u ∈ Rᶜ, remF F w u h := sum_le_sum fun h _ => col h
      _ = _ := sum_comm
  have hsum := sum_le_sum (s := T) (fun i _ => hs (C i))
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  rw [← hcard, mul_comm]
  exact hsum.trans (Nat.add_le_add (Nat.mul_le_mul_left _ sumC) (Nat.mul_le_mul_left _ sumU))
def bigRows (H : SimpleGraph W) [DecidableRel H.Adj] (F : V × W → ℕ) :=
  univ.filter fun g => 0.375 ≤ frac H (supp F g).card

variable {P : Finset V}

/-- Correct heavy misses in pairs and use residual witnesses for light misses. -/
lemma master (hf : Star G H 2 F) (hs : Bound H 70) (hn : 0 < gamma H)
    (hw : One G w) (opt : ∀ D ⊆ bigRows H F, 2*gammaSet G D ≤ D.card + P.card)
    (R : Finset V) :
    16*(gamma G : ℝ) ≤ 16*R.card + 8*P.card +
    (∑ u, frac H (rest F w u)) +
    ∑ g, if Disjoint R (closedNbhd G g) then pay (frac H (supp F g).card) else 0 := by
  let a := fun g => frac H (supp F g).card
  let X := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ a g < 0.375
  let D := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ 0.375 ≤ a g
  have hm : gamma G ≤ R.card + gammaSet G D + gammaSet G X := by
    obtain ⟨T,hT,ht⟩ := exists_min_cover G D
    obtain ⟨L,hL,hl⟩ := exists_min_cover G X
    have hc : IsDomSet G (R ∪ T ∪ L) := by
      intro g hg
      by_cases hr : Disjoint R (closedNbhd G g)
      · by_cases hx : a g < 0.375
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
  have hx := swapCost hf hw (deep hs) R X (fun _ h => (mem_filter.mp h).2.1)
  have hp : 0 < (gamma H : ℝ) := by exact_mod_cast hn
  have hxr : 16*(gammaSet G X:ℝ) ≤ 21*(∑ g ∈ X, a g) + ∑ u, frac H (rest F w u) := by
    have sub : ∑ u ∈ Rᶜ, rest F w u ≤ ∑ u, rest F w u := sum_le_sum_of_subset (subset_univ _)
    unfold a frac
    rw [← sum_div, ← sum_div]
    field_simp
    rify at hx sub
    linarith
  have he : (∑ g, if Disjoint R (closedNbhd G g) then pay (a g) else 0) =
      21*(∑ g ∈ X, a g) + 8*(D.card:ℝ) := by
    rw [mul_sum, mul_comm (8:ℝ), ← nsmul_eq_mul, ← sum_const]
    unfold X D
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    unfold pay
    by_cases hr : Disjoint R (closedNbhd G g) <;> by_cases hl : a g < 0.375 <;>
      simp [hr,hl,le_of_not_gt,not_le.mpr]
  rw [he]
  rify at hd hm
  linarith

/-- The fee on a packed center pays for its correction. -/
lemma localBound (hf : Star G H 2 F) (hs : Bound H 70) (hn : 0 < gamma H)
    (hw : One G w) (hb : ∀ i, w i ≠ 0 → i ∈ bigRows H F) (g : V) :
    let r := fun u => frac H (rest F w u)
    let y := ∑ u ∈ closedNbhd G g, r u
    16*(1-exp (-(0.8*r g))) + r g + pay (frac H (supp F g).card)*exp (-(0.8*y)) +
      8*w g + 2*(∑ u ∈ closedNbhd G g, (w u:ℝ))*r g ≤
      16*frac H (mass F g) + 2*w g*y := by
  let r := fun u => frac H (rest F w u)
  let y := ∑ u ∈ closedNbhd G g, r u
  let a := frac H (supp F g).card
  let m := frac H (misses H (supp F g)).card
  have hp : 0 < (gamma H:ℝ) := by exact_mod_cast hn
  have ha : 0 ≤ a := by unfold a frac; positivity
  have hr : 0 ≤ r g := by unfold r frac; positivity
  have hm := atBand hs hn (supp F g)
  unfold BandLayer at hm
  have hd : 16 ≤ 21*a+m := by
    have hh := deep hs (supp F g)
    unfold a m frac
    field_simp
    rify at hh
    linarith
  have hN := nearOne hw g
  have hw' : ∑ u ∈ closedNbhd G g, (w u:ℝ) ≤ 1 := by exact_mod_cast hw g
  have cost := mul_le_mul_of_nonneg_right hw' hr
  have low (k : ℕ) (hk : k ≤ 2 - near G w g) : r g + k*m ≤ y := by
    have ht := (Nat.mul_le_mul_right _ hk).trans (rem_total hf w g)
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
    have hh := outside ha ar mn hd hm (show r g + m ≤ y by simpa using low 1 (by omega))
    rw [h,Nat.cast_zero]
    have e : frac H (mass F g) = r g := by unfold r; rw [eq]
    rw [e]
    linarith
  have wh : w g = 1 := by omega
  have he : 0.375 ≤ a := (mem_filter.mp (hb g h)).2
  have hi := inside he hr mn hd hm (low 2 (by omega))
  rw [ite_eq_right h] at eq
  have e : frac H (mass F g) = r g + a := by
    unfold a r frac
    rw [← eq,Nat.cast_add,add_div]
  rw [e,wh,Nat.cast_one]
  linarith

lemma oriented (hf : Star G H 2 F) (hs : Bound H 70) (hn : 0 < gamma H) :
    gamma G * gamma H ≤ ∑ x, F x := by
  obtain ⟨P,sub,sp,opt⟩ := maxSparse G (bigRows H F)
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
  let b := fun g => ∑ u ∈ closedNbhd G g, r u
  let S : V ⊕ V → Finset V := Sum.elim (fun g => {g}) (closedNbhd G)
  let c : V ⊕ V → ℝ := Sum.elim (fun _ => -16) p
  let B := 16*(gamma G:ℝ) - 8*P.card - (∑ u, r u) - 16*Fintype.card V
  have det (R : Finset V) : B ≤ ∑ i, if Disjoint R (S i) then c i else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [S,c,Sum.elim_inl,Sum.elim_inr,disjoint_singleton_right]
    rw [← sum_filter,show univ.filter (fun g => g ∉ R) = Rᶜ by ext; simp,sum_const,nsmul_eq_mul]
    have hR : ((Rᶜ).card:ℝ) + R.card = Fintype.card V := by exact_mod_cast card_compl_add_card R
    unfold B p r
    have hh := master hf hs hn hw opt R
    linarith!
  have av := average 0.8 (by norm_num) r (fun v => by unfold r frac; positivity) S c B det
  rw [Fintype.sum_sum_type] at av
  simp only [S,c,Sum.elim_inl,Sum.elim_inr,sum_singleton,neg_mul] at av
  have hsum := sum_le_sum (s := univ) fun g _ => localBound hf hs hn hw hb g
  dsimp only at hsum
  have cancel : ∑ g, (∑ u ∈ closedNbhd G g, (w u:ℝ))*r g = ∑ g, w g * b g := by
    simp only [b,sum_mul,mul_sum]
    exact (transposeSum G (fun g u => (w g:ℝ)*r u)).symm
  have ew : ∑ g, (w g:ℝ) = P.card := by simp [w]
  have hh : (gamma G : ℝ) ≤ ∑ g, frac H (mass F g) := by
    unfold B p at av
    unfold b r at cancel
    unfold r at av
    rw [sum_neg_distrib,← mul_sum] at av
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
      mul_assoc,ew,cancel] at hsum
    linarith
  unfold frac mass at hh
  rw [← sum_div, le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < gamma H)] at hh
  rw [Fintype.sum_prod_type]
  exact_mod_cast hh

end LowTwo

theorem two_of_bound70 (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hh : Bound H 70) : gamma G * gamma H ≤ gamma_k (G □ H) 2 := by
  obtain ⟨F,hf,_,eq⟩ := attain (G □ H) 2
  rw [← eq]
  by_cases hn : gamma H = 0
  · simp [hn]
  exact LowTwo.oriented (toStar G H hf) hh (Nat.pos_of_ne_zero hn)

/-- The low packing hypothesis can be on either factor. -/
theorem two_of_either_bound70 (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (h : Bound G 70 ∨ Bound H 70) : gamma G * gamma H ≤ gamma_k (G □ H) 2 := by
  rcases h with hg | hh
  · obtain ⟨F,hf,_,eq⟩ := attain (G □ H) 2
    by_cases hn : gamma G = 0
    · simp [hn]
    have bound := LowTwo.oriented (toStar G H hf).flip hg (Nat.pos_of_ne_zero hn)
    rwa [totalFlip,eq,mul_comm] at bound
  exact two_of_bound70 G H hh

end
end Vizing
