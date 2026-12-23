module

public import Vizing.Blocks
public import Vizing.Local
public import Vizing.Rounding
public import Vizing.Stage
public import Vizing.Pair0outer
public import Vizing.Pair0inner
public import Vizing.Pair1outer
public import Vizing.Pair1inner
public import Vizing.Pair2outer
public import Vizing.Pair2inner
public import Vizing.Pair3outer
public import Vizing.Pair3inner
public import Vizing.Pair4outer
public import Vizing.Pair4inner
public import Vizing.Pair5outer
public import Vizing.Pair5inner

/-! The deterministic cover, independent averaging, and the final factor choice.
The sums of transfers cancel by symmetry of the closed neighborhood relation. -/

@[expose] public section

namespace Vizing
open Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {w : V → ℕ}

lemma master (hf : Good G H F) {z : Bool} (hs : Small H z) (hn : 0 < gamma H)
    (hw : IsTwoPacking G w) (R : Finset V) :
    J z*gamma G ≤ J z*R.card + J z/3*rho2Set G (heavy H F) +
    (∑ u ∈ Rᶜ, frac H (rest F w u)) +
    ∑ g, if Disjoint R (closedNbhd G g) then price z (frac H (supp F g).card) else 0 := by
  let a := fun g => frac H (supp F g).card
  let X := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ a g < 0.1585
  let D := univ.filter fun g => Disjoint R (closedNbhd G g) ∧ 0.1585 ≤ a g
  have hm : gamma G ≤ R.card + gammaSet G D + gammaSet G X := by
    obtain ⟨T,hT,ht⟩ := exists_min_cover G D
    obtain ⟨L,hL,hl⟩ := exists_min_cover G X
    have hc : IsDomSet G (R ∪ T ∪ L) := by
      intro g hg
      by_cases hr : Disjoint R (closedNbhd G g)
      · by_cases hx : a g < 0.1585
        · obtain ⟨v,hv,he⟩ := mem_closedNbhdSet.mp (hL (mem_filter.mpr ⟨hg,hr,hx⟩))
          exact mem_closedNbhdSet.mpr ⟨v,mem_union_right _ hv,he⟩
        obtain ⟨v,hv,he⟩ := mem_closedNbhdSet.mp (hT (mem_filter.mpr ⟨hg,hr,le_of_not_gt hx⟩))
        exact mem_closedNbhdSet.mpr ⟨v,mem_union_left _ (mem_union_right _ hv),he⟩
      obtain ⟨v,hv,he⟩ := not_disjoint_iff.mp hr
      exact mem_closedNbhdSet.mpr ⟨v,mem_union_left _ (mem_union_left _ hv),mem_closedNbhd_comm.mp he⟩
    rw [← ht, ← hl]
    exact (gammaSet_le_card hc).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hd : 3 * gammaSet G D ≤ D.card + rho2Set G (heavy H F) := by
    apply (three_mul_gammaSet_le G D).trans
    exact Nat.add_le_add_left (rho2Set_mono G (fun g hg =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2.2⟩)) _
  have hx := swapCost hf hw (A := base z) (j := 700) (fun C => (layer hs C).2.2.2.2) R X (fun _ h => (mem_filter.mp h).2.1)
  have hp : 0 < (gamma H : ℝ) := by exact_mod_cast hn
  have hxr : J z*gammaSet G X ≤ 7*(∑ g ∈ X, a g) + ∑ u ∈ Rᶜ, frac H (rest F w u) := by
    unfold a frac J
    rw [← sum_div, ← sum_div]
    field_simp
    have hh : (base z : ℝ) * (gamma H : ℝ) * gammaSet G X ≤
        700 * (∑ g ∈ X, ((supp F g).card : ℝ)) + 100 * ∑ u ∈ Rᶜ, (rest F w u : ℝ) := by
      exact_mod_cast hx
    linarith
  have he : (∑ g, if Disjoint R (closedNbhd G g) then price z (a g) else 0) =
      7*(∑ g ∈ X, a g) + J z/3*D.card := by
    rw [mul_sum, mul_comm (J z/3), ← nsmul_eq_mul, ← sum_const]
    unfold X D
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    unfold price
    by_cases hr : Disjoint R (closedNbhd G g) <;> by_cases hl : a g < 0.1585 <;>
      simp [hr,hl,le_of_not_gt,not_le.mpr]
  rw [he]
  have hmr : (gamma G : ℝ) ≤ R.card + (gammaSet G D : ℝ) + gammaSet G X := by exact_mod_cast hm
  have hdr : 3*(gammaSet G D : ℝ) ≤ D.card + (rho2Set G (heavy H F) : ℝ) := by exact_mod_cast hd
  cases z <;> norm_num [J,base] at * <;> linarith

lemma oriented (hf : Good G H F) {z : Bool} (hs : Small H z) (hn : 0 < gamma H) :
    gamma G * gamma H ≤ ∑ x, F x := by
  obtain ⟨w,hw,ew⟩ := twoMax G (heavy H F)
  let r := rate H F w
  let v := fun u => frac H (rest F w u)
  let p := fun u => price z (frac H (supp F u).card)
  let b := fun g => ∑ u ∈ closedNbhd G g, r u
  let S : V ⊕ V → Finset V := Sum.elim (fun g => {g}) (closedNbhd G)
  let c : V ⊕ V → ℝ := Sum.elim (fun g => v g-J z) p
  let B := J z*gamma G - J z/3*rho2Set G (heavy H F) - J z*Fintype.card V
  have det (R : Finset V) : B ≤ ∑ i, if Disjoint R (S i) then c i else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [S,c,Sum.elim_inl,Sum.elim_inr,disjoint_singleton_right]
    have hR : (∑ g, if g ∉ R then v g-J z else 0) = ∑ g ∈ Rᶜ, (v g-J z) := by
      rw [← sum_filter, show univ.filter (fun g => g ∉ R) = Rᶜ by ext; simp]
    rw [hR, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hcard : ((Rᶜ).card : ℝ) + R.card = Fintype.card V := by exact_mod_cast card_compl_add_card R
    have h := master hf hs hn hw.1 R
    unfold B p v J at *
    have hh := congrArg (fun x : ℝ => (base z : ℝ)*x) hcard
    linarith!
  have av := average 0.42 (by norm_num) r (fun v => by unfold r rate; exact add_nonneg (by unfold frac; positivity) (boost_nn _ _)) S c B det
  rw [Fintype.sum_sum_type] at av
  simp only [S,c,Sum.elim_inl,Sum.elim_inr,sum_singleton] at av
  change B ≤ (∑ g, (v g-J z)*q (r g)) + ∑ g, p g*q (b g) at av
  have hsum : ∑ g, (J z + (v g-J z)*q (r g) + p g*q (b g) + J z/3*w g +
      (∑ u ∈ closedNbhd G g, fee z (w u))*r g) ≤
      ∑ g, (J z*frac H (mass F g) + fee z (w g)*b g) :=
    sum_le_sum fun g _ => rowCost hf hs hn hw g
  have cancel : ∑ g, (∑ u ∈ closedNbhd G g, fee z (w u))*r g = ∑ g, fee z (w g)*b g := by
    simp only [b,sum_mul,mul_sum]
    exact transposeSum G (fun g u => fee z (w u)*r g)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, cancel,
    ← mul_sum, ← Nat.cast_sum, ew] at hsum
  have hh : (gamma G : ℝ) ≤ ∑ g, frac H (mass F g) := by
    unfold B at *
    unfold v at *
    cases z <;> norm_num [J,base] at * <;> linarith
  unfold frac mass at hh
  rw [← sum_div, le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < gamma H)] at hh
  rw [Fintype.sum_prod_type]
  exact_mod_cast hh

private lemma plan0 : Plan 640 682 0.99 10.5 0.048 0.74 0.39 0.095 :=
  ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,Pair0outer,Pair0inner⟩

private lemma plan1 : Plan 367 391 0.904 100 0.005 0.82 0.845 0.063 :=
  ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,Pair1outer,Pair1inner⟩

private lemma plan2 : Plan 560 640 0.98 12 0.042 0.73 0.47 0.091 :=
  ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,Pair2outer,Pair2inner⟩

private lemma plan3 : Plan 367 447 0.916 50 0.01 0.72 0.88 0.078 :=
  ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,Pair3outer,Pair3inner⟩

private lemma plan4 : Plan 500 560 0.958 19 0.026 0.69 0.57 0.087 :=
  ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,Pair4outer,Pair4inner⟩

private lemma plan5 : Plan 367 500 0.947 24 0.021 0.63 0.83 0.089 :=
  ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,Pair5outer,Pair5inner⟩

omit [DecidableEq V] [DecidableEq W] in
lemma totalFlip (F : V × W → ℕ) : ∑ x : W × V, F x.swap = ∑ x, F x := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  rfl

lemma opposite (hf : Good G H F) (ht : ∑ x, F x < gamma G * gamma H)
    {u v : ℕ} (h : ¬ Bound H u) (r : 1000000 ≤ 4*u*v) : Bound G v := by
  by_contra j
  unfold Bound at h j
  push Not at h j
  obtain ⟨w,hw,ew⟩ := h
  obtain ⟨z,hz,ez⟩ := j
  have a := Nat.mul_le_mul ez.le ew.le
  have b := Nat.mul_le_mul_right (gamma G * gamma H) r
  linarith [rectangle60 hf hz hw]

lemma upperHalf (hf : Good G H F) (hm : 0 < gamma G) (hn : 0 < gamma H)
    (ht : ∑ x, F x < gamma G * gamma H) (hg : ¬ Bound G 367)
    (hh : ¬ Bound H 500) : False := by
  have ht' : ∑ x : W × V, F x.swap < gamma H * gamma G := by
    rw [totalFlip,Nat.mul_comm]; exact ht
  by_cases ha : Bound H 560
  · have s := buildStage hf hn ht hh ha plan4
    have t := buildStage hf.flip hm ht' hg (opposite hf ht hh (by norm_num : 1000000 ≤ 4*500*500)) plan5
    exact impossible hf hm hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) s t
  by_cases hb : Bound H 640
  · have s := buildStage hf hn ht ha hb plan2
    have t := buildStage hf.flip hm ht' hg (opposite hf ht ha (by norm_num : 1000000 ≤ 4*560*447)) plan3
    exact impossible hf hm hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) s t
  have s := buildStage hf hn ht hb (opposite hf.flip ht' hg (by norm_num : 1000000 ≤ 4*367*682)) plan0
  have t := buildStage hf.flip hm ht' hg (opposite hf ht hb (by norm_num : 1000000 ≤ 4*640*391)) plan1
  exact impossible hf hm hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) s t

theorem bhk_k_ge_four (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (k : ℕ) (hk : 4 ≤ k) :
    gamma G * gamma H ≤ gamma_k (G □ H) k := by
  obtain ⟨F,hf,_,he⟩ := attain (G □ H) k
  rw [← he]
  have hg := toGood G H hk hf
  by_cases hm : gamma G = 0
  · simp [hm]
  by_cases hn : gamma H = 0
  · simp [hn]

  replace hm := Nat.pos_of_ne_zero hm
  replace hn := Nat.pos_of_ne_zero hn
  by_cases hh : Bound H 367
  · exact oriented hg (z := false) hh hn
  by_cases h : Bound G 367
  · have left := oriented hg.flip (z := false) h hm
    rw [totalFlip,Nat.mul_comm] at left
    exact left
  by_contra! ht
  have ht' : ∑ x : W × V, F x.swap < gamma H * gamma G := by
    rw [totalFlip,Nat.mul_comm]; exact ht
  by_cases a : Bound H 500
  · by_cases b : Bound G 500
    · have s := buildStage hg hn ht hh a plan5
      have t := buildStage hg.flip hm ht' h b plan5
      exact impossible hg hm hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) s t
    exact upperHalf hg.flip hn hm ht' hh b
  exact upperHalf hg hm hn ht h a
end
end Vizing
