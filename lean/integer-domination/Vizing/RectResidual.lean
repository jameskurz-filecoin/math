module

public import Vizing.RectDelete

/-! Two-sided replacement on arbitrary target rectangles, following Residual. -/

@[expose] public section

namespace Vizing
open Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {w : V → ℕ}


variable {U : Finset V} {D : Finset W}

lemma RectThree.miss (hf : RectThree G H F U D) {g : V} {h : W} (hg : g ∈ U)
    (hh : h ∈ D) (hm : h ∈ misses H (supp F g)) :
    3 ≤ ∑ i ∈ (closedNbhd G g).erase g, F (i,h) := by
  have hz : ∑ j ∈ closedNbhd H h, F (g,j) = 0 := by
    apply sum_eq_zero
    intro j hj
    by_contra hn
    exact (mem_sdiff.mp hm).2 (mem_closedNbhdSet.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hn⟩,mem_closedNbhd_comm.mp hj⟩)
  simpa only [hz,zero_add] using hf g hg h hh

lemma RectThree.swap (hf : RectThree G H F U D) (X : Finset V) (Y S : Finset W)
    (hx : X ⊆ U) (hy : Y ⊆ D) (hS : Covers H S (D \ Y)) :
    gammaSet H D * gammaSet G X ≤ S.card * gammaSet G X + weight F X +
      weight (fun x => F x.swap) Y := by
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
  have col (h : W) (hh : h ∈ Y) : (T.filter fun i => h ∈ U i).card ≤ (supp (fun x : W × V => F x.swap) h).card := by
    let B := T.filter fun i => h ∈ U i
    let L := supp (fun x : W × V => F x.swap) h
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
        have hp := hf.miss (hx hg) (hy hh) hm
        have hex : ∃ u ∈ (closedNbhd G g).erase g, 0 < F (u,h) := by
          by_contra! hz
          rw [sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (hz u hu))] at hp
          omega
        obtain ⟨u,hu,hpos⟩ := hex
        have hn' := (mem_erase.mp hu).2
        exact mem_closedNbhdSet.mpr ⟨u,mem_union_right _
          (mem_filter.mpr ⟨mem_univ _,hpos⟩),
          mem_closedNbhd_comm.mp hn'⟩
      exact mem_closedNbhdSet.mpr ⟨A g,mem_union_left _ (mem_sdiff.mpr ⟨hi,hb⟩),he⟩
    have hb : B ⊆ T := filter_subset _ _
    have he := (gammaSet_le_card cov).trans (card_union_le _ _)
    have he' := card_sdiff_add_card_eq_card hb
    change B.card ≤ L.card
    omega
  have sumU : ∑ i ∈ T, (Y ∩ U i).card ≤ weight (fun x => F x.swap) Y := by
    calc
      _ = ∑ h ∈ Y, (T.filter fun i => h ∈ U i).card := by
        simp only [card_filter]
        rw [sum_comm]
        simp
      _ ≤ _ := sum_le_sum fun h hh => col h hh
  have row (i : V) : gammaSet H D ≤ S.card + (C i).card + (Y ∩ U i).card := by
    have hc : Covers H ((S ∪ C i) ∪ (Y ∩ U i)) D := by
      intro h hh
      by_cases hy : h ∈ Y
      · by_cases hc : h ∈ closedNbhdSet H (C i)
        · obtain ⟨v,hv,hv'⟩ := mem_closedNbhdSet.mp hc
          exact mem_closedNbhdSet.mpr ⟨v,mem_union_left _ (mem_union_right _ hv),hv'⟩
        exact mem_closedNbhdSet.mpr ⟨h,mem_union_right _
          (mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨mem_univ _,hc⟩⟩),self_mem_closedNbhd H h⟩
      obtain ⟨v,hv,hv'⟩ := mem_closedNbhdSet.mp (hS (mem_sdiff.mpr ⟨hh,hy⟩))
      exact mem_closedNbhdSet.mpr ⟨v,mem_union_left _ (mem_union_left _ hv),hv'⟩
    exact (gammaSet_le_card hc).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have q := sum_le_sum (s := T) (fun i _ => row i)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
      hcard,mul_comm,mul_comm _ S.card] at q
  exact q.trans (Nat.add_le_add (Nat.add_le_add_left sumC _) sumU)


def TargetStage (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (F : V × W → ℕ) (U : Finset V) (D : Finset W) (C b : ℝ) :=
  ∃ A X, X ⊆ U ∧ Covers G A (U \ X) ∧
    A.card * (gammaSet H D : ℝ) + b * weight F X < C * gammaSet G U * gammaSet H D

lemma targetResidual (A X : Finset V) (hA : Covers G A (U \ X)) :
    gammaSet G U ≤ A.card + gammaSet G X := by
  obtain ⟨T,t,e⟩ := exists_min_cover G X
  have c : Covers G (A ∪ T) U := by
    intro v hv
    by_cases x : v ∈ X
    · obtain ⟨u,hu,vu⟩ := mem_closedNbhdSet.mp (t x)
      exact mem_closedNbhdSet.mpr ⟨u,mem_union_right _ hu,vu⟩
    obtain ⟨u,hu,vu⟩ := mem_closedNbhdSet.mp (hA (mem_sdiff.mpr ⟨hv,x⟩))
    exact mem_closedNbhdSet.mpr ⟨u,mem_union_left _ hu,vu⟩
  rw [← e]
  exact (gammaSet_le_card c).trans (card_union_le _ _)

theorem RectThree.impossible {C b L e : ℝ} (hf : RectThree G H F U D)
    (hm : 0 < gammaSet G U) (hn : 0 < gammaSet H D)
    (hC : C < 1) (hD : L < 1) (hb : 0 < b) (he : 0 < e)
    (h1 : 1 ≤ b*(1-L)) (h2 : 1 ≤ e*(1-C))
    (p : TargetStage G H F U D C b) (q : TargetStage H G (fun x => F x.swap) D U L e) : False := by
  obtain ⟨A,X,hx,c,h⟩ := p
  obtain ⟨S,Y,hy,d,k⟩ := q
  let m : ℝ := gammaSet G U
  let n : ℝ := gammaSet H D
  let r : ℝ := weight F X
  let t : ℝ := weight (fun x => F x.swap) Y
  have mp : 0 < m := by unfold m; exact_mod_cast hm
  have np : 0 < n := by unfold n; exact_mod_cast hn
  have rp : 0 ≤ r := Nat.cast_nonneg _
  have tp : 0 ≤ t := Nat.cast_nonneg _
  have leftBound : (1-C)*m*n + b*r < (m-A.card)*n := by unfold m n r; linarith
  have R : (1-L)*n*m + e*t < (n-S.card)*m := by unfold m n t; linarith
  have pos : 0 < n-S.card := pos_of_mul_pos_left
    (lt_trans (by have : 0 < 1-L := by linarith
                  positivity) R) mp.le
  have cross : (n-S.card)*(m-A.card) ≤ r+t := by
    have g : m ≤ A.card + (gammaSet G X : ℝ) := by unfold m; exact_mod_cast targetResidual A X c
    have s : n * gammaSet G X ≤ (S.card:ℝ)*gammaSet G X + r+t := by
      unfold n r t
      exact_mod_cast hf.swap X Y S hx hy d
    linarith [mul_le_mul_of_nonneg_left g pos.le]
  have P := mul_lt_mul_of_pos_left R (show 0 < (1-C)*m*n+b*r by
    have : 0 < 1-C := by linarith
    positivity)
  have Q := mul_lt_mul_of_pos_right leftBound (mul_pos pos mp)
  have M := mul_le_mul_of_nonneg_right cross (mul_pos mp np).le
  have a := mul_le_mul_of_nonneg_right h1 (show 0 ≤ r*n*m by positivity)
  have f := mul_le_mul_of_nonneg_right h2 (show 0 ≤ t*m*n by positivity)
  have j := mul_nonneg (show 0 ≤ (1-C)*m*n by
    have : 0 ≤ 1-C := by linarith
    positivity) (show 0 ≤ (1-L)*n*m by
      have : 0 ≤ 1-L := by linarith
      positivity)
  linarith only [P,Q,M,a,f,j,show 0 ≤ b*r*(e*t) by positivity]
end
end Vizing
