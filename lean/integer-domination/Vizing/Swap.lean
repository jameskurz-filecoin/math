module

public import Vizing.Rows

/-! Column swaps for uncovered light rows. Assign covering centers to themselves,
then replace missed parts by all residual witnesses outside the sampled set. -/

@[expose] public section

namespace Vizing
open Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {w : V → ℕ}

lemma swapCost (hf : Good G H F) (hw : IsTwoPacking G w) {A j : ℕ}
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
        have hn := near_le hw g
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
end
end Vizing
