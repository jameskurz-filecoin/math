module
public import Vizing.SoloLayer

/-! Choosing projections for light targets and replacing missed parts. -/
@[expose] public section
namespace Vizing
open Finset Real
noncomputable section
set_option maxHeartbeats 4000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {F : V × W → ℕ} {X : Finset V} {Y : Finset W} {i : V}

variable {w : V → ℕ}

/-- The smaller projection suffices with at most one trimmed neighbor. -/
theorem TightThree.project (h : TightThree G H F X Y) (hw : IsTwoPacking G w) (i : V) :
    ∃ C : Finset W, C ⊆ supp F i ∧
      (near G w i ≤ 1 → smCard H Y C ≤ 1.5*axisMass H Y F i-axisProfit H Y F i) ∧
      (i ∈ X → ∀ k ∈ missedTargets H Y C,
        ∃ j ∈ (closedNbhd G i).erase i, 0 < remF F w j k) := by
  obtain ⟨z,hz,e⟩ := (bestOn_spec H Y F i).1
  let f (k : W) := if near G w i ≤ 1 then z k / 2 else 0
  refine ⟨cutCols F f i,?_,?_,?_⟩
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hk).2⟩
  · intro a
    have cnt : 2*(cutCols F f i).card + bestOn H Y F i ≤ 3*mass F i := by
      rw [← e]
      unfold cutCols mass
      rw [card_filter,mul_sum,← sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro j _
      simp only [f,a,ite_true]
      have := hz.1.le_two j
      interval_cases z j <;> norm_num <;> split_ifs <;> omega
    have pn : (0:ℝ) < gammaSet H Y := by exact_mod_cast h.pos.2
    rify at cnt
    unfold smCard axisMass axisProfit
    field_simp
    linarith
  intro hi k hk
  have cap (j : W) : ∑ v ∈ closedNbhd H j, f v ≤ 2-near G w i := by
    by_cases a : near G w i ≤ 1
    · have b : 2 * (∑ v ∈ closedNbhd H j, f v) ≤ 2 := by
        rw [mul_sum]
        apply le_trans _ (hz.1 j)
        exact sum_le_sum fun v _ => by simp only [f,a,ite_true]; omega
      omega
    simp [f,a]
  have u := rectCutOpen h.rect cap hi hk
  have n := near_le hw i
  by_contra! none
  have bad : ∑ j ∈ (closedNbhd G i).erase i, F (j,k) ≤ near G w i := by
    apply sum_le_sum
    intro j hj
    have m := none j hj
    unfold remF at m
    unfold flag
    omega
  omega

lemma smSwap {P : V → Finset W} {U R : Finset V}
    (h : TightThree G H F X Y) (small : ratio60 H Y ≤ 0.381) (sub : U ⊆ X)
    (hx : ∀ i ∈ U, Disjoint R (closedNbhd G i))
    (surv : ∀ i ∈ X, ∀ k ∈ missedTargets H Y (P i),
      ∃ j ∈ (closedNbhd G i).erase i, 0 < remF F w j k) :
    3.19635*gammaSet G U ≤ 7*(∑ i ∈ U, smCard H Y (P i)) +
      ∑ j ∈ Rᶜ, (rest F w j:ℝ)/gammaSet H Y := by
  obtain ⟨T,hT,hcard⟩ := exists_min_cover G U
  have assign : ∀ g, ∃ i, g ∈ U → i ∈ T ∧ g ∈ closedNbhd G i := by
    intro g
    by_cases hg : g ∈ U
    · obtain ⟨i,hi,he⟩ := mem_closedNbhdSet.mp (hT hg)
      exact ⟨i, fun _ => ⟨hi,he⟩⟩
    exact ⟨g,fun h => (hg h).elim⟩
  choose f hf' using assign
  let A (g : V) := if g ∈ T then g else f g
  have hA : ∀ g ∈ U, A g ∈ T ∧ g ∈ closedNbhd G (A g) := by
    intro g hg
    unfold A
    split
    · exact ⟨by assumption,self_mem_closedNbhd G g⟩
    exact hf' g hg
  let C (i : V) := (U.filter fun g => A g = i).biUnion P
  let M (i : V) := missedTargets H Y (C i)
  have sumC : ∑ i ∈ T, (C i).card ≤ ∑ g ∈ U, (P g).card := by
    apply le_trans _ (sum_fiberwise_of_maps_to (g := A) (t := T)
      (fun g hg => (hA g hg).1) (fun g => (P g).card)).le
    exact sum_le_sum fun i _ => card_biUnion_le
  have col (h : W) : (T.filter fun i => h ∈ M i).card ≤ ∑ u ∈ Rᶜ, remF F w u h := by
    let B := T.filter fun i => h ∈ M i
    let L := (Rᶜ).filter fun u => 0 < remF F w u h
    have cov : Covers G ((T \ B) ∪ L) U := by
      intro g hg
      obtain ⟨hi,he⟩ := hA g hg
      by_cases hb : A g ∈ B
      · have hm : h ∈ missedTargets H Y (P g) := by
          apply mem_sdiff.mpr
          refine ⟨(mem_sdiff.mp (mem_filter.mp hb).2).1,fun hh => (mem_sdiff.mp (mem_filter.mp hb).2).2 ?_⟩
          obtain ⟨v,hv,hv'⟩ := mem_closedNbhdSet.mp hh
          exact mem_closedNbhdSet.mpr ⟨v,mem_biUnion.mpr
            ⟨g,mem_filter.mpr ⟨hg,rfl⟩,hv⟩,hv'⟩
        obtain ⟨u,hu,hpos⟩ := surv g (sub hg) h hm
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
  have sumU : ∑ i ∈ T, (M i).card ≤ ∑ u ∈ Rᶜ, rest F w u := by
    calc
      _ = ∑ h, (T.filter fun i => h ∈ M i).card := by
        simp only [card_filter]
        rw [sum_comm]
        simp
      _ ≤ ∑ h, ∑ u ∈ Rᶜ, remF F w u h := sum_le_sum fun h _ => col h
      _ = _ := sum_comm

  have hsum := sum_le_sum (s := T) (fun i _ => (h.smLayer small (C i)).2.2.2.2.2.2)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,hcard] at hsum
  have pc : (∑ i ∈ T, smCard H Y (C i)) ≤ ∑ g ∈ U, smCard H Y (P g) := by
    unfold smCard
    rw [← sum_div,← sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast sumC) (by positivity)
  have pm : (∑ i ∈ T, smCard H Y (missedTargets H Y (C i))) ≤
      ∑ j ∈ Rᶜ, (rest F w j:ℝ)/gammaSet H Y := by
    unfold smCard
    rw [← sum_div,← sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast sumU) (by positivity)
  linarith only [hsum,pc,pm]
end
end Vizing
