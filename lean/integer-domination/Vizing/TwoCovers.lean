module
public import Vizing.Product
@[expose] public section

/-! Two covers at demand two. The independent-set lemma is adapted from
Vizing.Round13 in the companion vizing-conjecture project. -/
namespace Vizing.TwoCovers
open Finset
set_option maxHeartbeats 2000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- A maximal independent set on the optional vertices and its complement
give two covers after including the compulsory vertices in both. -/
lemma half (G : SimpleGraph V) [DecidableRel G.Adj] (A C : Finset V) (sub : C ⊆ A)
    (out : ∀ g, g ∉ A → g ∈ closedNbhdSet G C)
    (inside : ∀ g ∈ A, g ∉ C → ∃ u ∈ A, G.Adj g u) :
    2 * gamma G ≤ A.card + C.card := by
  classical
  let B := A \ C
  let F := B.powerset.filter fun K => ∀ g ∈ K, ∀ u ∈ K, ¬ G.Adj g u
  obtain ⟨K, hk, mx⟩ := F.exists_max_image card ⟨∅, by simp [F]⟩
  obtain ⟨ks,ind⟩ : K ⊆ B ∧ ∀ g ∈ K, ∀ u ∈ K, ¬ G.Adj g u := by simpa [F] using hk
  have one : IsDomSet G (K ∪ C) := by
    intro g _
    by_cases ha : g ∈ A
    · by_cases hc : g ∈ C
      · exact subset_closedNbhdSet G _ (mem_union_right _ hc)
      by_contra hn
      have ne : ∀ u ∈ K, ¬ G.Adj g u := fun u hu e =>
        hn (mem_closedNbhdSet.mpr ⟨u, mem_union_left _ hu, mem_closedNbhd.mpr (.inr e.symm)⟩)
      have ng : g ∉ K := fun h => hn (subset_closedNbhdSet G _ (mem_union_left _ h))
      have h : insert g K ∈ F := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mpr ⟨ha,hc⟩) ks), ?_⟩
        intro x hx y hy
        rcases mem_insert.mp hx with rfl | hx1 <;> rcases mem_insert.mp hy with rfl | hy1
        · exact G.loopless.irrefl _
        · exact ne _ hy1
        · exact fun e => ne _ hx1 e.symm
        · exact ind _ hx1 _ hy1
      have := mx _ h
      rw [card_insert_of_notMem ng] at this
      omega
    obtain ⟨u,hu,h⟩ := mem_closedNbhdSet.mp (out _ ha)
    exact mem_closedNbhdSet.mpr ⟨u,mem_union_right _ hu,h⟩
  have ka : K ⊆ A := ks.trans sdiff_subset
  have two : IsDomSet G (A \ K) := by
    intro g _
    by_cases ha : g ∈ A
    · by_cases hg : g ∈ K
      · obtain ⟨u,hu,e⟩ := inside _ ha (mem_sdiff.mp (ks hg)).2
        exact mem_closedNbhdSet.mpr ⟨u,mem_sdiff.mpr ⟨hu,fun h => ind _ hg _ h e⟩,
          mem_closedNbhd.mpr (.inr e.symm)⟩
      exact subset_closedNbhdSet G _ (mem_sdiff.mpr ⟨ha,hg⟩)
    obtain ⟨u,hu,h⟩ := mem_closedNbhdSet.mp (out _ ha)
    exact mem_closedNbhdSet.mpr ⟨u,mem_sdiff.mpr ⟨sub hu,fun h => (mem_sdiff.mp (ks h)).2 hu⟩,h⟩
  have a : gamma G ≤ K.card + C.card := (gammaSet_le_card one).trans (card_union_le _ _)
  have b : gamma G ≤ (A \ K).card := gammaSet_le_card two
  have := card_sdiff_add_card_eq_card ka
  omega

def carriers (t : W → ℕ) := univ.filter fun i => 0 < t i

def deficient (H : SimpleGraph W) [DecidableRel H.Adj] (t : W → ℕ) :=
  univ.filter fun i => (∑ j ∈ closedNbhd H i, t j) < 2

def activeRows (H : SimpleGraph W) [DecidableRel H.Adj] (f : W → Finset W) (t : W → ℕ) :=
  (deficient H t)ᶜ ∪ (carriers t).biUnion f

def price (H : SimpleGraph W) [DecidableRel H.Adj] (f : W → Finset W) (t : W → ℕ) :=
  (activeRows H f t).card + (carriers t).card +
    ((activeRows H f t \ carriers t) \ (deficient H t).biUnion f).card

/-- Every label with fewer than two horizontal units activates its entire
assigned set in some neighboring row. -/
lemma receive {F : V × W → ℕ} (hf : Star G H 2 F) (g : V) {h : W}
    (hh : h ∈ deficient H (fun j => F (g,j))) :
    ∃ u, G.Adj g u ∧ 0 < F (u,h) := by
  have low := (mem_filter.mp hh).2
  by_contra! hn
  specialize hf g h
  rw [sum_product, ← add_sum_erase _ _ (self_mem_closedNbhd G g)] at hf
  have z (u : V) (hu : u ∈ (closedNbhd G g).erase g) :
      (∑ v ∈ closedNbhd H h, if u = g ∨ v = h then F (u,v) else 0) = 0 := by
    obtain ⟨ne,hu⟩ := mem_erase.mp hu
    have e := Nat.eq_zero_of_le_zero (hn u ((mem_closedNbhd.mp hu).resolve_left ne))
    simp [ne,e]
  simp only [true_or,ite_true,sum_eq_zero z,add_zero] at hf
  exact (not_lt_of_ge hf) low

theorem coupled {F : V × W → ℕ} (hf : Star G H 2 F)
    (f : W → Finset W) (self : ∀ h, h ∈ f h) :
    2 * gamma G * Fintype.card W ≤ ∑ g, price H f (fun h => F (g,h)) := by
  classical
  let T := fun g => carriers (fun h => F (g,h))
  let A := fun g => activeRows H f (fun h => F (g,h))
  let D := fun g => deficient H (fun h => F (g,h))
  let I := fun g => (A g \ T g).filter fun s => ∀ u, G.Adj g u → s ∉ A u
  let C := fun g => T g ∪ I g
  have ac (g : V) {h s : W} (m : h ∈ T g) (e : s ∈ f h) : s ∈ A g :=
    mem_union_right _ (mem_biUnion.mpr ⟨h,m,e⟩)
  have ji (g) : I g ⊆ (A g \ T g) \ (D g).biUnion f := by
    intro s hs
    obtain ⟨hs,hn⟩ := mem_filter.mp hs
    refine mem_sdiff.mpr ⟨hs,fun h => ?_⟩
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp h
    obtain ⟨u,e,m⟩ := receive hf g hy
    exact hn u e (ac u (mem_filter.mpr ⟨mem_univ _,m⟩) he)
  have line (s : W) :
      2 * gamma G ≤ (univ.filter fun g => s ∈ A g).card + (univ.filter fun g => s ∈ C g).card := by
    apply half
    · intro g hg
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp (mem_filter.mp hg).2 with h|h
      · exact ac g h (self s)
      exact (mem_sdiff.mp (mem_filter.mp h).1).1
    · intro g hg
      have miss : s ∈ D g := by
        by_contra no
        exact hg (mem_filter.mpr ⟨mem_univ _,mem_union_left _ (mem_compl.mpr no)⟩)
      obtain ⟨u,e,m⟩ := receive hf g miss
      exact mem_closedNbhdSet.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,mem_union_left _
        (mem_filter.mpr ⟨mem_univ _,m⟩)⟩,mem_closedNbhd.mpr (.inr e.symm)⟩
    · intro g hg hc
      have hn : s ∉ C g := fun h => hc (mem_filter.mpr ⟨mem_univ _,h⟩)
      by_contra ne
      apply hn
      refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨(mem_filter.mp hg).2,fun m => hn (mem_union_left _ m)⟩,?_⟩)
      exact fun u e m => ne ⟨u,mem_filter.mpr ⟨mem_univ _,m⟩,e⟩
  have swap (L : V → Finset W) :
      ∑ s, (univ.filter fun g => s ∈ L g).card = ∑ g, (L g).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp
  have b := sum_le_sum (s := univ) (fun s _ => line s)
  rw [sum_const,card_univ,smul_eq_mul,mul_comm,sum_add_distrib,swap,swap,← sum_add_distrib] at b
  apply b.trans
  apply sum_le_sum
  intro g _
  unfold price
  rw [add_assoc]
  exact Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left (card_le_card (ji g)) _)) _

/-- A one-factor criterion. Only the finitely many rows with entries at
most two need checking. -/
theorem criterion (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (f : W → Finset W) (self : ∀ h, h ∈ f h)
    (test : ∀ t : W → ℕ, (∀ h, t h ≤ 2) → gamma H * price H f t ≤
      2 * Fintype.card W * ∑ h, t h) :
    gamma G * gamma H ≤ gamma_k (G □ H) 2 := by
  obtain ⟨F,h,b,e⟩ := attain (G □ H) 2
  have l := coupled (toStar G H h) f self
  have u := sum_le_sum (s := univ) fun g _ => test (fun h => F (g,h)) (fun i => b (g,i))
  rw [← mul_sum,← mul_sum,← Fintype.sum_prod_type,e] at u
  by_cases hw : Fintype.card W = 0
  · have := (gammaSet_le_card (covers_self H univ)).trans (card_univ.le)
    unfold gamma at *
    simp [Nat.eq_zero_of_le_zero (this.trans hw.le)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*Fintype.card W by omega)
  nlinarith only [u,Nat.mul_le_mul_left (gamma H) l]

end Vizing.TwoCovers
