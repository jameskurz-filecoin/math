module

public import Vizing.MathlibBridge

@[expose] public section

/-! Coupling the row supports through the actual neighbors of a missed label. -/
namespace Vizing.Round13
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

def active (H : SimpleGraph W) [DecidableRel H.Adj] (f : W → W) (T : Finset W) :=
  if T.card = 1 then closedNbhdSet H T ∪ T.image f else closedNbhdSet H T

def inner (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) :=
  (closedNbhdSet H T \ T) \ closedNbhdSet H (univ \ closedNbhdSet H T)

def Check (H : SimpleGraph W) [DecidableRel H.Adj] (f : W → W) (k : ℕ) (T : Finset W) : Prop :=
  let J := inner H T
  let a := (active H f T).card + T.card + J.card
  a ≤ k*T.card ∨ (a ≤ k*T.card+1 ∧ ∃ h ∈ univ \ closedNbhdSet H T,
    f h ∈ J ∧ univ \ closedNbhdSet H J ⊆ {h})

instance (H : SimpleGraph W) [DecidableRel H.Adj] (f : W → W) (k : ℕ) (T : Finset W) :
    Decidable (Check H f k T) := by unfold Check; dsimp only; infer_instance

theorem coupled {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D)
    (f : W → W) (k : ℕ) (ck : ∀ T, Check H f k T) :
    2 * gamma G * Fintype.card W ≤ k * D.card := by
  classical
  let T := layerG D
  let A := fun g => active H f (T g)
  let J := fun g => (closedNbhdSet H (T g) \ T g).filter fun s =>
    ∀ u, G.Adj g u → s ∉ A u
  have act (g) : closedNbhdSet H (T g) ⊆ A g := by
    unfold A active
    split
    · exact subset_union_left
    · exact Subset.rfl
  have ta (g) := (subset_closedNbhdSet H (T g)).trans (act g)
  have miss (g : V) (h : W) (hh : h ∉ closedNbhdSet H (T g)) :
      ∃ u, G.Adj g u ∧ h ∈ T u := by
    have mem (u y) (m : (u,y) ∈ D) : y ∈ T u :=
      mem_image.mpr ⟨(u,y),mem_filter.mpr ⟨m,rfl⟩,rfl⟩
    rcases box_dom_dichotomy hd g h with ⟨u,hu,m⟩ | ⟨y,hy,m⟩
    · rcases mem_closedNbhd.mp hu with rfl | e
      · exact (hh (subset_closedNbhdSet H _ (mem _ _ m))).elim
      exact ⟨u,e,mem _ _ m⟩
    exact (hh (mem_closedNbhdSet.mpr ⟨y,mem _ _ m,mem_closedNbhd_comm.mp hy⟩)).elim
  have cost (g) : (A g).card + (T g).card + (J g).card ≤ k * (T g).card := by
    have ji : J g ⊆ inner H (T g) := by
      intro s hs
      obtain ⟨hs,hn⟩ := mem_filter.mp hs
      refine mem_sdiff.mpr ⟨hs,fun h => ?_⟩
      obtain ⟨y,hy,he⟩ := mem_closedNbhdSet.mp h
      obtain ⟨u,e,m⟩ := miss g y (mem_sdiff.mp hy).2
      exact hn u e (act u (mem_closedNbhdSet.mpr ⟨y,m,he⟩))
    have c := ck (T g)
    unfold Check at c
    dsimp only at c
    change (active H f (T g)).card + _ + _ ≤ _
    rcases c with c | ⟨c,h,hh,hf,hsub⟩
    · exact (Nat.add_le_add_left (card_le_card ji) _).trans c
    obtain ⟨u,e,m⟩ := miss g h (mem_sdiff.mp hh).2
    have avoid : ∀ s ∈ J g, s ∉ A u := fun s hs => (mem_filter.mp hs).2 u e
    have strict : (J g).card < (inner H (T g)).card := by
      apply card_lt_card
      refine ⟨ji,fun rev => ?_⟩
      have eq : T u = {h} := by
        apply Subset.antisymm _ (singleton_subset_iff.mpr m)
        intro y hy
        refine hsub (mem_sdiff.mpr ⟨mem_univ _,fun hn => ?_⟩)
        obtain ⟨s,hs,he⟩ := mem_closedNbhdSet.mp hn
        exact avoid s (rev hs) (act u (mem_closedNbhdSet.mpr ⟨y,hy,mem_closedNbhd_comm.mp he⟩))
      apply avoid (f h) (rev hf)
      simp [A,active,eq]
    omega
  let C := fun g => T g ∪ J g
  have line (s : W) :
      2 * gamma G ≤ (univ.filter fun g => s ∈ A g).card + (univ.filter fun g => s ∈ C g).card := by
    apply half
    · intro g hg
      obtain ⟨-,h⟩ := mem_filter.mp hg
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp h with h|h
      · exact ta g h
      exact act g (mem_sdiff.mp (mem_filter.mp h).1).1
    · intro g hg
      obtain ⟨u,e,m⟩ := miss g s (fun h => hg (mem_filter.mpr ⟨mem_univ _,act g h⟩))
      exact mem_closedNbhdSet.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,mem_union_left _ m⟩,
        mem_closedNbhd.mpr (.inr e.symm)⟩
    · intro g _ hc
      have hn : s ∉ C g := fun h => hc (mem_filter.mpr ⟨mem_univ _,h⟩)
      by_cases h : s ∈ closedNbhdSet H (T g)
      · by_contra ne
        apply hn
        refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,fun m => hn (mem_union_left _ m)⟩,?_⟩)
        exact fun u e m => ne ⟨u,mem_filter.mpr ⟨mem_univ _,m⟩,e⟩
      obtain ⟨u,e,m⟩ := miss g s h
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,ta u m⟩,e⟩
  have swap (L : V → Finset W) :
      ∑ s, (univ.filter fun g => s ∈ L g).card = ∑ g, (L g).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp
  have b := sum_le_sum (s := univ) (fun s _ => line s)
  rw [sum_const,card_univ,smul_eq_mul,mul_comm,sum_add_distrib,swap,swap,← sum_add_distrib] at b
  have tot : ∑ g, (T g).card = D.card := by
    unfold T; rw [sum_card_layerG]; simp [sliceG]
  refine b.trans ?_
  rw [← tot,mul_sum]
  exact sum_le_sum fun g _ => by
    unfold C
    have := card_union_le (T g) (J g)
    have := cost g
    omega

end Vizing.Round13
#print axioms Vizing.Round13.coupled

namespace Vizing.Round13
open Finset
abbrev F := Fin 12
def edge (i j : F) : Bool :=
  j == i+1 || j == i-1 || j == (if i.val % 2 == 0 then i+5 else i-5)
def franklin : SimpleGraph F where
  Adj i j := edge i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel franklin.Adj := fun _ _ => by unfold franklin; infer_instance

def shift (i : F) : F := if i.val % 2 == 0 then i+4 else i-4

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def ball (i : F) : Finset F := {i,i+1,i-1,if i.val % 2 == 0 then i+5 else i-5}
lemma ball_eq : ball = closedNbhd franklin := by
  funext i
  ext j
  revert i j
  decide
def nbs (T : Finset F) := T.biUnion ball
lemma nbs_eq : nbs = closedNbhdSet franklin := by
  unfold nbs closedNbhdSet
  rw [ball_eq]
def fast (T : Finset F) : Prop :=
  let C := nbs T
  let J := C.filter fun x => x ∉ T ∧ ball x ⊆ C
  let a := (if T.card = 1 then C ∪ T.image shift else C).card + T.card + J.card
  a ≤ 6*T.card ∨ (a ≤ 6*T.card+1 ∧ ∃ h ∈ univ, h ∉ C ∧
    shift h ∈ J ∧ ∀ i : F, i = h ∨ i ∈ nbs J)
instance (T : Finset F) : Decidable (fast T) := by unfold fast; dsimp only; infer_instance
lemma fast_ok (T : Finset F) (ht : fast T) : Check franklin shift 6 T := by
  unfold fast at ht
  rw [nbs_eq, ball_eq] at ht
  have e : (closedNbhdSet franklin T).filter (fun x => x ∉ T ∧
      closedNbhd franklin x ⊆ closedNbhdSet franklin T) = inner franklin T := by
    ext x
    simp only [inner,mem_filter,mem_sdiff]
    have aux : x ∉ closedNbhdSet franklin (univ \ closedNbhdSet franklin T) ↔
        closedNbhd franklin x ⊆ closedNbhdSet franklin T := by
      constructor
      · intro hn y hy
        by_contra hh
        exact hn (mem_closedNbhdSet.mpr ⟨y,mem_sdiff.mpr ⟨mem_univ _,hh⟩,mem_closedNbhd_comm.mp hy⟩)
      · intro hn hy
        obtain ⟨y,h,e⟩ := mem_closedNbhdSet.mp hy
        exact (mem_sdiff.mp h).2 (hn (mem_closedNbhd_comm.mp e))
    rw [aux, and_assoc]
  dsimp only at ht
  rw [e] at ht
  rcases ht with h | ⟨h,y,_,hy,hs,hj⟩
  · exact Or.inl h
  refine Or.inr ⟨h,y,mem_sdiff.mpr ⟨mem_univ _,hy⟩,hs,fun i hi => ?_⟩
  exact mem_singleton.mpr ((hj i).resolve_right (mem_sdiff.mp hi).2)

/-- Split the small subsets by their first available element. -/
private def sweep (A : Finset F) (xs : List F) (n : ℕ) : Prop :=
  ∀ T ⊆ xs.toFinset, T.card ≤ n → fast (T ∪ A)

private lemma leaf0 {A xs} (h : fast A) : sweep A xs 0 := by
  intro T _ ht
  simpa [card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)] using h

private lemma leafNil {A n} (h : fast A) : sweep A [] n := by
  intro T ht _
  have : T = ∅ := by simpa using ht
  simpa [this] using h

private lemma branch {A x xs n} (l : sweep A xs (n+1)) (r : sweep (insert x A) xs n) :
    sweep A (x :: xs) (n+1) := by
  intro T ht hc
  rw [List.toFinset_cons] at ht
  by_cases hx : x ∈ T
  · have hs : T.erase x ⊆ xs.toFinset := fun i hi =>
      (mem_insert.mp (ht (mem_of_mem_erase hi))).resolve_left (mem_erase.mp hi).1
    have he := card_erase_add_one hx
    have b := r _ hs (by omega)
    rwa [union_insert,← insert_union,insert_erase hx] at b
  exact l _ (fun i hi => (mem_insert.mp (ht hi)).resolve_left (fun e => hx (e ▸ hi))) hc

private lemma little : sweep ∅ [0,1,2,3,4,5,6,7,8,9,10,11] 3 := by
  repeat' first | apply branch | apply leaf0 | apply leafNil
  all_goals decide

lemma franklinCheck (T : Finset F) : Check franklin shift 6 T := by
  by_cases h : T.card ≤ 3
  · have hu : ([0,1,2,3,4,5,6,7,8,9,10,11] : List F).toFinset = univ := by decide
    apply fast_ok
    simpa using little T (hu.symm ▸ subset_univ T) h
  have ha : (active franklin shift T).card ≤ 12 := by
    simpa [F] using card_le_univ (active franklin shift T)
  have hj : inner franklin T ⊆ univ \ T := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_sdiff.mp hx).1).2⟩
  have he : (univ \ T).card + T.card = 12 := by
    simpa [F] using card_sdiff_add_card_eq_card (subset_univ T)
  left
  have := card_le_card hj
  omega

theorem vizing_franklin {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (SimpleGraph.boxProd G franklin).Adj] :
    gamma G * gamma franklin ≤ gamma (SimpleGraph.boxProd G franklin) := by
  rw [← gamma_congr (boxProd_eq_mathlib G franklin)]
  have h : gamma franklin ≤ 4 := by
    have c : IsDomSet franklin {0, 9, 2, 5} := by unfold IsDomSet Covers; decide
    exact (gammaSet_le_card c).trans (by decide)
  obtain ⟨D,hd,he⟩ := exists_min_cover (boxProd G franklin) univ
  have z := coupled hd shift 6 franklinCheck
  rw [show Fintype.card F = 12 by decide] at z
  change _ ≤ gammaSet _ _
  rw [← he]
  exact (Nat.mul_le_mul_left _ h).trans (by omega)
end Vizing.Round13
#print axioms Vizing.Round13.vizing_franklin
