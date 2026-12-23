module

public import Vizing.Round9Extraction

@[expose] public section

/-! Central cells. A capped miss counts at most twice in an old block,
and a surviving center leaves room for only one miss. -/
namespace Vizing.Round9
open Finset
set_option maxHeartbeats 1600000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

def budget (T A B u c : ℕ) : Prop :=
  u + c ≤ 2 ∧ c ≤ 1 ∧ A + u ≤ T ∧ A + B + u ≤ T + 1 ∧
    (A ≠ 0 → c = 0 ∧ (u = 0 ∨ A + B + u ≤ T))

lemma combine {T A B u v c e : ℕ} (h : budget T A B u c) (h' : budget T B A v e) :
    4*A + 4*B + 3*u + 3*v + c + e ≤ 3 + 5*T := by
  unfold budget at *
  by_cases ha : A = 0 <;> by_cases hb : B = 0 <;> omega

end Vizing.Round9
namespace Vizing.VizingData
open Finset Vizing.Round9
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable (d : VizingData G H (3503/5000))

def clear : Prop := ∀ h ∈ d.PH, Cleared G d.PG (layerH d.D h) (d.R h)
def tile (p : V) (h : W) :=
  d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.2 ∈ closedNbhd H h)
def line (p : V) (h : W) :=
  d.D.filter (fun q => q.1 ∈ closedNbhd G p ∧ q.2 = h)
def kept (p : V) (h : W) := if p ∈ d.R h then 1 else 0
def capN (p : V) (h : W) := capped G (layerH d.D h) p

lemma witness (h : W) (g : V) (hg : g ∈ univ \ closedNbhdSet G (layerH d.D h)) :
    ∃ j ∈ closedNbhd H h, j ≠ h ∧ (g,j) ∈ d.D := by
  have no (i : V) (hi : i ∈ closedNbhd G g) (hm : (i,h) ∈ d.D) : False :=
    (mem_sdiff.mp hg).2 (mem_closedNbhdSet.mpr ⟨i,
      mem_image.mpr ⟨(i,h),mem_filter.mpr ⟨hm,rfl⟩,rfl⟩,mem_closedNbhd_comm.mp hi⟩)
  rcases box_dom_dichotomy d.hD g h with ⟨i,hi,hm⟩ | ⟨j,hj,hm⟩
  · exact (no i hi hm).elim
  · exact ⟨j,hj,fun he => no g (self_mem_closedNbhd _ _) (he ▸ hm),hm⟩

lemma cell_budget (hc : d.clear) {p : V} (hp : p ∈ d.PG) {h : W} (hh : h ∈ d.PH) :
    budget (d.tile p h).card (d.line p h).card (d.swap.line h p).card
      (d.capN p h) (d.kept p h) := by
  let U := (univ \ closedNbhdSet G (layerH d.D h)) ∩ closedNbhd G p
  let T := d.tile p h
  let A := d.line p h
  let B := d.D.filter (fun q => q.1 = p ∧ q.2 ∈ closedNbhd H h)
  have b : (d.swap.line h p).card = B.card := by
    change ((d.D.image Prod.swap).filter (fun q => q.1 ∈ closedNbhd H h ∧ q.2 = p)).card = _
    rw [card_filter_swap]
    simp [B,and_comm]
  rw [b]
  change budget T.card A.card B.card (min 2 U.card) (d.kept p h)
  have subA : A ⊆ T := by
    intro q hq
    obtain ⟨hq,hi,he⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq,hi,he.symm ▸ self_mem_closedNbhd _ _⟩
  have subB : B ⊆ T := by
    intro q hq
    obtain ⟨hq,he,hi⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq,he.symm ▸ self_mem_closedNbhd _ _,hi⟩
  have hu : A.card + U.card ≤ T.card := by
    have hs : U ⊆ (T \ A).image Prod.fst := by
      intro g hg
      obtain ⟨hg,hp'⟩ := mem_inter.mp hg
      obtain ⟨j,hj,ne,hm⟩ := d.witness h g hg
      exact mem_image.mpr ⟨(g,j),mem_sdiff.mpr ⟨mem_filter.mpr ⟨hm,hp',hj⟩,
        fun ha => ne (mem_filter.mp ha).2.2⟩,rfl⟩
    have hle := (card_le_card hs).trans card_image_le
    rw [card_sdiff_of_subset subA] at hle
    have := card_le_card subA
    omega
  have he : (A ∪ B).card + (U.erase p).card ≤ T.card := by
    have hs : U.erase p ⊆ (T \ (A ∪ B)).image Prod.fst := by
      intro g hg
      obtain ⟨hne,hg⟩ := mem_erase.mp hg
      obtain ⟨hg,hp'⟩ := mem_inter.mp hg
      obtain ⟨j,hj,ne,hm⟩ := d.witness h g hg
      refine mem_image.mpr ⟨(g,j),mem_sdiff.mpr ⟨mem_filter.mpr ⟨hm,hp',hj⟩,?_⟩,rfl⟩
      intro hab
      rcases mem_union.mp hab with ha | hb
      · exact ne (mem_filter.mp ha).2.2
      · exact hne (mem_filter.mp hb).2.1
    have hle := (card_le_card hs).trans card_image_le
    rw [card_sdiff_of_subset (union_subset subA subB)] at hle
    have := card_le_card (union_subset subA subB)
    omega
  have hab := card_union_add_card_inter A B
  have hkept : min 2 U.card + d.kept p h ≤ 2 ∧ d.kept p h ≤ 1 := by
    unfold kept; split
    · have : min 2 U.card ≤ 1 := (hc h hh).2 p hp (by assumption)
      omega
    · omega
  refine ⟨hkept.1,hkept.2,by omega,?_⟩
  by_cases hi : (A ∩ B).Nonempty
  · have hsub : A ∩ B ⊆ {(p,h)} := by
      intro q hq
      obtain ⟨ha,hb⟩ := mem_inter.mp hq
      exact mem_singleton.mpr (Prod.ext (mem_filter.mp hb).2.1 (mem_filter.mp ha).2.2)
    have hle := card_le_card hsub
    rw [card_singleton] at hle
    obtain ⟨q,hq⟩ := hi
    have hmem : (p,h) ∈ d.D := (mem_singleton.mp (hsub hq)) ▸ (mem_filter.mp (mem_inter.mp hq).1).1
    have hpc : p ∈ layerH d.D h := mem_image.mpr ⟨(p,h),mem_filter.mpr ⟨hmem,rfl⟩,rfl⟩
    have hn : U = ∅ := eq_empty_of_forall_notMem fun g hg =>
      (mem_sdiff.mp (mem_inter.mp hg).1).2 (mem_closedNbhdSet.mpr ⟨p,hpc,(mem_inter.mp hg).2⟩)
    have hk : p ∉ d.R h := fun hr => (mem_sdiff.mp (d.hR_sub h hh hr)).2
      (subset_closedNbhdSet G _ hpc)
    rw [hn,card_empty,kept,ite_eq_right hk]
    omega
  · have hz := not_nonempty_iff_eq_empty.mp hi
    rw [hz,card_empty] at hab
    constructor
    · by_cases hpu : p ∈ U
      · have := card_erase_add_one hpu; omega
      · rw [erase_eq_of_notMem hpu] at he; omega
    · intro ha
      obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero ha)
      obtain ⟨hm,hp',heq⟩ := mem_filter.mp hq
      have hpc : p ∈ closedNbhdSet G (layerH d.D h) :=
        mem_closedNbhdSet.mpr ⟨q.1,mem_image.mpr ⟨q,mem_filter.mpr ⟨hm,heq⟩,rfl⟩,
          mem_closedNbhd_comm.mp hp'⟩
      have hk : p ∉ d.R h := fun hr => (mem_sdiff.mp (d.hR_sub h hh hr)).2 hpc
      have hu' : p ∉ U := fun hpu => (mem_sdiff.mp (mem_inter.mp hpu).1).2 hpc
      rw [erase_eq_of_notMem hu'] at he
      rw [kept,ite_eq_right hk]
      omega

lemma cell_bound (hc : d.clear) (hc' : d.swap.clear) {p : V} (hp : p ∈ d.PG)
    {h : W} (hh : h ∈ d.PH) :
    4*(d.line p h).card + 4*(d.swap.line h p).card + 3*d.capN p h +
      3*d.swap.capN h p + d.kept p h + d.swap.kept h p ≤ 3 + 5*(d.tile p h).card := by
  apply combine (d.cell_budget hc hp hh)
  have hu := d.swap.cell_budget hc' hh hp
  have he : (d.swap.tile h p).card = (d.tile p h).card := by
    change ((d.D.image Prod.swap).filter (fun q => q.1 ∈ closedNbhd H h ∧ q.2 ∈ closedNbhd G p)).card = _
    rw [card_filter_swap]; simp [tile,and_comm]
  rw [he,d.twice] at hu
  exact hu
end Vizing.VizingData
