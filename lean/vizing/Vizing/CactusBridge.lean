module

public import Vizing.CactusAndKneser3

@[expose] public section

/-!
# Cacti via maximal 2-connected induced subgraphs

Connectivity after deleting a vertex is Mathlib reachability in the induced graph.
The block condition uses graph isomorphism and makes no reference to certificates.
-/

open Finset SimpleGraph
namespace Vizing.FairCert

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
  {H : SimpleGraph W} {A B : Finset W}

/-- On at least three vertices, connectivity after each single deletion. -/
def TwoConnectedOn (H : SimpleGraph W) (A : Finset W) : Prop :=
  3 ≤ A.card ∧ ∀ v ∈ A, (H.induce (↑(A.erase v) : Set W)).Preconnected

/-- Every nontrivial block is a cycle. Edges, isolates and disconnected graphs are allowed. -/
def IsCactus (H : SimpleGraph W) : Prop :=
  ∀ B, Maximal (TwoConnectedOn H) B →
    ∃ n, 3 ≤ n ∧ Nonempty (SimpleGraph.cycleGraph n ≃g H.induce (↑B : Set W))

private lemma two_neighbors (h : TwoConnectedOn H A) {x : W} (hx : x ∈ A) :
    ∃ y ∈ A, ∃ z ∈ A, H.Adj x y ∧ H.Adj x z ∧ y ≠ z := by
  have step (v : W) (hv : v ∈ A) (hne : x ≠ v) :
      ∃ y ∈ A, H.Adj x y ∧ y ≠ v := by
    obtain ⟨t, ht, ht'⟩ := not_subset.mp (show ¬ A ⊆ {x, v} from fun hs => by
      have := (card_le_card hs).trans (card_insert_le _ _)
      rw [card_singleton] at this
      have := h.1
      omega)
    simp only [mem_insert, mem_singleton, not_or] at ht'
    let a : (↑(A.erase v) : Set W) := ⟨x, mem_erase.mpr ⟨hne, hx⟩⟩
    let b : (↑(A.erase v) : Set W) := ⟨t, mem_erase.mpr ⟨ht'.2, ht⟩⟩
    have first {c : (↑(A.erase v) : Set W)}
        (p : (H.induce (↑(A.erase v) : Set W)).Walk a c) (hc : c ≠ a) :
        ∃ y ∈ A, H.Adj x y ∧ y ≠ v := by
      cases p with
      | nil => exact (hc rfl).elim
      | @cons _ y _ e _ =>
        obtain ⟨hn, hy⟩ := mem_erase.mp y.property
        exact ⟨y, hy, induce_adj.mp e, hn⟩
    exact first (h.2 v hv a b).some (fun e => ht'.1 (congrArg Subtype.val e))
  obtain ⟨v, hv⟩ : (A.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hx]
    have := h.1
    omega
  obtain ⟨hn, hv⟩ := mem_erase.mp hv
  obtain ⟨y, hy, e, -⟩ := step v hv hn.symm
  obtain ⟨z, hz, f, hzy⟩ := step y hy e.ne
  exact ⟨y, hy, z, hz, e, f, hzy.symm⟩

/-- Deleting even one vertex from a cycle precludes a 2-connected subgraph.
Rotate the missing vertex to zero and take the least remaining index. -/
private lemma whole_cycle {n : ℕ} (c : CycleOrder H B (n+3))
    (h : TwoConnectedOn H A) (hab : A ⊆ B) : A = B := by
  apply Subset.antisymm hab
  intro x hx
  by_contra hxa
  obtain ⟨i, rfl⟩ := (c.onto _).mp hx
  let d := c.turn i false
  have hz : d.v 0 ∉ A := by simpa [d, CycleOrder.turn] using hxa
  let S := univ.filter fun j => d.v j ∈ A
  have ne : S.Nonempty := by
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by have := h.1; omega)
    obtain ⟨j, rfl⟩ := (d.onto _).mp (hab ha)
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨j, hj, hm⟩ := exists_min_image S Fin.val ne
  obtain ⟨y, hy, z, ht, e, f, hyz⟩ := two_neighbors h (mem_filter.mp hj).2
  have unique (k : Fin (n+3)) (hk : d.v k ∈ A) (he : H.Adj (d.v j) (d.v k)) :
      k.val = j.val + 1 := by
    have lo := hm k (mem_filter.mpr ⟨mem_univ _, hk⟩)
    have pos : j.val ≠ 0 := fun h0 =>
      hz ((show j = 0 from Fin.ext h0) ▸ (mem_filter.mp hj).2)
    rw [d.adj, CycleOrder.linear_adj (by omega)] at he
    omega
  obtain ⟨k, rfl⟩ := (d.onto _).mp (hab hy)
  obtain ⟨l, rfl⟩ := (d.onto _).mp (hab ht)
  exact hyz (congrArg d.v (Fin.ext ((unique k hy e).trans (unique l ht f).symm)))

variable [Fintype W] [DecidableRel H.Adj]

private lemma cactus_block (hc : IsCactus H) (ha : TwoConnectedOn H A) :
    CactusBlocks H A := by
  classical
  let L := (univ : Finset W).powerset.filter fun B => A ⊆ B ∧ TwoConnectedOn H B
  obtain ⟨B, hb, hm⟩ := L.exists_max_image card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), Subset.refl _, ha⟩⟩
  obtain ⟨hab, hb⟩ := (mem_filter.mp hb).2
  have maxB : Maximal (TwoConnectedOn H) B := by
    refine ⟨hb, fun C hC hbc => ?_⟩
    have le := hm C (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hab.trans hbc, hC⟩)
    exact (eq_of_subset_of_card_le hbc le).ge
  obtain ⟨n, hn, ⟨e⟩⟩ := hc B maxB
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let c : CycleOrder H B (m+3) := {
    v := fun i => (e i).val
    inj := fun _ _ h => e.injective (Subtype.ext h)
    onto := by
      intro x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := e.surjective ⟨x,hx⟩
        exact ⟨i, congrArg Subtype.val hi⟩
      · rintro ⟨i, rfl⟩
        exact (e i).property
    adj := fun _ _ => e.map_adj_iff }
  rw [whole_cycle c ha hab]
  exact .cycle hn c

/-- A disconnected deletion splits the graph into two strictly smaller pieces.
This also works when the original graph is disconnected. -/
private lemma split_deletion {v : W} (hv : v ∈ A)
    (h : ¬ (H.induce (↑(A.erase v) : Set W)).Preconnected) :
    ∃ P Q, P ⊂ A ∧ Q ⊂ A ∧ A = P ∪ Q ∧ Cut H P Q v := by
  classical
  let U : Set W := ↑(A.erase v)
  unfold SimpleGraph.Preconnected at h
  push Not at h
  obtain ⟨x, y, hxy⟩ := h
  let R (z : W) := ∃ hz : z ∈ U, (H.induce U).Reachable x ⟨z,hz⟩
  let S := A.filter R
  have hx : x.val ∈ S := mem_filter.mpr ⟨(mem_erase.mp x.property).2, x.property, .refl _⟩
  have hy : y.val ∉ S := fun hy => hxy (mem_filter.mp hy).2.choose_spec
  have hn : v ∉ S := fun h => (mem_erase.mp (mem_filter.mp h).2.choose).1 rfl
  have sub : S ⊆ A := filter_subset _ _
  refine ⟨insert v S, A \ S, (ssubset_iff_of_subset (insert_subset hv sub)).mpr
    ⟨y, (mem_erase.mp y.property).2, ?_⟩, (ssubset_iff_of_subset sdiff_subset).mpr
    ⟨x, sub hx, fun h => (mem_sdiff.mp h).2 hx⟩, ?_, mem_insert_self _ _,
    mem_sdiff.mpr ⟨hv,hn⟩, ?_, ?_⟩
  · exact fun h => hy ((mem_insert.mp h).resolve_left (mem_erase.mp y.property).1)
  · ext z
    simp only [mem_union, mem_insert, mem_sdiff]
    by_cases h : z ∈ S
    · simp [h, sub h]
    · by_cases e : z = v <;> simp [e, hv, h]
  · intro z hz hw
    exact (mem_insert.mp hz).resolve_right (mem_sdiff.mp hw).2
  · intro z hz t ht nz nt hzt
    have zs := (mem_insert.mp hz).resolve_left nz
    obtain ⟨hu, hr⟩ := (mem_filter.mp zs).2
    obtain ⟨ha, hs⟩ := mem_sdiff.mp ht
    apply hs
    refine mem_filter.mpr ⟨ha, mem_erase.mpr ⟨nt, ha⟩, ?_⟩
    rcases mem_closedNbhd.mp hzt with e | e
    · exact (hs (e ▸ zs)).elim
    · exact hr.trans (SimpleGraph.Adj.reachable (induce_adj.mpr e.symm))

/-- Every induced subgraph of a cactus has a block assembly. -/
theorem IsCactus.blocks (hc : IsCactus H) (A : Finset W) : CactusBlocks H A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hs : A.card ≤ 2
    · exact .small hs
    by_cases ha : TwoConnectedOn H A
    · exact cactus_block hc ha
    have hn : ¬ ∀ v ∈ A, (H.induce (↑(A.erase v) : Set W)).Preconnected :=
      fun h => ha ⟨by omega, h⟩
    push Not at hn
    obtain ⟨v, hv, h⟩ := hn
    obtain ⟨P, Q, hp, hq, e, cut⟩ := split_deletion hv h
    exact e.symm ▸ CactusBlocks.glue (ih P hp) (ih Q hq) cut

theorem vizing_of_isCactus (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (SimpleGraph.boxProd G H).Adj] (h : IsCactus H) :
    gamma G * gamma H ≤ gamma (SimpleGraph.boxProd G H) :=
  vizing_cactus G H (h.blocks univ)

end Vizing.FairCert
#print axioms Vizing.FairCert.IsCactus.blocks
#print axioms Vizing.FairCert.vizing_of_isCactus
