module

public import Vizing.BlockCertificates
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

@[expose] public section

/-!
# Weighted star certificates for line graphs

A star whose center is missed can only be satisfied if every neighbor of
its center is covered. In complete multipartite graphs this already gives
an edge dominating set. More generally we may restrict to a set of centers
and bound the number of its vertices on a single edge.
-/

open Finset SimpleGraph
namespace Vizing.FairCert

variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (F : SimpleGraph X) [DecidableRel F.Adj] [DecidableRel F.lineGraph.Adj]

/-- The endpoints covered by a set of edges. -/
def ends (D : Finset F.edgeSet) : Finset X :=
  D.biUnion fun e => e.val.toFinset

/-- A vertex star in the root, viewed as a target in its line graph. -/
def lineStar (x : X) : Finset F.edgeSet :=
  univ.filter fun e => x ∈ (e.val : Sym2 X)

variable {F}

omit [Fintype X] [DecidableRel F.Adj] [DecidableRel F.lineGraph.Adj] in
lemma mem_ends {D : Finset F.edgeSet} {x : X} :
    x ∈ ends F D ↔ ∃ e ∈ D, x ∈ (e.val : Sym2 X) := by
  simp [ends]

omit [Fintype X] [DecidableEq X] [DecidableRel F.Adj] [DecidableRel F.lineGraph.Adj] in
lemma edge_form (e : F.edgeSet) : ∃ x y, F.Adj x y ∧ e.val = s(x,y) := by
  rcases e with ⟨z,hz⟩
  induction z using Sym2.inductionOn with
  | mk x y => exact ⟨x, y, F.mem_edgeSet.mp hz, rfl⟩

lemma line_dom_iff {D : Finset F.edgeSet} {e : F.edgeSet} :
    e ∈ closedNbhdSet F.lineGraph D ↔ ∃ x ∈ ends F D, x ∈ (e.val : Sym2 X) := by
  rw [mem_closedNbhdSet]
  constructor
  · rintro ⟨f, hf, he⟩
    rcases mem_closedNbhd.mp he with rfl | hadj
    · obtain ⟨x, y, _, h⟩ := edge_form e
      have hx : x ∈ (e.val : Sym2 X) := by simp [h]
      exact ⟨x, mem_ends.mpr ⟨e, hf, hx⟩, hx⟩
    · obtain ⟨_, x, hx, he⟩ := lineGraph_adj_iff_exists.mp hadj
      exact ⟨x, mem_ends.mpr ⟨f, hf, hx⟩, he⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨f, hf, hfx⟩ := mem_ends.mp hx
    refine ⟨f, hf, mem_closedNbhd.mpr ?_⟩
    by_cases h : f = e
    · exact Or.inl h.symm
    · exact Or.inr (lineGraph_adj_iff_exists.mpr ⟨h, x, hfx, he⟩)

omit [Fintype X] [DecidableRel F.Adj] [DecidableRel F.lineGraph.Adj] in
lemma ends_card_le (D : Finset F.edgeSet) : (ends F D).card ≤ 2 * D.card := by
  unfold ends
  refine card_biUnion_le.trans ?_
  simp [fun e : F.edgeSet => Sym2.card_toFinset_of_not_isDiag e.val
    (F.not_isDiag_of_mem_edgeSet e.property), mul_comm]

variable (F)

/-- A maximal family covering two fresh endpoints per edge is dominating. -/
theorem twice_gamma_line_le : 2 * gamma F.lineGraph ≤ Fintype.card X := by
  let Q := univ.filter fun D : Finset F.edgeSet => 2 * D.card ≤ (ends F D).card
  obtain ⟨D, hD, hmax⟩ := Q.exists_max_image card ⟨∅, by simp [Q]⟩
  have hd := (mem_filter.mp hD).2
  have hdom : IsDomSet F.lineGraph D := by
    intro e _
    by_contra hn
    have hdis : Disjoint e.val.toFinset (ends F D) := by
      exact disjoint_left.mpr fun x hx hy => hn (line_dom_iff.mpr ⟨x, hy, Sym2.mem_toFinset.mp hx⟩)
    have he : e ∉ D := fun h => hn (subset_closedNbhdSet F.lineGraph D h)
    have hq : insert e D ∈ Q := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      unfold ends at hdis
      rw [card_insert_of_notMem he, ends, biUnion_insert, card_union_of_disjoint hdis,
        Sym2.card_toFinset_of_not_isDiag _ (F.not_isDiag_of_mem_edgeSet e.property)]
      unfold ends at hd
      omega
    have := hmax _ hq
    rw [card_insert_of_notMem he] at this
    omega
  exact (Nat.mul_le_mul_left 2 (gammaSet_le_card hdom)).trans (hd.trans (card_le_univ _))

variable {F}

/-- A missed star center forces all its neighbors to be covered. -/
lemma star_forces {D : Finset F.edgeSet} {x : X}
    (hs : Sat F.lineGraph D (lineStar F x)) (hx : x ∉ ends F D) :
    F.neighborFinset x ⊆ ends F D := by
  rcases hs with ⟨e, he⟩ | hs
  · obtain ⟨hd, hm⟩ := mem_inter.mp he
    exact (hx (mem_ends.mpr ⟨e, hd, (mem_filter.mp hm).2⟩)).elim
  intro y hy
  let e : F.edgeSet := ⟨s(x,y), F.mem_edgeSet.mpr ((F.mem_neighborFinset x y).mp hy)⟩
  obtain ⟨z, hz, he⟩ := line_dom_iff.mp (hs (show e ∈ lineStar F x by simp [lineStar, e]))
  rcases Sym2.mem_iff.mp (show z ∈ s(x,y) from he) with rfl | rfl
  · exact (hx hz).elim
  · exact hz

variable (F)

/-- Each root edge uses at most `b` points of `A`. -/
def EdgeCap (A : Finset X) (b : ℕ) : Prop :=
  ∀ e : F.edgeSet, (A ∩ e.val.toFinset).card ≤ b

omit [Fintype X] [DecidableRel F.Adj] [DecidableRel F.lineGraph.Adj] in
lemma cap_two (A : Finset X) : EdgeCap F A 2 := by
  intro e
  exact (card_le_card inter_subset_right).trans
    (Sym2.card_toFinset_of_not_isDiag _ (F.not_isDiag_of_mem_edgeSet e.property)).le

variable {F}

omit [Fintype X] [DecidableRel F.Adj] [DecidableRel F.lineGraph.Adj] in
lemma EdgeCap.bound {A : Finset X} {b : ℕ} (hc : EdgeCap F A b) (D : Finset F.edgeSet) :
    (A ∩ ends F D).card ≤ b * D.card := by
  have he : A ∩ ends F D = D.biUnion fun e => A ∩ e.val.toFinset := by
    ext x
    simp [ends]
    grind
  rw [he]
  refine card_biUnion_le.trans ((sum_le_sum (fun e _ => hc e)).trans ?_)
  simp [mul_comm]

/-- Below the domination threshold, no center in `A` can have all its
neighbors covered while itself remaining uncovered. -/
def StarCondition (F : SimpleGraph X) [DecidableRel F.Adj] [DecidableRel F.lineGraph.Adj]
    (A : Finset X) : Prop :=
  ∀ x ∈ A, ∀ D : Finset F.edgeSet, x ∉ ends F D → F.neighborFinset x ⊆ ends F D →
    gamma F.lineGraph ≤ D.card

theorem star_fair {A : Finset X} {b : ℕ} (hc : EdgeCap F A b)
    (hs : StarCondition F A) (hn : b * gamma F.lineGraph ≤ A.card) :
    Fair F.lineGraph A.card (lineStar F)
      (fun x => if x ∈ A then gamma F.lineGraph else 0) := by
  intro D
  let T := A.filter fun x => Sat F.lineGraph D (lineStar F x)
  have he : (∑ x, if Sat F.lineGraph D (lineStar F x) then
      (if x ∈ A then gamma F.lineGraph else 0) else 0) = T.card * gamma F.lineGraph := by
    rw [← smul_eq_mul, ← sum_const]
    have ht : T = univ.filter (fun x => Sat F.lineGraph D (lineStar F x) ∧ x ∈ A) := by
      ext x
      simp [T, and_comm]
    rw [ht, sum_filter]
    exact sum_congr rfl fun x _ => by split_ifs <;> tauto
  rw [he]
  by_cases h : gamma F.lineGraph ≤ D.card
  · exact Nat.mul_le_mul (card_filter_le ..) h
  have ht : T ⊆ A ∩ ends F D := by
    intro x hx
    obtain ⟨ha, hsx⟩ := mem_filter.mp hx
    refine mem_inter.mpr ⟨ha, ?_⟩
    by_contra hx'
    exact h (hs x ha D hx' (star_forces hsx hx'))
  calc
    _ ≤ b * D.card * gamma F.lineGraph :=
      Nat.mul_le_mul_right _ ((card_le_card ht).trans (hc.bound D))
    _ = b * gamma F.lineGraph * D.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hn

/-- General criterion with a selected set of stars. -/
theorem vizing_lineStars [DecidableRel (SimpleGraph.boxProd G F.lineGraph).Adj]
    {A : Finset X} {b : ℕ} (hb : 0 < b) (hc : EdgeCap F A b)
    (hs : StarCondition F A) (hn : b * gamma F.lineGraph ≤ A.card) :
    gamma G * gamma F.lineGraph ≤ gamma (SimpleGraph.boxProd G F.lineGraph) := by
  by_cases hg : gamma F.lineGraph = 0
  · simp [hg]
  refine vizing_of_fair G F.lineGraph
    ((Nat.mul_pos hb (Nat.pos_of_ne_zero hg)).trans_le hn) (star_fair hc hs hn) ?_
  rw [← sum_filter]
  simp

/-- A local degree test. For independent neighborhoods take c = 1,
and for arbitrary neighborhoods take c = 2. -/
theorem starCondition_of_degree {A : Finset X}
    (h : ∀ x ∈ A, ∃ c, EdgeCap F (F.neighborFinset x) c ∧
      c * (gamma F.lineGraph - 1) < F.degree x) : StarCondition F A := by
  intro x hx D _ hd
  obtain ⟨c, hc, hdeg⟩ := h x hx
  have hle := hc.bound D
  rw [inter_eq_left.mpr hd, card_neighborFinset_eq_degree] at hle
  by_contra hn
  exact (not_le_of_gt hdeg) (hle.trans (Nat.mul_le_mul_left _ (by omega)))

theorem vizing_lineDense [DecidableRel (SimpleGraph.boxProd G F.lineGraph).Adj]
    (h : ∀ x, 2 * (gamma F.lineGraph - 1) < F.degree x) :
    gamma G * gamma F.lineGraph ≤ gamma (SimpleGraph.boxProd G F.lineGraph) := by
  apply vizing_lineStars G (by decide : 0 < 2) (cap_two F univ)
  · exact starCondition_of_degree fun x _ => ⟨2, cap_two F _, h x⟩
  · simpa using twice_gamma_line_le F

omit [Fintype X] [DecidableRel F.Adj] [DecidableRel F.lineGraph.Adj] in
lemma bipartite_cap {s t : Set X} (h : F.IsBipartiteWith s t) {A : Finset X}
    (ha : (A : Set X) ⊆ s) : EdgeCap F A 1 := by
  intro e
  obtain ⟨u, v, huv, he⟩ := edge_form e
  by_contra! hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hgt
  obtain ⟨hxa, hxe⟩ := mem_inter.mp hx
  obtain ⟨hya, hye⟩ := mem_inter.mp hy
  have hadj : F.Adj x y := by
    simp only [he, Sym2.mem_toFinset, Sym2.mem_iff] at hxe hye
    rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl <;>
      first | exact (hxy rfl).elim | exact huv | exact huv.symm
  exact Set.disjoint_left.mp h.disjoint (ha hya) (h.mem_of_mem_adj (ha hxa) hadj)

/-- It suffices to have at least γ vertices of degree at least γ on one side. -/
theorem vizing_lineBipartite [DecidableRel (SimpleGraph.boxProd G F.lineGraph).Adj]
    {s t : Set X} (h : F.IsBipartiteWith s t) (A : Finset X)
    (ha : (A : Set X) ⊆ s) (hn : gamma F.lineGraph ≤ A.card)
    (hd : ∀ x ∈ A, gamma F.lineGraph ≤ F.degree x) :
    gamma G * gamma F.lineGraph ≤ gamma (SimpleGraph.boxProd G F.lineGraph) := by
  by_cases hg : gamma F.lineGraph = 0
  · simp [hg]
  refine vizing_lineStars G Nat.one_pos (bipartite_cap h ha) (starCondition_of_degree ?_)
    (by simpa using hn)
  intro x hx
  refine ⟨1, bipartite_cap h.symm ?_, ?_⟩
  · intro y hy
    exact h.mem_of_mem_adj (ha hx) ((F.mem_neighborFinset x y).mp hy)
  · have := hd x hx
    omega

theorem multipartite_starCondition (hm : F.IsCompleteMultipartite) :
    StarCondition F univ := by
  intro x _ D _ hd
  apply gammaSet_le_card
  intro e _
  obtain ⟨u, v, huv, he⟩ := edge_form e
  apply line_dom_iff.mpr
  by_cases hu : F.Adj x u
  · exact ⟨u, hd ((F.mem_neighborFinset x u).mpr hu), by simp [he]⟩
  have hv : F.Adj x v := by
    by_contra hn
    exact hm.trans u x v (fun h => hu h.symm) hn huv
  exact ⟨v, hd ((F.mem_neighborFinset x v).mpr hv), by simp [he]⟩

/-- Every complete multipartite root admits the uniform weighted star family. -/
theorem fair_lineMultipartite (hm : F.IsCompleteMultipartite) :
    Fair F.lineGraph (Fintype.card X) (lineStar F) (fun _ => gamma F.lineGraph) := by
  simpa using star_fair (cap_two F univ) (multipartite_starCondition hm)
    (by simpa using twice_gamma_line_le F)

/-- Includes all complete bipartite roots, with arbitrary part sizes. -/
theorem vizing_lineMultipartite [DecidableRel (SimpleGraph.boxProd G F.lineGraph).Adj]
    (hm : F.IsCompleteMultipartite) :
    gamma G * gamma F.lineGraph ≤ gamma (SimpleGraph.boxProd G F.lineGraph) :=
  vizing_lineStars G (by decide : 0 < 2) (cap_two F univ)
    (multipartite_starCondition hm) (by simpa using twice_gamma_line_le F)

theorem gamma_lineComplete {n : ℕ}
    [DecidableRel (⊤ : SimpleGraph (Fin n)).lineGraph.Adj] :
    gamma (⊤ : SimpleGraph (Fin n)).lineGraph = n / 2 := by
  let K : SimpleGraph (Fin n) := ⊤
  obtain ⟨D, hd, he⟩ := exists_min_cover K.lineGraph univ
  have ht : (ends K D)ᶜ.card ≤ 1 := by
    by_contra! h
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h
    let e : K.edgeSet := ⟨s(x,y), K.mem_edgeSet.mpr ((top_adj x y).mpr hxy)⟩
    obtain ⟨z, hz, hz'⟩ := line_dom_iff.mp (hd (mem_univ e))
    rcases Sym2.mem_iff.mp (show z ∈ s(x,y) from hz') with rfl | rfl
    · exact mem_compl.mp hx hz
    · exact mem_compl.mp hy hz
  have hu := twice_gamma_line_le K
  rw [card_compl, Fintype.card_fin] at ht
  rw [Fintype.card_fin] at hu
  have hl := ends_card_le D
  change D.card = gamma K.lineGraph at he
  change gamma K.lineGraph = _
  omega

/-- At order n all n stars can be given numerator ⌊n/2⌋ and denominator n. -/
theorem fair_lineComplete {n : ℕ}
    [DecidableRel (⊤ : SimpleGraph (Fin n)).lineGraph.Adj] :
    Fair (⊤ : SimpleGraph (Fin n)).lineGraph n (lineStar (⊤ : SimpleGraph (Fin n)))
      (fun _ => n / 2) := by
  simpa only [Fintype.card_fin, gamma_lineComplete] using
    (fair_lineMultipartite (F := (⊤ : SimpleGraph (Fin n))) IsCompleteMultipartite.top)

/-- Exact Vizing against every line graph of a complete graph of order at least two. -/
theorem vizing_lineComplete {n : ℕ} (hn : 2 ≤ n)
    [DecidableRel (⊤ : SimpleGraph (Fin n)).lineGraph.Adj]
    [DecidableRel (SimpleGraph.boxProd G (⊤ : SimpleGraph (Fin n)).lineGraph).Adj] :
    gamma G * gamma (⊤ : SimpleGraph (Fin n)).lineGraph ≤
      gamma (SimpleGraph.boxProd G (⊤ : SimpleGraph (Fin n)).lineGraph) := by
  refine vizing_of_fair G _ (show 0 < n by omega) (fair_lineComplete (n := n)) ?_
  simp [gamma_lineComplete]

/-- Weak duality for arbitrary finitely indexed fair families. A dominating
row of cost γ alone gives the usual upper bound. Other rows can do better. -/
theorem fair_dual_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    {H : SimpleGraph X} [DecidableRel H.Adj] {k l : ℕ}
    {S : ι → Finset X} {w : ι → ℕ} (hf : Fair H k S w)
    (D : κ → Finset X) (y : κ → ℕ)
    (hy : ∀ T : Finset X, l ≤ ∑ j, if Sat H (D j) T then y j else 0) :
    l * ∑ i, w i ≤ k * ∑ j, y j * (D j).card := by
  calc
    _ = ∑ i, l * w i := mul_sum ..
    _ ≤ ∑ i, (∑ j, if Sat H (D j) (S i) then y j else 0) * w i :=
      sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hy _)
    _ = ∑ j, y j * (∑ i, if Sat H (D j) (S i) then w i else 0) := by
      simp only [sum_mul, mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
      exact sum_comm
    _ ≤ ∑ j, y j * (k * (D j).card) :=
      sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hf _)
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring

end Vizing.FairCert

#print axioms Vizing.FairCert.fair_dual_bound
#print axioms Vizing.FairCert.vizing_lineBipartite

#print axioms Vizing.FairCert.star_fair
#print axioms Vizing.FairCert.vizing_lineStars
#print axioms Vizing.FairCert.vizing_lineDense
#print axioms Vizing.FairCert.fair_lineMultipartite
#print axioms Vizing.FairCert.vizing_lineMultipartite
#print axioms Vizing.FairCert.gamma_lineComplete
#print axioms Vizing.FairCert.fair_lineComplete
#print axioms Vizing.FairCert.vizing_lineComplete
