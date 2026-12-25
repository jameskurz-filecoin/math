module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# Core Definitions for Random-Graph Vizing Formalizations (`RandomVizing`)

Mathlib-native definitions over `SimpleGraph V` and Cartesian product `G □ H`
(`SimpleGraph.boxProd`), with `module` headers throughout.
-/

@[expose] public section

namespace RandomVizing

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Open neighborhood $N_G(v) = \{u \in V : G.\mathrm{Adj}\, v\, u\}$. -/
def openNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Adj v u)

omit [DecidableEq V] in
lemma mem_openNbhd {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    u ∈ openNbhd G v ↔ G.Adj v u := by
  simp [openNbhd]

omit [DecidableEq V] in
lemma not_mem_openNbhd_self (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∉ openNbhd G v := by
  simp [openNbhd]

omit [DecidableEq V] in
lemma mem_openNbhd_comm {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    u ∈ openNbhd G v ↔ v ∈ openNbhd G u := by
  simp [openNbhd, G.adj_comm]

/-- Closed neighborhood $N_G[v] = \{u \in V : u = v \lor G.\mathrm{Adj}\, v\, u\}$. -/
def closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => u = v ∨ G.Adj v u)

lemma mem_closedNbhd {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    u ∈ closedNbhd G v ↔ u = v ∨ G.Adj v u := by
  simp [closedNbhd]

lemma self_mem_closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ closedNbhd G v := by
  simp [closedNbhd]

lemma mem_closedNbhd_comm {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    u ∈ closedNbhd G v ↔ v ∈ closedNbhd G u := by
  simp only [mem_closedNbhd, eq_comm, G.adj_comm]

lemma closedNbhd_eq_insert_openNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    closedNbhd G v = insert v (openNbhd G v) := by
  ext u
  simp [closedNbhd, openNbhd]

/-- Closed neighborhood $N_G[S] = \bigcup_{v \in S} N_G[v]$. -/
def closedNbhdSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.biUnion (closedNbhd G)

lemma mem_closedNbhdSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u : V} :
    u ∈ closedNbhdSet G S ↔ ∃ v ∈ S, u ∈ closedNbhd G v := by
  simp [closedNbhdSet]

lemma subset_closedNbhdSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    S ⊆ closedNbhdSet G S := by
  intro v hv
  exact mem_closedNbhdSet.mpr ⟨v, hv, self_mem_closedNbhd G v⟩

lemma closedNbhdSet_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    closedNbhdSet G ∅ = ∅ := by
  simp [closedNbhdSet]

/-- Missed set $R_H(T) = V \setminus N_H[T]$. -/
def missedSet (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Finset V :=
  Finset.univ \ closedNbhdSet G T

lemma mem_missedSet {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {u : V} :
    u ∈ missedSet G T ↔ u ∉ closedNbhdSet G T := by
  simp [missedSet]

lemma disjoint_self_missedSet (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    Disjoint T (missedSet G T) := by
  rw [Finset.disjoint_left]
  intro u huT huR
  exact (mem_missedSet.mp huR) (subset_closedNbhdSet G T huT)

/-- `S` covers (dominates) target subset `T` in `G`. -/
def Covers (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Prop :=
  T ⊆ closedNbhdSet G S

/-- `D` is a dominating set of `G`. -/
def IsDomSet (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  Covers G D Finset.univ

lemma covers_self (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    Covers G T T :=
  subset_closedNbhdSet G T

lemma isDomSet_iff_missedSet_eq_empty {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} :
    IsDomSet G D ↔ missedSet G D = ∅ := by
  constructor
  · intro h
    ext u
    simp only [mem_missedSet, notMem_empty, iff_false, not_not]
    exact h (mem_univ u)
  · intro h u _
    by_contra hu
    have : u ∈ missedSet G D := mem_missedSet.mpr hu
    rw [h] at this
    exact notMem_empty u this

/-- Target domination number $\gamma_G(T)$. -/
noncomputable def domNumTarget (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, Covers G D T ∧ D.card = k}

/-- Classical domination number $\gamma(G)$. -/
noncomputable def domNum (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  domNumTarget G Finset.univ

lemma domNumTarget_le_card {G : SimpleGraph V} [DecidableRel G.Adj] {D T : Finset V}
    (h : Covers G D T) : domNumTarget G T ≤ D.card :=
  Nat.sInf_le ⟨D, h, rfl⟩

lemma domNum_le_card {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V}
    (h : IsDomSet G D) : domNum G ≤ D.card :=
  domNumTarget_le_card h

lemma exists_min_domTarget (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    ∃ D : Finset V, Covers G D T ∧ D.card = domNumTarget G T := by
  have hne : {k : ℕ | ∃ D : Finset V, Covers G D T ∧ D.card = k}.Nonempty :=
    ⟨T.card, T, covers_self G T, rfl⟩
  exact Nat.sInf_mem hne

lemma exists_min_domSet (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Finset V, IsDomSet G D ∧ D.card = domNum G :=
  exists_min_domTarget G Finset.univ

lemma domNum_pos [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < domNum G := by
  obtain ⟨D, hD, hcard⟩ := exists_min_domSet G
  rw [← hcard]
  by_contra h0
  have hemp : D = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := hD (mem_univ v)
  rw [hemp, closedNbhdSet_empty] at hv
  exact notMem_empty v hv

lemma missedSet_nonempty_of_card_lt_domNum {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} (hT : T.card < domNum G) : (missedSet G T).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hdom : IsDomSet G T := isDomSet_iff_missedSet_eq_empty.mpr h
  exact absurd (domNum_le_card hdom) (by omega)

/-- Row slice $D_g = \{h \in W : (g, h) \in D\}$ of a subset $D \subseteq V \times W$. -/
def rowSlice (D : Finset (V × W)) (g : V) : Finset W :=
  Finset.univ.filter (fun h => (g, h) ∈ D)

omit [Fintype V] in
lemma mem_rowSlice {D : Finset (V × W)} {g : V} {h : W} :
    h ∈ rowSlice D g ↔ (g, h) ∈ D := by
  simp [rowSlice]

lemma sum_card_rowSlice (D : Finset (V × W)) :
    ∑ g : V, (rowSlice D g).card = D.card := by
  have h1 : ∑ g : V, (rowSlice D g).card =
      ∑ g : V, ∑ h : W, if (g, h) ∈ D then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro g _
    simp [rowSlice]
  rw [h1, ← Fintype.sum_prod_type']
  simp

/-- If `D` dominates `G □ H` and `h ∉ N_H[D_g]`, then some neighbor `g'` of `g` in `G` has `h ∈ D_{g'}`. -/
lemma vertical_dom_of_not_mem_closedNbhdSet {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {D : Finset (V × W)} (hD : IsDomSet (G □ H) D) {g : V} {h : W}
    (hh : h ∉ closedNbhdSet H (rowSlice D g)) :
    ∃ g' : V, G.Adj g g' ∧ h ∈ rowSlice D g' := by
  have hcov := hD (mem_univ (g, h))
  rcases mem_closedNbhdSet.mp hcov with ⟨⟨g', h'⟩, hmem, hgh⟩
  rw [mem_closedNbhd] at hgh
  rcases hgh with heq | hadj
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exfalso
    exact hh (subset_closedNbhdSet H (rowSlice D g) (mem_rowSlice.mpr hmem))
  · rw [SimpleGraph.boxProd_adj] at hadj
    rcases hadj with ⟨hG, hheq⟩ | ⟨hH, hgeq⟩
    · dsimp only at hG hheq
      subst hheq
      exact ⟨g', G.adj_symm hG, mem_rowSlice.mpr hmem⟩
    · dsimp only at hH hgeq
      subst hgeq
      exfalso
      exact hh (mem_closedNbhdSet.mpr ⟨h', mem_rowSlice.mpr hmem,
        mem_closedNbhd.mpr (Or.inr hH)⟩)

/-- `I` is an independent subset of `A` in `G`. -/
def IsIndepIn (G : SimpleGraph V) (A I : Finset V) : Prop :=
  I ⊆ A ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

lemma exists_maximal_indepIn (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∃ I : Finset V, IsIndepIn G A I ∧
      ∀ v ∈ A, v ∉ I → ∃ u ∈ I, G.Adj v u := by
  classical
  let ℱ := A.powerset.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
  have hne : ℱ.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset A, by simp⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image ℱ Finset.card hne
  have hI_sub : I ⊆ A := mem_powerset.mp (mem_filter.mp hI_mem).1
  have hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := (mem_filter.mp hI_mem).2
  refine ⟨I, ⟨hI_sub, hI_ind⟩, ?_⟩
  intro v hvA hvI
  by_contra hno
  push Not at hno
  have hmem' : insert v I ∈ ℱ := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hvA hI_sub), ?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with rfl | hxI <;> rcases mem_insert.mp hy with rfl | hyI
    · exact G.loopless.irrefl _
    · exact hno y hyI
    · exact fun hadj => hno x hxI (G.adj_symm hadj)
    · exact hI_ind x hxI y hyI
  have hle := hI_max (insert v I) hmem'
  rw [card_insert_of_notMem hvI] at hle
  omega

/-- Symmetry of summing over `openNbhd` in `G`. -/
lemma sum_openNbhd_swap {α : Type*} [AddCommMonoid α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : V → V → α) :
    ∑ u : V, ∑ v ∈ openNbhd G u, F u v = ∑ v : V, ∑ u ∈ openNbhd G v, F u v := by
  have hl : ∀ u : V, ∑ v ∈ openNbhd G u, F u v =
      ∑ v : V, if v ∈ openNbhd G u then F u v else 0 := fun u => by
    rw [← Finset.sum_filter]
    congr 1; ext v; simp
  have hr : ∀ v : V, ∑ u ∈ openNbhd G v, F u v =
      ∑ u : V, if u ∈ openNbhd G v then F u v else 0 := fun v => by
    rw [← Finset.sum_filter]
    congr 1; ext u; simp
  simp_rw [hl, hr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  simp only [mem_openNbhd_comm]

end RandomVizing
