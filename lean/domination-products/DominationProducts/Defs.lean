module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# Core Definitions for Cartesian-Product Domination Formalizations

Mathlib-native definitions over `SimpleGraph V` and Cartesian product `G □ H`
(`SimpleGraph.boxProd`), with `module` headers throughout:
- Open/closed neighborhoods, missed sets $R(T) = V \setminus N[T]$, domination number $\gamma(G)$
- `{2}`-domination $\gamma_{\{2\}}(G)$, Italian domination $\gamma_I(G)$, fractional variants
- Fractional packings and fractional domination (rational and real)
- `boxProd` neighborhood splitting and maximal independent sets
-/

@[expose] public section

namespace DominationProducts

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ### Neighborhoods and Domination -/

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

lemma card_closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (closedNbhd G v).card = (openNbhd G v).card + 1 := by
  rw [closedNbhd_eq_insert_openNbhd, card_insert_of_notMem (not_mem_openNbhd_self G v)]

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

lemma closedNbhdSet_mono {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}
    (h : S ⊆ T) : closedNbhdSet G S ⊆ closedNbhdSet G T := by
  intro u hu
  rcases mem_closedNbhdSet.mp hu with ⟨v, hv, huv⟩
  exact mem_closedNbhdSet.mpr ⟨v, h hv, huv⟩

/-- Missed set $R_H(T) = V \setminus N_H[T]$. -/
def missedSet (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Finset V :=
  Finset.univ \ closedNbhdSet G T

lemma mem_missedSet {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {u : V} :
    u ∈ missedSet G T ↔ u ∉ closedNbhdSet G T := by
  simp [missedSet]

lemma missedSet_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    missedSet G ∅ = Finset.univ := by
  simp [missedSet, closedNbhdSet_empty]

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

lemma domNum_le_card_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    domNum G ≤ Fintype.card V := by
  simpa using domNum_le_card (covers_self G Finset.univ)

lemma missedSet_nonempty_of_card_lt_domNum {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} (hT : T.card < domNum G) : (missedSet G T).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hdom : IsDomSet G T := isDomSet_iff_missedSet_eq_empty.mpr h
  exact absurd (domNum_le_card hdom) (by omega)

/-! ### Row slices in Cartesian product `G □ H` -/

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

/-! ### Maximal Independent Sets (for CFR two-cover) -/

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

/-! ### `{2}`-Domination, Italian Domination, and Fractional Packings -/

/-- `{2}`-dominating function $f : V \to \mathbb{N}$: $f(N_G[v]) \ge 2$ for all $v$. -/
def IsTwoDomFun (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  ∀ v : V, 2 ≤ f v + ∑ u ∈ openNbhd G v, f u

/-- `{2}`-domination number $\gamma_{\{2\}}(G)$. -/
noncomputable def twoDomNum (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {m : ℕ | ∃ f : V → ℕ, IsTwoDomFun G f ∧ ∑ v : V, f v = m}

omit [DecidableEq V] in
lemma exists_min_twoDomFun (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ f : V → ℕ, IsTwoDomFun G f ∧ ∑ v : V, f v = twoDomNum G := by
  have hconst : IsTwoDomFun G (fun _ => 2) := fun v => by dsimp only; omega
  have hne : {m : ℕ | ∃ f : V → ℕ, IsTwoDomFun G f ∧ ∑ v : V, f v = m}.Nonempty :=
    ⟨∑ _v : V, 2, fun _ => 2, hconst, rfl⟩
  exact Nat.sInf_mem hne

/-- Italian dominating function $f : V \to \mathbb{N}$:
whenever $f(v) = 0$, $\sum_{u \in N_G(v)} f(u) \ge 2$. -/
def IsItalianDomFun (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  ∀ v : V, f v = 0 → 2 ≤ ∑ u ∈ openNbhd G v, f u

/-- Italian domination number $\gamma_I(G)$. -/
noncomputable def italianDomNum (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {m : ℕ | ∃ f : V → ℕ, IsItalianDomFun G f ∧ ∑ v : V, f v = m}

omit [DecidableEq V] in
lemma exists_min_italianDomFun (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ f : V → ℕ, IsItalianDomFun G f ∧ ∑ v : V, f v = italianDomNum G := by
  have hconst : IsItalianDomFun G (fun _ => 1) := fun v hv => by simp at hv
  have hne : {m : ℕ | ∃ f : V → ℕ, IsItalianDomFun G f ∧ ∑ v : V, f v = m}.Nonempty :=
    ⟨∑ _v : V, 1, fun _ => 1, hconst, rfl⟩
  exact Nat.sInf_mem hne

/-- Fractional Italian dominating function $f : V \to \mathbb{Q}_{\ge 0}$:
$2 f(v) + \sum_{u \in N_G(v)} f(u) \ge 2$ for every $v \in V$. -/
def IsFracItalianDom (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ) : Prop :=
  (∀ v : V, 0 ≤ f v) ∧ ∀ v : V, (2 : ℚ) ≤ 2 * f v + ∑ u ∈ openNbhd G v, f u

omit [DecidableEq V] in
/-- Every integral Italian dominating function is a fractional Italian dominating function. -/
lemma isItalianDomFun_to_frac {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℕ}
    (hf : IsItalianDomFun G f) : IsFracItalianDom G (fun v => (f v : ℚ)) := by
  refine ⟨fun v => Nat.cast_nonneg _, fun v => ?_⟩
  by_cases hv : f v = 0
  · have h2 : 2 ≤ ∑ u ∈ openNbhd G v, f u := hf v hv
    have h2q : (2 : ℚ) ≤ ∑ u ∈ openNbhd G v, (f u : ℚ) := by exact_mod_cast h2
    simp only [hv, Nat.cast_zero, mul_zero, zero_add]
    exact h2q
  · have hv1 : (1 : ℚ) ≤ (f v : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hv
    have hsum : (0 : ℚ) ≤ ∑ u ∈ openNbhd G v, (f u : ℚ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith

/-- Fractional packing $z : V \to \mathbb{Q}_{\ge 0}$ with $z(N_G[v]) \le 1$ for every $v$. -/
def IsFracPacking (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℚ) : Prop :=
  (∀ v : V, 0 ≤ z v) ∧ ∀ v : V, ∑ u ∈ closedNbhd G v, z u ≤ 1

/-- Rational fractional dominating function $x : V \to \mathbb{Q}_{\ge 0}$ with $x(N_G[v]) \ge 1$. -/
def IsFracDom (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) : Prop :=
  (∀ v : V, 0 ≤ x v) ∧ ∀ v : V, (1 : ℚ) ≤ ∑ u ∈ closedNbhd G v, x u

/-- Real fractional dominating function $x : V \to \mathbb{R}_{\ge 0}$ with $x(N_G[v]) \ge 1$. -/
def IsFracDomReal (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ x v) ∧ ∀ v : V, (1 : ℝ) ≤ ∑ u ∈ closedNbhd G v, x u

/-- Split an open-neighborhood sum on `G □ H` into `G`-fiber and `H`-fiber sums. -/
lemma sum_openNbhd_boxProd {α : Type*} [AddCommMonoid α]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (f : V × W → α) (g : V) (h : W) :
    ∑ x ∈ openNbhd (G □ H) (g, h), f x =
      (∑ g' ∈ openNbhd G g, f (g', h)) + (∑ h' ∈ openNbhd H h, f (g, h')) := by
  have hpart : openNbhd (G □ H) (g, h) =
      (openNbhd G g).map ⟨fun g' => (g', h), fun _ _ h' => (Prod.mk.inj h').1⟩ ∪
      (openNbhd H h).map ⟨fun h' => (g, h'), fun _ _ h' => (Prod.mk.inj h').2⟩ := by
    ext ⟨g', h'⟩
    simp only [mem_openNbhd, SimpleGraph.boxProd_adj, mem_union, mem_map]
    constructor
    · rintro (⟨hG, hheq⟩ | ⟨hH, hgeq⟩)
      · subst hheq
        exact Or.inl ⟨g', hG, rfl⟩
      · subst hgeq
        exact Or.inr ⟨h', hH, rfl⟩
    · rintro (⟨g'', hG, hpair⟩ | ⟨h'', hH, hpair⟩)
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact Or.inl ⟨hG, rfl⟩
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact Or.inr ⟨hH, rfl⟩
  have hdisj : Disjoint
      ((openNbhd G g).map ⟨fun g' => (g', h), fun _ _ h' => (Prod.mk.inj h').1⟩)
      ((openNbhd H h).map ⟨fun h' => (g, h'), fun _ _ h' => (Prod.mk.inj h').2⟩) := by
    rw [Finset.disjoint_left]
    intro ⟨g', h'⟩ hx hy
    simp only [mem_map, mem_openNbhd] at hx hy
    rcases hx with ⟨g'', hG, hxpair⟩
    rcases hy with ⟨h'', _, hypair⟩
    have hg1 : g'' = g' := (Prod.mk.inj hxpair).1
    have hg2 : g = g' := (Prod.mk.inj hypair).1
    subst hg1; rw [← hg2] at hG
    exact G.loopless.irrefl g hG
  rw [hpart, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

/-- Symmetry of summing over `closedNbhd` in `G`. -/
lemma sum_closedNbhd_swap {α : Type*} [AddCommMonoid α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : V → V → α) :
    ∑ u : V, ∑ v ∈ closedNbhd G u, F u v = ∑ v : V, ∑ u ∈ closedNbhd G v, F u v := by
  have hl : ∀ u : V, ∑ v ∈ closedNbhd G u, F u v =
      ∑ v : V, if v ∈ closedNbhd G u then F u v else 0 := fun u => by
    rw [← Finset.sum_filter]
    congr 1; ext v; simp
  have hr : ∀ v : V, ∑ u ∈ closedNbhd G v, F u v =
      ∑ u : V, if u ∈ closedNbhd G v then F u v else 0 := fun v => by
    rw [← Finset.sum_filter]
    congr 1; ext u; simp
  simp_rw [hl, hr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  simp only [mem_closedNbhd_comm]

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

end DominationProducts
