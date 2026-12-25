module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Core Definitions for BHK at Demand `k = 2`

Mathlib-native definitions over `SimpleGraph V` and Cartesian product `G □ H` (`SimpleGraph.boxProd`):
- Neighborhoods, domination numbers `domNumTarget` ($\gamma_H(T)$) and `domNum` ($\gamma(G)$)
- `{2}`-dominating functions `IsTwoDomFun` and `{2}`-domination number `twoDomNum` ($\gamma_{\{2\}}(G)$)
- Server-Client LP feasibility `IsThetaFeasible` ($\theta_T(H)$)
- Set-Level Server Fair Reception `IsSFR2Feasible` ($\mathrm{SFR}_2(H)$)
- Ore's domination bound via maximal independent sets
-/

@[expose] public section

namespace BHK2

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

/-- `S` dominates (covers) target subset `T` in `G`. -/
def Covers (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Prop :=
  T ⊆ closedNbhdSet G S

/-- `D` is a dominating set of `G`. -/
def IsDomSet (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  Covers G D Finset.univ

lemma covers_self (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    Covers G T T :=
  subset_closedNbhdSet G T

/-- Target domination number $\gamma_H(T)$. -/
noncomputable def domNumTarget (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, Covers G D T ∧ D.card = k}

/-- Classical domination number $\gamma(G) = \gamma_G(V)$. -/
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

/-! ### `{2}`-Domination -/

/-- `f : V → ℕ` is a `{2}`-dominating function of `G` if $f(N_G[v]) \ge 2$ at every vertex `v`. -/
def IsTwoDomFun (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  ∀ v : V, 2 ≤ f v + ∑ u ∈ openNbhd G v, f u

/-- `{2}`-domination number $\gamma_{\{2\}}(G)$. -/
noncomputable def twoDomNum (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {m : ℕ | ∃ f : V → ℕ, IsTwoDomFun G f ∧ ∑ v : V, f v = m}

omit [DecidableEq V] in
lemma twoDomNum_le_sum {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℕ}
    (hf : IsTwoDomFun G f) : twoDomNum G ≤ ∑ v : V, f v :=
  Nat.sInf_le ⟨f, hf, rfl⟩

omit [DecidableEq V] in
lemma exists_min_twoDomFun (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ f : V → ℕ, IsTwoDomFun G f ∧ ∑ v : V, f v = twoDomNum G := by
  have hconst : IsTwoDomFun G (fun _ => 2) := fun v => by
    dsimp only
    omega
  have hne : {m : ℕ | ∃ f : V → ℕ, IsTwoDomFun G f ∧ ∑ v : V, f v = m}.Nonempty :=
    ⟨∑ _v : V, 2, fun _ => 2, hconst, rfl⟩
  exact Nat.sInf_mem hne

omit [DecidableEq V] in
/-- Capping a `{2}`-dominating function at `2` preserves `{2}`-domination. -/
lemma isTwoDomFun_min_two {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℕ}
    (hf : IsTwoDomFun G f) : IsTwoDomFun G (fun v => min (f v) 2) := by
  intro v
  dsimp only
  by_cases hv : 2 ≤ f v
  · have hmin : min (f v) 2 = 2 := Nat.min_eq_right hv
    omega
  · by_cases hu : ∃ u ∈ openNbhd G v, 2 ≤ f u
    · rcases hu with ⟨u, hu_mem, hu2⟩
      have hsingle : min (f u) 2 ≤ ∑ x ∈ openNbhd G v, min (f x) 2 :=
        Finset.single_le_sum (f := fun x => min (f x) 2) (fun _ _ => Nat.zero_le _) hu_mem
      have hmin : min (f u) 2 = 2 := Nat.min_eq_right hu2
      omega
    · push Not at hu
      have hfv : min (f v) 2 = f v := Nat.min_eq_left (by omega)
      have hsum : ∑ x ∈ openNbhd G v, min (f x) 2 = ∑ x ∈ openNbhd G v, f x := by
        apply Finset.sum_congr rfl
        intro x hx
        exact Nat.min_eq_left (by have := hu x hx; omega)
      have := hf v
      omega

/-- Sum of `f` over open neighborhood in `G □ H` splits into the `G`-fiber and `H`-fiber sums. -/
lemma sum_openNbhd_boxProd (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (f : V × W → ℕ) (g : V) (h : W) :
    ∑ x ∈ openNbhd (G □ H) (g, h), f x =
      (∑ g' ∈ openNbhd G g, f (g', h)) + (∑ h' ∈ openNbhd H h, f (g, h')) := by
  have hpart : openNbhd (G □ H) (g, h) =
      (openNbhd G g).map ⟨fun g' => (g', h), fun _ _ h' => (Prod.mk.inj h').1⟩ ∪
      (openNbhd H h).map ⟨fun h' => (g, h'), fun _ _ h' => (Prod.mk.inj h').2⟩ := by
    ext ⟨g', h'⟩
    simp only [mem_openNbhd, SimpleGraph.boxProd_adj, mem_union, mem_map]
    constructor
    · rintro (⟨hadj, rfl⟩ | ⟨hadj, rfl⟩)
      · exact Or.inl ⟨g', hadj, rfl⟩
      · exact Or.inr ⟨h', hadj, rfl⟩
    · rintro (⟨g'', hadj, heq⟩ | ⟨h'', hadj, heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inl ⟨hadj, rfl⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inr ⟨hadj, rfl⟩
  have hdisj : Disjoint
      ((openNbhd G g).map ⟨fun g' => (g', h), fun _ _ h' => (Prod.mk.inj h').1⟩)
      ((openNbhd H h).map ⟨fun h' => (g, h'), fun _ _ h' => (Prod.mk.inj h').2⟩) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_map] at hx1 hx2
    rcases hx1 with ⟨g', hg', rfl⟩
    rcases hx2 with ⟨h', hh', heq⟩
    have hg_eq : g' = g := (Prod.mk.inj heq).1.symm
    subst hg_eq
    exact not_mem_openNbhd_self G g' hg'
  rw [hpart, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

/-! ### Server-Client LP Feasibility ($\theta_T(H)$) -/

/-- `y : W → ℝ` is feasible for the Server-Client LP $\theta_T(H)$:
- `y ≥ 0` and supported on `T`
- (a) $y_u + \frac{1}{4} y(N_H(u)) \le 1$
- (b) $y(N_H[u]) \le 2$
for all $u \in V(H)$. -/
structure IsThetaFeasible (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset W) (y : W → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ y u
  supp : ∀ u, u ∉ T → y u = 0
  condA : ∀ u, y u + (1 / 4 : ℝ) * ∑ v ∈ openNbhd H u, y v ≤ 1
  condB : ∀ u, y u + ∑ v ∈ openNbhd H u, y v ≤ 2

/-! ### Set-Level Server Fair Reception ($\mathrm{SFR}_2(H)$) -/

/-- A capped row on `H` assigns a value in `{0, 1, 2}` to each vertex of `H`. -/
abbrev Row (W : Type*) := W → Fin 3

/-- Total weight $|t| = \sum_{u \in V(H)} t(u)$ of a row `t`. -/
def rowWeight (t : Row W) : ℕ :=
  ∑ u : W, (t u : ℕ)

/-- Columns with $t(h) = 0$ and $t(N_H(h)) \ge 2$. -/
def D2 (H : SimpleGraph W) [DecidableRel H.Adj] (t : Row W) : Finset W :=
  Finset.univ.filter (fun h => (t h : ℕ) = 0 ∧ 2 ≤ ∑ u ∈ openNbhd H h, (t u : ℕ))

/-- Deficit $\mathrm{def}_t(u) = \max(0, 2 - t(N_H[u]))$. -/
def defRow (H : SimpleGraph W) [DecidableRel H.Adj] (t : Row W) (u : W) : ℕ :=
  2 - ((t u : ℕ) + ∑ v ∈ openNbhd H u, (t v : ℕ))

/-- Row `c` hits column set `S` if $c(h) \ge 1$ for some $h \in S$. -/
def rowHits (c : Row W) (S : Finset W) : Prop :=
  ∃ h ∈ S, 0 < (c h : ℕ)

instance (c : Row W) (S : Finset W) : Decidable (rowHits c S) :=
  inferInstanceAs (Decidable (∃ h ∈ S, 0 < (c h : ℕ)))

/-- Server charge from a lonely row `t` to a neighbor row `c` on column set `S`. -/
noncomputable def sfr2ServerCharge (H : SimpleGraph W) [DecidableRel H.Adj]
    (σ : Row W → Finset W → W → ℝ) (c : Row W) (S : Finset W) (t : Row W) : ℝ :=
  (1 / 2 : ℝ) * ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H t u),
    σ t S u * min (1 : ℝ) ((c u : ℝ) / (defRow H t u : ℝ))

/-- Worst-case server charge over all rows `t` with $S \subseteq D_2(t)$, floored at `0`. -/
noncomputable def sfr2MaxServer (H : SimpleGraph W) [DecidableRel H.Adj]
    (σ : Row W → Finset W → W → ℝ) (c : Row W) (S : Finset W) : ℝ :=
  (Finset.univ.image (fun t : Row W =>
    if S ⊆ D2 H t then sfr2ServerCharge H σ c S t else 0) ∪ {0}).max' (by simp)

lemma sfr2MaxServer_nonneg (H : SimpleGraph W) [DecidableRel H.Adj]
    (σ : Row W → Finset W → W → ℝ) (c : Row W) (S : Finset W) :
    0 ≤ sfr2MaxServer H σ c S := by
  unfold sfr2MaxServer
  exact Finset.le_max' _ 0 (by simp)

lemma sfr2ServerCharge_le_maxServer (H : SimpleGraph W) [DecidableRel H.Adj]
    (σ : Row W → Finset W → W → ℝ) (c : Row W) (S : Finset W) (t : Row W)
    (ht : S ⊆ D2 H t) :
    sfr2ServerCharge H σ c S t ≤ sfr2MaxServer H σ c S := by
  unfold sfr2MaxServer
  apply Finset.le_max'
  simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton]
  exact Or.inl ⟨t, by simp [ht]⟩

lemma sfr2MaxServer_le (H : SimpleGraph W) [DecidableRel H.Adj]
    (σ : Row W → Finset W → W → ℝ) (c : Row W) (S : Finset W) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ t : Row W, S ⊆ D2 H t → sfr2ServerCharge H σ c S t ≤ B) :
    sfr2MaxServer H σ c S ≤ B := by
  unfold sfr2MaxServer
  apply Finset.max'_le
  intro x hx
  simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton] at hx
  rcases hx with ⟨t, rfl⟩ | rfl
  · split_ifs with ht
    · exact hB t ht
    · exact hB0
  · exact hB0

/-- Exact `SFR₂` cost of row `c` on column set `S`. -/
noncomputable def sfr2Cost (H : SimpleGraph W) [DecidableRel H.Adj]
    (o : Row W → Finset W → ℝ) (σ : Row W → Finset W → W → ℝ)
    (c : Row W) (S : Finset W) : ℝ :=
  if rowHits c S then 1
  else max (if S ⊆ D2 H c then (1 / 2 : ℝ) + (1 / 2 : ℝ) * o c S else 0)
           (sfr2MaxServer H σ c S)

/-- Total mass $\sum_{S \subseteq V(H)} \mu(S)$ of an `SFR₂` weighting `μ`. -/
def sfr2Mass (μ : Finset W → ℝ) : ℝ :=
  ∑ S : Finset W, μ S

/-- Feasibility of a Set-Level Server Fair Reception (`SFR₂`) scheme `(μ, o, σ)` on `H`. -/
structure IsSFR2Feasible (H : SimpleGraph W) [DecidableRel H.Adj]
    (μ : Finset W → ℝ) (o : Row W → Finset W → ℝ)
    (σ : Row W → Finset W → W → ℝ) : Prop where
  μ_nonneg : ∀ S, 0 ≤ μ S
  μ_empty : μ ∅ = 0
  o_nonneg : ∀ t S, 0 ≤ o t S
  σ_nonneg : ∀ t S u, 0 ≤ σ t S u
  prob : ∀ t S, S.Nonempty → S ⊆ D2 H t →
    o t S + ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H t u), σ t S u = 1
  row_cond : ∀ c : Row W,
    ∑ S : Finset W, μ S * sfr2Cost H o σ c S ≤ (rowWeight c : ℝ)

/-! ### Maximal Independent Sets and Ore's Theorem -/

/-- `I` is an independent set in `G`. -/
def IsIndep (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

instance (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) : Decidable (IsIndep G I) :=
  inferInstanceAs (Decidable (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v))

/-- Every subset `T ⊆ V` contains a maximal independent set (hence dominating `T`). -/
lemma exists_maximal_indep (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    ∃ I : Finset V, I ⊆ T ∧ IsIndep G I ∧
      ∀ v ∈ T, v ∉ I → ∃ u ∈ I, G.Adj v u := by
  let F := T.powerset.filter (fun I => IsIndep G I)
  have hne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset T), ?_⟩⟩
    intro u hu
    simp at hu
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image F Finset.card hne
  have hI_sub : I ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hI_mem).1
  have hI_ind : IsIndep G I := (Finset.mem_filter.mp hI_mem).2
  refine ⟨I, hI_sub, hI_ind, ?_⟩
  intro v hvT hvI
  by_contra hno
  push Not at hno
  have hIns_ind : IsIndep G (insert v I) := by
    intro a ha b hb
    simp only [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact G.loopless.irrefl _
    · exact hno b hb
    · exact fun hadj => hno a ha ((G.adj_comm _ _).mp hadj)
    · exact hI_ind a ha b hb
  have hIns_mem : insert v I ∈ F := by
    simp only [F, mem_filter, mem_powerset]
    exact ⟨Finset.insert_subset hvT hI_sub, hIns_ind⟩
  have hle := hI_max (insert v I) hIns_mem
  rw [Finset.card_insert_of_notMem hvI] at hle
  omega

/-- Ore's domination bound on any subset `T` with no isolated vertex in `G[T]`:
there exists `D ⊆ T` dominating `T` with `2 * |D| ≤ |T|`. -/
lemma ore_domination_subset (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (hnoiso : ∀ v ∈ T, ∃ u ∈ T, G.Adj v u) :
    ∃ D : Finset V, D ⊆ T ∧ Covers G D T ∧ 2 * D.card ≤ T.card := by
  obtain ⟨I, hI_sub, hI_ind, hI_max⟩ := exists_maximal_indep G T
  have hCovI : Covers G I T := by
    intro v hv
    rw [mem_closedNbhdSet]
    by_cases hvI : v ∈ I
    · exact ⟨v, hvI, self_mem_closedNbhd G v⟩
    · obtain ⟨u, huI, hadj⟩ := hI_max v hv hvI
      exact ⟨u, huI, mem_closedNbhd.mpr (Or.inr ((G.adj_comm _ _).mp hadj))⟩
  have hCovC : Covers G (T \ I) T := by
    intro v hv
    rw [mem_closedNbhdSet]
    by_cases hvI : v ∈ I
    · obtain ⟨u, huT, hadj⟩ := hnoiso v hv
      have hu_notI : u ∉ I := fun huI => hI_ind v hvI u huI hadj
      exact ⟨u, mem_sdiff.mpr ⟨huT, hu_notI⟩, mem_closedNbhd.mpr (Or.inr ((G.adj_comm _ _).mp hadj))⟩
    · exact ⟨v, mem_sdiff.mpr ⟨hv, hvI⟩, self_mem_closedNbhd G v⟩
  have hsum : (T \ I).card + I.card = T.card := Finset.card_sdiff_add_card_eq_card hI_sub
  by_cases hle : I.card ≤ (T \ I).card
  · exact ⟨I, hI_sub, hCovI, by omega⟩
  · exact ⟨T \ I, Finset.sdiff_subset, hCovC, by omega⟩

/-- Ore's theorem: every graph `G` with minimum degree at least `1` satisfies $2\gamma(G) \le |V(G)|$. -/
theorem ore_domNum_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, ∃ u : V, G.Adj v u) :
    2 * domNum G ≤ Fintype.card V := by
  obtain ⟨D, _, hCov, hcard⟩ := ore_domination_subset G Finset.univ
    (fun v _ => let ⟨u, hu⟩ := hmin v; ⟨u, Finset.mem_univ u, hu⟩)
  have hle : domNum G ≤ D.card := domNum_le_card hCov
  rw [Finset.card_univ] at hcard
  omega

end BHK2
