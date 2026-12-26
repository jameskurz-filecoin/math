module

public import ChiGnpE2E.GraphProb
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

/-!
# Native Mathlib Coloring & Independence Bridge for `G(n, p)` and `G(n, m)`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Bridges Mathlib's native `SimpleGraph.Coloring`, `SimpleGraph.Colorable`,
`SimpleGraph.chromaticNumber`, and `SimpleGraph.IsIndepSet` to the exact finite probability
spaces `gnpProb` / `gnmProb` of `ChiGnpE2E.GraphProb`:

- Independent sets (`isIndepSet`, `indepEdges`, `indepSetCount`), exact expectations
  `E[I_s] = C(n, s) (1 - p)^C(s, 2)` in `G(n, p)` and exact hypergeometric formula in `G(n, m)`.
- Exact `k`-coloring expectations in `G(n, p)` (`∑ σ, (1 - p)^{∑ C(|C_i|, 2)}`) and `G(n, m)`.
- Chromatic number / clique / independence number links (`chromaticNumber_le_iff_colorable_bridge`,
  `colorable_imp_card_le_mul_indep`, `clique_le_of_colorable`).
- Class-splitting lemma (`exists_surjective_coloring_of_colorable_bounded`,
  `factorial_le_card_coloring_of_colorable`) yielding the exact unordered first-moment bound
  `P(χ(G) ≤ k) ≤ E[Y_all(k) / k!]` for `k ≤ n` in both `G(n, p)` and `G(n, m)`.
- Direct Harris–FKG correlation theorems for `{G | G.Colorable k}`, `{G | ∃ S, |S| = s ∧ isIndepSet G S}`,
  and `{G | ¬ ∃ S, |S| = s ∧ isIndepSet G S}`, plus non-negative covariance of coloring counts
  and independent-set counts.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped Classical

/-! ### Part 1: Independent Sets and Exact First Moments -/

/-- A finset `S` of vertices in `Fin n` is independent in `G` if no two vertices in `S` are adjacent. -/
def isIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

theorem isIndepSet_iff_mathlib {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    isIndepSet G S ↔ G.IsIndepSet (S : Set (Fin n)) := by
  constructor
  · intro h u hu v hv _
    exact h u hu v hv
  · intro h u hu v hv hadj
    exact h hu hv (G.ne_of_adj hadj) hadj

theorem isIndepSet_antitone {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (hle : G₁ ≤ G₂)
    {S : Finset (Fin n)} (h : isIndepSet G₂ S) :
    isIndepSet G₁ S :=
  fun u hu v hv hadj => h u hu v hv (hle hadj)

/-- All non-diagonal unordered pairs whose endpoints both lie in `S`. -/
noncomputable def indepEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (edgePairs n).filter (fun e => ∀ v ∈ e, v ∈ S)

theorem indepEdges_subset_edgePairs {n : ℕ} (S : Finset (Fin n)) :
    indepEdges S ⊆ edgePairs n :=
  Finset.filter_subset _ _

theorem mem_indepEdges_iff {n : ℕ} {S : Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ indepEdges S ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S := by
  simp [indepEdges, mem_edgePairs_iff]

theorem card_indepEdges {n : ℕ} (S : Finset (Fin n)) :
    (indepEdges S).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
  · intro e he
    rw [mem_indepEdges_iff] at he
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Sym2.card_toFinset_of_not_isDiag e he.1⟩
    intro v hv
    exact he.2 v (Sym2.mem_toFinset.mp hv)
  · intro e₁ _ e₂ _ heq
    ext v
    have hv := Finset.ext_iff.mp heq v
    simpa [Sym2.mem_toFinset] using hv
  · intro P hP
    rw [Finset.mem_powersetCard] at hP
    rcases Finset.card_eq_two.mp hP.2 with ⟨u, v, huv, rfl⟩
    refine ⟨s(u, v), ?_, ?_⟩
    · rw [mem_indepEdges_iff]
      refine ⟨by simpa [Sym2.mk_isDiag_iff] using huv, ?_⟩
      intro w hw
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hP.1 (by simp)
      · exact hP.1 (by simp)
    · ext w
      simp [Sym2.mem_toFinset, Sym2.mem_iff]

theorem isIndepSet_iff_disjoint_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    isIndepSet G S ↔ Disjoint (indepEdges S) G.edgeFinset := by
  constructor
  · intro hS
    rw [Finset.disjoint_left]
    intro e heS heG
    rw [mem_indepEdges_iff] at heS
    rw [SimpleGraph.mem_edgeFinset] at heG
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ S := heS.2 u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := heS.2 v (Sym2.mem_mk_right u v)
      exact hS u hu v hv heG
  · intro hdisj u hu v hv hadj
    have heG : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    have heS : s(u, v) ∈ indepEdges S := by
      rw [mem_indepEdges_iff]
      refine ⟨by simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj hadj, ?_⟩
      intro w hw
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> assumption
    exact Finset.disjoint_left.mp hdisj heS heG

/-- Exact probability in `G(n, p)` that a fixed vertex subset `S` is an independent set. -/
theorem gnpProb_isIndepSet {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    gnpProb n p (fun G => isIndepSet G S) = (1 - p) ^ (S.card.choose 2) := by
  have h := gnpProb_sub_edges p (∅ : Finset (Sym2 (Fin n))) (indepEdges S)
    (Finset.empty_subset _) (indepEdges_subset_edgePairs S) (Finset.disjoint_empty_left _)
  rw [Finset.card_empty, pow_zero, one_mul, card_indepEdges] at h
  convert h using 1
  unfold gnpProb
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext G
  simp [isIndepSet_iff_disjoint_edgeFinset]

/-- Exact probability in `G(n, m)` that a fixed vertex subset `S` is an independent set. -/
theorem gnmProb_isIndepSet {n m : ℕ} (S : Finset (Fin n)) :
    gnmProb n m (fun G => isIndepSet G S)
      = ((n.choose 2 - S.card.choose 2).choose m : ℝ) / ((n.choose 2).choose m : ℝ) := by
  have h := gnmProb_sub_edges (n := n) (m := m) (∅ : Finset (Sym2 (Fin n))) (indepEdges S)
    (Finset.empty_subset _) (indepEdges_subset_edgePairs S) (Finset.disjoint_empty_left _)
    (Nat.zero_le m)
  rw [Finset.card_empty, Nat.sub_zero, Nat.sub_zero, card_indepEdges] at h
  convert h using 1
  unfold gnmProb
  congr 1
  exact congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ))
    (by ext G; simp [isIndepSet_iff_disjoint_edgeFinset])

/-- Number of independent sets of size `s` in `G`. -/
noncomputable def indepSetCount {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard s).filter (isIndepSet G)).card

theorem indepSetCount_eq_sum_indicator {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) :
    (indepSetCount G s : ℝ)
      = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          if isIndepSet G S then (1 : ℝ) else 0 := by
  unfold indepSetCount
  rw [Finset.sum_boole]

theorem indepSetCount_antitone {n : ℕ} (s : ℕ) :
    Antitone (fun G : SimpleGraph (Fin n) => (indepSetCount G s : ℝ)) := by
  intro G₁ G₂ hle
  dsimp only
  rw [indepSetCount_eq_sum_indicator, indepSetCount_eq_sum_indicator]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases h2 : isIndepSet G₂ S
  · simp [h2, isIndepSet_antitone hle h2]
  · by_cases h1 : isIndepSet G₁ S <;> simp [h1, h2]

/-- Exact first moment of independent sets of size `s` in `G(n, p)`:
`E[I_s] = C(n, s) * (1 - p)^{C(s, 2)}`. -/
theorem gnpExp_indepSetCount (n s : ℕ) (p : ℝ) :
    gnpExp n p (fun G => (indepSetCount G s : ℝ))
      = (n.choose s : ℝ) * (1 - p) ^ (s.choose 2) := by
  have hswap :
      gnpExp n p (fun G => (indepSetCount G s : ℝ))
        = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            gnpProb n p (fun G => isIndepSet G S) := by
    unfold gnpExp
    simp_rw [indepSetCount_eq_sum_indicator, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [gnpProb_eq_exp_indicator]
    rfl
  rw [hswap]
  have hconst :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          gnpProb n p (fun G => isIndepSet G S)
        = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (1 - p) ^ (s.choose 2) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [gnpProb_isIndepSet, (Finset.mem_powersetCard.mp hS).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Exact first moment of independent sets of size `s` in `G(n, m)`. -/
theorem gnmExp_indepSetCount (n m s : ℕ) :
    gnmExp n m (fun G => (indepSetCount G s : ℝ))
      = (n.choose s : ℝ) * ((n.choose 2 - s.choose 2).choose m : ℝ)
          / ((n.choose 2).choose m : ℝ) := by
  have hswap :
      gnmExp n m (fun G => (indepSetCount G s : ℝ))
        = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            gnmProb n m (fun G => isIndepSet G S) := by
    unfold gnmExp
    simp_rw [indepSetCount_eq_sum_indicator]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [gnmProb_eq_exp_indicator]
    rfl
  rw [hswap]
  have hconst :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          gnmProb n m (fun G => isIndepSet G S)
        = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ((n.choose 2 - s.choose 2).choose m : ℝ) / ((n.choose 2).choose m : ℝ) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [gnmProb_isIndepSet, (Finset.mem_powersetCard.mp hS).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, mul_div_assoc]

/-! ### Part 2: Colorings, Chromatic Number, and Monochromatic Pair Sets -/

/-- The color class of color `c` under vertex assignment `σ : Fin n → Fin k`. -/
def colorClassFinset {n k : ℕ} (σ : Fin n → Fin k) (c : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun v => σ v = c)

/-- All non-diagonal unordered pairs that are monochromatic under `σ : Fin n → Fin k`. -/
noncomputable def monoEdges {n k : ℕ} (σ : Fin n → Fin k) : Finset (Sym2 (Fin n)) :=
  (Finset.univ : Finset (Fin k)).biUnion (fun c => indepEdges (colorClassFinset σ c))

theorem monoEdges_subset_edgePairs {n k : ℕ} (σ : Fin n → Fin k) :
    monoEdges σ ⊆ edgePairs n := by
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨c, _, hc⟩
  exact indepEdges_subset_edgePairs _ hc

theorem card_monoEdges {n k : ℕ} (σ : Fin n → Fin k) :
    (monoEdges σ).card = ∑ c : Fin k, (colorClassFinset σ c).card.choose 2 := by
  unfold monoEdges
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun c _ => card_indepEdges (colorClassFinset σ c)
  · intro c₁ _ c₂ _ hne
    change Disjoint (indepEdges (colorClassFinset σ c₁)) (indepEdges (colorClassFinset σ c₂))
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [mem_indepEdges_iff] at he₁ he₂
    induction e using Sym2.ind with
    | _ u v =>
      have h1 : σ u = c₁ := (Finset.mem_filter.mp (he₁.2 u (Sym2.mem_mk_left u v))).2
      have h2 : σ u = c₂ := (Finset.mem_filter.mp (he₂.2 u (Sym2.mem_mk_left u v))).2
      exact hne (h1.symm.trans h2)

/-- Predicate that a vertex assignment `σ : Fin n → Fin k` is a proper coloring of `G`. -/
def isProperMap {n k : ℕ} (G : SimpleGraph (Fin n)) (σ : Fin n → Fin k) : Prop :=
  ∀ u v, G.Adj u v → σ u ≠ σ v

theorem isProperMap_antitone {n k : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (hle : G₁ ≤ G₂)
    {σ : Fin n → Fin k} (h : isProperMap G₂ σ) :
    isProperMap G₁ σ :=
  fun u v hadj => h u v (hle hadj)

theorem isProperMap_iff_disjoint_monoEdges {n k : ℕ}
    (G : SimpleGraph (Fin n)) (σ : Fin n → Fin k) :
    isProperMap G σ ↔ Disjoint (monoEdges σ) G.edgeFinset := by
  constructor
  · intro hprop
    rw [Finset.disjoint_left]
    intro e heM heG
    rcases Finset.mem_biUnion.mp heM with ⟨c, _, hc⟩
    rw [mem_indepEdges_iff] at hc
    rw [SimpleGraph.mem_edgeFinset] at heG
    induction e using Sym2.ind with
    | _ u v =>
      have hu : σ u = c := (Finset.mem_filter.mp (hc.2 u (Sym2.mem_mk_left u v))).2
      have hv : σ v = c := (Finset.mem_filter.mp (hc.2 v (Sym2.mem_mk_right u v))).2
      exact hprop u v heG (hu.trans hv.symm)
  · intro hdisj u v hadj heq
    have heG : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    have heM : s(u, v) ∈ monoEdges σ := by
      refine Finset.mem_biUnion.mpr ⟨σ u, Finset.mem_univ _, ?_⟩
      rw [mem_indepEdges_iff]
      refine ⟨by simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj hadj, ?_⟩
      intro w hw
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · simp [colorClassFinset]
      · simp [colorClassFinset, heq]
    exact Finset.disjoint_left.mp hdisj heM heG

/-- Exact probability in `G(n, p)` that a fixed assignment `σ : Fin n → Fin k` is proper. -/
theorem gnpProb_isProperMap {n k : ℕ} (p : ℝ) (σ : Fin n → Fin k) :
    gnpProb n p (fun G => isProperMap G σ)
      = (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
  have h := gnpProb_sub_edges p (∅ : Finset (Sym2 (Fin n))) (monoEdges σ)
    (Finset.empty_subset _) (monoEdges_subset_edgePairs σ) (Finset.disjoint_empty_left _)
  rw [Finset.card_empty, pow_zero, one_mul, card_monoEdges] at h
  convert h using 1
  unfold gnpProb
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext G
  simp [isProperMap_iff_disjoint_monoEdges]

/-- Exact probability in `G(n, m)` that a fixed assignment `σ : Fin n → Fin k` is proper. -/
theorem gnmProb_isProperMap {n m k : ℕ} (σ : Fin n → Fin k) :
    gnmProb n m (fun G => isProperMap G σ)
      = ((n.choose 2 - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose m : ℝ)
          / ((n.choose 2).choose m : ℝ) := by
  have h := gnmProb_sub_edges (n := n) (m := m) (∅ : Finset (Sym2 (Fin n))) (monoEdges σ)
    (Finset.empty_subset _) (monoEdges_subset_edgePairs σ) (Finset.disjoint_empty_left _)
    (Nat.zero_le m)
  rw [Finset.card_empty, Nat.sub_zero, Nat.sub_zero, card_monoEdges] at h
  convert h using 1
  unfold gnmProb
  congr 1
  exact congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ))
    (by ext G; simp [isProperMap_iff_disjoint_monoEdges])

/-- Equivalence between Mathlib `G.Coloring (Fin k)` and proper maps `σ : Fin n → Fin k`. -/
def coloringEquivProperMap {n k : ℕ} (G : SimpleGraph (Fin n)) :
    G.Coloring (Fin k) ≃ {σ : Fin n → Fin k // isProperMap G σ} where
  toFun C := ⟨fun v => C v, fun _ _ hadj => C.valid hadj⟩
  invFun σ := SimpleGraph.Coloring.mk σ.1 (fun hadj => σ.2 _ _ hadj)
  left_inv C := by ext v; rfl
  right_inv σ := by ext v; rfl

theorem card_coloring_eq_sum_proper {n k : ℕ} (G : SimpleGraph (Fin n)) :
    (Fintype.card (G.Coloring (Fin k)) : ℝ)
      = ∑ σ : Fin n → Fin k, if isProperMap G σ then (1 : ℝ) else 0 := by
  have hcard : Fintype.card (G.Coloring (Fin k))
      = ((Finset.univ : Finset (Fin n → Fin k)).filter (isProperMap G)).card := by
    rw [Fintype.card_congr (coloringEquivProperMap G), Fintype.card_subtype]
  rw [hcard, Finset.sum_boole]

/-- Exact expected number of ordered proper `k`-colorings in `G(n, p)`. -/
theorem gnpExp_card_coloring (n k : ℕ) (p : ℝ) :
    gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      = ∑ σ : Fin n → Fin k, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
  unfold gnpExp
  simp_rw [card_coloring_eq_sum_proper, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← gnpProb_isProperMap p σ, gnpProb_eq_exp_indicator]
  rfl

/-- Exact expected number of ordered proper `k`-colorings in `G(n, m)`. -/
theorem gnmExp_card_coloring (n m k : ℕ) :
    gnmExp n m (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      = ∑ σ : Fin n → Fin k,
          ((n.choose 2 - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose m : ℝ)
            / ((n.choose 2).choose m : ℝ) := by
  unfold gnmExp
  simp_rw [card_coloring_eq_sum_proper]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← gnmProb_isProperMap (n := n) (m := m) σ, gnmProb_eq_exp_indicator]
  rfl

/-! ### Part 3: Chromatic Number, Independence / Clique Links, and Class Splitting -/

/-- Native bridge between Mathlib `G.chromaticNumber ≤ k` and `G.Colorable k`. -/
theorem chromaticNumber_le_iff_colorable_bridge {n k : ℕ} (G : SimpleGraph (Fin n)) :
    G.chromaticNumber ≤ (k : ℕ∞) ↔ G.Colorable k :=
  SimpleGraph.chromaticNumber_le_iff_colorable

theorem colorable_iff_card_coloring_pos {n k : ℕ} (G : SimpleGraph (Fin n)) :
    G.Colorable k ↔ 0 < Fintype.card (G.Coloring (Fin k)) :=
  Fintype.card_pos_iff.symm

theorem colorable_antitone {n k : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (hle : G₁ ≤ G₂)
    (h : G₂.Colorable k) : G₁.Colorable k :=
  h.mono_left hle

theorem coloringCount_antitone {n k : ℕ} :
    Antitone (fun G : SimpleGraph (Fin n) => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
  intro G₁ G₂ hle
  dsimp only
  rw [card_coloring_eq_sum_proper, card_coloring_eq_sum_proper]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases h2 : isProperMap G₂ σ
  · simp [h2, isProperMap_antitone hle h2]
  · by_cases h1 : isProperMap G₁ σ <;> simp [h1, h2]

/-- Every color class of a proper `k`-coloring is an independent set. -/
theorem isIndepSet_colorClassFinset {n k : ℕ} {G : SimpleGraph (Fin n)}
    (C : G.Coloring (Fin k)) (c : Fin k) :
    isIndepSet G (colorClassFinset (fun v => C v) c) := by
  intro u hu v hv hadj
  have h1 : C u = c := (Finset.mem_filter.mp hu).2
  have h2 : C v = c := (Finset.mem_filter.mp hv).2
  exact C.valid hadj (h1.trans h2.symm)

/-- Independence-number link: if `G` is `k`-colorable and every independent set in `G` has size
at most `a`, then `n ≤ k * a`. -/
theorem colorable_imp_card_le_mul_indep {n k a : ℕ} {G : SimpleGraph (Fin n)}
    (hcol : G.Colorable k)
    (hind : ∀ S : Finset (Fin n), isIndepSet G S → S.card ≤ a) :
    n ≤ k * a := by
  rcases hcol with ⟨C⟩
  have hpart :
      n = ∑ c : Fin k, (colorClassFinset (fun v => C v) c).card := by
    have hdisj :
        (Finset.univ : Finset (Fin k)).biUnion (fun c => colorClassFinset (fun v => C v) c)
          = Finset.univ := by
      ext v
      simp [colorClassFinset]
    have hcard := congrArg Finset.card hdisj
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
    · exact hcard.symm
    · intro c₁ _ c₂ _ hne
      change Disjoint (colorClassFinset (fun v => C v) c₁) (colorClassFinset (fun v => C v) c₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  calc
    n = ∑ c : Fin k, (colorClassFinset (fun v => C v) c).card := hpart
    _ ≤ ∑ _c : Fin k, a := Finset.sum_le_sum fun c _ =>
        hind _ (isIndepSet_colorClassFinset C c)
    _ = k * a := by simp

/-- Subset pigeonhole link: for any `k`-colorable graph `G` and any subset `S : Finset (Fin n)`,
the vertices of `S` partition into `k` independent subsets `S ∩ C⁻¹(c)`. -/
theorem colorable_subset_partition_indep {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hcol : G.Colorable k) (S : Finset (Fin n)) :
    ∃ f : Fin k → Finset (Fin n),
      (∀ c, f c ⊆ S ∧ isIndepSet G (f c)) ∧
      S.card = ∑ c : Fin k, (f c).card := by
  rcases hcol with ⟨C⟩
  refine ⟨fun c => S.filter (fun v => C v = c), ?_, ?_⟩
  · intro c
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro u hu v hv hadj
    exact C.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · have hbi :
        (Finset.univ : Finset (Fin k)).biUnion (fun c => S.filter (fun v => C v = c)) = S := by
      ext v
      simp
    have hcard := congrArg Finset.card hbi
    rw [Finset.card_biUnion] at hcard
    · exact hcard.symm
    · intro c₁ _ c₂ _ hne
      change Disjoint (S.filter (fun v => C v = c₁)) (S.filter (fun v => C v = c₂))
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)

/-- Clique-number lower bound on colorability: an `r`-clique in a `k`-colorable graph satisfies `r ≤ k`. -/
theorem clique_le_of_colorable {n r k : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hclique : G.IsNClique r S) (hcol : G.Colorable k) : r ≤ k := by
  rcases hcol with ⟨C⟩
  have hinj : Set.InjOn (fun v => C v) (S : Set (Fin n)) := by
    intro u hu v hv hEq
    by_contra hne
    exact C.valid (hclique.1 hu hv hne) hEq
  have hcard : S.card ≤ (Finset.univ : Finset (Fin k)).card :=
    Finset.card_le_card_of_injOn (fun v => C v) (fun _ _ => Finset.mem_univ _) hinj
  simpa [hclique.2] using hcard

/-- **Class-Splitting Lemma (Preserving Class-Size Cap):**
If `k ≤ n`, `1 ≤ a`, and `σ : Fin n → Fin k` is a proper coloring of `G` with all color classes
of size `≤ a`, then there exists a *surjective* proper coloring `τ : Fin n → Fin k` of `G`
whose color classes all still have size `≤ a`. -/
theorem exists_surjective_properMap_of_bounded {n k a : ℕ} {G : SimpleGraph (Fin n)}
    (hkn : k ≤ n) (ha : 1 ≤ a) (σ : Fin n → Fin k)
    (hprop : isProperMap G σ)
    (hbdd : ∀ c : Fin k, (colorClassFinset σ c).card ≤ a) :
    ∃ τ : Fin n → Fin k,
      isProperMap G τ ∧ Function.Surjective τ ∧
      ∀ c : Fin k, (colorClassFinset τ c).card ≤ a := by
  suffices h :
      ∀ m : ℕ, ∀ σ : Fin n → Fin k,
        isProperMap G σ →
        (∀ c : Fin k, (colorClassFinset σ c).card ≤ a) →
        ((Finset.univ : Finset (Fin k)).filter (fun c => colorClassFinset σ c = ∅)).card ≤ m →
        ∃ τ : Fin n → Fin k,
          isProperMap G τ ∧ Function.Surjective τ ∧
          ∀ c : Fin k, (colorClassFinset τ c).card ≤ a by
    exact h k σ hprop hbdd (by
      calc
        ((Finset.univ : Finset (Fin k)).filter (fun c => colorClassFinset σ c = ∅)).card
            ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := by simp)
  intro m
  induction m with
  | zero =>
    intro σ hprop hbdd hempty
    refine ⟨σ, hprop, ?_, hbdd⟩
    intro c
    have h0 : ((Finset.univ : Finset (Fin k)).filter (fun c => colorClassFinset σ c = ∅)) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hempty)
    have hne : (colorClassFinset σ c).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hc
      have hmem : c ∈ (Finset.univ : Finset (Fin k)).filter (fun c => colorClassFinset σ c = ∅) := by
        simp [hc]
      rw [h0] at hmem
      exact Finset.notMem_empty c hmem
    rcases hne with ⟨v, hv⟩
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  | succ m ih =>
    intro σ hprop hbdd hempty
    let emptyColors := (Finset.univ : Finset (Fin k)).filter (fun c => colorClassFinset σ c = ∅)
    by_cases hE : emptyColors = ∅
    · exact ih σ hprop hbdd (by simp [emptyColors] at hE; simp [hE])
    · rcases Finset.ne_empty_iff_nonempty.mp hE with ⟨c₀, hc₀⟩
      have hc₀_empty : colorClassFinset σ c₀ = ∅ := (Finset.mem_filter.mp hc₀).2
      have hsum : ∑ c : Fin k, (colorClassFinset σ c).card = n := by
        have hbi :
            (Finset.univ : Finset (Fin k)).biUnion (fun c => colorClassFinset σ c) = Finset.univ := by
          ext v; simp [colorClassFinset]
        have hcard := congrArg Finset.card hbi
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
        · exact hcard
        · intro c₁ _ c₂ _ hne
          change Disjoint (colorClassFinset σ c₁) (colorClassFinset σ c₂)
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
      -- Since `c₀` is empty and `k ≤ n`, some color `c₁` must have at least 2 vertices.
      have hex_ge2 : ∃ c₁ : Fin k, 2 ≤ (colorClassFinset σ c₁).card := by
        by_contra hno
        push Not at hno
        have hle1 : ∀ c : Fin k, (colorClassFinset σ c).card ≤ if c = c₀ then 0 else 1 := by
          intro c
          split_ifs with hcc
          · subst hcc; simp [hc₀_empty]
          · exact Nat.lt_succ_iff.mp (hno c)
        have hsum_le : ∑ c : Fin k, (colorClassFinset σ c).card ≤ k - 1 := by
          calc
            ∑ c : Fin k, (colorClassFinset σ c).card
                ≤ ∑ c : Fin k, (if c = c₀ then 0 else 1) := Finset.sum_le_sum fun c _ => hle1 c
            _ = (Finset.univ.erase c₀).card := by
                rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
                  mul_one]
                congr 1
                ext c
                simp
            _ = k - 1 := by simp
        have hk_pos : 0 < k := Fin.pos c₀
        omega
      rcases hex_ge2 with ⟨c₁, hc₁_ge2⟩
      have hc₁_ne : c₁ ≠ c₀ := by
        intro hEq
        subst hEq
        simp [hc₀_empty] at hc₁_ge2
      have hc₁_nonempty : (colorClassFinset σ c₁).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hc₁_nonempty with ⟨v₀, hv₀⟩
      have hv₀_col : σ v₀ = c₁ := (Finset.mem_filter.mp hv₀).2
      -- Recolor `v₀` to the previously empty color `c₀`.
      let σ' : Fin n → Fin k := Function.update σ v₀ c₀
      have hprop' : isProperMap G σ' := by
        intro u v hadj
        by_cases hu : u = v₀
        · subst hu
          have hv_ne : v ≠ u := (G.ne_of_adj hadj).symm
          simp only [σ', Function.update_self, Function.update_of_ne hv_ne]
          intro hEq
          have hmem : v ∈ colorClassFinset σ c₀ := by simp [colorClassFinset, hEq.symm]
          rw [hc₀_empty] at hmem
          exact Finset.notMem_empty v hmem
        · by_cases hv : v = v₀
          · subst hv
            simp only [σ', Function.update_self, Function.update_of_ne hu]
            intro hEq
            have hmem : u ∈ colorClassFinset σ c₀ := by simp [colorClassFinset, hEq]
            rw [hc₀_empty] at hmem
            exact Finset.notMem_empty u hmem
          · simp only [σ', Function.update_of_ne hu, Function.update_of_ne hv]
            exact hprop u v hadj
      have hclass_c0 : colorClassFinset σ' c₀ = {v₀} := by
        ext v
        by_cases hv : v = v₀
        · subst hv; simp [colorClassFinset, σ']
        · simp only [colorClassFinset, σ', Finset.mem_filter, Finset.mem_univ, true_and,
            Function.update_of_ne hv, Finset.mem_singleton, hv, iff_false]
          intro hEq
          have hmem : v ∈ colorClassFinset σ c₀ := by simp [colorClassFinset, hEq]
          rw [hc₀_empty] at hmem
          exact Finset.notMem_empty v hmem
      have hclass_c1 : colorClassFinset σ' c₁ = (colorClassFinset σ c₁).erase v₀ := by
        ext v
        by_cases hv : v = v₀
        · subst hv; simp [colorClassFinset, σ', hc₁_ne.symm]
        · simp [colorClassFinset, σ', hv]
      have hclass_other : ∀ c : Fin k, c ≠ c₀ → c ≠ c₁ →
          colorClassFinset σ' c = colorClassFinset σ c := by
        intro c hc0 hc1
        ext v
        by_cases hv : v = v₀
        · subst hv; simp [colorClassFinset, σ', hc0.symm, hv₀_col, hc1.symm]
        · simp [colorClassFinset, σ', hv]
      have hbdd' : ∀ c : Fin k, (colorClassFinset σ' c).card ≤ a := by
        intro c
        by_cases hc0 : c = c₀
        · subst hc0; rw [hclass_c0, Finset.card_singleton]; exact ha
        · by_cases hc1 : c = c₁
          · subst hc1
            rw [hclass_c1]
            exact (Finset.card_erase_le).trans (hbdd c)
          · rw [hclass_other c hc0 hc1]
            exact hbdd c
      have hempty' :
          ((Finset.univ : Finset (Fin k)).filter (fun c => colorClassFinset σ' c = ∅)).card ≤ m := by
        have hsub :
            (Finset.univ : Finset (Fin k)).filter (fun c => colorClassFinset σ' c = ∅)
              ⊆ emptyColors.erase c₀ := by
          intro c hc
          have hc' : colorClassFinset σ' c = ∅ := (Finset.mem_filter.mp hc).2
          have hne0 : c ≠ c₀ := by
            intro hEq; subst hEq; rw [hclass_c0] at hc'
            exact (Finset.singleton_nonempty v₀).ne_empty hc'
          have hne1 : c ≠ c₁ := by
            intro hEq; subst hEq
            rw [hclass_c1] at hc'
            have hcard0 := congrArg Finset.card hc'
            rw [Finset.card_erase_of_mem hv₀, Finset.card_empty] at hcard0
            omega
          rw [Finset.mem_erase]
          refine ⟨hne0, ?_⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ c, ?_⟩
          rwa [hclass_other c hne0 hne1] at hc'
        have hlt := (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hc₀])
        have hempty_e : emptyColors.card ≤ m + 1 := hempty
        have hpos_e : 0 < emptyColors.card := Finset.card_pos.mpr ⟨c₀, hc₀⟩
        omega
      exact ih σ' hprop' hbdd' hempty'

/-- **Exact Factorial Lower Bound via Class Splitting:**
Whenever `k ≤ n` and `G` is `k`-colorable, `G` admits at least `k!` ordered proper `k`-colorings
(so `Z_all(k) = Y_all(k) / k! ≥ 1` whenever `χ(G) ≤ k ≤ n`). -/
theorem factorial_le_card_coloring_of_colorable {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hkn : k ≤ n) (hcol : G.Colorable k) :
    k.factorial ≤ Fintype.card (G.Coloring (Fin k)) := by
  by_cases hn : n = 0
  · subst hn
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst hk0
    have hpos : 0 < Fintype.card (G.Coloring (Fin 0)) :=
      (colorable_iff_card_coloring_pos G).mp hcol
    exact hpos
  · rcases hcol with ⟨C⟩
    have hna : 1 ≤ n := Nat.pos_of_ne_zero hn
    obtain ⟨τ, hprop, hsurj, _⟩ :=
      exists_surjective_properMap_of_bounded hkn hna (fun v => C v)
        (fun _ _ hadj => C.valid hadj)
        (fun c => by
          calc
            (colorClassFinset (fun v => C v) c).card ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_filter_le _ _
            _ = n := by simp)
    let Cτ : G.Coloring (Fin k) := SimpleGraph.Coloring.mk τ (fun hadj => hprop _ _ hadj)
    have hinj : Function.Injective (fun π : Equiv.Perm (Fin k) => G.recolorOfEquiv π Cτ) := by
      intro π₁ π₂ hEq
      apply Equiv.ext
      intro c
      rcases hsurj c with ⟨v, rfl⟩
      have hv := congrArg (fun C' : G.Coloring (Fin k) => C' v) hEq
      exact hv
    have hle := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_perm] using hle

/-! ### Part 4: Exact First-Moment Coloring Bounds in `G(n, p)` and `G(n, m)` -/

/-- Exact first-moment upper bound on `k`-colorability in `G(n, p)`. -/
theorem gnpProb_colorable_le_exp_card_coloring {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gnpProb n p (fun G => G.Colorable k)
      ≤ gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
  have hm := gnpExp_markov (n := n) hp0 hp1 (t := (1 : ℝ)) zero_lt_one
    (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
    (fun G => Nat.cast_nonneg _)
  rw [div_one] at hm
  refine le_trans (gnpProb_mono hp0 hp1 fun G hcol => ?_) hm
  exact_mod_cast (colorable_iff_card_coloring_pos G).mp hcol

/-- Exact first-moment upper bound on `k`-colorability in `G(n, m)`. -/
theorem gnmProb_colorable_le_exp_card_coloring (n m k : ℕ) :
    gnmProb n m (fun G => G.Colorable k)
      ≤ gnmExp n m (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
  have hm := gnmExp_markov (n := n) (m := m) (t := (1 : ℝ)) zero_lt_one
    (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
    (fun G => Nat.cast_nonneg _)
  rw [div_one] at hm
  refine le_trans (gnmProb_mono n m fun G hcol => ?_) hm
  exact_mod_cast (colorable_iff_card_coloring_pos G).mp hcol

/-- Exact unordered first-moment bound in `G(n, p)`:
for `k ≤ n`, `P(χ(G) ≤ k) ≤ E[Y_all(k) / k!]`. -/
theorem gnpProb_chromaticNumber_le_exp_unordered {n k : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hkn : k ≤ n) :
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞))
      ≤ gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ) / (k.factorial : ℝ)) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hm := gnpExp_markov (n := n) hp0 hp1 (t := (1 : ℝ)) zero_lt_one
    (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ) / (k.factorial : ℝ))
    (fun G => by positivity)
  rw [div_one] at hm
  refine le_trans (gnpProb_mono hp0 hp1 fun G hchi => ?_) hm
  have hcol : G.Colorable k := (chromaticNumber_le_iff_colorable_bridge G).mp hchi
  have hle : (k.factorial : ℝ) ≤ (Fintype.card (G.Coloring (Fin k)) : ℝ) :=
    Nat.cast_le.mpr (factorial_le_card_coloring_of_colorable hkn hcol)
  exact (one_le_div hfac_pos).mpr hle

/-- Exact unordered first-moment bound in `G(n, m)`:
for `k ≤ n`, `P(χ(G) ≤ k) ≤ E[Y_all(k) / k!]`. -/
theorem gnmProb_chromaticNumber_le_exp_unordered {n m k : ℕ} (hkn : k ≤ n) :
    gnmProb n m (fun G => G.chromaticNumber ≤ (k : ℕ∞))
      ≤ gnmExp n m (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ) / (k.factorial : ℝ)) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hm := gnmExp_markov (n := n) (m := m) (t := (1 : ℝ)) zero_lt_one
    (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ) / (k.factorial : ℝ))
    (fun G => by positivity)
  rw [div_one] at hm
  refine le_trans (gnmProb_mono n m fun G hchi => ?_) hm
  have hcol : G.Colorable k := (chromaticNumber_le_iff_colorable_bridge G).mp hchi
  have hle : (k.factorial : ℝ) ≤ (Fintype.card (G.Coloring (Fin k)) : ℝ) :=
    Nat.cast_le.mpr (factorial_le_card_coloring_of_colorable hkn hcol)
  exact (one_le_div hfac_pos).mpr hle

/-! ### Part 5: Direct Harris–FKG Applications to Coloring & Independence -/

/-- Both `G.Colorable k` and `∃ S, S.card = s ∧ isIndepSet G S` are decreasing in `G`,
so Harris–FKG yields positive correlation under `G(n, p)`. -/
theorem harris_fkg_colorable_existsIndepSet {n k s : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gnpProb n p (fun G => G.Colorable k) *
        gnpProb n p (fun G => ∃ S : Finset (Fin n), S.card = s ∧ isIndepSet G S)
      ≤ gnpProb n p (fun G => G.Colorable k ∧ ∃ S : Finset (Fin n), S.card = s ∧ isIndepSet G S) := by
  refine harris_fkg_decreasing hp0 hp1 _ _ ?_ ?_
  · intro G₁ G₂ hle hcol
    exact colorable_antitone hle hcol
  · intro G₁ G₂ hle ⟨S, hcard, hind⟩
    exact ⟨S, hcard, isIndepSet_antitone hle hind⟩

/-- `G.Colorable k` is decreasing while `¬ ∃ S, S.card = s ∧ isIndepSet G S` is increasing,
so Harris–FKG yields negative correlation under `G(n, p)`. -/
theorem harris_fkg_colorable_noIndepSet_le {n k s : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gnpProb n p (fun G => G.Colorable k ∧ ¬ ∃ S : Finset (Fin n), S.card = s ∧ isIndepSet G S)
      ≤ gnpProb n p (fun G => G.Colorable k) *
          gnpProb n p (fun G => ¬ ∃ S : Finset (Fin n), S.card = s ∧ isIndepSet G S) := by
  refine harris_fkg_decreasing_increasing hp0 hp1 _ _ ?_ ?_
  · intro G₁ G₂ hle hcol
    exact colorable_antitone hle hcol
  · intro G₁ G₂ hle hno ⟨S, hcard, hind⟩
    exact hno ⟨S, hcard, isIndepSet_antitone hle hind⟩

/-- Non-negative covariance between `k`-coloring count and `s`-independent-set count in `G(n, p)`. -/
theorem harris_fkg_coloringCount_indepSetCount_cov_nonneg {n k s : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ gnpCov n p
      (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      (fun G => (indepSetCount G s : ℝ)) :=
  harris_fkg_cov_decreasing hp0 hp1 _ _ coloringCount_antitone (indepSetCount_antitone s)

end ChiGnpE2E
