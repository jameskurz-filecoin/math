module

public import DegSeqVizing.DomDefs

/-!
# Weighted Coupled Fair Reception (CFR) — Real & Rational Weights

Formalizes weighted Coupled Fair Reception over Mathlib's `SimpleGraph.boxProd`:
- `cfrFocus`, `cfrPrice`, `cfr_two_cover`
- `vizing_of_cfr_real` (real weights, used directly by `Theorem E₀`)
- `vizing_of_cfr_rat` (rational weights, used directly by `Lemma E′`)
- Exact singleton price & saving identities
-/

@[expose] public section

namespace DegSeqVizing

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Focus set $F(S) = \{h \in W : S \subseteq N_H[h]\}$. -/
def cfrFocus (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) : Finset W :=
  Finset.univ.filter (fun h => S ⊆ closedNbhd H h)

lemma mem_cfrFocus {H : SimpleGraph W} [DecidableRel H.Adj] {S : Finset W} {h : W} :
    h ∈ cfrFocus H S ↔ S ⊆ closedNbhd H h := by
  simp [cfrFocus]

/-- CFR price $p(T; S) \in \{0, 1, 2\}$. -/
def cfrPrice (H : SimpleGraph W) [DecidableRel H.Adj] (T S : Finset W) : ℕ :=
  if ¬ Disjoint T S then 2
  else if ¬ (S ⊆ closedNbhdSet H T) then 0
  else if cfrFocus H S ⊆ closedNbhdSet H T then 2
  else 1

lemma cfrPrice_le_two (H : SimpleGraph W) [DecidableRel H.Adj] (T S : Finset W) :
    cfrPrice H T S ≤ 2 := by
  unfold cfrPrice
  split_ifs <;> omega

lemma cfrPrice_eq_zero_of {H : SimpleGraph W} [DecidableRel H.Adj] {T S : Finset W}
    (hdisj : Disjoint T S) (hnot : ¬ (S ⊆ closedNbhdSet H T)) :
    cfrPrice H T S = 0 := by
  simp [cfrPrice, hdisj, hnot]

lemma cfrPrice_empty_row {H : SimpleGraph W} [DecidableRel H.Adj] {S : Finset W}
    (hS : S.Nonempty) : cfrPrice H ∅ S = 0 := by
  apply cfrPrice_eq_zero_of (disjoint_empty_left S)
  rw [closedNbhdSet_empty]
  intro hsub
  obtain ⟨x, hx⟩ := hS
  exact notMem_empty x (hsub hx)

lemma cfrPrice_eq_two_of_not_disjoint {H : SimpleGraph W} [DecidableRel H.Adj] {T S : Finset W}
    (h : ¬ Disjoint T S) : cfrPrice H T S = 2 := by
  simp [cfrPrice, h]

/-- **Two-cover inequality:** For every finite graphs `G, H`,
every dominating set `D` of `G □ H`, and every nonempty `S ⊆ V(H)`,
$$2\,\gamma(G) \le \sum_{g \in V(G)} p(D_g; S).$$ -/
theorem cfr_two_cover (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {D : Finset (V × W)} (hD : IsDomSet (G □ H) D)
    {S : Finset W} (_hS : S.Nonempty) :
    2 * domNum G ≤ ∑ g : V, cfrPrice H (rowSlice D g) S := by
  classical
  let A := Finset.univ.filter (fun g : V =>
    ¬ Disjoint (rowSlice D g) S ∨ S ⊆ closedNbhdSet H (rowSlice D g))
  let C := Finset.univ.filter (fun g : V => cfrPrice H (rowSlice D g) S = 2)
  have hCA : C ⊆ A := by
    intro g hg
    have hp2 : cfrPrice H (rowSlice D g) S = 2 := (mem_filter.mp hg).2
    refine mem_filter.mpr ⟨mem_univ g, ?_⟩
    by_contra hnot
    push Not at hnot
    have hp0 := cfrPrice_eq_zero_of hnot.1 hnot.2
    omega
  have hnotA : ∀ g : V, g ∉ A → ∃ g' ∈ C, G.Adj g g' := by
    intro g hg
    have hnot : Disjoint (rowSlice D g) S ∧ ¬ (S ⊆ closedNbhdSet H (rowSlice D g)) := by
      have := mt (fun h => mem_filter.mpr ⟨mem_univ g, h⟩) hg
      push Not at this
      exact this
    obtain ⟨x, hxS, hxNT⟩ := Finset.not_subset.mp hnot.2
    obtain ⟨g', hgg', hxg'⟩ := vertical_dom_of_not_mem_closedNbhdSet hD hxNT
    refine ⟨g', mem_filter.mpr ⟨mem_univ g', ?_⟩, hgg'⟩
    exact cfrPrice_eq_two_of_not_disjoint (Finset.not_disjoint_iff.mpr ⟨x, hxg', hxS⟩)
  have hAC : ∀ g ∈ A \ C, ∃ g' ∈ A, G.Adj g g' := by
    intro g hg
    rcases mem_sdiff.mp hg with ⟨hgA, hgC⟩
    have hAprop := (mem_filter.mp hgA).2
    have hCprop : cfrPrice H (rowSlice D g) S ≠ 2 := fun h =>
      hgC (mem_filter.mpr ⟨mem_univ g, h⟩)
    have hdisj : Disjoint (rowSlice D g) S := by
      by_contra hnd
      exact hCprop (cfrPrice_eq_two_of_not_disjoint hnd)
    have hsub : S ⊆ closedNbhdSet H (rowSlice D g) := by
      rcases hAprop with hnd | hsub
      · exact absurd hdisj hnd
      · exact hsub
    have hFnot : ¬ (cfrFocus H S ⊆ closedNbhdSet H (rowSlice D g)) := by
      intro hF
      exact hCprop (by simp [cfrPrice, hdisj, hsub, hF])
    obtain ⟨h, hhF, hhNT⟩ := Finset.not_subset.mp hFnot
    obtain ⟨g', hgg', hhg'⟩ := vertical_dom_of_not_mem_closedNbhdSet hD hhNT
    refine ⟨g', mem_filter.mpr ⟨mem_univ g', Or.inr ?_⟩, hgg'⟩
    intro x hxS
    exact mem_closedNbhdSet.mpr ⟨h, hhg', mem_cfrFocus.mp hhF hxS⟩
  obtain ⟨I, ⟨hI_sub, hI_ind⟩, hI_max⟩ := exists_maximal_indepIn G (A \ C)
  have hI_dom1 : IsDomSet G (I ∪ C) := by
    intro g _
    by_cases hgA : g ∈ A
    · by_cases hgC : g ∈ C
      · exact subset_closedNbhdSet G (I ∪ C) (mem_union_right I hgC)
      · by_cases hgI : g ∈ I
        · exact subset_closedNbhdSet G (I ∪ C) (mem_union_left C hgI)
        · obtain ⟨u, huI, hgu⟩ := hI_max g (mem_sdiff.mpr ⟨hgA, hgC⟩) hgI
          exact mem_closedNbhdSet.mpr ⟨u, mem_union_left C huI,
            mem_closedNbhd.mpr (Or.inr (G.adj_symm hgu))⟩
    · obtain ⟨g', hg'C, hgg'⟩ := hnotA g hgA
      exact mem_closedNbhdSet.mpr ⟨g', mem_union_right I hg'C,
        mem_closedNbhd.mpr (Or.inr (G.adj_symm hgg'))⟩
  have hI_dom2 : IsDomSet G (A \ I) := by
    intro g _
    by_cases hgA : g ∈ A
    · by_cases hgI : g ∈ I
      · obtain ⟨g', hg'A, hgg'⟩ := hAC g (hI_sub hgI)
        have hg'I : g' ∉ I := fun h => hI_ind g hgI g' h hgg'
        exact mem_closedNbhdSet.mpr ⟨g', mem_sdiff.mpr ⟨hg'A, hg'I⟩,
          mem_closedNbhd.mpr (Or.inr (G.adj_symm hgg'))⟩
      · exact subset_closedNbhdSet G (A \ I) (mem_sdiff.mpr ⟨hgA, hgI⟩)
    · obtain ⟨g', hg'C, hgg'⟩ := hnotA g hgA
      have hg'I : g' ∉ I := fun h => (mem_sdiff.mp (hI_sub h)).2 hg'C
      exact mem_closedNbhdSet.mpr ⟨g', mem_sdiff.mpr ⟨hCA hg'C, hg'I⟩,
        mem_closedNbhd.mpr (Or.inr (G.adj_symm hgg'))⟩
  have h1 : domNum G ≤ (I ∪ C).card := domNum_le_card hI_dom1
  have h2 : domNum G ≤ (A \ I).card := domNum_le_card hI_dom2
  have hIC_disj : Disjoint I C := Finset.disjoint_left.mpr fun x hxI hxC =>
    (mem_sdiff.mp (hI_sub hxI)).2 hxC
  have hIA : I ⊆ A := hI_sub.trans Finset.sdiff_subset
  have hcard_eq : (I ∪ C).card + (A \ I).card = A.card + C.card := by
    rw [card_union_of_disjoint hIC_disj, card_sdiff, Finset.inter_eq_left.mpr hIA]
    have : I.card ≤ A.card := card_le_card hIA
    omega
  have hsum_eq : A.card + C.card = ∑ g : V, cfrPrice H (rowSlice D g) S := by
    have hA_eq : A.card = ∑ g : V, if g ∈ A then 1 else 0 := by simp
    have hC_eq : C.card = ∑ g : V, if g ∈ C then 1 else 0 := by simp
    rw [hA_eq, hC_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    simp only [A, C, mem_filter, mem_univ, true_and, cfrPrice]
    by_cases h1 : Disjoint (rowSlice D g) S <;>
    by_cases h2 : S ⊆ closedNbhdSet H (rowSlice D g) <;>
    by_cases h3 : cfrFocus H S ⊆ closedNbhdSet H (rowSlice D g) <;>
    simp [h1, h2, h3]
  omega

/-- **Weighted CFR Theorem (real weights):**
If a finite weighted family `(ι, S, w)` of nonempty subsets of `V(H)` with
nonnegative real weights summing to `1` satisfies
`∑ i, w i * p(T; S i) ≤ 2 * |T| / γ(H)` for every `T` with `|T| < γ(H)`,
then `γ(G) * γ(H) ≤ γ(G □ H)` for every finite graph `G`. -/
theorem vizing_of_cfr_real {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (S : ι → Finset W) (w : ι → ℝ)
    (hS : ∀ i, (S i).Nonempty)
    (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : ι, w i = 1)
    (hcfr : ∀ T : Finset W, T.card < domNum H →
      ∑ i : ι, w i * (cfrPrice H T (S i) : ℝ) ≤ 2 * (T.card : ℝ) / (domNum H : ℝ)) :
    domNum G * domNum H ≤ domNum (G □ H) := by
  by_cases hH0 : domNum H = 0
  · simp [hH0]
  have hHpos : (0 : ℝ) < (domNum H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH0
  obtain ⟨D, hD, hDcard⟩ := exists_min_domSet (G □ H)
  rw [← hDcard]
  have hrow_all : ∀ T : Finset W,
      ∑ i : ι, w i * (cfrPrice H T (S i) : ℝ) ≤ 2 * (T.card : ℝ) / (domNum H : ℝ) := by
    intro T
    by_cases hlt : T.card < domNum H
    · exact hcfr T hlt
    · have hge : (domNum H : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast not_lt.mp hlt
      have h1 : ∑ i : ι, w i * (cfrPrice H T (S i) : ℝ) ≤ ∑ i : ι, w i * 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast cfrPrice_le_two H T (S i)) (hw_nn i)
      rw [← Finset.sum_mul, hw_sum, one_mul] at h1
      have h2 : (2 : ℝ) ≤ 2 * (T.card : ℝ) / (domNum H : ℝ) := by
        rw [le_div_iff₀ hHpos]
        linarith
      exact h1.trans h2
  have havg : (2 * (domNum G : ℝ)) ≤
      ∑ i : ι, w i * (∑ g : V, (cfrPrice H (rowSlice D g) (S i) : ℝ)) := by
    calc (2 * (domNum G : ℝ))
        = (∑ i : ι, w i) * (2 * (domNum G : ℝ)) := by rw [hw_sum, one_mul]
      _ = ∑ i : ι, w i * (2 * (domNum G : ℝ)) := by rw [Finset.sum_mul]
      _ ≤ ∑ i : ι, w i * (∑ g : V, (cfrPrice H (rowSlice D g) (S i) : ℝ)) := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hw_nn i)
          exact_mod_cast cfr_two_cover G H hD (hS i)
  have hswap :
      ∑ i : ι, w i * (∑ g : V, (cfrPrice H (rowSlice D g) (S i) : ℝ)) =
      ∑ g : V, ∑ i : ι, w i * (cfrPrice H (rowSlice D g) (S i) : ℝ) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hupper :
      ∑ g : V, ∑ i : ι, w i * (cfrPrice H (rowSlice D g) (S i) : ℝ) ≤
      2 * (D.card : ℝ) / (domNum H : ℝ) := by
    calc ∑ g : V, ∑ i : ι, w i * (cfrPrice H (rowSlice D g) (S i) : ℝ)
        ≤ ∑ g : V, 2 * ((rowSlice D g).card : ℝ) / (domNum H : ℝ) :=
          Finset.sum_le_sum fun g _ => hrow_all (rowSlice D g)
      _ = (2 / (domNum H : ℝ)) * ∑ g : V, ((rowSlice D g).card : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g _; ring
      _ = 2 * (D.card : ℝ) / (domNum H : ℝ) := by
          have hsc : ∑ g : V, ((rowSlice D g).card : ℝ) = (D.card : ℝ) := by
            exact_mod_cast sum_card_rowSlice D
          rw [hsc]; ring
  have hfin : (2 * (domNum G : ℝ)) ≤ 2 * (D.card : ℝ) / (domNum H : ℝ) :=
    havg.trans (hswap ▸ hupper)
  rw [le_div_iff₀ hHpos] at hfin
  have hfin' : (domNum G : ℝ) * (domNum H : ℝ) ≤ (D.card : ℝ) := by linarith
  exact_mod_cast hfin'

/-- **Weighted CFR Theorem (rational weights):** direct specialization of `vizing_of_cfr_real`. -/
theorem vizing_of_cfr_rat {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (S : ι → Finset W) (w : ι → ℚ)
    (hS : ∀ i, (S i).Nonempty)
    (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : ι, w i = 1)
    (hcfr : ∀ T : Finset W, T.card < domNum H →
      ∑ i : ι, w i * (cfrPrice H T (S i) : ℚ) ≤ 2 * (T.card : ℚ) / (domNum H : ℚ)) :
    domNum G * domNum H ≤ domNum (G □ H) := by
  apply vizing_of_cfr_real G H S (fun i => (w i : ℝ)) hS
    (fun i => by exact_mod_cast hw_nn i)
    (by exact_mod_cast hw_sum)
  intro T hT
  have h : ((∑ i : ι, w i * (cfrPrice H T (S i) : ℚ) : ℚ) : ℝ) ≤
      ((2 * (T.card : ℚ) / (domNum H : ℚ) : ℚ) : ℝ) := by exact_mod_cast hcfr T hT
  push_cast at h
  exact h

/-! ### Exact Singleton Price Identities -/

/-- Focus of a singleton `{v}` is its closed neighborhood `N_H[v]`. -/
lemma cfrFocus_singleton (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) :
    cfrFocus H {v} = closedNbhd H v := by
  ext h
  simp [mem_cfrFocus, Finset.singleton_subset_iff, mem_closedNbhd_comm]

/-- Blocked vertices $k(T) = \#\{v \in N_H(T) \setminus T : N_H[v] \subseteq N_H[T]\}$. -/
def blockedSet (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) : Finset W :=
  (closedNbhdSet H T \ T).filter (fun v => closedNbhd H v ⊆ closedNbhdSet H T)

def blockedCount (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) : ℕ :=
  (blockedSet H T).card

/-- Overlap count $m(T) = \sum_{v \in N_H(T) \setminus T} (|N_H(v) \cap T| - 1)$. -/
def overlapCount (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) : ℕ :=
  ∑ v ∈ closedNbhdSet H T \ T, ((openNbhd H v ∩ T).card - 1)

/-- Degree-plus-two quantity $b_v = d_H(v) + 2$. -/
def bDeg (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) : ℕ :=
  (openNbhd H v).card + 2

/-- Exact singleton price `p(T; {v})`. -/
lemma cfrPrice_singleton (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) (v : W) :
    cfrPrice H T {v} =
      if v ∈ T then 2
      else if v ∉ closedNbhdSet H T then 0
      else if closedNbhd H v ⊆ closedNbhdSet H T then 2
      else 1 := by
  simp only [cfrPrice, Finset.disjoint_singleton_right, Finset.singleton_subset_iff,
    cfrFocus_singleton, not_not]

/-- Exact sum of singleton prices:
$\sum_{v \in V} p(T; \{v\}) = 2|T| + |N_H[T] \setminus T| + k(T)$. -/
lemma sum_cfrPrice_singleton_eq (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) :
    ∑ v : W, cfrPrice H T {v} =
      2 * T.card + (closedNbhdSet H T \ T).card + blockedCount H T := by
  have hsplit : ∑ v : W, cfrPrice H T {v} =
      (∑ v : W, if v ∈ T then 2 else 0) +
      (∑ v : W, if v ∈ closedNbhdSet H T \ T then 1 else 0) +
      (∑ v : W, if v ∈ blockedSet H T then 1 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [cfrPrice_singleton]
    simp only [mem_sdiff, blockedSet, mem_filter]
    by_cases hvT : v ∈ T
    · simp [hvT]
    · by_cases hvN : v ∈ closedNbhdSet H T
      · by_cases hvB : closedNbhd H v ⊆ closedNbhdSet H T <;> simp [hvT, hvN, hvB]
      · simp [hvT, hvN]
  rw [hsplit]
  have h1 : (∑ v : W, if v ∈ T then 2 else 0) = 2 * T.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : (∑ v : W, if v ∈ closedNbhdSet H T \ T then 1 else 0) = (closedNbhdSet H T \ T).card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  have h3 : (∑ v : W, if v ∈ blockedSet H T then 1 else 0) = blockedCount H T := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  rw [h1, h2, h3]

/-- Overlap degree inequality: $|N_H[T] \setminus T| + m(T) \le \sum_{u \in T} d_H(u)$. -/
lemma card_nbhd_sdiff_add_overlap_le_sum_deg (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset W) :
    (closedNbhdSet H T \ T).card + overlapCount H T ≤
      ∑ u ∈ T, (openNbhd H u).card := by
  have h1 : (closedNbhdSet H T \ T).card + overlapCount H T =
      ∑ v ∈ closedNbhdSet H T \ T, (openNbhd H v ∩ T).card := by
    unfold overlapCount
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rcases mem_sdiff.mp hv with ⟨hvN, hvT⟩
    rcases mem_closedNbhdSet.mp hvN with ⟨u, huT, huv⟩
    rcases mem_closedNbhd.mp huv with rfl | hadj
    · exact absurd huT hvT
    · have hpos : 0 < (openNbhd H v ∩ T).card :=
        Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨mem_openNbhd.mpr (H.adj_symm hadj), huT⟩⟩
      omega
  rw [h1]
  calc ∑ v ∈ closedNbhdSet H T \ T, (openNbhd H v ∩ T).card
      ≤ ∑ v : W, (openNbhd H v ∩ T).card :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ v : W, ∑ u ∈ openNbhd H v, if u ∈ T then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ u : W, ∑ v ∈ openNbhd H u, if u ∈ T then 1 else 0 :=
        sum_openNbhd_swap H (fun _ u => if u ∈ T then 1 else 0)
    _ = ∑ u ∈ T, (openNbhd H u).card := by
        have hstep : (∑ u : W, ∑ _v ∈ openNbhd H u, if u ∈ T then 1 else 0) =
            ∑ u : W, if u ∈ T then (openNbhd H u).card else 0 := by
          apply Finset.sum_congr rfl
          intro u _; by_cases hu : u ∈ T <;> simp [hu]
        rw [hstep, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Singleton price bound via $b_u = d_H(u) + 2$:
$\sum_{v \in V} p(T; \{v\}) + m(T) \le \sum_{u \in T} b_u + k(T)$. -/
lemma sum_cfrPrice_singleton_le_overlap (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) :
    (∑ v : W, cfrPrice H T {v}) + overlapCount H T ≤
      (∑ u ∈ T, bDeg H u) + blockedCount H T := by
  unfold bDeg
  rw [sum_cfrPrice_singleton_eq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm T.card 2]
  have h := card_nbhd_sdiff_add_overlap_le_sum_deg H T
  omega

/-- Exact singleton saving lower bound on a row `T` missing `w`:
if $w \in R_H(T)$, then $\sum_{v \in V} (2 - p(T; \{v\})) \ge d_H(w) + 2$. -/
lemma sum_cfrSave_singleton_ge_of_mem_missed (H : SimpleGraph W) [DecidableRel H.Adj]
    {T : Finset W} {w : W} (hw : w ∈ missedSet H T) :
    bDeg H w ≤ ∑ v : W, (2 - cfrPrice H T {v}) := by
  unfold bDeg
  have hwNT : w ∉ closedNbhdSet H T := mem_missedSet.mp hw
  have hwT : w ∉ T := fun h => hwNT (subset_closedNbhdSet H T h)
  have hNw_disj : ∀ v ∈ openNbhd H w, v ∉ T := by
    intro v hv hvT
    exact hwNT (mem_closedNbhdSet.mpr ⟨v, hvT, mem_closedNbhd.mpr (Or.inr (H.adj_symm (mem_openNbhd.mp hv)))⟩)
  calc (openNbhd H w).card + 2
      = 2 + ∑ _v ∈ openNbhd H w, 1 := by simp [add_comm]
    _ ≤ (2 - cfrPrice H T {w}) + ∑ v ∈ openNbhd H w, (2 - cfrPrice H T {v}) := by
        have hw_price : cfrPrice H T {w} = 0 := by
          rw [cfrPrice_singleton]; simp [hwT, hwNT]
        have hopen : ∀ v ∈ openNbhd H w, 1 ≤ 2 - cfrPrice H T {v} := by
          intro v hv
          rw [cfrPrice_singleton]
          have hvT : v ∉ T := hNw_disj v hv
          have hv_not_blk : ¬ (closedNbhd H v ⊆ closedNbhdSet H T) := fun hsub' =>
            hwNT (hsub' (mem_closedNbhd.mpr (Or.inr (H.adj_symm (mem_openNbhd.mp hv)))))
          simp [hvT, hv_not_blk]
          split_ifs <;> omega
        have hsum := Finset.sum_le_sum hopen
        omega
    _ = ∑ v ∈ closedNbhd H w, (2 - cfrPrice H T {v}) := by
        rw [closedNbhd_eq_insert_openNbhd, Finset.sum_insert (not_mem_openNbhd_self H w)]
    _ ≤ ∑ v : W, (2 - cfrPrice H T {v}) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Singleton saving lower bound from any subset `R' ⊆ R_H(T)`:
$\sum_{v \in V} (2 - p(T; \{v\})) \ge |N_H[R']|$. -/
lemma sum_cfrSave_singleton_ge_card_nbhd (H : SimpleGraph W) [DecidableRel H.Adj]
    {T R' : Finset W} (hR' : R' ⊆ missedSet H T) :
    (closedNbhdSet H R').card ≤ ∑ v : W, (2 - cfrPrice H T {v}) := by
  calc (closedNbhdSet H R').card
      = ∑ _v ∈ closedNbhdSet H R', 1 := by simp
    _ ≤ ∑ v ∈ closedNbhdSet H R', (2 - cfrPrice H T {v}) := by
        apply Finset.sum_le_sum
        intro v hv
        rcases mem_closedNbhdSet.mp hv with ⟨w, hwR', hvw⟩
        have hwNT : w ∉ closedNbhdSet H T := mem_missedSet.mp (hR' hwR')
        have hvT : v ∉ T := by
          intro hvT
          exact hwNT (mem_closedNbhdSet.mpr ⟨v, hvT, mem_closedNbhd_comm.mp hvw⟩)
        have hv_not_blk : ¬ (closedNbhd H v ⊆ closedNbhdSet H T) := fun hsub =>
          hwNT (hsub (mem_closedNbhd_comm.mp hvw))
        rw [cfrPrice_singleton]
        simp [hvT, hv_not_blk]
        split_ifs <;> omega
    _ ≤ ∑ v : W, (2 - cfrPrice H T {v}) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

end DegSeqVizing
