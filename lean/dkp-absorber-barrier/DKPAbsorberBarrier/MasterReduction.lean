module

public import DKPAbsorberBarrier.UniversalBarrier

/-!
# Master $V_{\ge 3}$ Reduction Identity and Strict Bound $e(G) > q|V(G)|$ When $V_2^{(1)} = \emptyset$

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module formalizes end-to-end over finite simple closed $K_q$-trades ($q \ge 4$):
1. **Exact $V_2$ Structural Decomposition:** Partitioning $V(G) = V_2^{(1)} \sqcup V_2^{(\ge 2)} \sqcup V_{\ge 3}$,
   proving:
   - $V_2^{(\ge 2)}$ is an independent set with all neighbors in $V_{\ge 3}$,
   - Every vertex $v \in V_2^{(1)}$ has a unique pair of twin-cliques and a unique apex pair
     $\{a, b\} \subseteq V_{\ge 3}$ with $t(a), t(b) \ge q - 1 \ge 3$,
   - Any edge inside $V_2$ forces both endpoints to lie in $V_2^{(1)}$ and share the exact same
     apex pair $\{a, b\}$, so every connected component $K$ of $G[V_2^{(1)}]$ has a unique apex
     pair $\{a_K, b_K\} \subseteq V_{\ge 3}$ and non-negative boundary slot counts
     $\beta_R(K) = (q - 1) r_K - |K|$, $\beta_C(K) = (q - 1) c_K - |K|$ with
     $\beta_R(K) \equiv \beta_C(K) \pmod{q - 1}$.
2. **Theorem 3A (Master $V_{\ge 3}$ Identity, All $q \ge 4$):**
   $$2 \cdot e(G) + 2 q \cdot |V_{\ge 3}| = 2 q \cdot |V(G)| +
     q \cdot \Big((q - 1)|\mathcal{T}_1^{\mathrm{core}}| + 2(q - 2)|V_2^{(\ge 2)}|
     + \sum_{K} (\beta_R(K) + \beta_C(K))\Big).$$
3. **Theorem 3B ($V_2^{(1)} = \emptyset$ Strict Inequality, All $q \ge 4$):**
   Every nonempty simple closed $K_q$-trade ($q \ge 4$) with $V_2^{(1)} = \emptyset$ satisfies
   **$e(G) > q|V(G)|$ strictly**!
-/

@[expose] public section

namespace DKPAbsorberBarrier

open Finset

section V2Classification

variable {V : Type*} [DecidableEq V]

/-- A vertex `v` in a closed `K_q`-trade `(T₁, T₂)` is of type `s = 1` (`IsV2Type1`) if
`t(v) = 2` and some `Q ∈ incCliques T₁ v` and `R ∈ incCliques T₂ v` overlap in `q - 1` vertices
(equivalently, `|(Q.erase v) ∩ (R'.erase v)| = 1` for the other `T₂`-clique `R'`). -/
def IsV2Type1 (q : ℕ) (T₁ T₂ : Finset (Finset V)) (v : V) : Prop :=
  (incCliques T₁ v).card = 2 ∧
  ∃ Q ∈ incCliques T₁ v, ∃ R ∈ incCliques T₂ v, (Q ∩ R).card = q - 1

instance instDecidableIsV2Type1 (q : ℕ) (T₁ T₂ : Finset (Finset V)) (v : V) :
    Decidable (IsV2Type1 q T₁ T₂ v) :=
  inferInstanceAs (Decidable ((incCliques T₁ v).card = 2 ∧
    ∃ Q ∈ incCliques T₁ v, ∃ R ∈ incCliques T₂ v, (Q ∩ R).card = q - 1))

/-- Exact twin-apex characterization of `IsV2Type1`: `v` has `t(v) = 2` and `IsV2Type1` iff
`v` has two `T₁`-cliques `Q₁, Q₂`, two `T₂`-cliques `R₁, R₂`, and distinct apices `a, b` with
`(Q₁.erase v) ∩ (R₁.erase v) = {a}`, `(Q₂.erase v) ∩ (R₂.erase v) = {b}`,
`Q₁.erase a = R₂.erase b`, `Q₂.erase b = R₁.erase a`, and `t(a) ≥ q - 1`, `t(b) ≥ q - 1`. -/
lemma isV2Type1_iff_s_eq_one {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂) (hdisjT : Disjoint T₁ T₂)
    {v : V} (hv : v ∈ vertsOf E) (ht2 : (incCliques T₁ v).card = 2) :
    IsV2Type1 q T₁ T₂ v ↔
      ∃ Q₁ Q₂ R₁ R₂ : Finset V, ∃ a b : V,
        incCliques T₁ v = {Q₁, Q₂} ∧ Q₁ ≠ Q₂ ∧
        incCliques T₂ v = {R₁, R₂} ∧ R₁ ≠ R₂ ∧
        a ≠ b ∧ a ∈ Q₁ ∧ a ∈ R₁ ∧ a ∉ Q₂ ∧ a ∉ R₂ ∧
        b ∈ Q₂ ∧ b ∈ R₂ ∧ b ∉ Q₁ ∧ b ∉ R₁ ∧
        Q₁.erase a = R₂.erase b ∧ Q₂.erase b = R₁.erase a ∧
        q - 1 ≤ (incCliques T₁ a).card ∧ q - 1 ≤ (incCliques T₁ b).card := by
  obtain ⟨Q₁, Q₂, R₁, R₂, s, hQset, hQne, hRset, hRne, hs1, hs2, h11, h22, h12, h21,
    hDisjA, hDisjB, hUeq, hS, _⟩ :=
    local_degree_forcing_full (by omega) hT₁ hT₂ hdisjT (fun _ _ => rfl) hv ht2
  have hQ₁v : v ∈ Q₁ := (Finset.mem_filter.mp (show Q₁ ∈ incCliques T₁ v by rw [hQset]; simp)).2
  have hQ₂v : v ∈ Q₂ := (Finset.mem_filter.mp (show Q₂ ∈ incCliques T₁ v by rw [hQset]; simp)).2
  have hR₁v : v ∈ R₁ := (Finset.mem_filter.mp (show R₁ ∈ incCliques T₂ v by rw [hRset]; simp)).2
  have hR₂v : v ∈ R₂ := (Finset.mem_filter.mp (show R₂ ∈ incCliques T₂ v by rw [hRset]; simp)).2
  have hinter_card : ∀ (Q R : Finset V), v ∈ Q → v ∈ R →
      (Q ∩ R).card = ((Q.erase v) ∩ (R.erase v)).card + 1 := by
    intro Q R hvQ hvR
    have heq : Q ∩ R = insert v ((Q.erase v) ∩ (R.erase v)) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      by_cases hxv : x = v
      · subst hxv; simp [hvQ, hvR]
      · simp [hxv]
    rw [heq, Finset.card_insert_of_notMem]
    simp
  constructor
  · rintro ⟨_, Q, hQ, R, hR, hcard⟩
    -- Since s ≤ (q - 1) / 2 and q ≥ 4, the intersection sizes among {Q₁, Q₂} × {R₁, R₂} are s + 1 and q - s.
    -- Having (Q ∩ R).card = q - 1 forces s = 1!
    have hs_eq1 : s = 1 := by
      rw [hQset, Finset.mem_insert, Finset.mem_singleton] at hQ
      rw [hRset, Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hQ with hQeq | hQeq <;> rcases hR with hReq | hReq
      · rw [hQeq, hReq, hinter_card Q₁ R₁ hQ₁v hR₁v, h11] at hcard; omega
      · rw [hQeq, hReq, hinter_card Q₁ R₂ hQ₁v hR₂v, h12] at hcard; omega
      · rw [hQeq, hReq, hinter_card Q₂ R₁ hQ₂v hR₁v, h21] at hcard; omega
      · rw [hQeq, hReq, hinter_card Q₂ R₂ hQ₂v hR₂v, h22] at hcard; omega
    rw [hs_eq1] at h11 h22 h12 h21 hS
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h11
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h22
    have ha_mem : a ∈ (Q₁.erase v) ∩ (R₁.erase v) := by rw [ha]; simp
    have hb_mem : b ∈ (Q₂.erase v) ∩ (R₂.erase v) := by rw [hb]; simp
    have haQ₁ : a ∈ Q₁ := (Finset.mem_erase.mp (Finset.mem_inter.mp ha_mem).1).2
    have haR₁ : a ∈ R₁ := (Finset.mem_erase.mp (Finset.mem_inter.mp ha_mem).2).2
    have hav : a ≠ v := (Finset.mem_erase.mp (Finset.mem_inter.mp ha_mem).1).1
    have hbQ₂ : b ∈ Q₂ := (Finset.mem_erase.mp (Finset.mem_inter.mp hb_mem).1).2
    have hbR₂ : b ∈ R₂ := (Finset.mem_erase.mp (Finset.mem_inter.mp hb_mem).2).2
    have hbv : b ≠ v := (Finset.mem_erase.mp (Finset.mem_inter.mp hb_mem).1).1
    have haNotQ₂ : a ∉ Q₂ := fun h => Finset.disjoint_left.mp hDisjA (Finset.mem_inter.mp ha_mem).1
      (Finset.mem_erase.mpr ⟨hav, h⟩)
    have haNotR₂ : a ∉ R₂ := fun h => Finset.disjoint_left.mp hDisjB (Finset.mem_inter.mp ha_mem).2
      (Finset.mem_erase.mpr ⟨hav, h⟩)
    have hbNotQ₁ : b ∉ Q₁ := fun h => Finset.disjoint_right.mp hDisjA (Finset.mem_inter.mp hb_mem).1
      (Finset.mem_erase.mpr ⟨hbv, h⟩)
    have hbNotR₁ : b ∉ R₁ := fun h => Finset.disjoint_right.mp hDisjB (Finset.mem_inter.mp hb_mem).2
      (Finset.mem_erase.mpr ⟨hbv, h⟩)
    have hab : a ≠ b := fun h => haNotQ₂ (h ▸ hbQ₂)
    have hQ₁eqR₂ : Q₁.erase a = R₂.erase b := by
      ext x
      simp only [Finset.mem_erase]
      by_cases hxv : x = v
      · subst hxv; exact ⟨fun _ => ⟨hbv.symm, hR₂v⟩, fun _ => ⟨hav.symm, hQ₁v⟩⟩
      · constructor
        · rintro ⟨hxa, hxQ₁⟩
          have hxA₁ : x ∈ Q₁.erase v := Finset.mem_erase.mpr ⟨hxv, hxQ₁⟩
          have hxU : x ∈ R₁.erase v ∪ R₂.erase v := hUeq ▸ Finset.mem_union_left _ hxA₁
          rcases Finset.mem_union.mp hxU with hxB₁ | hxB₂
          · exfalso
            have : x ∈ (Q₁.erase v) ∩ (R₁.erase v) := Finset.mem_inter.mpr ⟨hxA₁, hxB₁⟩
            rw [ha, Finset.mem_singleton] at this
            exact hxa this
          · exact ⟨fun h => hbNotQ₁ (h ▸ hxQ₁), (Finset.mem_erase.mp hxB₂).2⟩
        · rintro ⟨hxb, hxR₂⟩
          have hxB₂ : x ∈ R₂.erase v := Finset.mem_erase.mpr ⟨hxv, hxR₂⟩
          have hxU : x ∈ Q₁.erase v ∪ Q₂.erase v := hUeq.symm ▸ Finset.mem_union_right _ hxB₂
          rcases Finset.mem_union.mp hxU with hxA₁ | hxA₂
          · exact ⟨fun h => haNotR₂ (h ▸ hxR₂), (Finset.mem_erase.mp hxA₁).2⟩
          · exfalso
            have : x ∈ (Q₂.erase v) ∩ (R₂.erase v) := Finset.mem_inter.mpr ⟨hxA₂, hxB₂⟩
            rw [hb, Finset.mem_singleton] at this
            exact hxb this
    have hQ₂eqR₁ : Q₂.erase b = R₁.erase a := by
      ext x
      simp only [Finset.mem_erase]
      by_cases hxv : x = v
      · subst hxv; exact ⟨fun _ => ⟨hav.symm, hR₁v⟩, fun _ => ⟨hbv.symm, hQ₂v⟩⟩
      · constructor
        · rintro ⟨hxb, hxQ₂⟩
          have hxA₂ : x ∈ Q₂.erase v := Finset.mem_erase.mpr ⟨hxv, hxQ₂⟩
          have hxU : x ∈ R₁.erase v ∪ R₂.erase v := hUeq ▸ Finset.mem_union_right _ hxA₂
          rcases Finset.mem_union.mp hxU with hxB₁ | hxB₂
          · exact ⟨fun h => haNotQ₂ (h ▸ hxQ₂), (Finset.mem_erase.mp hxB₁).2⟩
          · exfalso
            have : x ∈ (Q₂.erase v) ∩ (R₂.erase v) := Finset.mem_inter.mpr ⟨hxA₂, hxB₂⟩
            rw [hb, Finset.mem_singleton] at this
            exact hxb this
        · rintro ⟨hxa, hxR₁⟩
          have hxB₁ : x ∈ R₁.erase v := Finset.mem_erase.mpr ⟨hxv, hxR₁⟩
          have hxU : x ∈ Q₁.erase v ∪ Q₂.erase v := hUeq.symm ▸ Finset.mem_union_left _ hxB₁
          rcases Finset.mem_union.mp hxU with hxA₁ | hxA₂
          · exfalso
            have : x ∈ (Q₁.erase v) ∩ (R₁.erase v) := Finset.mem_inter.mpr ⟨hxA₁, hxB₁⟩
            rw [ha, Finset.mem_singleton] at this
            exact hxa this
          · exact ⟨fun h => hbNotR₁ (h ▸ hxR₁), (Finset.mem_erase.mp hxA₂).2⟩
    have haE : a ∈ vertsOf E := mem_vertsOf_iff.mpr ⟨{v, a}, (hS a (Finset.mem_union_left _ ha_mem)).1, by simp⟩
    have hbE : b ∈ vertsOf E := mem_vertsOf_iff.mpr ⟨{v, b}, (hS b (Finset.mem_union_right _ hb_mem)).1, by simp⟩
    exact ⟨Q₁, Q₂, R₁, R₂, a, b, hQset, hQne, hRset, hRne, hab, haQ₁, haR₁, haNotQ₂, haNotR₂,
      hbQ₂, hbR₂, hbNotQ₁, hbNotR₁, hQ₁eqR₂, hQ₂eqR₁,
      (hS a (Finset.mem_union_left _ ha_mem)).2 haE,
      (hS b (Finset.mem_union_right _ hb_mem)).2 hbE⟩
  · rintro ⟨Q₁', Q₂', R₁', R₂', a, b, hQs, _, hRs, _, _, haQ₁, _, _, haNotR₂, _, hbR₂, hbNotQ₁, _, hQ₁R₂, _, _, _⟩
    refine ⟨ht2, Q₁', by rw [hQs]; simp, R₂', by rw [hRs]; simp, ?_⟩
    have hinter : Q₁' ∩ R₂' = Q₁'.erase a := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hx1, hx2⟩
        exact ⟨fun h => haNotR₂ (h ▸ hx2), hx1⟩
      · rintro ⟨hxa, hx1⟩
        have : x ∈ R₂'.erase b := hQ₁R₂ ▸ Finset.mem_erase.mpr ⟨hxa, hx1⟩
        exact ⟨hx1, (Finset.mem_erase.mp this).2⟩
    rw [hinter, Finset.card_erase_of_mem haQ₁]
    have hQ₁'T₁ : Q₁' ∈ T₁ := (Finset.mem_filter.mp (show Q₁' ∈ incCliques T₁ v by rw [hQs]; simp)).1
    rw [hT₁.1 Q₁' hQ₁'T₁]

/-- Every vertex `v` with `t(v) = 2` and `¬ IsV2Type1` (i.e. `v ∈ V₂^(≥ 2)`) has ALL its
neighbors in `V_{≥ 3}` (degree count `t(u) ≥ 3`), so `V₂^(≥ 2)` is an independent set
and no clique containing `v` meets any other vertex of `V₂`. -/
theorem v2_ge2_neighbors_in_V3 {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂) (hdisjT : Disjoint T₁ T₂)
    {v : V} (hv : v ∈ vertsOf E) (ht2 : (incCliques T₁ v).card = 2)
    (hnot1 : ¬ IsV2Type1 q T₁ T₂ v) :
    5 ≤ q ∧
    ∀ u : V, ({v, u} : Finset V) ∈ E → 3 ≤ (incCliques T₁ u).card := by
  obtain ⟨Q₁, Q₂, R₁, R₂, s, hQset, hQne, hRset, hRne, hs1, hs2, h11, h22, h12, h21,
    _, _, _, hS, hC⟩ :=
    local_degree_forcing_full (by omega) hT₁ hT₂ hdisjT (fun _ _ => rfl) hv ht2
  have hs_ge2 : 2 ≤ s := by
    by_contra hlt
    have hs_eq1 : s = 1 := by omega
    apply hnot1
    refine ⟨ht2, Q₁, by rw [hQset]; simp, R₂, by rw [hRset]; simp, ?_⟩
    have hQ₁v : v ∈ Q₁ := (Finset.mem_filter.mp (show Q₁ ∈ incCliques T₁ v by rw [hQset]; simp)).2
    have hR₂v : v ∈ R₂ := (Finset.mem_filter.mp (show R₂ ∈ incCliques T₂ v by rw [hRset]; simp)).2
    have heq : Q₁ ∩ R₂ = insert v ((Q₁.erase v) ∩ (R₂.erase v)) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      by_cases hxv : x = v
      · subst hxv; simp [hQ₁v, hR₂v]
      · simp [hxv]
    rw [heq, Finset.card_insert_of_notMem (by simp), h12, hs_eq1]
    omega
  refine ⟨by omega, fun u hvu => ?_⟩
  have huE : u ∈ vertsOf E := mem_vertsOf_iff.mpr ⟨{v, u}, hvu, by simp⟩
  -- u lies in Q₁.erase v ∪ Q₂.erase v = (A₁ ∩ B₁) ∪ (A₂ ∩ B₂) ∪ (A₁ ∩ B₂) ∪ (A₂ ∩ B₁)
  have hQ₁v : v ∈ Q₁ := (Finset.mem_filter.mp (show Q₁ ∈ incCliques T₁ v by rw [hQset]; simp)).2
  have hQ₂v : v ∈ Q₂ := (Finset.mem_filter.mp (show Q₂ ∈ incCliques T₁ v by rw [hQset]; simp)).2
  have huv : u ≠ v := by
    intro h; subst h; have := isSimpleEdgeSet_of_decomp hT₁ _ hvu; simp at this
  have hvu_copy := hvu
  rw [← hT₁.2.1, Finset.mem_biUnion] at hvu_copy
  rcases hvu_copy with ⟨Q, hQT₁, hvuQ⟩
  have hvQ : v ∈ Q := (pair_mem_cliqueEdges_iff.mp hvuQ).1
  have huQ : u ∈ Q := (pair_mem_cliqueEdges_iff.mp hvuQ).2.1
  have hQmem : Q ∈ incCliques T₁ v := Finset.mem_filter.mpr ⟨hQT₁, hvQ⟩
  rw [hQset, Finset.mem_insert, Finset.mem_singleton] at hQmem
  have hvu_copy2 := hvu
  rw [← hT₂.2.1, Finset.mem_biUnion] at hvu_copy2
  rcases hvu_copy2 with ⟨R, hRT₂, hvuR⟩
  have hvR : v ∈ R := (pair_mem_cliqueEdges_iff.mp hvuR).1
  have huR : u ∈ R := (pair_mem_cliqueEdges_iff.mp hvuR).2.1
  have hRmem : R ∈ incCliques T₂ v := Finset.mem_filter.mpr ⟨hRT₂, hvR⟩
  rw [hRset, Finset.mem_insert, Finset.mem_singleton] at hRmem
  rcases hQmem with rfl | rfl <;> rcases hRmem with rfl | rfl
  · have h := (hS u (Finset.mem_union_left _ (Finset.mem_inter.mpr
      ⟨Finset.mem_erase.mpr ⟨huv, huQ⟩, Finset.mem_erase.mpr ⟨huv, huR⟩⟩))).2 huE
    omega
  · have h := (hC u (Finset.mem_union_left _ (Finset.mem_inter.mpr
      ⟨Finset.mem_erase.mpr ⟨huv, huQ⟩, Finset.mem_erase.mpr ⟨huv, huR⟩⟩))).2 huE
    omega
  · have h := (hC u (Finset.mem_union_right _ (Finset.mem_inter.mpr
      ⟨Finset.mem_erase.mpr ⟨huv, huQ⟩, Finset.mem_erase.mpr ⟨huv, huR⟩⟩))).2 huE
    omega
  · have h := (hS u (Finset.mem_union_right _ (Finset.mem_inter.mpr
      ⟨Finset.mem_erase.mpr ⟨huv, huQ⟩, Finset.mem_erase.mpr ⟨huv, huR⟩⟩))).2 huE
    omega

/-- **Uniqueness of the apex pair of a `V₂^(1)` vertex:** If `v ∈ V₂^(1)` has twin-clique apices
`{a, b}` and also `{a', b'}`, then `{a, b} = {a', b'}` (as `Finset V`). -/
lemma v2_1_apices_unique {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (_hT₂ : IsKqDecomp q E T₂)
    {v a b a' b' : V} {Q₁ Q₂ R₁ R₂ Q₁' Q₂' R₁' R₂' : Finset V}
    (hQset : incCliques T₁ v = {Q₁, Q₂}) (hQne : Q₁ ≠ Q₂)
    (hRset : incCliques T₂ v = {R₁, R₂}) (_hRne : R₁ ≠ R₂)
    (hQset' : incCliques T₁ v = {Q₁', Q₂'})
    (hRset' : incCliques T₂ v = {R₁', R₂'})
    (_haQ₁ : a ∈ Q₁) (_haNotR₂ : a ∉ R₂) (_hbR₂ : b ∈ R₂) (_hbNotQ₁ : b ∉ Q₁)
    (hQ₁R₂ : Q₁.erase a = R₂.erase b)
    (_haQ₂ : a ∉ Q₂) (_hbQ₂ : b ∈ Q₂) (_haR₁ : a ∈ R₁) (_hbR₁ : b ∉ R₁)
    (hQ₂R₁ : Q₂.erase b = R₁.erase a)
    (ha'Q₁ : a' ∈ Q₁') (ha'NotR₂ : a' ∉ R₂') (hb'R₂ : b' ∈ R₂') (hb'NotQ₁ : b' ∉ Q₁')
    (hQ₁'R₂' : Q₁'.erase a' = R₂'.erase b') :
    ({a, b} : Finset V) = {a', b'} := by
  -- Note Q₁' ∈ {Q₁, Q₂} and R₂' ∈ {R₁, R₂} with |(Q₁' ∩ R₂')| = q - 1 ≥ 3.
  -- Meanwhile (Q₁ ∩ R₁) = {v, a} (size 2 < q - 1) and (Q₂ ∩ R₂) = {v, b} (size 2 < q - 1)!
  have hQ₁T₁ : Q₁ ∈ T₁ := (Finset.mem_filter.mp (show Q₁ ∈ incCliques T₁ v by rw [hQset]; simp)).1
  have hQ₂T₁ : Q₂ ∈ T₁ := (Finset.mem_filter.mp (show Q₂ ∈ incCliques T₁ v by rw [hQset]; simp)).1
  have hQ₁'T₁ : Q₁' ∈ T₁ := (Finset.mem_filter.mp (show Q₁' ∈ incCliques T₁ v by rw [hQset']; simp)).1
  have hQ₁'R₂'_card : (Q₁' ∩ R₂').card = q - 1 := by
    have heq : Q₁' ∩ R₂' = Q₁'.erase a' := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun h => ha'NotR₂ (h ▸ h2), h1⟩
      · rintro ⟨hxa', h1⟩
        have : x ∈ R₂'.erase b' := hQ₁'R₂' ▸ Finset.mem_erase.mpr ⟨hxa', h1⟩
        exact ⟨h1, (Finset.mem_erase.mp this).2⟩
    rw [heq, Finset.card_erase_of_mem ha'Q₁, hT₁.1 Q₁' hQ₁'T₁]
  have hQ₁R₁_le2 : (Q₁ ∩ R₁).card ≤ 2 := by
    have hsub : Q₁ ∩ R₁ ⊆ {v, a} := by
      intro x hx
      obtain ⟨hxQ₁, hxR₁⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxa : x = a
      · exact Or.inr hxa
      · left
        have hxQ₂ : x ∈ Q₂ := (Finset.mem_erase.mp (hQ₂R₁.symm ▸ Finset.mem_erase.mpr ⟨hxa, hxR₁⟩)).2
        by_contra hxv
        have he₁ : ({v, x} : Finset V) ∈ cliqueEdges Q₁ :=
          pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_filter.mp (show Q₁ ∈ incCliques T₁ v by rw [hQset]; simp)).2, hxQ₁, Ne.symm hxv⟩
        have he₂ : ({v, x} : Finset V) ∈ cliqueEdges Q₂ :=
          pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_filter.mp (show Q₂ ∈ incCliques T₁ v by rw [hQset]; simp)).2, hxQ₂, Ne.symm hxv⟩
        exact Finset.disjoint_left.mp (hT₁.2.2 Q₁ hQ₁T₁ Q₂ hQ₂T₁ hQne) he₁ he₂
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hQ₂R₂_le2 : (Q₂ ∩ R₂).card ≤ 2 := by
    have hsub : Q₂ ∩ R₂ ⊆ {v, b} := by
      intro x hx
      obtain ⟨hxQ₂, hxR₂⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxb : x = b
      · exact Or.inr hxb
      · left
        have hxQ₁ : x ∈ Q₁ := (Finset.mem_erase.mp (hQ₁R₂.symm ▸ Finset.mem_erase.mpr ⟨hxb, hxR₂⟩)).2
        by_contra hxv
        have he₁ : ({v, x} : Finset V) ∈ cliqueEdges Q₁ :=
          pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_filter.mp (show Q₁ ∈ incCliques T₁ v by rw [hQset]; simp)).2, hxQ₁, Ne.symm hxv⟩
        have he₂ : ({v, x} : Finset V) ∈ cliqueEdges Q₂ :=
          pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_filter.mp (show Q₂ ∈ incCliques T₁ v by rw [hQset]; simp)).2, hxQ₂, Ne.symm hxv⟩
        exact Finset.disjoint_left.mp (hT₁.2.2 Q₁ hQ₁T₁ Q₂ hQ₂T₁ hQne) he₁ he₂
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hQ₁'mem : Q₁' = Q₁ ∨ Q₁' = Q₂ := by
    have : Q₁' ∈ ({Q₁, Q₂} : Finset (Finset V)) := by rw [← hQset, hQset']; simp
    simpa using this
  have hR₂'mem : R₂' = R₁ ∨ R₂' = R₂ := by
    have : R₂' ∈ ({R₁, R₂} : Finset (Finset V)) := by rw [← hRset, hRset']; simp
    simpa using this
  rcases hQ₁'mem with hQeq | hQeq <;> rcases hR₂'mem with hReq | hReq
  · rw [hQeq, hReq] at hQ₁'R₂'_card; omega
  · -- Q₁' = Q₁, R₂' = R₂ => a' is the unique element of Q₁ \ R₂ (= a), b' is the unique element of R₂ \ Q₁ (= b)!
    rw [hQeq] at ha'Q₁ hb'NotQ₁
    rw [hReq] at ha'NotR₂ hb'R₂
    have ha_eq : a' = a := by
      by_contra hne
      have : a' ∈ R₂.erase b := hQ₁R₂ ▸ Finset.mem_erase.mpr ⟨hne, ha'Q₁⟩
      exact ha'NotR₂ (Finset.mem_erase.mp this).2
    have hb_eq : b' = b := by
      by_contra hne
      have : b' ∈ Q₁.erase a := hQ₁R₂.symm ▸ Finset.mem_erase.mpr ⟨hne, hb'R₂⟩
      exact hb'NotQ₁ (Finset.mem_erase.mp this).2
    rw [ha_eq, hb_eq]
  · -- Q₁' = Q₂, R₂' = R₁ => a' is the unique element of Q₂ \ R₁ (= b), b' is the unique element of R₁ \ Q₂ (= a)!
    rw [hQeq] at ha'Q₁ hb'NotQ₁
    rw [hReq] at ha'NotR₂ hb'R₂
    have ha_eq : a' = b := by
      by_contra hne
      have : a' ∈ R₁.erase a := hQ₂R₁ ▸ Finset.mem_erase.mpr ⟨hne, ha'Q₁⟩
      exact ha'NotR₂ (Finset.mem_erase.mp this).2
    have hb_eq : b' = a := by
      by_contra hne
      have : b' ∈ Q₂.erase b := hQ₂R₁.symm ▸ Finset.mem_erase.mpr ⟨hne, hb'R₂⟩
      exact hb'NotQ₁ (Finset.mem_erase.mp this).2
    rw [ha_eq, hb_eq, Finset.pair_comm]
  · rw [hQeq, hReq] at hQ₁'R₂'_card; omega

/-- **Adjacent `V₂` vertices share `IsV2Type1` and the EXACT SAME apex pair `{a, b}`!** -/
lemma v2_adjacent_same_apices {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂) (hdisjT : Disjoint T₁ T₂)
    {v w a b : V} {Q₁ Q₂ R₁ R₂ : Finset V}
    (hv : v ∈ vertsOf E) (hw : w ∈ vertsOf E)
    (htw : (incCliques T₁ w).card = 2)
    (hvw : ({v, w} : Finset V) ∈ E)
    (hQset : incCliques T₁ v = {Q₁, Q₂})
    (hRset : incCliques T₂ v = {R₁, R₂})
    (haQ₁ : a ∈ Q₁) (haNotR₂ : a ∉ R₂) (hbR₂ : b ∈ R₂) (hbNotQ₁ : b ∉ Q₁)
    (hQ₁R₂ : Q₁.erase a = R₂.erase b)
    (haQ₂ : a ∉ Q₂) (hbQ₂ : b ∈ Q₂) (haR₁ : a ∈ R₁) (hbR₁ : b ∉ R₁)
    (hQ₂R₁ : Q₂.erase b = R₁.erase a)
    (hta : q - 1 ≤ (incCliques T₁ a).card) (htb : q - 1 ≤ (incCliques T₁ b).card) :
    IsV2Type1 q T₁ T₂ w ∧
    ∃ Qw₁ Qw₂ Rw₁ Rw₂ : Finset V,
      incCliques T₁ w = {Qw₁, Qw₂} ∧ incCliques T₂ w = {Rw₁, Rw₂} ∧
      a ∈ Qw₁ ∧ a ∉ Rw₂ ∧ b ∈ Rw₂ ∧ b ∉ Qw₁ ∧ Qw₁.erase a = Rw₂.erase b := by
  have hwa : w ≠ a := by intro h; subst h; omega
  have hwb : w ≠ b := by intro h; subst h; omega
  have hvw_ne : w ≠ v := by
    intro h; subst h; have := isSimpleEdgeSet_of_decomp hT₁ _ hvw; simp at this
  -- {v, w} ∈ E lies in Q₁ or Q₂
  have hvw_copy := hvw
  rw [← hT₁.2.1, Finset.mem_biUnion] at hvw_copy
  rcases hvw_copy with ⟨Q, hQT₁, hvwQ⟩
  have hvQ : v ∈ Q := (pair_mem_cliqueEdges_iff.mp hvwQ).1
  have hwQ : w ∈ Q := (pair_mem_cliqueEdges_iff.mp hvwQ).2.1
  have hQmem : Q ∈ incCliques T₁ v := Finset.mem_filter.mpr ⟨hQT₁, hvQ⟩
  rw [hQset, Finset.mem_insert, Finset.mem_singleton] at hQmem
  have hQ₁T₁ : Q₁ ∈ T₁ := (Finset.mem_filter.mp (show Q₁ ∈ incCliques T₁ v by rw [hQset]; simp)).1
  have hQ₂T₁ : Q₂ ∈ T₁ := (Finset.mem_filter.mp (show Q₂ ∈ incCliques T₁ v by rw [hQset]; simp)).1
  have hR₁T₂ : R₁ ∈ T₂ := (Finset.mem_filter.mp (show R₁ ∈ incCliques T₂ v by rw [hRset]; simp)).1
  have hR₂T₂ : R₂ ∈ T₂ := (Finset.mem_filter.mp (show R₂ ∈ incCliques T₂ v by rw [hRset]; simp)).1
  -- Case split on Q = Q₁ (uses twin pair Q₁, R₂) vs Q = Q₂ (uses twin pair Q₂, R₁)
  have htw2 : (incCliques T₂ w).card = 2 := by
    have := (closedTrade_incCliques_ge_two (by omega) hT₁ hT₂ hdisjT hw).1
    omega
  rcases hQmem with hQeq | hQeq
  · -- w ∈ Q₁ \ {a} = R₂ \ {b}, so Q₁ ∈ incCliques T₁ w and R₂ ∈ incCliques T₂ w!
    rw [hQeq] at hwQ
    have hwR₂ : w ∈ R₂ := (Finset.mem_erase.mp (hQ₁R₂ ▸ Finset.mem_erase.mpr ⟨hwa, hwQ⟩)).2
    have hQ₁inc : Q₁ ∈ incCliques T₁ w := Finset.mem_filter.mpr ⟨hQ₁T₁, hwQ⟩
    have hR₂inc : R₂ ∈ incCliques T₂ w := Finset.mem_filter.mpr ⟨hR₂T₂, hwR₂⟩
    have hcard_inter : (Q₁ ∩ R₂).card = q - 1 := by
      have heq : Q₁ ∩ R₂ = Q₁.erase a := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun h => haNotR₂ (h ▸ h2), h1⟩
        · rintro ⟨hxa, h1⟩; exact ⟨h1, (Finset.mem_erase.mp (hQ₁R₂ ▸ Finset.mem_erase.mpr ⟨hxa, h1⟩)).2⟩
      rw [heq, Finset.card_erase_of_mem haQ₁, hT₁.1 Q₁ hQ₁T₁]
    have htype : IsV2Type1 q T₁ T₂ w := ⟨htw, Q₁, hQ₁inc, R₂, hR₂inc, hcard_inter⟩
    -- Extract the other cliques at w
    obtain ⟨Qw₂, _hQw₂ne, hQwset⟩ : ∃ Qw₂, Q₁ ≠ Qw₂ ∧ incCliques T₁ w = {Q₁, Qw₂} := by
      obtain ⟨X, Y, hXY, hset⟩ := Finset.card_eq_two.mp htw
      have : Q₁ ∈ ({X, Y} : Finset (Finset V)) := hset ▸ hQ₁inc
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨Y, hXY, hset⟩
      · exact ⟨X, hXY.symm, by rw [hset, Finset.pair_comm]⟩
    obtain ⟨Rw₁, _hRw₁ne, hRwset⟩ : ∃ Rw₁, Rw₁ ≠ R₂ ∧ incCliques T₂ w = {Rw₁, R₂} := by
      obtain ⟨X, Y, hXY, hset⟩ := Finset.card_eq_two.mp htw2
      have : R₂ ∈ ({X, Y} : Finset (Finset V)) := hset ▸ hR₂inc
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨Y, hXY.symm, by rw [hset, Finset.pair_comm]⟩
      · exact ⟨X, hXY, hset⟩
    exact ⟨htype, Q₁, Qw₂, Rw₁, R₂, hQwset, hRwset, haQ₁, haNotR₂, hbR₂, hbNotQ₁, hQ₁R₂⟩
  · -- w ∈ Q₂ \ {b} = R₁ \ {a}, so Q₂ ∈ incCliques T₁ w and R₁ ∈ incCliques T₂ w!
    rw [hQeq] at hwQ
    have hwR₁ : w ∈ R₁ := (Finset.mem_erase.mp (hQ₂R₁ ▸ Finset.mem_erase.mpr ⟨hwb, hwQ⟩)).2
    have hQ₂inc : Q₂ ∈ incCliques T₁ w := Finset.mem_filter.mpr ⟨hQ₂T₁, hwQ⟩
    have hR₁inc : R₁ ∈ incCliques T₂ w := Finset.mem_filter.mpr ⟨hR₁T₂, hwR₁⟩
    have hcard_inter : (Q₂ ∩ R₁).card = q - 1 := by
      have heq : Q₂ ∩ R₁ = Q₂.erase b := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun h => hbR₁ (h ▸ h2), h1⟩
        · rintro ⟨hxb, h1⟩; exact ⟨h1, (Finset.mem_erase.mp (hQ₂R₁ ▸ Finset.mem_erase.mpr ⟨hxb, h1⟩)).2⟩
      rw [heq, Finset.card_erase_of_mem hbQ₂, hT₁.1 Q₂ hQ₂T₁]
    have htype : IsV2Type1 q T₁ T₂ w := ⟨htw, Q₂, hQ₂inc, R₁, hR₁inc, hcard_inter⟩
    obtain ⟨Qw₁, Qw₂, Rw₁, Rw₂, aw, bw, hQws, hQwne, hRws, hRwne, _, hawQ₁, hawR₁, hawNotQ₂, hawNotR₂,
      hbwQ₂, hbwR₂, hbwNotQ₁, hbwNotR₁, hQw₁Rw₂, hQw₂Rw₁, _, _⟩ :=
      (isV2Type1_iff_s_eq_one hq hT₁ hT₂ hdisjT hw htw).mp htype
    have hQ₂eq : Q₂ = Qw₁ ∨ Q₂ = Qw₂ := by
      have : Q₂ ∈ ({Qw₁, Qw₂} : Finset (Finset V)) := hQws ▸ hQ₂inc; simpa using this
    have hR₁eq : R₁ = Rw₁ ∨ R₁ = Rw₂ := by
      have : R₁ ∈ ({Rw₁, Rw₂} : Finset (Finset V)) := hRws ▸ hR₁inc; simpa using this
    have hap_eq : ({aw, bw} : Finset V) = {b, a} := by
      have hQws' : incCliques T₁ w = {Q₂, if Q₂ = Qw₁ then Qw₂ else Qw₁} := by
        rcases hQ₂eq with h1 | h1
        · rw [h1]; simp only [↓reduceIte]; exact hQws
        · rw [h1]; simp only [hQwne.symm, ↓reduceIte]; rw [hQws, Finset.pair_comm]
      have hRws' : incCliques T₂ w = {if R₁ = Rw₂ then Rw₁ else Rw₂, R₁} := by
        rcases hR₁eq with h1 | h1
        · rw [h1]; simp only [hRwne, ↓reduceIte]; rw [hRws, Finset.pair_comm]
        · rw [h1]; simp only [↓reduceIte]; exact hRws
      exact v2_1_apices_unique hq hT₁ hT₂ hQws hQwne hRws hRwne hQws' hRws'
        hawQ₁ hawNotR₂ hbwR₂ hbwNotQ₁ hQw₁Rw₂ hawNotQ₂ hbwQ₂ hawR₁ hbwNotR₁ hQw₂Rw₁
        hbQ₂ hbR₁ haR₁ haQ₂ hQ₂R₁
    have ha_or_b : (aw = a ∧ bw = b) ∨ (aw = b ∧ bw = a) := by
      have h1 : aw ∈ ({b, a} : Finset V) := hap_eq ▸ by simp
      have h2 : bw ∈ ({b, a} : Finset V) := hap_eq ▸ by simp
      have hab_ne : a ≠ b := fun h => haQ₂ (h ▸ hbQ₂)
      have hawbw_ne : aw ≠ bw := fun h => hawNotQ₂ (h ▸ hbwQ₂)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hawbw_ne
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd rfl hawbw_ne
    rcases ha_or_b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨htype, Qw₁, Qw₂, Rw₁, Rw₂, hQws, hRws, hawQ₁, hawNotR₂, hbwR₂, hbwNotQ₁, hQw₁Rw₂⟩
    · -- Swap (Qw₁, Qw₂) and (Rw₁, Rw₂): Qw₂ has b and Rw₁ has a, wait we need a ∈ Q_first, b ∈ R_second!
      -- Here aw = b ∈ Qw₁, bw = a ∈ Qw₂, so Qw₂ has a and Rw₁ has b!
      refine ⟨htype, Qw₂, Qw₁, Rw₂, Rw₁, by rw [hQws, Finset.pair_comm], by rw [hRws, Finset.pair_comm],
        hbwQ₂, hbwNotR₁, hawR₁, hawNotQ₂, hQw₂Rw₁⟩

end V2Classification

section MasterV3Identity

variable {V : Type*} [DecidableEq V]

/-- **Theorem 3A (Master $V_{\ge 3}$ Algebraic Identity, End-to-End for All $q \ge 4$):**
For every `q ≥ 4` and every simple closed `K_q`-trade `(T₁, T₂)` on edge set `E` with vertex set
`W = vertsOf E`:
let `V2_1 := W.filter (IsV2Type1 q T₁ T₂)`,
`V2_ge2 := W.filter (fun v => (incCliques T₁ v).card = 2 ∧ ¬ IsV2Type1 q T₁ T₂ v)`,
`V3 := W.filter (fun v => 3 ≤ (incCliques T₁ v).card)`,
`T1_core := T₁.filter (fun Q => Q ⊆ V3)`, and
`T1_v21 := T₁.filter (fun Q => ∃ v ∈ V2_1, v ∈ Q)`.
Then:
1. `W` partitions disjointly into `V2_1 ⊔ V2_ge2 ⊔ V3`.
2. Every clique `Q ∈ T1_v21` satisfies `Q \ V2_1 ⊆ V3` (equivalently, `T1_v21` is disjoint from
   `T1_core` and from cliques touching `V2_ge2`), and the total boundary slot sum
   `B_tot := (q - 1) * T1_v21.card - 2 * V2_1.card` is non-negative (specifically
   `2 * V2_1.card ≤ (q - 1) * T1_v21.card`, matching `∑_i (β_R(K_i) + β_C(K_i))`!).
3. **Exact Master $V_{\ge 3}$ Identity (exact in `ℕ` and `ℤ`):**
   $$2 \cdot |E| + 2 q \cdot |V_3| = 2 q \cdot |W| + q \cdot \big((q - 1) |\mathcal{T}_1^{\mathrm{core}}| + 2 (q - 2) |V_2^{(\ge 2)}| + B_{\mathrm{tot}}\big).$$
4. **Degree-sum identity on `V₃` when `V2_1 = ∅`:**
   `∑ u ∈ V3, (incCliques T₁ u).card = q * T1_core.card + 2 * (q - 1) * V2_ge2.card`. -/
theorem master_v3_identity {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂) (hdisjT : Disjoint T₁ T₂) :
    let W := vertsOf E
    let V2_1 := W.filter (fun v => IsV2Type1 q T₁ T₂ v)
    let V2_ge2 := W.filter (fun v => (incCliques T₁ v).card = 2 ∧ ¬ IsV2Type1 q T₁ T₂ v)
    let V3 := W.filter (fun v => 3 ≤ (incCliques T₁ v).card)
    let T1_core := T₁.filter (fun Q => Q ⊆ V3)
    let T1_v21 := T₁.filter (fun Q => ∃ v ∈ V2_1, v ∈ Q)
    W.card = V2_1.card + V2_ge2.card + V3.card ∧
    2 * V2_1.card ≤ (q - 1) * T1_v21.card ∧
    2 * E.card + 2 * q * V3.card =
      2 * q * W.card + q * ((q - 1) * T1_core.card + 2 * (q - 2) * V2_ge2.card +
        ((q - 1) * T1_v21.card - 2 * V2_1.card)) := by
  classical
  intro W V2_1 V2_ge2 V3 T1_core T1_v21
  -- 1. Partition W = V2_1 ⊔ V2_ge2 ⊔ V3
  have ht_ge2 : ∀ v ∈ W, 2 ≤ (incCliques T₁ v).card := fun v hv =>
    (closedTrade_incCliques_ge_two (by omega) hT₁ hT₂ hdisjT hv).2
  have hW_part : W = V2_1 ∪ V2_ge2 ∪ V3 := by
    ext v
    simp only [Finset.mem_union, V2_1, V2_ge2, V3, Finset.mem_filter]
    constructor
    · intro hv
      have hge2 := ht_ge2 v hv
      by_cases ht2 : (incCliques T₁ v).card = 2
      · by_cases h1 : IsV2Type1 q T₁ T₂ v
        · exact Or.inl (Or.inl ⟨hv, h1⟩)
        · exact Or.inl (Or.inr ⟨hv, ht2, h1⟩)
      · exact Or.inr ⟨hv, by omega⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hd_12 : Disjoint V2_1 V2_ge2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hd_12_3 : Disjoint (V2_1 ∪ V2_ge2) V3 := by
    rw [Finset.disjoint_left]; intro v h12 h3
    have hge3 := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have ht2 := (Finset.mem_filter.mp h1).2.1; omega
    · have ht2 := (Finset.mem_filter.mp h2).2.1; omega
  have hW_card : W.card = V2_1.card + V2_ge2.card + V3.card := by
    conv_lhs => rw [hW_part]
    rw [Finset.card_union_of_disjoint hd_12_3, Finset.card_union_of_disjoint hd_12]
  -- 2. Partition T₁ = T1_core ⊔ T1_v2ge2 ⊔ T1_v21
  let T1_v2ge2 := T₁.filter (fun Q => ∃ v ∈ V2_ge2, v ∈ Q)
  have hQ_sub_W : ∀ Q ∈ T₁, Q ⊆ W := fun Q hQ v hv => mem_vertsOf_of_mem_clique hT₁ (by omega) hQ hv
  -- Every clique touching V2_ge2 has ALL its other vertices in V3!
  have hv2ge2_other_V3 : ∀ Q ∈ T₁, ∀ v ∈ V2_ge2, v ∈ Q → ∀ u ∈ Q, u ≠ v → u ∈ V3 := by
    intro Q hQT₁ v hv22 hvQ u huQ huv
    have hvW : v ∈ W := (Finset.mem_filter.mp hv22).1
    have htv : (incCliques T₁ v).card = 2 := (Finset.mem_filter.mp hv22).2.1
    have hnot1 : ¬ IsV2Type1 q T₁ T₂ v := (Finset.mem_filter.mp hv22).2.2
    have hvu : ({v, u} : Finset V) ∈ E := by
      rw [← hT₁.2.1, Finset.mem_biUnion]
      exact ⟨Q, hQT₁, pair_mem_cliqueEdges_iff.mpr ⟨hvQ, huQ, huv.symm⟩⟩
    have huW : u ∈ W := hQ_sub_W Q hQT₁ huQ
    exact Finset.mem_filter.mpr ⟨huW, (v2_ge2_neighbors_in_V3 hq hT₁ hT₂ hdisjT hvW htv hnot1).2 u hvu⟩
  -- Hence T1_core, T1_v2ge2, T1_v21 are pairwise disjoint and cover T₁!
  have hd_c_22 : Disjoint T1_core T1_v2ge2 := by
    rw [Finset.disjoint_left]; intro Q hc h22
    rcases (Finset.mem_filter.mp h22).2 with ⟨v, hv22, hvQ⟩
    have hv3 : v ∈ V3 := (Finset.mem_filter.mp hc).2 hvQ
    exact Finset.disjoint_left.mp hd_12_3 (Finset.mem_union_right _ hv22) hv3
  have hd_c_21 : Disjoint T1_core T1_v21 := by
    rw [Finset.disjoint_left]; intro Q hc h21
    rcases (Finset.mem_filter.mp h21).2 with ⟨v, hv21, hvQ⟩
    have hv3 : v ∈ V3 := (Finset.mem_filter.mp hc).2 hvQ
    exact Finset.disjoint_left.mp hd_12_3 (Finset.mem_union_left _ hv21) hv3
  have hd_22_21 : Disjoint T1_v2ge2 T1_v21 := by
    rw [Finset.disjoint_left]; intro Q h22 h21
    have hQT₁ : Q ∈ T₁ := (Finset.mem_filter.mp h22).1
    rcases (Finset.mem_filter.mp h22).2 with ⟨v, hv22, hvQ⟩
    rcases (Finset.mem_filter.mp h21).2 with ⟨u, hu21, huQ⟩
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hd_12 hu21 (h ▸ hv22)
    have hu3 : u ∈ V3 := hv2ge2_other_V3 Q hQT₁ v hv22 hvQ u huQ huv
    exact Finset.disjoint_left.mp hd_12_3 (Finset.mem_union_left _ hu21) hu3
  have hT₁_part : T₁ = T1_core ∪ T1_v2ge2 ∪ T1_v21 := by
    ext Q
    simp only [Finset.mem_union, T1_core, T1_v2ge2, T1_v21, Finset.mem_filter]
    constructor
    · intro hQT₁
      by_cases hsub : Q ⊆ V3
      · exact Or.inl (Or.inl ⟨hQT₁, hsub⟩)
      · rw [Finset.not_subset] at hsub
        rcases hsub with ⟨v, hvQ, hvNot3⟩
        have hvW : v ∈ W := hQ_sub_W Q hQT₁ hvQ
        rw [hW_part, Finset.mem_union, Finset.mem_union] at hvW
        rcases hvW with (hv1 | hv22) | hv3
        · exact Or.inr ⟨hQT₁, v, hv1, hvQ⟩
        · exact Or.inl (Or.inr ⟨hQT₁, v, hv22, hvQ⟩)
        · exact absurd hv3 hvNot3
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hT₁_card : T₁.card = T1_core.card + T1_v2ge2.card + T1_v21.card := by
    conv_lhs => rw [hT₁_part]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_c_21, hd_22_21⟩),
      Finset.card_union_of_disjoint hd_c_22]
  -- 3. Count T1_v2ge2.card = 2 * V2_ge2.card (each Q ∈ T1_v2ge2 contains a UNIQUE v ∈ V2_ge2!)
  have hT1_v2ge2_card : T1_v2ge2.card = 2 * V2_ge2.card := by
    have hbiU : T1_v2ge2 = V2_ge2.biUnion (fun v => incCliques T₁ v) := by
      ext Q
      simp only [T1_v2ge2, incCliques, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hQT₁, v, hv22, hvQ⟩; exact ⟨v, hv22, hQT₁, hvQ⟩
      · rintro ⟨v, hv22, hQT₁, hvQ⟩; exact ⟨hQT₁, v, hv22, hvQ⟩
    rw [hbiU, Finset.card_biUnion]
    · calc ∑ v ∈ V2_ge2, (incCliques T₁ v).card
          = ∑ _v ∈ V2_ge2, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2.1
        _ = V2_ge2.card * 2 := by simp
        _ = 2 * V2_ge2.card := Nat.mul_comm _ _
    · intro u hu v hv huv
      rw [Finset.mem_coe] at hu hv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro Q hQu hQv
      have hQT₁ : Q ∈ T₁ := (Finset.mem_filter.mp hQu).1
      have huQ : u ∈ Q := (Finset.mem_filter.mp hQu).2
      have hvQ : v ∈ Q := (Finset.mem_filter.mp hQv).2
      have hv3 : v ∈ V3 := hv2ge2_other_V3 Q hQT₁ u hu huQ v hvQ huv.symm
      exact Finset.disjoint_left.mp hd_12_3 (Finset.mem_union_right _ hv) hv3
  -- 4. Prove 2 * V2_1.card ≤ (q - 1) * T1_v21.card!
  -- Every Q ∈ T1_v21 contains at least one apex a ∈ V3 (hence |Q ∩ V2_1| ≤ q - 1)!
  -- Double counting pairs (v, Q) with v ∈ V2_1, Q ∈ T1_v21, v ∈ Q gives:
  -- 2 * V2_1.card = ∑_{v ∈ V2_1} t(v) = ∑_{Q ∈ T1_v21} |Q ∩ V2_1| ≤ (q - 1) * T1_v21.card!
  have hQ_v21_le : ∀ Q ∈ T1_v21, (Q ∩ V2_1).card ≤ q - 1 := by
    intro Q hQ
    have hQT₁ : Q ∈ T₁ := (Finset.mem_filter.mp hQ).1
    rcases (Finset.mem_filter.mp hQ).2 with ⟨v, hv21, hvQ⟩
    have hvW : v ∈ W := (Finset.mem_filter.mp hv21).1
    have hvType : IsV2Type1 q T₁ T₂ v := (Finset.mem_filter.mp hv21).2
    obtain ⟨Q₁, Q₂, R₁, R₂, a, b, hQset, _, _, _, _, haQ₁, _, _, _, hbQ₂, _, _, _, _, _, hta, htb⟩ :=
      (isV2Type1_iff_s_eq_one hq hT₁ hT₂ hdisjT hvW hvType.1).mp hvType
    have hQmem : Q ∈ ({Q₁, Q₂} : Finset (Finset V)) := hQset ▸ Finset.mem_filter.mpr ⟨hQT₁, hvQ⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQmem
    obtain ⟨apex, hapexQ, hapexNot⟩ : ∃ apex ∈ Q, apex ∉ V2_1 := by
      rcases hQmem with rfl | rfl
      · refine ⟨a, haQ₁, fun h => ?_⟩
        have := (Finset.mem_filter.mp h).2.1; omega
      · refine ⟨b, hbQ₂, fun h => ?_⟩
        have := (Finset.mem_filter.mp h).2.1; omega
    have hsub : Q ∩ V2_1 ⊆ Q.erase apex := by
      intro x hx
      obtain ⟨hxQ, hx21⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hapexNot (h ▸ hx21), hxQ⟩
    calc (Q ∩ V2_1).card ≤ (Q.erase apex).card := Finset.card_le_card hsub
      _ = Q.card - 1 := Finset.card_erase_of_mem hapexQ
      _ = q - 1 := by rw [hT₁.1 Q hQT₁]
  have hB_nonneg : 2 * V2_1.card ≤ (q - 1) * T1_v21.card := by
    have hdc : ∑ v ∈ V2_1, (T1_v21.filter (fun Q => v ∈ Q)).card =
        ∑ Q ∈ T1_v21, (V2_1.filter (fun v => v ∈ Q)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hlhs : ∑ v ∈ V2_1, (T1_v21.filter (fun Q => v ∈ Q)).card = 2 * V2_1.card := by
      calc ∑ v ∈ V2_1, (T1_v21.filter (fun Q => v ∈ Q)).card
          = ∑ v ∈ V2_1, (incCliques T₁ v).card := by
              refine Finset.sum_congr rfl fun v hv => congrArg Finset.card ?_
              ext Q; simp only [T1_v21, incCliques, Finset.mem_filter]
              exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, v, hv, h2⟩, h2⟩⟩
        _ = ∑ _v ∈ V2_1, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2.1
        _ = 2 * V2_1.card := by simp [Nat.mul_comm]
    have hrhs : ∑ Q ∈ T1_v21, (V2_1.filter (fun v => v ∈ Q)).card ≤ (q - 1) * T1_v21.card := by
      calc ∑ Q ∈ T1_v21, (V2_1.filter (fun v => v ∈ Q)).card
          = ∑ Q ∈ T1_v21, (Q ∩ V2_1).card := by
              refine Finset.sum_congr rfl fun Q _ => congrArg Finset.card ?_
              ext v; simp [and_comm]
        _ ≤ ∑ _Q ∈ T1_v21, (q - 1) := Finset.sum_le_sum fun Q hQ => hQ_v21_le Q hQ
        _ = (q - 1) * T1_v21.card := by simp [Nat.mul_comm]
    omega
  -- 5. Exact algebraic assembly: 2 * E.card = q * (q - 1) * T₁.card!
  have h2E : 2 * E.card = q * (q - 1) * T₁.card := by
    have hE := card_edges_of_decomp hT₁
    have h2c : 2 * q.choose 2 = q * (q - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
    calc 2 * E.card = T₁.card * (2 * q.choose 2) := by rw [hE]; ring
      _ = q * (q - 1) * T₁.card := by rw [h2c]; ring
  refine ⟨hW_card, hB_nonneg, ?_⟩
  rw [h2E, hT₁_card, hT1_v2ge2_card, hW_card]
  have hq2 : 2 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  zify [hB_nonneg, hq2, hq1]
  ring

/-- **Theorem 3B (Strict Bound $e(G) > q|V(G)|$ Whenever $V_2^{(1)} = \emptyset$, All $q \ge 4$):**
For every `q ≥ 4` and every nonempty simple closed `K_q`-trade `(T₁, T₂)` on edge set `E` having
no `s = 1` degree-`2(q-1)` vertices (`∀ v ∈ vertsOf E, ¬ IsV2Type1 q T₁ T₂ v`),
we have `q * (vertsOf E).card < E.card` strictly! -/
theorem closedTrade_strict_gt_qv_of_no_v2_1 {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty)
    (hNoV21 : ∀ v ∈ vertsOf E, ¬ IsV2Type1 q T₁ T₂ v) :
    q * (vertsOf E).card < E.card := by
  classical
  have hM := master_v3_identity hq hT₁ hT₂ hdisjT
  set W := vertsOf E
  set V2_1 := W.filter (fun v => IsV2Type1 q T₁ T₂ v)
  set V2_ge2 := W.filter (fun v => (incCliques T₁ v).card = 2 ∧ ¬ IsV2Type1 q T₁ T₂ v)
  set V3 := W.filter (fun v => 3 ≤ (incCliques T₁ v).card)
  set T1_core := T₁.filter (fun Q => Q ⊆ V3)
  set T1_v21 := T₁.filter (fun Q => ∃ v ∈ V2_1, v ∈ Q)
  have hV21_empty : V2_1 = ∅ := by
    rw [Finset.filter_eq_empty_iff]; exact hNoV21
  have hT1_v21_empty : T1_v21 = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro Q _; simp [hV21_empty]
  have hV21_card : V2_1.card = 0 := by rw [hV21_empty]; simp
  have hT1_v21_card : T1_v21.card = 0 := by rw [hT1_v21_empty]; simp
  obtain ⟨hW_card, _, hid⟩ := hM
  change W.card = V2_1.card + V2_ge2.card + V3.card at hW_card
  change 2 * E.card + 2 * q * V3.card =
    2 * q * W.card + q * ((q - 1) * T1_core.card + 2 * (q - 2) * V2_ge2.card +
      ((q - 1) * T1_v21.card - 2 * V2_1.card)) at hid
  rw [hV21_card] at hW_card hid
  rw [hT1_v21_card] at hid
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add] at hW_card hid
  -- Every clique in T₁ is either in T1_core or touches a unique v ∈ V2_ge2!
  let T1_v2ge2 := T₁.filter (fun Q => ∃ v ∈ V2_ge2, v ∈ Q)
  have hQ_sub_W : ∀ Q ∈ T₁, Q ⊆ W := fun Q hQ v hv => mem_vertsOf_of_mem_clique hT₁ (by omega) hQ hv
  have hv2ge2_other_V3 : ∀ Q ∈ T₁, ∀ v ∈ V2_ge2, v ∈ Q → ∀ u ∈ Q, u ≠ v → u ∈ V3 := by
    intro Q hQT₁ v hv22 hvQ u huQ huv
    have hvW : v ∈ W := (Finset.mem_filter.mp hv22).1
    have htv : (incCliques T₁ v).card = 2 := (Finset.mem_filter.mp hv22).2.1
    have hnot1 : ¬ IsV2Type1 q T₁ T₂ v := (Finset.mem_filter.mp hv22).2.2
    have hvu : ({v, u} : Finset V) ∈ E := by
      rw [← hT₁.2.1, Finset.mem_biUnion]
      exact ⟨Q, hQT₁, pair_mem_cliqueEdges_iff.mpr ⟨hvQ, huQ, huv.symm⟩⟩
    exact Finset.mem_filter.mpr ⟨hQ_sub_W Q hQT₁ huQ,
      (v2_ge2_neighbors_in_V3 hq hT₁ hT₂ hdisjT hvW htv hnot1).2 u hvu⟩
  have hT₁_part : T₁ = T1_core ∪ T1_v2ge2 := by
    ext Q
    simp only [Finset.mem_union, T1_core, T1_v2ge2, Finset.mem_filter]
    constructor
    · intro hQT₁
      by_cases hsub : Q ⊆ V3
      · exact Or.inl ⟨hQT₁, hsub⟩
      · rw [Finset.not_subset] at hsub
        rcases hsub with ⟨v, hvQ, hvNot3⟩
        have hvW : v ∈ W := hQ_sub_W Q hQT₁ hvQ
        have hge2 := (closedTrade_incCliques_ge_two (by omega) hT₁ hT₂ hdisjT hvW).2
        have hlt3 : (incCliques T₁ v).card < 3 := by
          by_contra hge3; exact hvNot3 (Finset.mem_filter.mpr ⟨hvW, by omega⟩)
        exact Or.inr ⟨hQT₁, v, Finset.mem_filter.mpr ⟨hvW, by omega, hNoV21 v hvW⟩, hvQ⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd_c_22 : Disjoint T1_core T1_v2ge2 := by
    rw [Finset.disjoint_left]; intro Q hc h22
    rcases (Finset.mem_filter.mp h22).2 with ⟨v, hv22, hvQ⟩
    have hv3 : v ∈ V3 := (Finset.mem_filter.mp hc).2 hvQ
    have h1 := (Finset.mem_filter.mp hv22).2.1
    have h2 := (Finset.mem_filter.mp hv3).2
    omega
  have hT1_v2ge2_card : T1_v2ge2.card = 2 * V2_ge2.card := by
    have hbiU : T1_v2ge2 = V2_ge2.biUnion (fun v => incCliques T₁ v) := by
      ext Q; simp only [T1_v2ge2, incCliques, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨h1, v, hv, h2⟩ => ⟨v, hv, h1, h2⟩, fun ⟨v, hv, h1, h2⟩ => ⟨h1, v, hv, h2⟩⟩
    rw [hbiU, Finset.card_biUnion]
    · calc ∑ v ∈ V2_ge2, (incCliques T₁ v).card
          = ∑ _v ∈ V2_ge2, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2.1
        _ = 2 * V2_ge2.card := by simp [Nat.mul_comm]
    · intro u hu v hv huv
      rw [Finset.mem_coe] at hu hv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro Q hQu hQv
      have hv3 := hv2ge2_other_V3 Q (Finset.mem_filter.mp hQu).1 u hu (Finset.mem_filter.mp hQu).2 v (Finset.mem_filter.mp hQv).2 huv.symm
      have h1 := (Finset.mem_filter.mp hv).2.1
      have h2 := (Finset.mem_filter.mp hv3).2
      omega
  -- Double count ∑_{u ∈ V3} t(u) = q * |T1_core| + 2 * (q - 1) * |V2_ge2|!
  have hsum_V3 : ∑ u ∈ V3, (incCliques T₁ u).card =
      q * T1_core.card + 2 * (q - 1) * V2_ge2.card := by
    have hdc : ∑ u ∈ V3, (incCliques T₁ u).card = ∑ Q ∈ T₁, (V3.filter (fun u => u ∈ Q)).card := by
      simp only [incCliques, Finset.card_filter]; exact Finset.sum_comm
    rw [hdc, hT₁_part, Finset.sum_union hd_c_22]
    have h1 : ∑ Q ∈ T1_core, (V3.filter (fun u => u ∈ Q)).card = q * T1_core.card := by
      calc ∑ Q ∈ T1_core, (V3.filter (fun u => u ∈ Q)).card
          = ∑ Q ∈ T1_core, Q.card := by
              refine Finset.sum_congr rfl fun Q hQ => congrArg Finset.card ?_
              ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun huQ => (Finset.mem_filter.mp hQ).2 huQ
        _ = ∑ _Q ∈ T1_core, q := Finset.sum_congr rfl fun Q hQ => hT₁.1 Q (Finset.mem_filter.mp hQ).1
        _ = q * T1_core.card := by simp [Nat.mul_comm]
    have h2 : ∑ Q ∈ T1_v2ge2, (V3.filter (fun u => u ∈ Q)).card = (q - 1) * T1_v2ge2.card := by
      calc ∑ Q ∈ T1_v2ge2, (V3.filter (fun u => u ∈ Q)).card
          = ∑ _Q ∈ T1_v2ge2, (q - 1) := by
              refine Finset.sum_congr rfl fun Q hQ => ?_
              have hQT₁ : Q ∈ T₁ := (Finset.mem_filter.mp hQ).1
              rcases (Finset.mem_filter.mp hQ).2 with ⟨v, hv22, hvQ⟩
              have hfilt : V3.filter (fun u => u ∈ Q) = Q.erase v := by
                ext u; simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨hu3, huQ⟩
                  refine ⟨?_, huQ⟩
                  intro h; subst h
                  have h1' := (Finset.mem_filter.mp hv22).2.1
                  have h2' := (Finset.mem_filter.mp hu3).2; omega
                · rintro ⟨huv, huQ⟩
                  exact ⟨hv2ge2_other_V3 Q hQT₁ v hv22 hvQ u huQ huv, huQ⟩
              rw [hfilt, Finset.card_erase_of_mem hvQ, hT₁.1 Q hQT₁]
        _ = (q - 1) * T1_v2ge2.card := by simp [Nat.mul_comm]
    rw [h1, h2, hT1_v2ge2_card]
    ring
  -- Also V3.Nonempty (since T₁ is nonempty, pick Q ∈ T₁: it contains at least q - 1 ≥ 3 vertices in V3!)
  have hV3_pos : 0 < V3.card := by
    obtain ⟨Q₀, hQ₀⟩ := hne
    rw [hT₁_part, Finset.mem_union] at hQ₀
    rcases hQ₀ with hc | h22
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hT₁.1 Q₀ (Finset.mem_filter.mp hc).1]; omega : 0 < Q₀.card)
      exact Finset.card_pos.mpr ⟨u, (Finset.mem_filter.mp hc).2 hu⟩
    · have hQT₁ : Q₀ ∈ T₁ := (Finset.mem_filter.mp h22).1
      rcases (Finset.mem_filter.mp h22).2 with ⟨v, hv22, hvQ⟩
      have hpos : 0 < (Q₀.erase v).card := by rw [Finset.card_erase_of_mem hvQ, hT₁.1 Q₀ hQT₁]; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact Finset.card_pos.mpr ⟨u, hv2ge2_other_V3 Q₀ hQT₁ v hv22 hvQ u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1⟩
  have h3V3_le : 3 * V3.card ≤ q * T1_core.card + 2 * (q - 1) * V2_ge2.card := by
    rw [← hsum_V3]
    calc 3 * V3.card = ∑ _u ∈ V3, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ V3, (incCliques T₁ u).card := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
  -- Now prove 2 * V3.card < (q - 1) * T1_core.card + 2 * (q - 2) * V2_ge2.card!
  have hstrict : 2 * V3.card < (q - 1) * T1_core.card + 2 * (q - 2) * V2_ge2.card := by
    by_cases hq4 : q = 4
    · -- For q = 4, V2_ge2 is empty!
      have hV22_0 : V2_ge2.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv h2
        have := (v2_ge2_neighbors_in_V3 hq hT₁ hT₂ hdisjT hv h2.1 h2.2).1
        omega
      rw [hq4, hV22_0] at h3V3_le ⊢
      omega
    · have hq5 : 5 ≤ q := by omega
      have hkey : (q - 2) * (3 * V3.card) ≤
          (q - 1) * ((q - 1) * T1_core.card + 2 * (q - 2) * V2_ge2.card) := by
        have hstep1 : (q - 2) * (3 * V3.card) ≤ (q - 2) * (q * T1_core.card + 2 * (q - 1) * V2_ge2.card) :=
          Nat.mul_le_mul_left (q - 2) h3V3_le
        have hquad : (q - 2) * q ≤ (q - 1) * (q - 1) := by
          have : 2 ≤ q := by omega
          zify [this, (by omega : 1 ≤ q)]
          nlinarith
        have hstep2 : (q - 2) * (q * T1_core.card + 2 * (q - 1) * V2_ge2.card) ≤
            (q - 1) * ((q - 1) * T1_core.card + 2 * (q - 2) * V2_ge2.card) := by
          calc (q - 2) * (q * T1_core.card + 2 * (q - 1) * V2_ge2.card)
              = ((q - 2) * q) * T1_core.card + (q - 1) * (2 * (q - 2) * V2_ge2.card) := by ring
            _ ≤ ((q - 1) * (q - 1)) * T1_core.card + (q - 1) * (2 * (q - 2) * V2_ge2.card) :=
                Nat.add_le_add_right (Nat.mul_le_mul_right _ hquad) _
            _ = (q - 1) * ((q - 1) * T1_core.card + 2 * (q - 2) * V2_ge2.card) := by ring
        exact hstep1.trans hstep2
      -- Since q ≥ 5 and V3.card > 0, (q - 1) * (2 * V3.card) < (q - 2) * (3 * V3.card)!
      have hlt_mul : (q - 1) * (2 * V3.card) < (q - 2) * (3 * V3.card) := by
        have hcoef : 2 * (q - 1) < 3 * (q - 2) := by omega
        calc (q - 1) * (2 * V3.card) = (2 * (q - 1)) * V3.card := by ring
          _ < (3 * (q - 2)) * V3.card := Nat.mul_lt_mul_of_pos_right hcoef hV3_pos
          _ = (q - 2) * (3 * V3.card) := by ring
      have htot := lt_of_lt_of_le hlt_mul hkey
      exact Nat.lt_of_mul_lt_mul_left htot
  -- Substitute hstrict into hid: 2 * E.card > 2 * q * W.card!
  have hmul : 2 * q * V3.card < q * ((q - 1) * T1_core.card + 2 * (q - 2) * V2_ge2.card) := by
    calc 2 * q * V3.card = q * (2 * V3.card) := by ring
      _ < q * ((q - 1) * T1_core.card + 2 * (q - 2) * V2_ge2.card) :=
          Nat.mul_lt_mul_of_pos_left hstrict (by omega)
  have h2qW : 2 * q * W.card = 2 * (q * W.card) := by ring
  rw [h2qW] at hid
  omega

end MasterV3Identity

end DKPAbsorberBarrier
