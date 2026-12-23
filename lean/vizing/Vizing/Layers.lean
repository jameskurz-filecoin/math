module

public import Vizing.Cover

@[expose] public section

/-!
# Layer 2: Cartesian product, block counts, multiplicity bound (4), and c ≥ 2/3

We define the Cartesian product `G □ H` of two finite simple graphs, prove the fundamental
block slacks `ℓ_g ≥ 0` and `k_g ≥ 0`, prove the replacement/multiplicity bound (4), and
derive the complete milestone theorem `3 * |D| ≥ 2 * γ(G) * γ(H)` (`c ≥ 2/3`).
-/

namespace Vizing

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Cartesian product `G □ H` of two simple graphs. -/
def boxProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2)
  symm := ⟨by
    rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ (⟨rfl, hh⟩ | ⟨hg, rfl⟩)
    · exact Or.inl ⟨rfl, hh.symm⟩
    · exact Or.inr ⟨hg.symm, rfl⟩⟩
  loopless := ⟨by
    rintro ⟨g, h⟩ (⟨_, hh⟩ | ⟨hg, _⟩)
    · exact H.loopless.irrefl h hh
    · exact G.loopless.irrefl g hg⟩

instance boxProdDecidableAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (boxProd G H).Adj := by
  intro p q
  dsimp [boxProd]
  infer_instance

/-- Characterization of closed neighborhoods in `G □ H`:
`(g', h') ∈ N[(g, h)]` iff `(g' = g ∧ h' ∈ N[h]) ∨ (g' ∈ N[g] ∧ h' = h)`. -/
lemma mem_closedNbhd_boxProd {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {g g' : V} {h h' : W} :
    (g', h') ∈ closedNbhd (boxProd G H) (g, h) ↔
      (g' = g ∧ h' ∈ closedNbhd H h) ∨ (g' ∈ closedNbhd G g ∧ h' = h) := by
  rw [mem_closedNbhd, mem_closedNbhd, mem_closedNbhd]
  dsimp [boxProd]
  aesop

/-- A dominating set `D` of `G □ H` dominates every `(g, h)` either horizontally or vertically. -/
lemma box_dom_dichotomy {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {D : Finset (V × W)}
    (hD : IsDomSet (boxProd G H) D) (g : V) (h : W) :
    (∃ g' ∈ closedNbhd G g, (g', h) ∈ D) ∨ (∃ h' ∈ closedNbhd H h, (g, h') ∈ D) := by
  have hmem := hD (Finset.mem_univ (g, h))
  obtain ⟨⟨g', h'⟩, hmemD, hnb⟩ := mem_closedNbhdSet.mp hmem
  rw [mem_closedNbhd_comm, mem_closedNbhd_boxProd] at hnb
  rcases hnb with ⟨rfl, hh⟩ | ⟨hg, rfl⟩
  · exact Or.inr ⟨h', hh, hmemD⟩
  · exact Or.inl ⟨g', hg, hmemD⟩

/-- Points of `D` whose first coordinate lies in `A ⊆ V`. -/
def sliceG (D : Finset (V × W)) (A : Finset V) : Finset (V × W) :=
  D.filter (fun p => p.1 ∈ A)

/-- Layer of `D` at a single vertex `g ∈ V`, projected to `W`. -/
def layerG (D : Finset (V × W)) (g : V) : Finset W :=
  (D.filter (fun p => p.1 = g)).image Prod.snd

lemma card_layerG (D : Finset (V × W)) (g : V) :
    (layerG D g).card = (sliceG D {g}).card := by
  rw [layerG, sliceG]
  have hsub : (D.filter (fun p => p.1 = g)) = (D.filter (fun p => p.1 ∈ ({g} : Finset V))) := by
    ext p; simp
  rw [← hsub]
  apply Finset.card_image_of_injOn
  intro p₁ hp₁ p₂ hp₂ h
  simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
  exact Prod.ext (hp₁.2.trans hp₂.2.symm) h

lemma sum_card_layerG (D : Finset (V × W)) (A : Finset V) :
    ∑ g ∈ A, (layerG D g).card = (sliceG D A).card := by
  have h : (sliceG D A).card = ∑ g ∈ A, (D.filter (fun p => p.1 = g)).card := by
    rw [sliceG]
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨g, h⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      aesop
    · intro g₁ _ g₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  rw [h]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [card_layerG, sliceG]
  congr 1; ext p; simp

/-- **Block domination (`ℓ_g ≥ 0`):** for every `g ∈ V`, `|D ∩ (N[g] × W)| ≥ γ(H)`. -/
lemma gamma_le_slice_closedNbhd {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {D : Finset (V × W)}
    (hD : IsDomSet (boxProd G H) D) (g : V) :
    gamma H ≤ (sliceG D (closedNbhd G g)).card := by
  let S := (sliceG D (closedNbhd G g)).image Prod.snd
  have hcov : Covers H S Finset.univ := by
    intro h _
    rcases box_dom_dichotomy hD g h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
    · exact mem_closedNbhdSet.mpr ⟨h, Finset.mem_image.mpr ⟨(g', h),
        Finset.mem_filter.mpr ⟨hmem, hg'⟩, rfl⟩, self_mem_closedNbhd H h⟩
    · exact mem_closedNbhdSet.mpr ⟨h', Finset.mem_image.mpr ⟨(g, h'),
        Finset.mem_filter.mpr ⟨hmem, self_mem_closedNbhd G g⟩, rfl⟩, mem_closedNbhd_comm.mp hh'⟩
  calc gamma H ≤ S.card := gammaSet_le_card hcov
    _ ≤ (sliceG D (closedNbhd G g)).card := Finset.card_image_le

/-- **Layer-plus-block inequality (`k_g ≥ 0`):**
`2 * γ(H) - ρ(H) ≤ |D ∩ (N[g] × W)| + |D ∩ ({g} × W)|`.
Equivalently `|D ∩ (N[g] × W)| + |layerG D g| + ρ(H) ≥ 2 * γ(H)`. -/
lemma two_mul_gamma_le_block_add_layer {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {D : Finset (V × W)}
    (hD : IsDomSet (boxProd G H) D) (g : V) :
    2 * gamma H ≤ (sliceG D (closedNbhd G g)).card + (layerG D g).card + rho H := by
  let C := layerG D g
  let U := Finset.univ \ closedNbhdSet H C
  -- First, γ(H) ≤ |C| + γ_H(U).
  obtain ⟨S, hScov, hScard⟩ := exists_min_cover H U
  have hcovAll : Covers H (C ∪ S) Finset.univ := by
    intro h _
    by_cases hh : h ∈ closedNbhdSet H C
    · obtain ⟨c, hc, hhc⟩ := mem_closedNbhdSet.mp hh
      exact mem_closedNbhdSet.mpr ⟨c, Finset.mem_union_left S hc, hhc⟩
    · have hhU : h ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, hh⟩
      obtain ⟨s, hs, hhs⟩ := mem_closedNbhdSet.mp (hScov hhU)
      exact mem_closedNbhdSet.mpr ⟨s, Finset.mem_union_right C hs, hhs⟩
  have hgam : gamma H ≤ C.card + gammaSet H U := by
    calc gamma H ≤ (C ∪ S).card := gammaSet_le_card hcovAll
      _ ≤ C.card + S.card := Finset.card_union_le C S
      _ = C.card + gammaSet H U := by rw [hScard]
  -- Second, every h ∈ U has a witness (g', h) ∈ D with g' ∈ N(g) = N[g] \ {g}.
  let openSlice := D.filter (fun p => p.1 ∈ closedNbhd G g ∧ p.1 ≠ g)
  have hU_le : U.card ≤ openSlice.card := by
    have hsub : U ⊆ openSlice.image Prod.snd := by
      intro h hh
      have hnot : h ∉ closedNbhdSet H C := (Finset.mem_sdiff.mp hh).2
      rcases box_dom_dichotomy hD g h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
      · have hne : g' ≠ g := by
          intro hge
          subst hge
          apply hnot
          exact mem_closedNbhdSet.mpr ⟨h, Finset.mem_image.mpr ⟨(g', h),
            Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩, self_mem_closedNbhd H h⟩
        exact Finset.mem_image.mpr ⟨(g', h), Finset.mem_filter.mpr ⟨hmem, hg', hne⟩, rfl⟩
      · exfalso
        apply hnot
        exact mem_closedNbhdSet.mpr ⟨h', Finset.mem_image.mpr ⟨(g, h'),
          Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩, mem_closedNbhd_comm.mp hh'⟩
    calc U.card ≤ (openSlice.image Prod.snd).card := Finset.card_le_card hsub
      _ ≤ openSlice.card := Finset.card_image_le
  -- Third, openSlice + layer = closedNbhd slice.
  have hsplit : openSlice.card + (layerG D g).card = (sliceG D (closedNbhd G g)).card := by
    rw [card_layerG]
    have hdisj : Disjoint openSlice (sliceG D {g}) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [openSlice, sliceG, Finset.mem_filter, Finset.mem_singleton] at hp1 hp2
      exact hp1.2.2 hp2.2
    have hunion : openSlice ∪ sliceG D {g} = sliceG D (closedNbhd G g) := by
      ext p
      simp only [openSlice, sliceG, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, hp1⟩)
        · exact ⟨h1, h2⟩
        · rw [hp1]; exact ⟨h1, self_mem_closedNbhd G g⟩
      · rintro ⟨h1, h2⟩
        by_cases heq : p.1 = g
        · exact Or.inr ⟨h1, heq⟩
        · exact Or.inl ⟨h1, h2, heq⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Combine with Lemma 1: 2 * γ_H(U) ≤ |U| + ρ_H(U) ≤ |U| + ρ(H).
  have hL1 := two_mul_gammaSet_le H U
  have hrho : rhoSet H U ≤ rho H := by
    obtain ⟨P, hPsub, hPp, hPc⟩ := exists_max_packing H U
    rw [← hPc]
    exact card_le_rhoSet (Finset.subset_univ P) hPp
  have hCeq : C.card = (layerG D g).card := rfl
  omega

/--
**Multiplicity / Replacement Lemma (Eq. 4):**
Given any `S ⊆ V` and a minimum cover `M` of `V₀ = V \ N[S]`, partition `V₀` into parts
assigned to centers `i ∈ M`, and let `U_i = W \ N[C_i]` be the vertices of `H` missed by
the projection `C_i` of `D` over part `i`. Then for every `h ∈ W`:
`#{i ∈ M : h ∈ U_i} ≤ |D ∩ ((V \ S) × {h})|`.
-/
lemma replacement_multiplicity {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {D : Finset (V × W)}
    (hD : IsDomSet (boxProd G H) D)
    (S M : Finset V) (hMmin : ∀ M' : Finset V, Covers G M' (Finset.univ \ closedNbhdSet G S) → M.card ≤ M'.card)
    (assign : V → V)
    (hassign_mem : ∀ v ∈ Finset.univ \ closedNbhdSet G S, assign v ∈ M)
    (hassign_nbhd : ∀ v ∈ Finset.univ \ closedNbhdSet G S, v ∈ closedNbhd G (assign v))
    (h : W) :
    let V0 := Finset.univ \ closedNbhdSet G S
    let part (i : V) := V0.filter (fun v => assign v = i)
    let C (i : V) := (D.filter (fun p => p.1 ∈ part i)).image Prod.snd
    let missed := M.filter (fun i => h ∉ closedNbhdSet H (C i))
    missed.card ≤ (D.filter (fun p => p.1 ∉ S ∧ p.2 = h)).card := by
  intro V0 part C missed
  let repl := (D.filter (fun p => p.1 ∉ S ∧ p.2 = h)).image Prod.fst
  let M' := (M \ missed) ∪ repl
  -- Show M' covers V0!
  have hcov : Covers G M' V0 := by
    intro v hv
    let i := assign v
    have hiM : i ∈ M := hassign_mem v hv
    by_cases him : i ∈ missed
    · -- Part i misses h, so v cannot be dominated vertically at h; hence dominated horizontally at h!
      have hnot : h ∉ closedNbhdSet H (C i) := (Finset.mem_filter.mp him).2
      rcases box_dom_dichotomy hD v h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
      · have hg'S : g' ∉ S := by
          intro hg'in
          have hvnot : v ∉ closedNbhdSet G S := (Finset.mem_sdiff.mp hv).2
          exact hvnot (mem_closedNbhdSet.mpr ⟨g', hg'in, mem_closedNbhd_comm.mp hg'⟩)
        have hg'repl : g' ∈ repl :=
          Finset.mem_image.mpr ⟨(g', h), Finset.mem_filter.mpr ⟨hmem, hg'S, rfl⟩, rfl⟩
        exact mem_closedNbhdSet.mpr ⟨g', Finset.mem_union_right _ hg'repl, mem_closedNbhd_comm.mp hg'⟩
      · exfalso
        apply hnot
        have hvpart : v ∈ part i := Finset.mem_filter.mpr ⟨hv, rfl⟩
        have hh'C : h' ∈ C i :=
          Finset.mem_image.mpr ⟨(v, h'), Finset.mem_filter.mpr ⟨hmem, hvpart⟩, rfl⟩
        exact mem_closedNbhdSet.mpr ⟨h', hh'C, mem_closedNbhd_comm.mp hh'⟩
    · exact mem_closedNbhdSet.mpr ⟨i, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hiM, him⟩),
        hassign_nbhd v hv⟩
  have hle : M.card ≤ M'.card := hMmin M' hcov
  have hsub : missed ⊆ M := Finset.filter_subset _ M
  have hM' : M'.card ≤ M.card - missed.card + repl.card := by
    calc M'.card ≤ (M \ missed).card + repl.card := Finset.card_union_le _ _
      _ = M.card - missed.card + repl.card := by rw [Finset.card_sdiff_of_subset hsub]
  have hrepl : repl.card ≤ (D.filter (fun p => p.1 ∉ S ∧ p.2 = h)).card := Finset.card_image_le
  have hmc : missed.card ≤ M.card := Finset.card_le_card hsub
  omega

/--
**Core 3c Bound (Undiscounted Case of Eq. 6):**
For every subset `S ⊆ V`:
`3 * |D| + |S| * (2 * γ(H) - ρ(H)) + γ(G) * ρ(H) ≥ 2 * γ(G) * γ(H) + 2 * |D ∩ (N[S] × W)| + |D ∩ (S × W)|`.
Equivalently (with `|S| = mx`, `ρ(H) = ny`):
`3 * c ≥ (2 - y) * (1 - x) + 2 * d_G(N[S]) + d_G(S)`.
-/
lemma three_mul_card_bound {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {D : Finset (V × W)}
    (hD : IsDomSet (boxProd G H) D) (S : Finset V) :
    2 * gamma G * gamma H + 2 * (sliceG D (closedNbhdSet G S)).card + (sliceG D S).card ≤
      3 * D.card + S.card * (2 * gamma H - rho H) + gamma G * rho H := by
  let V0 := Finset.univ \ closedNbhdSet G S
  obtain ⟨M, hMcov, hMcard⟩ := exists_min_cover G V0
  have hMmin : ∀ M' : Finset V, Covers G M' V0 → M.card ≤ M'.card := by
    intro M' h'
    rw [hMcard]
    exact gammaSet_le_card h'
  -- Size bound: γ(G) ≤ |S| + |M|.
  have hSM : gamma G ≤ S.card + M.card := by
    have hcovAll : Covers G (S ∪ M) Finset.univ := by
      intro v _
      by_cases hv : v ∈ closedNbhdSet G S
      · obtain ⟨s, hs, hvs⟩ := mem_closedNbhdSet.mp hv
        exact mem_closedNbhdSet.mpr ⟨s, Finset.mem_union_left M hs, hvs⟩
      · obtain ⟨m, hm, hvm⟩ := mem_closedNbhdSet.mp (hMcov (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
        exact mem_closedNbhdSet.mpr ⟨m, Finset.mem_union_right S hm, hvm⟩
    calc gamma G ≤ (S ∪ M).card := gammaSet_le_card hcovAll
      _ ≤ S.card + M.card := Finset.card_union_le S M
  -- Choose assignment of each v ∈ V0 to a center in M.
  have hchoose : ∀ v ∈ V0, ∃ i ∈ M, v ∈ closedNbhd G i := fun v hv =>
    mem_closedNbhdSet.mp (hMcov hv)
  classical
  let assign : V → V := fun v => if hv : v ∈ V0 then (hchoose v hv).choose else v
  have hassign_mem : ∀ v ∈ V0, assign v ∈ M := fun v hv => by
    simp only [assign, dif_pos hv]; exact (hchoose v hv).choose_spec.1
  have hassign_nbhd : ∀ v ∈ V0, v ∈ closedNbhd G (assign v) := fun v hv => by
    simp only [assign, dif_pos hv]; exact (hchoose v hv).choose_spec.2
  let part (i : V) := V0.filter (fun v => assign v = i)
  let C (i : V) := (D.filter (fun p => p.1 ∈ part i)).image Prod.snd
  let U (i : V) := Finset.univ \ closedNbhdSet H (C i)
  -- Step 1: For each i ∈ M, 2 * γ(H) - ρ(H) ≤ 2 * |C i| + |U i|.
  have hpart_ineq : ∀ i ∈ M, 2 * gamma H ≤ 2 * (C i).card + (U i).card + rho H := by
    intro i _
    obtain ⟨T, hTcov, hTcard⟩ := exists_min_cover H (U i)
    have hcovH : Covers H (C i ∪ T) Finset.univ := by
      intro h _
      by_cases hh : h ∈ closedNbhdSet H (C i)
      · obtain ⟨c, hc, hhc⟩ := mem_closedNbhdSet.mp hh
        exact mem_closedNbhdSet.mpr ⟨c, Finset.mem_union_left T hc, hhc⟩
      · obtain ⟨t, ht, hht⟩ := mem_closedNbhdSet.mp (hTcov (Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, hh⟩))
        exact mem_closedNbhdSet.mpr ⟨t, Finset.mem_union_right (C i) ht, hht⟩
    have hgamH : gamma H ≤ (C i).card + gammaSet H (U i) := by
      calc gamma H ≤ (C i ∪ T).card := gammaSet_le_card hcovH
        _ ≤ (C i).card + T.card := Finset.card_union_le _ _
        _ = (C i).card + gammaSet H (U i) := by rw [hTcard]
    have hL1 := two_mul_gammaSet_le H (U i)
    have hrho : rhoSet H (U i) ≤ rho H := by
      obtain ⟨P, _, hPp, hPc⟩ := exists_max_packing H (U i)
      rw [← hPc]; exact card_le_rhoSet (Finset.subset_univ P) hPp
    omega
  -- Step 2: Sum over i ∈ M.
  have hsum_parts : M.card * (2 * gamma H) ≤
      2 * (∑ i ∈ M, (C i).card) + (∑ i ∈ M, (U i).card) + M.card * rho H := by
    have h1 := Finset.sum_le_sum hpart_ineq
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h1
    exact h1
  -- Step 3: ∑ |C i| ≤ |sliceG D V0|.
  have hsumC : ∑ i ∈ M, (C i).card ≤ (sliceG D V0).card := by
    calc ∑ i ∈ M, (C i).card
        ≤ ∑ i ∈ M, (D.filter (fun p => p.1 ∈ part i)).card :=
          Finset.sum_le_sum fun i _ => Finset.card_image_le
      _ = (M.biUnion (fun i => D.filter (fun p => p.1 ∈ part i))).card := by
          symm
          apply Finset.card_biUnion
          intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          simp only [part, Finset.mem_filter] at hp1 hp2
          exact hij (hp1.2.2.symm.trans hp2.2.2)
      _ ≤ (sliceG D V0).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_biUnion, part, sliceG, Finset.mem_filter] at hp ⊢
          obtain ⟨i, _, hpD, hv0, _⟩ := hp
          exact ⟨hpD, hv0⟩
  -- Step 4: ∑ |U i| ≤ |sliceG D (univ \ S)| by double counting + replacement_multiplicity!
  have hsumU : ∑ i ∈ M, (U i).card ≤ (sliceG D (Finset.univ \ S)).card := by
    have hswap : ∑ i ∈ M, (U i).card =
        ∑ h ∈ (Finset.univ : Finset W), (M.filter (fun i => h ∉ closedNbhdSet H (C i))).card := by
      have h1 : ∀ i ∈ M, (U i).card = ∑ h ∈ (Finset.univ : Finset W), if h ∉ closedNbhdSet H (C i) then 1 else 0 := by
        intro i _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext h; simp [U]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.card_filter]
    have hsum_h : ∑ h ∈ (Finset.univ : Finset W), (M.filter (fun i => h ∉ closedNbhdSet H (C i))).card ≤
        ∑ h ∈ (Finset.univ : Finset W), (D.filter (fun p => p.1 ∉ S ∧ p.2 = h)).card :=
      Finset.sum_le_sum fun h _ =>
        replacement_multiplicity hD S M hMmin assign hassign_mem hassign_nbhd h
    have hrhs : ∑ h ∈ (Finset.univ : Finset W), (D.filter (fun p => p.1 ∉ S ∧ p.2 = h)).card =
        (sliceG D (Finset.univ \ S)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨g, h⟩
        simp [sliceG, Finset.mem_biUnion, Finset.mem_filter]
      · intro h₁ _ h₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hne (hp1.2.2.symm.trans hp2.2.2)
    omega
  -- Step 5: Exact partitions of D:
  -- |sliceG D V0| + |sliceG D (N[S])| = |D| and |sliceG D (univ \ S)| + |sliceG D S| = |D|.
  have hpartV0 : (sliceG D V0).card + (sliceG D (closedNbhdSet G S)).card = D.card := by
    have hdisj : Disjoint (sliceG D V0) (sliceG D (closedNbhdSet G S)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [sliceG, V0, Finset.mem_filter, Finset.mem_sdiff] at hp1 hp2
      exact hp1.2.2 hp2.2
    have hunion : sliceG D V0 ∪ sliceG D (closedNbhdSet G S) = D := by
      ext p; simp only [sliceG, V0, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hpartS : (sliceG D (Finset.univ \ S)).card + (sliceG D S).card = D.card := by
    have hdisj : Disjoint (sliceG D (Finset.univ \ S)) (sliceG D S) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [sliceG, Finset.mem_filter, Finset.mem_sdiff] at hp1 hp2
      exact hp1.2.2 hp2.2
    have hunion : sliceG D (Finset.univ \ S) ∪ sliceG D S = D := by
      ext p; simp only [sliceG, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Step 6: Combine with γ(G) ≤ |S| + |M| and ρ(H) ≤ γ(H).
  have hrho_le : rho H ≤ gamma H := rhoSet_le_gammaSet H Finset.univ
  have hM_mul : (gamma G - S.card) * (2 * gamma H - rho H) ≤ M.card * (2 * gamma H - rho H) :=
    Nat.mul_le_mul_right _ (by omega)
  have hmain : M.card * (2 * gamma H - rho H) + 2 * (sliceG D (closedNbhdSet G S)).card +
      (sliceG D S).card ≤ 3 * D.card := by
    have : M.card * (2 * gamma H - rho H) + M.card * rho H = M.card * (2 * gamma H) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    omega
  have hdist : (gamma G - S.card) * (2 * gamma H - rho H) + S.card * (2 * gamma H - rho H) ≥
      gamma G * (2 * gamma H - rho H) := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hdist2 : gamma G * (2 * gamma H - rho H) + gamma G * rho H = 2 * gamma G * gamma H := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    ring
  omega

/--
**Milestone Theorem 1 (Aliabadi–Krop 2026, `c ≥ 2/3`):**
For all finite simple graphs `G, H` and every dominating set `D` of `G □ H`,
`3 * |D| ≥ 2 * γ(G) * γ(H)`.
-/
theorem vizing_two_thirds (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {D : Finset (V × W)}
    (hD : IsDomSet (boxProd G H) D) :
    2 * gamma G * gamma H ≤ 3 * D.card := by
  -- Apply three_mul_card_bound at a maximum packing P_G of G, and use block_add_layer on each p ∈ P_G!
  obtain ⟨P, _, hPp, hPcard⟩ := exists_max_packing G Finset.univ
  have h3 := three_mul_card_bound hD P
  -- Because P is a packing, the slices sliceG D (N[p]) are pairwise disjoint and sum to sliceG D (N[P]).
  have hdisjN : (P : Set V).PairwiseDisjoint (fun p => sliceG D (closedNbhd G p)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [sliceG, Finset.mem_filter] at hx1 hx2
    exact Finset.disjoint_left.mp (hPp p₁ hp₁ p₂ hp₂ hne) hx1.2 hx2.2
  have hunionN : P.biUnion (fun p => sliceG D (closedNbhd G p)) = sliceG D (closedNbhdSet G P) := by
    ext x
    simp only [sliceG, closedNbhdSet, Finset.mem_biUnion, Finset.mem_filter]
    aesop
  have hsumN : (sliceG D (closedNbhdSet G P)).card = ∑ p ∈ P, (sliceG D (closedNbhd G p)).card := by
    rw [← hunionN, Finset.card_biUnion hdisjN]
  have hsumP : (sliceG D P).card = ∑ p ∈ P, (layerG D p).card := (sum_card_layerG D P).symm
  -- On each p ∈ P: |sliceG D (N[p])| ≥ γ(H) and |sliceG D (N[p])| + |layerG D p| + ρ(H) ≥ 2*γ(H).
  have hper : ∀ p ∈ P, 3 * gamma H ≤ 2 * (sliceG D (closedNbhd G p)).card + (layerG D p).card + rho H := by
    intro p _
    have h1 := gamma_le_slice_closedNbhd hD p
    have h2 := two_mul_gamma_le_block_add_layer hD p
    omega
  have hsumPer := Finset.sum_le_sum hper
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsumPer
  rw [← hsumN, ← hsumP] at hsumPer
  -- Wait: h3 gives 2*m*n + 2*N + L ≤ 3*|D| + |P|*(2n - ρ(H)) + m*ρ(H)
  -- and hsumPer gives |P|*(3n - ρ(H)) ≤ 2*N + L.
  -- Combining gives 2*m*n + |P|*n ≤ 3*|D| + m*ρ(H), i.e. 3*|D| ≥ 2*m*n + ρ(G)*γ(H) - γ(G)*ρ(H)!!
  -- By symmetry (swapping G and H), we ALSO have 3*|D| ≥ 2*m*n + γ(G)*ρ(H) - ρ(G)*γ(H)!
  -- Adding the two gives 6*|D| ≥ 4*m*n, i.e., 3*|D| ≥ 2*m*n!
  have hdir1 : 2 * gamma G * gamma H + rho G * gamma H ≤ 3 * D.card + gamma G * rho H := by
    have hPeq : P.card = rho G := hPcard
    have hrho_le : rho H ≤ gamma H := rhoSet_le_gammaSet H Finset.univ
    have h1 : P.card * (2 * gamma H - rho H) + P.card * rho H = P.card * (2 * gamma H) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : P.card * (3 * gamma H) = P.card * (2 * gamma H) + rho G * gamma H := by
      rw [hPeq]; ring
    linarith
  -- Now apply the exact same argument with G and H swapped!
  let D' : Finset (W × V) := D.image Prod.swap
  have hD'card : D'.card = D.card := by
    apply Finset.card_image_of_injective
    exact Prod.swap_injective
  have hD' : IsDomSet (boxProd H G) D' := by
    intro ⟨h, g⟩ _
    rcases box_dom_dichotomy hD g h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
    · exact mem_closedNbhdSet.mpr ⟨(h, g'), Finset.mem_image.mpr ⟨(g', h), hmem, rfl⟩,
        mem_closedNbhd_boxProd.mpr (Or.inl ⟨rfl, mem_closedNbhd_comm.mp hg'⟩)⟩
    · exact mem_closedNbhdSet.mpr ⟨(h', g), Finset.mem_image.mpr ⟨(g, h'), hmem, rfl⟩,
        mem_closedNbhd_boxProd.mpr (Or.inr ⟨mem_closedNbhd_comm.mp hh', rfl⟩)⟩
  obtain ⟨Q, _, hQp, hQcard⟩ := exists_max_packing H Finset.univ
  have h3' := three_mul_card_bound hD' Q
  have hdisjN' : (Q : Set W).PairwiseDisjoint (fun q => sliceG D' (closedNbhd H q)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [sliceG, Finset.mem_filter] at hx1 hx2
    exact Finset.disjoint_left.mp (hQp q₁ hq₁ q₂ hq₂ hne) hx1.2 hx2.2
  have hunionN' : Q.biUnion (fun q => sliceG D' (closedNbhd H q)) = sliceG D' (closedNbhdSet H Q) := by
    ext x
    simp only [sliceG, closedNbhdSet, Finset.mem_biUnion, Finset.mem_filter]
    aesop
  have hsumN' : (sliceG D' (closedNbhdSet H Q)).card = ∑ q ∈ Q, (sliceG D' (closedNbhd H q)).card := by
    rw [← hunionN', Finset.card_biUnion hdisjN']
  have hsumQ : (sliceG D' Q).card = ∑ q ∈ Q, (layerG D' q).card := (sum_card_layerG D' Q).symm
  have hper' : ∀ q ∈ Q, 3 * gamma G ≤ 2 * (sliceG D' (closedNbhd H q)).card + (layerG D' q).card + rho G := by
    intro q _
    have h1 := gamma_le_slice_closedNbhd hD' q
    have h2 := two_mul_gamma_le_block_add_layer hD' q
    omega
  have hsumPer' := Finset.sum_le_sum hper'
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsumPer'
  rw [← hsumN', ← hsumQ] at hsumPer'
  have hdir2 : 2 * gamma H * gamma G + rho H * gamma G ≤ 3 * D'.card + gamma H * rho G := by
    have hQeq : Q.card = rho H := hQcard
    have hrho_le : rho G ≤ gamma G := rhoSet_le_gammaSet G Finset.univ
    have h1 : Q.card * (2 * gamma G - rho G) + Q.card * rho G = Q.card * (2 * gamma G) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : Q.card * (3 * gamma G) = Q.card * (2 * gamma G) + rho H * gamma G := by
      rw [hQeq]; ring
    linarith
  rw [hD'card] at hdir2
  have hcomm1 : 2 * gamma H * gamma G = 2 * gamma G * gamma H := by ring
  have hcomm2 : rho H * gamma G = gamma G * rho H := Nat.mul_comm _ _
  have hcomm3 : gamma H * rho G = rho G * gamma H := Nat.mul_comm _ _
  linarith

end Vizing
