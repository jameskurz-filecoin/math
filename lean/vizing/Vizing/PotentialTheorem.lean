module

public import Vizing.Potential

@[expose] public section

/-!
# Layer 3b: General Smooth Potential Theorem (Eq. 6)

Formalizes the main potential inequality of Rounds 4–5:
For every `S ⊆ V`, `V₀ = univ \ N[S]`, `j ≥ 2`, `J > 0` satisfying the slice-cover admissibility
bound `|W \ N[C]| ≥ J * n - j * |C|` (where `n = γ(H)`), we have:
  `(j + 1) * |D| ≥ J * n * (γ(G) - |S|) + j * |D ∩ (N[S] × W)| + |D ∩ (S × W)| + n * ∑ g ∈ V₀, φ_{J,j}(|D_g| / n)`.

Also proves the base admissibility lemma `admissible_A2` for `j = 2`, `J = 2 - ρ(H) / γ(H)`.
-/

namespace Vizing

open Finset

section PotentialTheorem

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- `gamma G ≤ |S| + |M|` whenever `M` covers `univ \ N[S]` (since `M ∪ S` dominates `G`). -/
lemma gamma_le_card_add_cover (S M : Finset V)
    (hcov : Covers G M (Finset.univ \ closedNbhdSet G S)) :
    gamma G ≤ S.card + M.card := by
  have hdom : IsDomSet G (S ∪ M) := by
    intro v _
    by_cases hv : v ∈ closedNbhdSet G S
    · rcases mem_closedNbhdSet.mp hv with ⟨s, hs, hvs⟩
      exact mem_closedNbhdSet.mpr ⟨s, mem_union_left M hs, hvs⟩
    · have hv0 : v ∈ Finset.univ \ closedNbhdSet G S := mem_sdiff.mpr ⟨mem_univ v, hv⟩
      rcases mem_closedNbhdSet.mp (hcov hv0) with ⟨m, hm, hvm⟩
      exact mem_closedNbhdSet.mpr ⟨m, mem_union_right S hm, hvm⟩
  calc gamma G ≤ (S ∪ M).card := gammaSet_le_card hdom
    _ ≤ S.card + M.card := card_union_le S M

/-- Base `(A, 2)` admissibility: for `j = 2` and `J = 2 - ρ(H) / γ(H)` (when `γ(H) > 0`),
every `C ⊆ W` satisfies `|W \ N[C]| ≥ J * γ(H) - 2 * |C|`. -/
lemma admissible_A2 (hn : 0 < gamma H) (C : Finset W) :
    (2 - (rho H : ℝ) / (gamma H : ℝ)) * (gamma H : ℝ) - 2 * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ) := by
  set U := Finset.univ \ closedNbhdSet H C
  have h1 : gamma H ≤ C.card + gammaSet H U := by
    obtain ⟨M, hMcov, hMcard⟩ := exists_min_cover H U
    have hdom : IsDomSet H (C ∪ M) := by
      intro w _
      by_cases hw : w ∈ closedNbhdSet H C
      · rcases mem_closedNbhdSet.mp hw with ⟨c, hc, hwc⟩
        exact mem_closedNbhdSet.mpr ⟨c, mem_union_left M hc, hwc⟩
      · rcases mem_closedNbhdSet.mp (hMcov (mem_sdiff.mpr ⟨mem_univ w, hw⟩)) with ⟨m, hm, hwm⟩
        exact mem_closedNbhdSet.mpr ⟨m, mem_union_right C hm, hwm⟩
    calc gamma H ≤ (C ∪ M).card := gammaSet_le_card hdom
      _ ≤ C.card + M.card := card_union_le C M
      _ = C.card + gammaSet H U := by rw [hMcard]
  have h2 : 2 * gammaSet H U ≤ U.card + rhoSet H U := two_mul_gammaSet_le H U
  have h3 : rhoSet H U ≤ rho H := by
    obtain ⟨P, hPU, hPpack, hPcard⟩ := exists_max_packing H U
    rw [← hPcard]
    exact card_le_rhoSet (subset_univ P) hPpack
  have hnat : 2 * gamma H ≤ 2 * C.card + U.card + rho H := by omega
  have hreal : (2 : ℝ) * (gamma H : ℝ) ≤ 2 * (C.card : ℝ) + (U.card : ℝ) + (rho H : ℝ) := by
    exact_mod_cast hnat
  have hn' : (gamma H : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmul : (2 - (rho H : ℝ) / (gamma H : ℝ)) * (gamma H : ℝ) =
      2 * (gamma H : ℝ) - (rho H : ℝ) := by
    rw [sub_mul, div_mul_cancel₀ _ hn']
  linarith

/-- **General Smooth Potential Theorem (Lemma 3 / Eq. 6):**
For every `S ⊆ V`, `V₀ = univ \ N[S]`, `j ≥ 2`, `J > 0` admissible for `H`,
`(j + 1) * |D| ≥ J * γ(H) * (γ(G) - |S|) + j * |D ∩ (N[S] × W)| + |D ∩ (S × W)| + γ(H) * ∑ g ∈ V₀, φ_{J, j}(|D_g| / γ(H))`. -/
theorem general_potential_ineq
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    (hn : 0 < gamma H)
    (S : Finset V) (j : ℕ) (hj : 2 ≤ j) (J : ℝ) (hJ : 0 < J)
    (hJ_adm : ∀ C : Finset W, J * (gamma H : ℝ) - (j : ℝ) * (C.card : ℝ) ≤
      ((Finset.univ \ closedNbhdSet H C).card : ℝ)) :
    let V0 := Finset.univ \ closedNbhdSet G S
    let n : ℝ := (gamma H : ℝ)
    J * n * ((gamma G : ℝ) - (S.card : ℝ)) +
      (j : ℝ) * ((D.filter (fun p => p.1 ∈ closedNbhdSet G S)).card : ℝ) +
      ((D.filter (fun p => p.1 ∈ S)).card : ℝ) +
      n * ∑ g ∈ V0, phi J j (((layerG D g).card : ℝ) / n) ≤
    ((j : ℝ) + 1) * (D.card : ℝ) := by
  intro V0 n
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  -- Center discounts w(g) = η_{J,j}(|D_g| / n) on V₀, and 0 outside V₀.
  let t (g : V) : ℝ := ((layerG D g).card : ℝ) / n
  let w (g : V) : ℝ := if g ∈ V0 then eta J j (t g) else 0
  have ht_nonneg : ∀ g, 0 ≤ t g := fun g => div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hw_nonneg : ∀ g, 0 ≤ w g := by
    intro g; dsimp only [w]; split_ifs
    · exact eta_nonneg hJ hj (ht_nonneg g)
    · norm_num
  have hw_le_one : ∀ g, w g ≤ 1 := by
    intro g; dsimp only [w]; split_ifs
    · exact eta_le_one hJ hj (ht_nonneg g)
    · norm_num
  -- Choose M minimizing ∑ i ∈ M, (1 - w i) among all covers of V₀.
  let coversFin := (Finset.univ : Finset (Finset V)).filter (fun M' => Covers G M' V0)
  have hcov_ne : coversFin.Nonempty := by
    refine ⟨Finset.univ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro v _
    exact mem_closedNbhdSet.mpr ⟨v, mem_univ v, self_mem_closedNbhd G v⟩
  obtain ⟨M, hMmem, hMopt⟩ := coversFin.exists_min_image (fun M' => ∑ i ∈ M', (1 - w i)) hcov_ne
  have hMcov : Covers G M V0 := (mem_filter.mp hMmem).2
  have hMmin : ∀ M' : Finset V, Covers G M' V0 →
      ∑ i ∈ M, (1 - w i) ≤ ∑ i ∈ M', (1 - w i) := by
    intro M' hM'
    exact hMopt M' (mem_filter.mpr ⟨mem_univ _, hM'⟩)
  -- Define assignment map assign : V → V (fixing M ∩ V₀).
  let assign : V → V := fun v =>
    if hv : v ∈ M ∩ V0 then v
    else if hv0 : v ∈ V0 then
      Classical.choose (mem_closedNbhdSet.mp (hMcov hv0))
    else v
  have hassign_self : ∀ v ∈ M ∩ V0, assign v = v := fun v hv => by simp only [assign, hv, dite_true]
  have hassign_mem : ∀ v ∈ V0, assign v ∈ M := by
    intro v hv0
    by_cases hvM : v ∈ M
    · have hv : v ∈ M ∩ V0 := mem_inter.mpr ⟨hvM, hv0⟩
      rw [hassign_self v hv]; exact hvM
    · have hv : v ∉ M ∩ V0 := fun h => hvM (mem_inter.mp h).1
      simp only [assign, hv, hv0, dite_false, dite_true]
      exact (Classical.choose_spec (mem_closedNbhdSet.mp (hMcov hv0))).1
  have hassign_nbhd : ∀ v ∈ V0, v ∈ closedNbhd G (assign v) := by
    intro v hv0
    by_cases hvM : v ∈ M
    · have hv : v ∈ M ∩ V0 := mem_inter.mpr ⟨hvM, hv0⟩
      rw [hassign_self v hv]; exact self_mem_closedNbhd G v
    · have hv : v ∉ M ∩ V0 := fun h => hvM (mem_inter.mp h).1
      simp only [assign, hv, hv0, dite_false, dite_true]
      exact (Classical.choose_spec (mem_closedNbhdSet.mp (hMcov hv0))).2
  -- Partition V₀ by assign and define projections C(i).
  let part (i : V) := V0.filter (fun v => assign v = i)
  let C (i : V) := (D.filter (fun p => p.1 ∈ part i)).image Prod.snd
  -- Sum weighted_replacement over all h ∈ W.
  have hsum_repl :
      ∑ h : W, ∑ i ∈ M.filter (fun i => h ∉ closedNbhdSet H (C i)), (1 - w i) ≤
      ∑ h : W, ∑ p ∈ D.filter (fun p => p.2 = h ∧ p.1 ∉ S ∧ p.1 ∉ M ∩ V0), (1 - w p.1) := by
    apply Finset.sum_le_sum
    intro h _
    exact weighted_replacement hD S M w hw_nonneg hw_le_one hMmin assign
      hassign_mem hassign_nbhd hassign_self h
  -- Rewrite LHS by swapping sums over h and i.
  have hLHS_eq :
      ∑ h : W, ∑ i ∈ M.filter (fun i => h ∉ closedNbhdSet H (C i)), (1 - w i) =
      ∑ i ∈ M, (1 - w i) * ((Finset.univ \ closedNbhdSet H (C i)).card : ℝ) := by
    calc ∑ h : W, ∑ i ∈ M.filter (fun i => h ∉ closedNbhdSet H (C i)), (1 - w i)
        = ∑ h : W, ∑ i ∈ M, if h ∉ closedNbhdSet H (C i) then (1 - w i) else 0 := by
            congr 1; ext h; rw [Finset.sum_filter]
      _ = ∑ i ∈ M, ∑ h : W, if h ∉ closedNbhdSet H (C i) then (1 - w i) else 0 := Finset.sum_comm
      _ = ∑ i ∈ M, (1 - w i) * ((Finset.univ \ closedNbhdSet H (C i)).card : ℝ) := by
            congr 1; ext i
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            congr 2
            apply congr_arg Finset.card
            ext h
            simp [mem_sdiff]
  -- Lower bound LHS using admissibility of (J, j).
  have hLHS_lb :
      J * n * (M.card : ℝ) - (j : ℝ) * ∑ i ∈ M, ((C i).card : ℝ) -
        ∑ i ∈ M, w i * (J * n - (j : ℝ) * ((C i).card : ℝ)) ≤
      ∑ i ∈ M, (1 - w i) * ((Finset.univ \ closedNbhdSet H (C i)).card : ℝ) := by
    have hstep : ∑ i ∈ M, (1 - w i) * (J * n - (j : ℝ) * ((C i).card : ℝ)) ≤
        ∑ i ∈ M, (1 - w i) * ((Finset.univ \ closedNbhdSet H (C i)).card : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hJ_adm (C i)) (by linarith [hw_le_one i])
    have hexp : ∑ i ∈ M, (1 - w i) * (J * n - (j : ℝ) * ((C i).card : ℝ)) =
        J * n * (M.card : ℝ) - (j : ℝ) * ∑ i ∈ M, ((C i).card : ℝ) -
          ∑ i ∈ M, w i * (J * n - (j : ℝ) * ((C i).card : ℝ)) := by
      have h1 : ∀ i ∈ M, (1 - w i) * (J * n - (j : ℝ) * ((C i).card : ℝ)) =
          (J * n - (j : ℝ) * ((C i).card : ℝ)) - w i * (J * n - (j : ℝ) * ((C i).card : ℝ)) := by
        intro i _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, mul_comm (M.card : ℝ) (J * n), ← Finset.mul_sum]
    linarith
  -- Bound ∑ i ∈ M, |C i| ≤ |D ∩ (V₀ × W)|.
  have hsumC_le : ∑ i ∈ M, ((C i).card : ℝ) ≤ ((D.filter (fun p => p.1 ∈ V0)).card : ℝ) := by
    have hnat : ∑ i ∈ M, (C i).card ≤ (D.filter (fun p => p.1 ∈ V0)).card := by
      have h1 : ∑ i ∈ M, (C i).card ≤ ∑ i ∈ M, (D.filter (fun p => p.1 ∈ part i)).card :=
        Finset.sum_le_sum fun i _ => Finset.card_image_le
      have hdisj : Set.PairwiseDisjoint (M : Set V) (fun i => D.filter (fun p => p.1 ∈ part i)) := by
        intro i₁ _ i₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        have ha1 : assign p.1 = i₁ := (mem_filter.mp (mem_filter.mp hp1).2).2
        have ha2 : assign p.1 = i₂ := (mem_filter.mp (mem_filter.mp hp2).2).2
        exact hne (ha1.symm.trans ha2)
      have hbi : ∑ i ∈ M, (D.filter (fun p => p.1 ∈ part i)).card =
          (M.biUnion (fun i => D.filter (fun p => p.1 ∈ part i))).card :=
        (Finset.card_biUnion hdisj).symm
      have hsub : M.biUnion (fun i => D.filter (fun p => p.1 ∈ part i)) ⊆
          D.filter (fun p => p.1 ∈ V0) := by
        intro p hp
        rcases mem_biUnion.mp hp with ⟨i, _, hpi⟩
        exact mem_filter.mpr ⟨(mem_filter.mp hpi).1, (mem_filter.mp (mem_filter.mp hpi).2).1⟩
      exact h1.trans (hbi ▸ Finset.card_le_card hsub)
    exact_mod_cast hnat
  -- Bound ∑ i ∈ M, w i * (J*n - j*|C i|) ≤ ∑ g ∈ M ∩ V₀, w g * (J*n - j*|D_g|).
  have hdisc_ub :
      ∑ i ∈ M, w i * (J * n - (j : ℝ) * ((C i).card : ℝ)) ≤
      ∑ g ∈ M ∩ V0, w g * (J * n - (j : ℝ) * ((layerG D g).card : ℝ)) := by
    have hsplit : ∑ i ∈ M, w i * (J * n - (j : ℝ) * ((C i).card : ℝ)) =
        ∑ i ∈ M ∩ V0, w i * (J * n - (j : ℝ) * ((C i).card : ℝ)) := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      intro i hiM hiNot
      have hiV0 : i ∉ V0 := fun hv0 => hiNot (mem_inter.mpr ⟨hiM, hv0⟩)
      simp [w, hiV0]
    rw [hsplit]
    apply Finset.sum_le_sum
    intro g hg
    have hgV0 : g ∈ V0 := (mem_inter.mp hg).2
    have hlayer_le : (layerG D g).card ≤ (C g).card := by
      apply Finset.card_le_card
      intro h hh
      rcases mem_image.mp hh with ⟨p, hp, rfl⟩
      have hpD : p ∈ D := (mem_filter.mp hp).1
      have hp1 : p.1 = g := (mem_filter.mp hp).2
      refine mem_image.mpr ⟨p, mem_filter.mpr ⟨hpD, mem_filter.mpr ⟨hp1 ▸ hgV0, ?_⟩⟩, rfl⟩
      rw [hp1, hassign_self g hg]
    have hlayer_le_r : ((layerG D g).card : ℝ) ≤ ((C g).card : ℝ) := by exact_mod_cast hlayer_le
    have hwg : 0 ≤ w g := hw_nonneg g
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hinner : J * n - (j : ℝ) * ((C g).card : ℝ) ≤ J * n - (j : ℝ) * ((layerG D g).card : ℝ) := by
      have : (j : ℝ) * ((layerG D g).card : ℝ) ≤ (j : ℝ) * ((C g).card : ℝ) :=
        mul_le_mul_of_nonneg_left hlayer_le_r hj_nn
      linarith
    exact mul_le_mul_of_nonneg_left hinner hwg
  -- Rewrite RHS of hsum_repl cleanly!
  have hRHS_eq :
      ∑ h : W, ∑ p ∈ D.filter (fun p => p.2 = h ∧ p.1 ∉ S ∧ p.1 ∉ M ∩ V0), (1 - w p.1) =
      (D.card : ℝ) - ((D.filter (fun p => p.1 ∈ S)).card : ℝ) -
        ∑ g ∈ M ∩ V0, ((layerG D g).card : ℝ) -
        ∑ g ∈ V0 \ M, w g * ((layerG D g).card : ℝ) := by
    -- Collapse outer sum over h : W into a single sum over D.filter (p.1 ∉ S ∧ p.1 ∉ M ∩ V0).
    let D' := D.filter (fun p => p.1 ∉ S ∧ p.1 ∉ M ∩ V0)
    have hcoll : ∑ h : W, ∑ p ∈ D.filter (fun p => p.2 = h ∧ p.1 ∉ S ∧ p.1 ∉ M ∩ V0), (1 - w p.1) =
        ∑ p ∈ D', (1 - w p.1) := by
      have h1 : ∀ h : W, D.filter (fun p => p.2 = h ∧ p.1 ∉ S ∧ p.1 ∉ M ∩ V0) =
          D'.filter (fun p => p.2 = h) := by
        intro h; ext p; simp only [D', mem_filter]; tauto
      simp_rw [h1]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)]
      intro p _; exact mem_univ p.2
    rw [hcoll, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    -- Part 1: |D'| = |D| - |D ∩ (S × W)| - |D ∩ ((M ∩ V₀) × W)| (disjoint since S ∩ V₀ = ∅).
    have hS_disj : Disjoint (D.filter (fun p => p.1 ∈ S)) (D.filter (fun p => p.1 ∈ M ∩ V0)) := by
      rw [Finset.disjoint_left]
      intro p hpS hpM
      have h1 : p.1 ∈ S := (mem_filter.mp hpS).2
      have h2 : p.1 ∈ V0 := (mem_inter.mp (mem_filter.mp hpM).2).2
      exact (mem_sdiff.mp h2).2 (mem_closedNbhdSet.mpr ⟨p.1, h1, self_mem_closedNbhd G p.1⟩)
    have hD_part : D' ∪ (D.filter (fun p => p.1 ∈ S) ∪ D.filter (fun p => p.1 ∈ M ∩ V0)) = D := by
      ext p; simp only [D', mem_union, mem_filter]; tauto
    have hD'_disj : Disjoint D' (D.filter (fun p => p.1 ∈ S) ∪ D.filter (fun p => p.1 ∈ M ∩ V0)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [D', mem_union, mem_filter] at hp1 hp2; tauto
    have hcard_D' : (D'.card : ℝ) = (D.card : ℝ) - ((D.filter (fun p => p.1 ∈ S)).card : ℝ) -
        ((D.filter (fun p => p.1 ∈ M ∩ V0)).card : ℝ) := by
      have hnat : D'.card + (D.filter (fun p => p.1 ∈ S)).card +
          (D.filter (fun p => p.1 ∈ M ∩ V0)).card = D.card := by
        rw [add_assoc, ← Finset.card_union_of_disjoint hS_disj,
            ← Finset.card_union_of_disjoint hD'_disj, hD_part]
      have hr : (D'.card : ℝ) + ((D.filter (fun p => p.1 ∈ S)).card : ℝ) +
          ((D.filter (fun p => p.1 ∈ M ∩ V0)).card : ℝ) = (D.card : ℝ) := by exact_mod_cast hnat
      linarith
    -- Part 2: |D ∩ ((M ∩ V₀) × W)| = ∑ g ∈ M ∩ V₀, |layerG D g|.
    have hcard_g : ∀ g : V, (D.filter (fun p => p.1 = g)).card = (layerG D g).card := by
      intro g
      rw [card_layerG D g, sliceG]
      congr 1; ext p; simp
    have hcard_MV0 : ((D.filter (fun p => p.1 ∈ M ∩ V0)).card : ℝ) =
        ∑ g ∈ M ∩ V0, ((layerG D g).card : ℝ) := by
      have hnat : (D.filter (fun p => p.1 ∈ M ∩ V0)).card = ∑ g ∈ M ∩ V0, (layerG D g).card := by
        simp_rw [← hcard_g]
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp only [mem_filter, mem_biUnion]
          constructor
          · intro ⟨hpD, hpM⟩; exact ⟨p.1, hpM, hpD, rfl⟩
          · rintro ⟨g, hg, hpD, rfl⟩; exact ⟨hpD, hg⟩
        · intro g₁ _ g₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
          intro p h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      exact_mod_cast hnat
    -- Part 3: ∑ p ∈ D', w p.1 = ∑ g ∈ V₀ \ M, w g * |layerG D g|.
    have hsum_wD' : ∑ p ∈ D', w p.1 = ∑ g ∈ V0 \ M, w g * ((layerG D g).card : ℝ) := by
      have hsub : D'.filter (fun p => p.1 ∈ V0 \ M) = D.filter (fun p => p.1 ∈ V0 \ M) := by
        ext p; simp only [D', mem_filter, mem_sdiff, mem_inter]
        constructor
        · rintro ⟨⟨hpD, _, _⟩, hv0, hvM⟩; exact ⟨hpD, hv0, hvM⟩
        · rintro ⟨hpD, hv0, hvM⟩
          refine ⟨⟨hpD, ?_, fun h => hvM h.1⟩, hv0, hvM⟩
          intro hpS
          exact (mem_sdiff.mp hv0).2 (mem_closedNbhdSet.mpr ⟨p.1, hpS, self_mem_closedNbhd G p.1⟩)
      have hzero : ∑ p ∈ D', w p.1 = ∑ p ∈ D'.filter (fun p => p.1 ∈ V0 \ M), w p.1 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ D')
        intro p hpD' hpNot
        have hpNotIn : p.1 ∉ V0 \ M := fun h => hpNot (mem_filter.mpr ⟨hpD', h⟩)
        have hpNotM0 : p.1 ∉ M ∩ V0 := (mem_filter.mp hpD').2.2
        have hpNotV0 : p.1 ∉ V0 := by
          intro hv0
          by_cases hM' : p.1 ∈ M
          · exact hpNotM0 (mem_inter.mpr ⟨hM', hv0⟩)
          · exact hpNotIn (mem_sdiff.mpr ⟨hv0, hM'⟩)
        simp [w, hpNotV0]
      rw [hzero, hsub]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := V0 \ M)
          (fun p hp => (mem_filter.mp hp).2)]
      apply Finset.sum_congr rfl
      intro g hg
      have hf : (D.filter (fun p => p.1 ∈ V0 \ M)).filter (fun p => p.1 = g) =
          D.filter (fun p => p.1 = g) := by
        ext p; simp only [mem_filter]; constructor
        · rintro ⟨⟨hpD, _⟩, rfl⟩; exact ⟨hpD, rfl⟩
        · rintro ⟨hpD, rfl⟩; exact ⟨⟨hpD, hg⟩, rfl⟩
      rw [hf]
      have hcon : ∑ p ∈ D.filter (fun p => p.1 = g), w p.1 =
          ∑ _p ∈ D.filter (fun p => p.1 = g), w g :=
        Finset.sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, mul_comm, hcard_g g]
    linarith
  -- Combine M ∩ V₀ and V₀ \ M into full potential sum ∑ g ∈ V₀, n * phi J j (t g)!
  have hpot_MV0 :
      ∑ g ∈ M ∩ V0, n * phi J j (t g) ≤
      ∑ g ∈ M ∩ V0, ((layerG D g).card : ℝ) -
        ∑ g ∈ M ∩ V0, w g * (J * n - (j : ℝ) * ((layerG D g).card : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro g hg
    have hgV0 : g ∈ V0 := (mem_inter.mp hg).2
    have hwg : w g = eta J j (t g) := by simp [w, hgV0]
    have hcp := center_potential_ineq hJ hj (ht_nonneg g)
    have hmul := mul_le_mul_of_nonneg_left hcp hn_pos.le
    have htn : n * t g = ((layerG D g).card : ℝ) := mul_div_cancel₀ _ hn_ne
    have hrhs : n * (t g - eta J j (t g) * (J - (j : ℝ) * t g)) =
        ((layerG D g).card : ℝ) - w g * (J * n - (j : ℝ) * ((layerG D g).card : ℝ)) := by
      rw [hwg]
      calc n * (t g - eta J j (t g) * (J - (j : ℝ) * t g))
          = n * t g - eta J j (t g) * (J * n - (j : ℝ) * (n * t g)) := by ring
        _ = ((layerG D g).card : ℝ) - eta J j (t g) * (J * n - (j : ℝ) * ((layerG D g).card : ℝ)) := by
            rw [htn]
    linarith
  have hpot_V0M :
      ∑ g ∈ V0 \ M, w g * ((layerG D g).card : ℝ) = ∑ g ∈ V0 \ M, n * phi J j (t g) := by
    apply Finset.sum_congr rfl
    intro g hg
    have hgV0 : g ∈ V0 := (mem_sdiff.mp hg).1
    have hwg : w g = eta J j (t g) := by simp [w, hgV0]
    have htn : n * t g = ((layerG D g).card : ℝ) := mul_div_cancel₀ _ hn_ne
    rw [hwg, phi]
    calc eta J j (t g) * ((layerG D g).card : ℝ)
        = eta J j (t g) * (n * t g) := by rw [htn]
      _ = n * (t g * eta J j (t g)) := by ring
  have hpot_full :
      n * ∑ g ∈ V0, phi J j (t g) =
      ∑ g ∈ M ∩ V0, n * phi J j (t g) + ∑ g ∈ V0 \ M, n * phi J j (t g) := by
    rw [Finset.mul_sum]
    have hunion : (M ∩ V0) ∪ (V0 \ M) = V0 := by
      ext g; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hdisj : Disjoint (M ∩ V0) (V0 \ M) := by
      rw [Finset.disjoint_left]; intro g h1 h2
      exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
    rw [← Finset.sum_union hdisj, hunion]
  -- Relate |D ∩ (V₀ × W)| + |D ∩ (N[S] × W)| = |D| and |M| ≥ γ(G) - |S|.
  have hD_split :
      ((D.filter (fun p => p.1 ∈ V0)).card : ℝ) +
        ((D.filter (fun p => p.1 ∈ closedNbhdSet G S)).card : ℝ) = (D.card : ℝ) := by
    have hnat : (D.filter (fun p => p.1 ∈ V0)).card +
        (D.filter (fun p => p.1 ∈ closedNbhdSet G S)).card = D.card := by
      have hdisj : Disjoint (D.filter (fun p => p.1 ∈ V0))
          (D.filter (fun p => p.1 ∈ closedNbhdSet G S)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h1).2).2 (mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext p; simp only [V0, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    exact_mod_cast hnat
  have hM_lb : (gamma G : ℝ) - (S.card : ℝ) ≤ (M.card : ℝ) := by
    have hnat : gamma G ≤ S.card + M.card := gamma_le_card_add_cover S M hMcov
    have hr : (gamma G : ℝ) ≤ (S.card : ℝ) + (M.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hJn_pos : 0 < J * n := mul_pos hJ hn_pos
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hJ_M : J * n * ((gamma G : ℝ) - (S.card : ℝ)) ≤ J * n * (M.card : ℝ) :=
    mul_le_mul_of_nonneg_left hM_lb hJn_pos.le
  have hj_C : (j : ℝ) * ∑ i ∈ M, ((C i).card : ℝ) ≤
      (j : ℝ) * ((D.filter (fun p => p.1 ∈ V0)).card : ℝ) :=
    mul_le_mul_of_nonneg_left hsumC_le hj_nn
  have hj_split : (j : ℝ) * ((D.filter (fun p => p.1 ∈ V0)).card : ℝ) +
      (j : ℝ) * ((D.filter (fun p => p.1 ∈ closedNbhdSet G S)).card : ℝ) = (j : ℝ) * (D.card : ℝ) := by
    linear_combination (j : ℝ) * hD_split
  linarith

end PotentialTheorem

end Vizing
