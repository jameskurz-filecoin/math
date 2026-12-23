module

public import Vizing.Blocks

@[expose] public section

/-!
# Layer 5b: White Blocks, `T(h)` Bounds, Deterministic 2-Packing Thinning, and Small-Ratio Bound
(Sections 5, 6, 7 of `codex_round4.md`: Eqs. 21, 22, 24, 25, and Section 7 `3c ≥ 2 - x + (2 - x) y₂ / 2`)

Highlights:
1. `tau_mul_min_le_ATh` & `t_mul_min_le_AT_untrunc`: exact scalar `T(h)` inequalities (Eq. 22 core).
2. `white_block_partition`: produces the minimum cover `M` of `W_H = W \ N[PH]` with `n - |PH| ≤ |M| ≤ n`,
   missed sets `U_i ⊆ V`, and the multiplicity bound `#{i ∈ M : g ∈ U_i} ≤ min(|layerG D g|, n)` plus
   Eqs. (21) and (24).
3. `ThinComp` / `evalThin`: pure finite-sum deterministic expectation over independent component choices
   for ANY 2-packing function `u : V → ℕ`, requiring ZERO measure theory!
4. `two_packing_thinning_eq25`: proves Eq. (25) `q(1 - q) L_u + q^2 T_u ≤ a - (1 - 2q) f + 2 q b`.
5. `small_ratio_two_packing_bound`: proves Section 7's `3c ≥ 2 - x + (2 - x) y₂ / 2`!
-/

namespace Vizing

open Finset

section Thinning

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-! ### 1. Scalar `T(h)` inequalities (Eq. 22) -/

/-- **Eq. (22) truncated scalar core:** for `0 ≤ y ≤ 1`, `A = 2 - y`, `0 ≤ h ≤ 1/4`, `0 ≤ t`:
`min t 1 * min t (1 - y) ≤ A * ((1 - h)^2 * phi A 2 t + h^2 * t)`. -/
lemma tau_mul_min_le_ATh {y h t : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 4) (ht : 0 ≤ t) :
    min t 1 * min t (1 - y) ≤ (2 - y) * ((1 - h) ^ 2 * phi (2 - y) 2 t + h ^ 2 * t) := by
  set A := 2 - y
  have hA : 0 < A := by dsimp only [A]; linarith
  by_cases hlt : t < A / 2
  · have hlt' : t < A / ((2 : ℕ) : ℝ) := by norm_num; exact hlt
    unfold phi eta
    rw [if_pos hlt']
    have hjm : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [hjm, one_mul]
    have hden : 0 < A - t := by linarith
    have hprod : min t 1 * min t (1 - y) ≤ t ^ 2 := by
      have h1 : 0 ≤ min t 1 := le_min ht zero_le_one
      have h2 : min t 1 ≤ t := min_le_left t 1
      have h3 : min t (1 - y) ≤ t := min_le_left t (1 - y)
      nlinarith
    have hkey : t ^ 2 ≤ A * ((1 - h) ^ 2 * (t * (t / (A - t))) + h ^ 2 * t) := by
      have hrw : A * ((1 - h) ^ 2 * (t * (t / (A - t))) + h ^ 2 * t) =
          (A * (1 - h) ^ 2 * t ^ 2 + A * h ^ 2 * t * (A - t)) / (A - t) := by
        apply mul_right_cancel₀ hden.ne'
        rw [div_mul_cancel₀ _ hden.ne']
        have hc : t / (A - t) * (A - t) = t := div_mul_cancel₀ t hden.ne'
        calc A * ((1 - h) ^ 2 * (t * (t / (A - t))) + h ^ 2 * t) * (A - t)
            = A * (1 - h) ^ 2 * t * (t / (A - t) * (A - t)) + A * h ^ 2 * t * (A - t) := by ring
          _ = A * (1 - h) ^ 2 * t * t + A * h ^ 2 * t * (A - t) := by rw [hc]
          _ = A * (1 - h) ^ 2 * t ^ 2 + A * h ^ 2 * t * (A - t) := by ring
      rw [hrw, le_div_iff₀ hden]
      have hid : A * (1 - h) ^ 2 * t ^ 2 + A * h ^ 2 * t * (A - t) - t ^ 2 * (A - t) =
          t * (t - h * A) ^ 2 := by ring
      have hnn : 0 ≤ t * (t - h * A) ^ 2 := mul_nonneg ht (sq_nonneg _)
      linarith
    exact hprod.trans hkey
  · push Not at hlt
    have hphi : phi A 2 t = t := by
      unfold phi eta
      have hnot : ¬ (t < A / ((2 : ℕ) : ℝ)) := by norm_num; exact hlt
      rw [if_neg hnot, mul_one]
    rw [hphi]
    have hsum_h : (1 : ℝ) / 2 ≤ (1 - h) ^ 2 + h ^ 2 := by
      have hid : (1 - h) ^ 2 + h ^ 2 - 1 / 2 = (1 - 2 * h) ^ 2 / 2 := by ring
      nlinarith [sq_nonneg (1 - 2 * h)]
    have h1y_le : 1 - y ≤ A / 2 := by dsimp only [A]; linarith
    have hprod : min t 1 * min t (1 - y) ≤ t * (A / 2) := by
      have h1 : 0 ≤ min t 1 := le_min ht zero_le_one
      have h2 : min t 1 ≤ t := min_le_left t 1
      have h3 : min t (1 - y) ≤ 1 - y := min_le_right t (1 - y)
      nlinarith
    have hrhs : t * (A / 2) ≤ A * ((1 - h) ^ 2 * t + h ^ 2 * t) := by
      have heq : A * ((1 - h) ^ 2 * t + h ^ 2 * t) = A * ((1 - h) ^ 2 + h ^ 2) * t := by ring
      rw [heq]
      have h1 : A * (1 / 2) ≤ A * ((1 - h) ^ 2 + h ^ 2) := mul_le_mul_of_nonneg_left hsum_h hA.le
      have h2 := mul_le_mul_of_nonneg_right h1 ht
      linarith
    exact hprod.trans hrhs

/-- **Eq. (22) untruncated scalar core at `h = 1/20`:** for `0 ≤ y ≤ 1/2`, `A = 2 - y`, `0 ≤ t`:
`min t 1 * t ≤ A * ((19/20)^2 * phi A 2 t + (1/20)^2 * t)`. -/
lemma t_mul_min_le_AT_untrunc {y t : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) (ht : 0 ≤ t) :
    min t 1 * t ≤ (2 - y) * ((1 - (1 : ℝ) / 20) ^ 2 * phi (2 - y) 2 t + ((1 : ℝ) / 20) ^ 2 * t) := by
  set A := 2 - y
  set h : ℝ := 1 / 20
  have hA : 3 / 2 ≤ A := by dsimp only [A]; linarith
  have hApos : 0 < A := by linarith
  by_cases hlt : t < A / 2
  · have hlt' : t < A / ((2 : ℕ) : ℝ) := by norm_num; exact hlt
    unfold phi eta
    rw [if_pos hlt']
    have hjm : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [hjm, one_mul]
    have hden : 0 < A - t := by linarith
    have hprod : min t 1 * t ≤ t ^ 2 := by
      have h2 : min t 1 ≤ t := min_le_left t 1
      nlinarith
    have hkey : t ^ 2 ≤ A * ((1 - h) ^ 2 * (t * (t / (A - t))) + h ^ 2 * t) := by
      have hrw : A * ((1 - h) ^ 2 * (t * (t / (A - t))) + h ^ 2 * t) =
          (A * (1 - h) ^ 2 * t ^ 2 + A * h ^ 2 * t * (A - t)) / (A - t) := by
        apply mul_right_cancel₀ hden.ne'
        rw [div_mul_cancel₀ _ hden.ne']
        have hc : t / (A - t) * (A - t) = t := div_mul_cancel₀ t hden.ne'
        calc A * ((1 - h) ^ 2 * (t * (t / (A - t))) + h ^ 2 * t) * (A - t)
            = A * (1 - h) ^ 2 * t * (t / (A - t) * (A - t)) + A * h ^ 2 * t * (A - t) := by ring
          _ = A * (1 - h) ^ 2 * t * t + A * h ^ 2 * t * (A - t) := by rw [hc]
          _ = A * (1 - h) ^ 2 * t ^ 2 + A * h ^ 2 * t * (A - t) := by ring
      rw [hrw, le_div_iff₀ hden]
      have hid : A * (1 - h) ^ 2 * t ^ 2 + A * h ^ 2 * t * (A - t) - t ^ 2 * (A - t) =
          t * (t - h * A) ^ 2 := by ring
      have hnn : 0 ≤ t * (t - h * A) ^ 2 := mul_nonneg ht (sq_nonneg _)
      linarith
    exact hprod.trans hkey
  · push Not at hlt
    have hphi : phi A 2 t = t := by
      unfold phi eta
      have hnot : ¬ (t < A / ((2 : ℕ) : ℝ)) := by norm_num; exact hlt
      rw [if_neg hnot, mul_one]
    rw [hphi]
    have hprod : min t 1 * t ≤ t := by
      have h2 : min t 1 ≤ 1 := min_le_right t 1
      nlinarith
    have hcoeff : 1 ≤ A * ((1 - h) ^ 2 + h ^ 2) := by
      have hh : (1 - h) ^ 2 + h ^ 2 = 362 / 400 := by dsimp only [h]; norm_num
      rw [hh]; linarith
    have hrhs : t ≤ A * ((1 - h) ^ 2 * t + h ^ 2 * t) := by
      have heq : A * ((1 - h) ^ 2 * t + h ^ 2 * t) = A * ((1 - h) ^ 2 + h ^ 2) * t := by ring
      rw [heq]; nlinarith
    exact hprod.trans hrhs

/-! ### 2. White-block partition (Eqs. 21 & 24) -/

/-- **White-Block Partition Theorem (Section 5 & Section 6, Eqs. 21 & 24):**
Given packings `PG` in `G` and `PH` in `H`, let `BG = N[PG] \ PG`, `WG = V \ N[PG]`,
`BH = N[PH] \ PH`, `WH = W \ N[PH]`. Then there exist a minimum cover `M` of `WH` in `H`
and missed sets `U : W → Finset V` indexed by `i ∈ M` such that:
1. `gamma H - PH.card ≤ M.card` and `M.card ≤ gamma H`,
2. For each `i ∈ M`, `gamma G - PG.card ≤ (C_i \ PG).card + gammaSet G (U i ∩ WG)`,
   with `∑_{i ∈ M} (C_i \ PG).card ≤ |D ∩ (BG × WH)| + |D ∩ (WG × WH)|`,
3. `∑_{i ∈ M} (U i ∩ WG).card ≤ |D ∩ (WG × BH)| + |D ∩ (WG × WH)|`,
4. For every `g ∈ WG`, `#{i ∈ M : g ∈ U i} ≤ min (layerG D g).card M.card`. -/
lemma exists_white_block_partition
    {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D)
    {PG : Finset V} {PH : Finset W} :
    let BG := closedNbhdSet G PG \ PG
    let WG := Finset.univ \ closedNbhdSet G PG
    let BH := closedNbhdSet H PH \ PH
    let WH := Finset.univ \ closedNbhdSet H PH
    ∃ (M : Finset W) (C_out U : W → Finset V),
      gamma H - PH.card ≤ M.card ∧
      M.card ≤ gamma H ∧
      (∀ i ∈ M, gamma G - PG.card ≤ (C_out i).card + gammaSet G (U i ∩ WG)) ∧
      (∑ i ∈ M, (C_out i).card) ≤
        (D.filter (fun q => q.1 ∈ BG ∧ q.2 ∈ WH)).card +
        (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ WH)).card ∧
      (∑ i ∈ M, (U i ∩ WG).card) ≤
        (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ BH)).card +
        (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ WH)).card ∧
      (∀ g ∈ WG, (M.filter (fun i => g ∈ U i)).card ≤ (layerG D g).card) := by
  classical
  intro BG WG BH WH
  -- Apply replacement_multiplicity transposed to (H, G, D') with S = PH, V0 = WH!
  let D' : Finset (W × V) := D.image Prod.swap
  have hD' : IsDomSet (boxProd H G) D' := by
    intro ⟨h, g⟩ _
    rcases box_dom_dichotomy hD g h with ⟨g', hg', hmem⟩ | ⟨h', hh', hmem⟩
    · exact mem_closedNbhdSet.mpr ⟨(h, g'), mem_image.mpr ⟨(g', h), hmem, rfl⟩,
        mem_closedNbhd_boxProd.mpr (Or.inl ⟨rfl, mem_closedNbhd_comm.mp hg'⟩)⟩
    · exact mem_closedNbhdSet.mpr ⟨(h', g), mem_image.mpr ⟨(g, h'), hmem, rfl⟩,
        mem_closedNbhd_boxProd.mpr (Or.inr ⟨mem_closedNbhd_comm.mp hh', rfl⟩)⟩
  obtain ⟨M, hMcov, hMcard⟩ := exists_min_cover H WH
  have hMmin : ∀ M' : Finset W, Covers H M' WH → M.card ≤ M'.card := by
    intro M' h'; rw [hMcard]; exact gammaSet_le_card h'
  -- Bound 1: gamma H - PH.card ≤ M.card ≤ gamma H!
  have hM_lb : gamma H - PH.card ≤ M.card := by
    have hcovAll : IsDomSet H (PH ∪ M) := by
      intro w _
      by_cases hw : w ∈ closedNbhdSet H PH
      · rcases mem_closedNbhdSet.mp hw with ⟨p, hp, hwp⟩
        exact mem_closedNbhdSet.mpr ⟨p, mem_union_left M hp, hwp⟩
      · rcases mem_closedNbhdSet.mp (hMcov (mem_sdiff.mpr ⟨mem_univ w, hw⟩)) with ⟨m, hm, hwm⟩
        exact mem_closedNbhdSet.mpr ⟨m, mem_union_right PH hm, hwm⟩
    have h1 : gamma H ≤ (PH ∪ M).card := gammaSet_le_card hcovAll
    have h2 : (PH ∪ M).card ≤ PH.card + M.card := card_union_le PH M
    omega
  have hM_ub : M.card ≤ gamma H := by
    obtain ⟨M0, hM0cov, hM0card⟩ := exists_min_cover H Finset.univ
    have hcovWH : Covers H M0 WH := fun w _ => hM0cov (mem_univ w)
    have h1 : M.card ≤ M0.card := hMmin M0 hcovWH
    rw [hM0card] at h1
    exact h1
  -- Assign each w ∈ WH to a center i ∈ M covering w.
  have hchoose : ∀ w ∈ WH, ∃ i ∈ M, w ∈ closedNbhd H i := fun w hw => mem_closedNbhdSet.mp (hMcov hw)
  let assign : W → W := fun w => if hw : w ∈ WH then (hchoose w hw).choose else w
  have hassign_mem : ∀ w ∈ WH, assign w ∈ M := fun w hw => by
    dsimp only [assign]; rw [dif_pos hw]; exact (hchoose w hw).choose_spec.1
  have hassign_nbhd : ∀ w ∈ WH, w ∈ closedNbhd H (assign w) := fun w hw => by
    dsimp only [assign]; rw [dif_pos hw]; exact (hchoose w hw).choose_spec.2
  let part (i : W) := WH.filter (fun w => assign w = i)
  let C (i : W) := (D'.filter (fun q => q.1 ∈ part i)).image Prod.snd
  let C_out (i : W) := C i \ PG
  let U (i : W) := Finset.univ \ closedNbhdSet G (C i)
  -- Bound 2: PG ∪ C_out i ∪ (cover of U i ∩ WG) dominates G!
  have hdom_i : ∀ i ∈ M, gamma G - PG.card ≤ (C_out i).card + gammaSet G (U i ∩ WG) := by
    intro i _
    obtain ⟨K, hKcov, hKcard⟩ := exists_min_cover G (U i ∩ WG)
    have hdomG : IsDomSet G (PG ∪ C_out i ∪ K) := by
      intro g _
      by_cases hgPG : g ∈ closedNbhdSet G PG
      · rcases mem_closedNbhdSet.mp hgPG with ⟨p, hp, hgp⟩
        exact mem_closedNbhdSet.mpr ⟨p, mem_union_left K (mem_union_left _ hp), hgp⟩
      · by_cases hgCi : g ∈ closedNbhdSet G (C i)
        · rcases mem_closedNbhdSet.mp hgCi with ⟨c, hc, hgc⟩
          by_cases hcPG : c ∈ PG
          · exact mem_closedNbhdSet.mpr ⟨c, mem_union_left K (mem_union_left _ hcPG), hgc⟩
          · exact mem_closedNbhdSet.mpr ⟨c, mem_union_left K (mem_union_right _ (mem_sdiff.mpr ⟨hc, hcPG⟩)), hgc⟩
        · have hmem : g ∈ U i ∩ WG :=
            mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ g, hgCi⟩, mem_sdiff.mpr ⟨mem_univ g, hgPG⟩⟩
          rcases mem_closedNbhdSet.mp (hKcov hmem) with ⟨k, hk, hgk⟩
          exact mem_closedNbhdSet.mpr ⟨k, mem_union_right _ hk, hgk⟩
    have h1 : gamma G ≤ (PG ∪ C_out i ∪ K).card := gammaSet_le_card hdomG
    have h2 : (PG ∪ C_out i ∪ K).card ≤ PG.card + (C_out i).card + K.card := by
      have ha := card_union_le (PG ∪ C_out i) K
      have hb := card_union_le PG (C_out i)
      omega
    rw [hKcard] at h2
    omega
  -- Bound 3: ∑_{i ∈ M} |C_out i| ≤ |D(BG, WH)| + |D(WG, WH)|.
  have hsum_Cout : ∑ i ∈ M, (C_out i).card ≤
      (D.filter (fun q => q.1 ∈ BG ∧ q.2 ∈ WH)).card +
      (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ WH)).card := by
    have h1 : ∀ i ∈ M, (C_out i).card ≤ (D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)).card := by
      intro i _
      have hsub : C_out i ⊆ (D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)).image Prod.snd := by
        intro g hg
        have hgC : g ∈ C i := (mem_sdiff.mp hg).1
        have hgNotPG : g ∉ PG := (mem_sdiff.mp hg).2
        rcases mem_image.mp hgC with ⟨q, hq, rfl⟩
        exact mem_image.mpr ⟨q, mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2, hgNotPG⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hdisj : Set.PairwiseDisjoint (M : Set W) (fun i => D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)) := by
      intro i₁ _ i₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro q h1 h2
      have ha := (mem_filter.mp (mem_filter.mp h1).2.1).2
      have hb := (mem_filter.mp (mem_filter.mp h2).2.1).2
      exact hne (ha.symm.trans hb)
    have hsum_le : ∑ i ∈ M, (C_out i).card ≤ (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∉ PG)).card := by
      calc ∑ i ∈ M, (C_out i).card
          ≤ ∑ i ∈ M, (D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG)).card := Finset.sum_le_sum h1
        _ = (M.biUnion (fun i => D'.filter (fun q => q.1 ∈ part i ∧ q.2 ∉ PG))).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∉ PG)).card := by
            apply Finset.card_le_card; intro q hq
            rcases mem_biUnion.mp hq with ⟨i, _, hqi⟩
            exact mem_filter.mpr ⟨(mem_filter.mp hqi).1, (mem_filter.mp (mem_filter.mp hqi).2.1).1,
              (mem_filter.mp hqi).2.2⟩
    have hswap : (D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∉ PG)).card =
        (D.filter (fun q => q.1 ∉ PG ∧ q.2 ∈ WH)).card := by
      have heq : D'.filter (fun q => q.1 ∈ WH ∧ q.2 ∉ PG) =
          (D.filter (fun q => q.1 ∉ PG ∧ q.2 ∈ WH)).image Prod.swap := by
        ext ⟨w, g⟩
        simp only [D', mem_filter, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨a, b, hab, rfl, rfl⟩, hw, hg⟩; exact ⟨a, b, ⟨hab, hg, hw⟩, rfl, rfl⟩
        · rintro ⟨a, b, ⟨hab, hg, hw⟩, rfl, rfl⟩; exact ⟨⟨a, b, hab, rfl, rfl⟩, hw, hg⟩
      rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
    have hsplit : (D.filter (fun q => q.1 ∉ PG ∧ q.2 ∈ WH)).card =
        (D.filter (fun q => q.1 ∈ BG ∧ q.2 ∈ WH)).card +
        (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ WH)).card := by
      have hdisj2 : Disjoint (D.filter (fun q => q.1 ∈ BG ∧ q.2 ∈ WH))
          (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ WH)) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).2.1).2 (mem_sdiff.mp (mem_filter.mp h1).2.1).1
      rw [← Finset.card_union_of_disjoint hdisj2]
      congr 1; ext q
      simp only [BG, WG, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
      have hPG_sub : q.1 ∈ PG → q.1 ∈ closedNbhdSet G PG := fun hp =>
        mem_closedNbhdSet.mpr ⟨q.1, hp, self_mem_closedNbhd G q.1⟩
      tauto
    omega
  -- Bound 4: Replacement multiplicity for every g ∈ V!
  have hmult : ∀ g : V, (M.filter (fun i => g ∈ U i)).card ≤ (D'.filter (fun q => q.1 ∉ PH ∧ q.2 = g)).card := by
    intro g
    have hrep := replacement_multiplicity hD' PH M hMmin assign hassign_mem hassign_nbhd g
    have hfeq : M.filter (fun i => g ∈ U i) = M.filter (fun i => g ∉ closedNbhdSet G (C i)) := by
      ext i; simp [U]
    rw [hfeq]
    exact hrep
  -- Bound 4a: ∑_{i ∈ M} (U i ∩ WG).card ≤ |D(WG, BH)| + |D(WG, WH)|.
  have hsum_UWG : ∑ i ∈ M, (U i ∩ WG).card ≤
      (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ BH)).card +
      (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ WH)).card := by
    have hswap_sum : ∑ i ∈ M, (U i ∩ WG).card = ∑ g ∈ WG, (M.filter (fun i => g ∈ U i)).card := by
      have h1 : ∀ i ∈ M, (U i ∩ WG).card = ∑ g ∈ WG, if g ∈ U i then 1 else 0 := by
        intro i _
        rw [← Finset.card_filter]; congr 1; ext g; simp [and_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.card_filter]
    rw [hswap_sum]
    have h1 : ∑ g ∈ WG, (M.filter (fun i => g ∈ U i)).card ≤
        ∑ g ∈ WG, (D'.filter (fun q => q.1 ∉ PH ∧ q.2 = g)).card :=
      Finset.sum_le_sum fun g _ => hmult g
    have hdisj : Set.PairwiseDisjoint (WG : Set V) (fun g => D'.filter (fun q => q.1 ∉ PH ∧ q.2 = g)) := by
      intro g₁ _ g₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro q h1 h2; exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
    have hbi : ∑ g ∈ WG, (D'.filter (fun q => q.1 ∉ PH ∧ q.2 = g)).card =
        (D'.filter (fun q => q.1 ∉ PH ∧ q.2 ∈ WG)).card := by
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext q; simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨g, hg, hqD, hq1, rfl⟩; exact ⟨hqD, hq1, hg⟩
      · rintro ⟨hqD, hq1, hq2⟩; exact ⟨q.2, hq2, hqD, hq1, rfl⟩
    have hswap2 : (D'.filter (fun q => q.1 ∉ PH ∧ q.2 ∈ WG)).card =
        (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∉ PH)).card := by
      have heq : D'.filter (fun q => q.1 ∉ PH ∧ q.2 ∈ WG) =
          (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∉ PH)).image Prod.swap := by
        ext ⟨w, g⟩
        simp only [D', mem_filter, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨a, b, hab, rfl, rfl⟩, hw, hg⟩; exact ⟨a, b, ⟨hab, hg, hw⟩, rfl, rfl⟩
        · rintro ⟨a, b, ⟨hab, hg, hw⟩, rfl, rfl⟩; exact ⟨⟨a, b, hab, rfl, rfl⟩, hw, hg⟩
      rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
    have hsplit2 : (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∉ PH)).card =
        (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ BH)).card +
        (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ WH)).card := by
      have hdisj2 : Disjoint (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ BH))
          (D.filter (fun q => q.1 ∈ WG ∧ q.2 ∈ WH)) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).2.2).2 (mem_sdiff.mp (mem_filter.mp h1).2.2).1
      rw [← Finset.card_union_of_disjoint hdisj2]
      congr 1; ext q
      simp only [BH, WH, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
      have hPH_sub : q.2 ∈ PH → q.2 ∈ closedNbhdSet H PH := fun hp =>
        mem_closedNbhdSet.mpr ⟨q.2, hp, self_mem_closedNbhd H q.2⟩
      tauto
    omega
  -- Bound 4b: For each g ∈ WG, #{i ∈ M : g ∈ U i} ≤ |layerG D g|.
  have hmult_layer : ∀ g ∈ WG, (M.filter (fun i => g ∈ U i)).card ≤ (layerG D g).card := by
    intro g _
    have h1 := hmult g
    have h2 : (D'.filter (fun q => q.1 ∉ PH ∧ q.2 = g)).card ≤ (D'.filter (fun q => q.2 = g)).card :=
      Finset.card_le_card (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩)
    have h3 : (D'.filter (fun q => q.2 = g)).card = (layerG D g).card := by
      rw [card_layerG, sliceG]
      have heq : D'.filter (fun q => q.2 = g) = (D.filter (fun p => p.1 ∈ ({g} : Finset V))).image Prod.swap := by
        ext ⟨w, x⟩
        simp only [D', mem_filter, mem_image, mem_singleton, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨a, b, hab, rfl, rfl⟩, rfl⟩; exact ⟨a, b, ⟨hab, rfl⟩, rfl, rfl⟩
        · rintro ⟨a, b, ⟨hab, rfl⟩, rfl, rfl⟩; exact ⟨⟨a, b, hab, rfl, rfl⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
    omega
  exact ⟨M, C_out, U, hM_lb, hM_ub, hdom_i, hsum_Cout, hsum_UWG, hmult_layer⟩

/-! ### 3. Deterministic Finite-Sum 2-Packing Thinning (Sections 6 & 7) -/

/-- A component of the support of a 2-packing function `u : V → ℕ`:
either a double vertex (`u g = 2`), an isolated single (`u g = 1`), or an edge of two adjacent singles. -/
inductive ThinComp (V : Type*) where
  | double (g : V)
  | iso (g : V)
  | edge (g₁ g₂ : V)

/-- Vertices belonging to a thinning component. -/
def ThinComp.verts : ThinComp V → Finset V
  | .double g => {g}
  | .iso g => {g}
  | .edge g₁ g₂ => {g₁, g₂}

/-- Contribution of a thinning component to `u(v)`. -/
def ThinComp.weight (v : V) : ThinComp V → ℕ
  | .double g => if v = g then 2 else 0
  | .iso g => if v = g then 1 else 0
  | .edge g₁ g₂ => (if v = g₁ then 1 else 0) + (if v = g₂ then 1 else 0)

/-- Probability that a single component picks a vertex inside `N[v]`, for parameter `q ∈ (0, 1/2]`. -/
noncomputable def ThinComp.hitProb (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (v : V) : ThinComp V → ℝ
  | .double g => if g ∈ closedNbhd G v then 2 * q else 0
  | .iso g => if g ∈ closedNbhd G v then q else 0
  | .edge g₁ g₂ =>
      (if g₁ ∈ closedNbhd G v then q else 0) + (if g₂ ∈ closedNbhd G v then q else 0)

/-- Deterministic finite-sum expectation operator over independent component choices (`0 ≤ q ≤ 1/2`). -/
noncomputable def evalThin (q : ℝ) : List (ThinComp V) → (Finset V → ℝ) → ℝ
  | [], F => F ∅
  | .double g :: rest, F =>
      (2 * q) * evalThin q rest (fun S => F (insert g S)) +
      (1 - 2 * q) * evalThin q rest F
  | .iso g :: rest, F =>
      q * evalThin q rest (fun S => F (insert g S)) +
      (1 - q) * evalThin q rest F
  | .edge g₁ g₂ :: rest, F =>
      q * evalThin q rest (fun S => F (insert g₁ S)) +
      q * evalThin q rest (fun S => F (insert g₂ S)) +
      (1 - 2 * q) * evalThin q rest F

lemma evalThin_const (q : ℝ) (cs : List (ThinComp V)) (c : ℝ) :
    evalThin q cs (fun _ => c) = c := by
  induction cs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd <;> simp only [evalThin, ih] <;> ring

lemma evalThin_add (q : ℝ) (cs : List (ThinComp V)) (F₁ F₂ : Finset V → ℝ) :
    evalThin q cs (fun S => F₁ S + F₂ S) = evalThin q cs F₁ + evalThin q cs F₂ := by
  induction cs generalizing F₁ F₂ with
  | nil => rfl
  | cons hd tl ih =>
    cases hd <;> simp only [evalThin, ih] <;> ring

lemma evalThin_sub (q : ℝ) (cs : List (ThinComp V)) (F₁ F₂ : Finset V → ℝ) :
    evalThin q cs (fun S => F₁ S - F₂ S) = evalThin q cs F₁ - evalThin q cs F₂ := by
  induction cs generalizing F₁ F₂ with
  | nil => rfl
  | cons hd tl ih =>
    cases hd <;> simp only [evalThin, ih] <;> ring

lemma evalThin_mul_const (q : ℝ) (cs : List (ThinComp V)) (a : ℝ) (F : Finset V → ℝ) :
    evalThin q cs (fun S => a * F S) = a * evalThin q cs F := by
  induction cs generalizing F with
  | nil => rfl
  | cons hd tl ih =>
    cases hd <;> simp only [evalThin, ih] <;> ring

lemma evalThin_sum {ι : Type*} (q : ℝ) (cs : List (ThinComp V))
    (s : Finset ι) (F : ι → Finset V → ℝ) :
    evalThin q cs (fun S => ∑ i ∈ s, F i S) = ∑ i ∈ s, evalThin q cs (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalThin_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [evalThin_add, ih]

lemma evalThin_mono {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (cs : List (ThinComp V)) {F₁ F₂ : Finset V → ℝ}
    (hle : ∀ S : Finset V, (∀ v ∈ S, ∃ c ∈ cs, v ∈ c.verts) → F₁ S ≤ F₂ S) :
    evalThin q cs F₁ ≤ evalThin q cs F₂ := by
  induction cs generalizing F₁ F₂ with
  | nil =>
    exact hle ∅ (fun v hv => absurd hv (notMem_empty v))
  | cons hd tl ih =>
    have h12 : 0 ≤ 1 - 2 * q := by linarith
    have h11 : 0 ≤ 1 - q := by linarith
    cases hd with
    | double g =>
      simp only [evalThin]
      have hA : evalThin q tl (fun S => F₁ (insert g S)) ≤ evalThin q tl (fun S => F₂ (insert g S)) := by
        apply ih; intro S hS; apply hle; intro v hv
        rcases mem_insert.mp hv with hv_eq | hvS
        · exact ⟨.double g, List.mem_cons_self .., by simp [ThinComp.verts, hv_eq]⟩
        · obtain ⟨c, hc, hvc⟩ := hS v hvS; exact ⟨c, List.mem_cons_of_mem _ hc, hvc⟩
      have hB : evalThin q tl F₁ ≤ evalThin q tl F₂ := by
        apply ih; intro S hS; apply hle; intro v hv
        obtain ⟨c, hc, hvc⟩ := hS v hv; exact ⟨c, List.mem_cons_of_mem _ hc, hvc⟩
      nlinarith
    | iso g =>
      simp only [evalThin]
      have hA : evalThin q tl (fun S => F₁ (insert g S)) ≤ evalThin q tl (fun S => F₂ (insert g S)) := by
        apply ih; intro S hS; apply hle; intro v hv
        rcases mem_insert.mp hv with hv_eq | hvS
        · exact ⟨.iso g, List.mem_cons_self .., by simp [ThinComp.verts, hv_eq]⟩
        · obtain ⟨c, hc, hvc⟩ := hS v hvS; exact ⟨c, List.mem_cons_of_mem _ hc, hvc⟩
      have hB : evalThin q tl F₁ ≤ evalThin q tl F₂ := by
        apply ih; intro S hS; apply hle; intro v hv
        obtain ⟨c, hc, hvc⟩ := hS v hv; exact ⟨c, List.mem_cons_of_mem _ hc, hvc⟩
      nlinarith
    | edge g₁ g₂ =>
      simp only [evalThin]
      have hA : evalThin q tl (fun S => F₁ (insert g₁ S)) ≤ evalThin q tl (fun S => F₂ (insert g₁ S)) := by
        apply ih; intro S hS; apply hle; intro v hv
        rcases mem_insert.mp hv with hv_eq | hvS
        · exact ⟨.edge g₁ g₂, List.mem_cons_self .., by simp [ThinComp.verts, hv_eq]⟩
        · obtain ⟨c, hc, hvc⟩ := hS v hvS; exact ⟨c, List.mem_cons_of_mem _ hc, hvc⟩
      have hB : evalThin q tl (fun S => F₁ (insert g₂ S)) ≤ evalThin q tl (fun S => F₂ (insert g₂ S)) := by
        apply ih; intro S hS; apply hle; intro v hv
        rcases mem_insert.mp hv with hv_eq | hvS
        · exact ⟨.edge g₁ g₂, List.mem_cons_self .., by simp [ThinComp.verts, hv_eq]⟩
        · obtain ⟨c, hc, hvc⟩ := hS v hvS; exact ⟨c, List.mem_cons_of_mem _ hc, hvc⟩
      have hC : evalThin q tl F₁ ≤ evalThin q tl F₂ := by
        apply ih; intro S hS; apply hle; intro v hv
        obtain ⟨c, hc, hvc⟩ := hS v hv; exact ⟨c, List.mem_cons_of_mem _ hc, hvc⟩
      nlinarith

/-- Exact product formula for the probability that `v ∉ N[Z]`! -/
lemma evalThin_not_covered
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (v : V) (cs : List (ThinComp V)) :
    evalThin q cs (fun Z => if v ∈ closedNbhdSet G Z then (0 : ℝ) else 1) =
      (cs.map (fun c => 1 - c.hitProb G q v)).prod := by
  induction cs with
  | nil => simp [evalThin, closedNbhdSet]
  | cons hd tl ih =>
    have hins : ∀ (g : V) (S : Finset V),
        (if v ∈ closedNbhdSet G (insert g S) then (0 : ℝ) else 1) =
        (if g ∈ closedNbhd G v then 0 else if v ∈ closedNbhdSet G S then 0 else 1) := by
      intro g S
      by_cases hgv : g ∈ closedNbhd G v
      · have hv_in : v ∈ closedNbhdSet G (insert g S) :=
          mem_closedNbhdSet.mpr ⟨g, mem_insert_self g S, mem_closedNbhd_comm.mp hgv⟩
        rw [if_pos hv_in, if_pos hgv]
      · rw [if_neg hgv]
        by_cases hvS : v ∈ closedNbhdSet G S
        · rcases mem_closedNbhdSet.mp hvS with ⟨s, hs, hvs⟩
          have hv_in : v ∈ closedNbhdSet G (insert g S) :=
            mem_closedNbhdSet.mpr ⟨s, mem_insert_of_mem hs, hvs⟩
          rw [if_pos hv_in, if_pos hvS]
        · have hv_not : v ∉ closedNbhdSet G (insert g S) := by
            intro hmem
            rcases mem_closedNbhdSet.mp hmem with ⟨s, hs, hvs⟩
            rcases mem_insert.mp hs with rfl | hsS
            · exact hgv (mem_closedNbhd_comm.mp hvs)
            · exact hvS (mem_closedNbhdSet.mpr ⟨s, hsS, hvs⟩)
          rw [if_neg hv_not, if_neg hvS]
    cases hd with
    | double g =>
      simp only [evalThin, List.map_cons, List.prod_cons]
      have hhd : (ThinComp.double g).hitProb G q v = if g ∈ closedNbhd G v then 2 * q else 0 := rfl
      rw [hhd]; simp_rw [hins]
      by_cases hgv : g ∈ closedNbhd G v
      · simp only [if_pos hgv, evalThin_const, ih]; ring
      · simp only [if_neg hgv, ih]; ring
    | iso g =>
      simp only [evalThin, List.map_cons, List.prod_cons]
      have hhd : (ThinComp.iso g).hitProb G q v = if g ∈ closedNbhd G v then q else 0 := rfl
      rw [hhd]; simp_rw [hins]
      by_cases hgv : g ∈ closedNbhd G v
      · simp only [if_pos hgv, evalThin_const, ih]; ring
      · simp only [if_neg hgv, ih]; ring
    | edge g₁ g₂ =>
      simp only [evalThin, List.map_cons, List.prod_cons]
      have hhd : (ThinComp.edge g₁ g₂).hitProb G q v =
          (if g₁ ∈ closedNbhd G v then q else 0) + (if g₂ ∈ closedNbhd G v then q else 0) := rfl
      rw [hhd]; simp_rw [hins]
      by_cases h1 : g₁ ∈ closedNbhd G v <;> by_cases h2 : g₂ ∈ closedNbhd G v
      · simp only [if_pos h1, if_pos h2, evalThin_const, ih]; ring
      · simp only [if_pos h1, if_neg h2, evalThin_const, ih]; ring
      · simp only [if_neg h1, if_pos h2, evalThin_const, ih]; ring
      · simp only [if_neg h1, if_neg h2, ih]; ring

/-- Exact vertex membership probability when the components have pairwise-disjoint vertex sets
and no edge component has `g₁ = g₂`. -/
lemma evalThin_mem
    (q : ℝ) (v : V) (cs : List (ThinComp V))
    (hdisj : cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts))
    (hne : ∀ c ∈ cs, ∀ g₁ g₂, c = .edge g₁ g₂ → g₁ ≠ g₂) :
    evalThin q cs (fun Z => if v ∈ Z then (1 : ℝ) else 0) =
      q * ((cs.map (fun c => c.weight v)).sum : ℝ) := by
  induction cs with
  | nil => simp [evalThin]
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hdisj
    have htl_ih := ih hdisj.2 (fun c hc => hne c (List.mem_cons_of_mem _ hc))
    have hnot_in_tl : ∀ x ∈ hd.verts, ∀ c ∈ tl, x ∉ c.verts := fun x hx c hc =>
      Finset.disjoint_left.mp (hdisj.1 c hc) hx
    -- Whenever v ∈ hd.verts, v cannot appear in any S produced by tl!
    have hzero_tl : ∀ x ∈ hd.verts, evalThin q tl (fun S => if x ∈ S then (1 : ℝ) else 0) = 0 := by
      intro x hx
      have htl_x := ih hdisj.2 (fun c hc => hne c (List.mem_cons_of_mem _ hc))
      -- Actually prove directly for x by replacing v with x: wait, use a small helper!
      clear htl_ih htl_x
      have hle : ∀ S : Finset V, (∀ y ∈ S, ∃ c ∈ tl, y ∈ c.verts) → (if x ∈ S then (1 : ℝ) else 0) = 0 := by
        intro S hS
        rw [if_neg]
        intro hxS
        obtain ⟨c, hc, hxc⟩ := hS x hxS
        exact hnot_in_tl x hx c hc hxc
      -- Prove directly by induction on tl without q bounds!
      have hgen : ∀ (l : List (ThinComp V)), (∀ c ∈ l, x ∉ c.verts) →
          evalThin q l (fun S => if x ∈ S then (1 : ℝ) else 0) = 0 := by
        intro l hl
        induction l with
        | nil => simp [evalThin]
        | cons c l' ihl =>
          have hx_c : x ∉ c.verts := hl c (List.mem_cons_self ..)
          have hx_l' : ∀ c' ∈ l', x ∉ c'.verts := fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')
          have ih' := ihl hx_l'
          cases c with
          | double g =>
            have hne' : x ≠ g := by simpa [ThinComp.verts] using hx_c
            simp only [evalThin, mem_insert, hne', false_or, ih']; ring
          | iso g =>
            have hne' : x ≠ g := by simpa [ThinComp.verts] using hx_c
            simp only [evalThin, mem_insert, hne', false_or, ih']; ring
          | edge g₁ g₂ =>
            have hne1 : x ≠ g₁ := fun heq => hx_c (by simp [ThinComp.verts, heq])
            have hne2 : x ≠ g₂ := fun heq => hx_c (by simp [ThinComp.verts, heq])
            simp only [evalThin, mem_insert, hne1, hne2, false_or, ih']; ring
      exact hgen tl (hnot_in_tl x hx)
    cases hd with
    | double g =>
      simp only [evalThin, List.map_cons, List.sum_cons, Nat.cast_add]
      have hhd : (ThinComp.double g).weight v = if v = g then 2 else 0 := rfl
      rw [hhd]
      by_cases hvg : v = g
      · subst hvg
        have htl0 : evalThin q tl (fun S => if v ∈ S then (1 : ℝ) else 0) = 0 :=
          hzero_tl v (by simp [ThinComp.verts])
        have hwt0 : (tl.map (fun c => (c.weight v : ℝ))).sum = 0 := by
          apply List.sum_eq_zero; intro x hx
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          have hnv := hnot_in_tl v (by simp [ThinComp.verts]) c hc
          have hz : c.weight v = 0 := by
            cases c with
            | double a => simp [ThinComp.weight, ThinComp.verts] at hnv ⊢; exact hnv
            | iso a => simp [ThinComp.weight, ThinComp.verts] at hnv ⊢; exact hnv
            | edge a b =>
              have h1 : v ≠ a := fun h => hnv (by simp [ThinComp.verts, h])
              have h2 : v ≠ b := fun h => hnv (by simp [ThinComp.verts, h])
              simp [ThinComp.weight, h1, h2]
          exact_mod_cast hz
        simp only [mem_insert, true_or, ↓reduceIte, evalThin_const, htl0, hwt0, add_zero]
        ring
      · simp only [mem_insert, hvg, false_or, ↓reduceIte, Nat.cast_zero, zero_add, htl_ih]
        ring
    | iso g =>
      simp only [evalThin, List.map_cons, List.sum_cons, Nat.cast_add]
      have hhd : (ThinComp.iso g).weight v = if v = g then 1 else 0 := rfl
      rw [hhd]
      by_cases hvg : v = g
      · subst hvg
        have htl0 : evalThin q tl (fun S => if v ∈ S then (1 : ℝ) else 0) = 0 :=
          hzero_tl v (by simp [ThinComp.verts])
        have hwt0 : (tl.map (fun c => (c.weight v : ℝ))).sum = 0 := by
          apply List.sum_eq_zero; intro x hx
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          have hnv := hnot_in_tl v (by simp [ThinComp.verts]) c hc
          have hz : c.weight v = 0 := by
            cases c with
            | double a => simp [ThinComp.weight, ThinComp.verts] at hnv ⊢; exact hnv
            | iso a => simp [ThinComp.weight, ThinComp.verts] at hnv ⊢; exact hnv
            | edge a b =>
              have h1 : v ≠ a := fun h => hnv (by simp [ThinComp.verts, h])
              have h2 : v ≠ b := fun h => hnv (by simp [ThinComp.verts, h])
              simp [ThinComp.weight, h1, h2]
          exact_mod_cast hz
        simp only [mem_insert, true_or, ↓reduceIte, evalThin_const, htl0, hwt0, add_zero]
        ring
      · simp only [mem_insert, hvg, false_or, ↓reduceIte, Nat.cast_zero, zero_add, htl_ih]
        ring
    | edge g₁ g₂ =>
      have hgne : g₁ ≠ g₂ := hne (.edge g₁ g₂) (List.mem_cons_self ..) g₁ g₂ rfl
      simp only [evalThin, List.map_cons, List.sum_cons, Nat.cast_add]
      have hhd : (ThinComp.edge g₁ g₂).weight v = (if v = g₁ then 1 else 0) + (if v = g₂ then 1 else 0) := rfl
      rw [hhd]
      by_cases hv1 : v = g₁
      · subst hv1
        have htl0 : evalThin q tl (fun S => if v ∈ S then (1 : ℝ) else 0) = 0 :=
          hzero_tl v (by simp [ThinComp.verts])
        have hwt0 : (tl.map (fun c => (c.weight v : ℝ))).sum = 0 := by
          apply List.sum_eq_zero; intro x hx
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          have hnv := hnot_in_tl v (by simp [ThinComp.verts]) c hc
          have hz : c.weight v = 0 := by
            cases c with
            | double a => simp [ThinComp.weight, ThinComp.verts] at hnv ⊢; exact hnv
            | iso a => simp [ThinComp.weight, ThinComp.verts] at hnv ⊢; exact hnv
            | edge a b =>
              have h1 : v ≠ a := fun h => hnv (by simp [ThinComp.verts, h])
              have h2 : v ≠ b := fun h => hnv (by simp [ThinComp.verts, h])
              simp [ThinComp.weight, h1, h2]
          exact_mod_cast hz
        simp only [mem_insert, true_or, hgne, false_or, ↓reduceIte, evalThin_const, htl0, hwt0, add_zero]
        ring
      · by_cases hv2 : v = g₂
        · subst hv2
          have htl0 : evalThin q tl (fun S => if v ∈ S then (1 : ℝ) else 0) = 0 :=
            hzero_tl v (by simp [ThinComp.verts])
          have hwt0 : (tl.map (fun c => (c.weight v : ℝ))).sum = 0 := by
            apply List.sum_eq_zero; intro x hx
            rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
            have hnv := hnot_in_tl v (by simp [ThinComp.verts]) c hc
            have hz : c.weight v = 0 := by
              cases c with
              | double a => simp [ThinComp.weight, ThinComp.verts] at hnv ⊢; exact hnv
              | iso a => simp [ThinComp.weight, ThinComp.verts] at hnv ⊢; exact hnv
              | edge a b =>
                have h1 : v ≠ a := fun h => hnv (by simp [ThinComp.verts, h])
                have h2 : v ≠ b := fun h => hnv (by simp [ThinComp.verts, h])
                simp [ThinComp.weight, h1, h2]
            exact_mod_cast hz
          simp only [mem_insert, true_or, hv1, false_or, ↓reduceIte, evalThin_const, htl0, hwt0,
            zero_add, add_zero]
          ring
        · simp only [mem_insert, hv1, hv2, false_or, ↓reduceIte, Nat.cast_zero, zero_add, htl_ih]
          ring

/-- Every 2-packing function `u : V → ℕ` supported in `U` decomposes into pairwise-disjoint
components (doubles, isolated singles, and disjoint single-edges) whose vertex weights recover `u`
and whose neighborhoods satisfy the sharp coverage bounds! -/
lemma exists_two_packing_decomp
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {u : V → ℕ}
    (hu : IsTwoPackingOn G U u) :
    ∃ cs : List (ThinComp V),
      (∀ c ∈ cs, c.verts ⊆ U) ∧
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts) ∧
      (∀ c ∈ cs, ∀ g₁ g₂, c = .edge g₁ g₂ → g₁ ≠ g₂ ∧ G.Adj g₁ g₂) ∧
      (∀ v : V, (cs.map (fun c => c.weight v)).sum = u v) ∧
      (∀ (q : ℝ) (v : V), 0 ≤ q → q ≤ 1 / 2 →
        1 - 2 * q ≤ (cs.map (fun c => 1 - c.hitProb G q v)).prod) ∧
      (∀ (q : ℝ) (v : V), 0 ≤ q → q ≤ 1 / 2 →
        (2 * q - q ^ 2) * ((∑ g ∈ closedNbhd G v, u g : ℕ) : ℝ) + q ^ 2 * (u v : ℝ) ≤
          2 * (1 - (cs.map (fun c => 1 - c.hitProb G q v)).prod)) := by
  classical
  -- Induct on the support S = {v ∈ U | u v > 0}!
  have hbuild : ∀ (S : Finset V),
      (∀ v ∈ S, v ∈ U ∧ 0 < u v) →
      (∀ v ∈ S, ∀ w ∈ U, 0 < u w → G.Adj v w → w ∈ S) →
      ∃ cs : List (ThinComp V),
        (∀ c ∈ cs, c.verts ⊆ S) ∧
        cs.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts) ∧
        (∀ c ∈ cs, ∀ g₁ g₂, c = .edge g₁ g₂ → g₁ ≠ g₂ ∧ G.Adj g₁ g₂) ∧
        (∀ g, .iso g ∈ cs → ∀ w ∈ S, ¬ G.Adj g w) ∧
        (∀ v : V, (cs.map (fun c => c.weight v)).sum = if v ∈ S then u v else 0) := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      intro hSU hSclosed
      by_cases hne : S.Nonempty
      · obtain ⟨v, hvS⟩ := hne
        have hvU : v ∈ U := (hSU v hvS).1
        have hvpos : 0 < u v := (hSU v hvS).2
        have hvle2 : u v ≤ 2 := by
          have := hu.1 v
          have h1 : u v ≤ ∑ g ∈ closedNbhd G v, u g :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (self_mem_closedNbhd G v)
          omega
        by_cases hv2 : u v = 2
        · -- v is a double: no neighbor w ≠ v can have u w > 0!
          let S' := S.erase v
          have hS'card : S'.card < k := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hvS
          have hS'U : ∀ x ∈ S', x ∈ U ∧ 0 < u x := fun x hx => hSU x (mem_of_mem_erase hx)
          have hS'closed : ∀ x ∈ S', ∀ w ∈ U, 0 < u w → G.Adj x w → w ∈ S' := by
            intro x hx w hwU hwpos hadj
            have hwS : w ∈ S := hSclosed x (mem_of_mem_erase hx) w hwU hwpos hadj
            refine mem_erase.mpr ⟨?_, hwS⟩
            intro hwv; subst hwv
            have hxne : x ≠ w := (mem_erase.mp hx).1
            have hxN : x ∈ closedNbhd G w := mem_closedNbhd.mpr (Or.inr hadj.symm)
            have hsub : ({w, x} : Finset V) ⊆ closedNbhd G w := by
              intro y hy; simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl; exact self_mem_closedNbhd G y; exact hxN
            have hsum := Finset.sum_le_sum_of_subset (f := u) hsub
            rw [Finset.sum_pair hxne.symm] at hsum
            have hxpos : 0 < u x := (hSU x (mem_of_mem_erase hx)).2
            have hle := hu.1 w
            omega
          obtain ⟨cs', hcs'sub, hcs'disj, hcs'edge, hcs'iso, hcs'wt⟩ := ih S'.card hS'card S' rfl hS'U hS'closed
          refine ⟨.double v :: cs', ?_, ?_, ?_, ?_, ?_⟩
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
            · simp [ThinComp.verts, hvS]
            · exact (hcs'sub c hc').trans (erase_subset v S)
          · rw [List.pairwise_cons]
            refine ⟨fun c hc => ?_, hcs'disj⟩
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have hxv : x = v := by simpa [ThinComp.verts] using hx1
            subst hxv; exact (mem_erase.mp (hcs'sub c hc hx2)).1 rfl
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
            · intro _ _ h; cases h
            · exact hcs'edge c hc'
          · intro g hg w hwS hadj
            rcases List.mem_cons.mp hg with h | hg'
            · cases h
            · by_cases hwv : w = v
              · subst hwv
                have hgS' : g ∈ S' := hcs'sub (.iso g) hg' (by simp [ThinComp.verts])
                have hgne : g ≠ w := (mem_erase.mp hgS').1
                have hgpos : 0 < u g := (hSU g (mem_of_mem_erase hgS')).2
                have hsub : ({w, g} : Finset V) ⊆ closedNbhd G w := by
                  intro y hy; simp only [mem_insert, mem_singleton] at hy
                  rcases hy with rfl | rfl; exact self_mem_closedNbhd G y; exact mem_closedNbhd.mpr (Or.inr hadj.symm)
                have hsum := Finset.sum_le_sum_of_subset (f := u) hsub
                rw [Finset.sum_pair hgne.symm] at hsum
                have hle := hu.1 w; omega
              · exact hcs'iso g hg' w (mem_erase.mpr ⟨hwv, hwS⟩) hadj
          · intro x
            rw [List.map_cons, List.sum_cons, hcs'wt x]
            have hhd : (ThinComp.double v).weight x = if x = v then 2 else 0 := rfl
            rw [hhd]
            by_cases hxv : x = v
            · subst hxv; simp [S', hvS, hv2]
            · simp [S', hxv]
        · -- u v = 1! Check if v has an adjacent neighbor w ∈ S!
          have hv1 : u v = 1 := by omega
          by_cases hadj_ex : ∃ w ∈ S, G.Adj v w
          · obtain ⟨w, hwS, hvw⟩ := hadj_ex
            have hne_vw : v ≠ w := fun heq => G.loopless.irrefl v (heq ▸ hvw)
            have hwpos : 0 < u w := (hSU w hwS).2
            have hw1 : u w = 1 := by
              have hsub : ({v, w} : Finset V) ⊆ closedNbhd G v := by
                intro y hy; simp only [mem_insert, mem_singleton] at hy
                rcases hy with rfl | rfl; exact self_mem_closedNbhd G y; exact mem_closedNbhd.mpr (Or.inr hvw)
              have hsum := Finset.sum_le_sum_of_subset (f := u) hsub
              rw [Finset.sum_pair hne_vw] at hsum
              have hle := hu.1 v; omega
            -- Neither v nor w can have ANY other neighbor x ∈ U with u x > 0!
            let S' := (S.erase v).erase w
            have hS'card : S'.card < k := by
              rw [← hcard]
              exact (Finset.card_erase_le).trans_lt (Finset.card_erase_lt_of_mem hvS)
            have hS'U : ∀ x ∈ S', x ∈ U ∧ 0 < u x := fun x hx =>
              hSU x (mem_of_mem_erase (mem_of_mem_erase hx))
            have hS'closed : ∀ x ∈ S', ∀ z ∈ U, 0 < u z → G.Adj x z → z ∈ S' := by
              intro x hx z hzU hzpos hxz
              have hxS : x ∈ S := mem_of_mem_erase (mem_of_mem_erase hx)
              have hxne_w : x ≠ w := (mem_erase.mp hx).1
              have hxne_v : x ≠ v := (mem_erase.mp (mem_erase.mp hx).2).1
              have hzS : z ∈ S := hSclosed x hxS z hzU hzpos hxz
              refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hzS⟩⟩
              · intro hzw; subst hzw
                have hsub : ({z, v, x} : Finset V) ⊆ closedNbhd G z := by
                  intro y hy; simp only [mem_insert, mem_singleton] at hy
                  rcases hy with rfl | rfl | rfl
                  · exact self_mem_closedNbhd G y
                  · exact mem_closedNbhd.mpr (Or.inr hvw.symm)
                  · exact mem_closedNbhd.mpr (Or.inr hxz.symm)
                have hsum := Finset.sum_le_sum_of_subset (f := u) hsub
                have hzv : z ≠ v := hne_vw.symm
                have hzx : z ≠ x := hxne_w.symm
                have hvx : v ≠ x := hxne_v.symm
                rw [Finset.sum_insert (by simp [hzv, hzx]), Finset.sum_pair hvx] at hsum
                have hxpos : 0 < u x := (hSU x hxS).2
                have hle := hu.1 z; omega
              · intro hzv; subst hzv
                have hsub : ({z, w, x} : Finset V) ⊆ closedNbhd G z := by
                  intro y hy; simp only [mem_insert, mem_singleton] at hy
                  rcases hy with rfl | rfl | rfl
                  · exact self_mem_closedNbhd G y
                  · exact mem_closedNbhd.mpr (Or.inr hvw)
                  · exact mem_closedNbhd.mpr (Or.inr hxz.symm)
                have hsum := Finset.sum_le_sum_of_subset (f := u) hsub
                have hzw : z ≠ w := hne_vw
                have hzx : z ≠ x := hxne_v.symm
                have hwx : w ≠ x := hxne_w.symm
                rw [Finset.sum_insert (by simp [hzw, hzx]), Finset.sum_pair hwx] at hsum
                have hxpos : 0 < u x := (hSU x hxS).2
                have hle := hu.1 z; omega
            obtain ⟨cs', hcs'sub, hcs'disj, hcs'edge, hcs'iso, hcs'wt⟩ := ih S'.card hS'card S' rfl hS'U hS'closed
            refine ⟨.edge v w :: cs', ?_, ?_, ?_, ?_, ?_⟩
            · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
              · intro x hx; simp only [ThinComp.verts, mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              · exact (hcs'sub c hc').trans ((erase_subset w _).trans (erase_subset v S))
            · rw [List.pairwise_cons]
              refine ⟨fun c hc => ?_, hcs'disj⟩
              rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [ThinComp.verts, mem_insert, mem_singleton] at hx1
              rcases hx1 with rfl | rfl
              · exact (mem_erase.mp (mem_erase.mp (hcs'sub c hc hx2)).2).1 rfl
              · exact (mem_erase.mp (hcs'sub c hc hx2)).1 rfl
            · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
              · intro g₁ g₂ heq; cases heq; exact ⟨hne_vw, hvw⟩
              · exact hcs'edge c hc'
            · intro g hg z hzS hadj
              rcases List.mem_cons.mp hg with h | hg'
              · cases h
              · have hgS' : g ∈ S' := hcs'sub (.iso g) hg' (by simp [ThinComp.verts])
                have hzS' : z ∈ S' := hS'closed g hgS' z (hSU z hzS).1 (hSU z hzS).2 hadj
                exact hcs'iso g hg' z hzS' hadj
            · intro x
              rw [List.map_cons, List.sum_cons, hcs'wt x]
              have hhd : (ThinComp.edge v w).weight x = (if x = v then 1 else 0) + (if x = w then 1 else 0) := rfl
              rw [hhd]
              by_cases hxv : x = v
              · subst hxv; simp [S', hvS, hv1, hne_vw]
              · by_cases hxw : x = w
                · subst hxw; simp [S', hwS, hw1, hne_vw.symm]
                · simp [S', hxv, hxw]
          · -- v is an isolated single!
            let S' := S.erase v
            have hS'card : S'.card < k := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hvS
            have hS'U : ∀ x ∈ S', x ∈ U ∧ 0 < u x := fun x hx => hSU x (mem_of_mem_erase hx)
            have hS'closed : ∀ x ∈ S', ∀ z ∈ U, 0 < u z → G.Adj x z → z ∈ S' := by
              intro x hx z hzU hzpos hxz
              have hxS : x ∈ S := mem_of_mem_erase hx
              have hzS : z ∈ S := hSclosed x hxS z hzU hzpos hxz
              refine mem_erase.mpr ⟨?_, hzS⟩
              intro hzv; subst hzv
              exact hadj_ex ⟨x, hxS, hxz.symm⟩
            obtain ⟨cs', hcs'sub, hcs'disj, hcs'edge, hcs'iso, hcs'wt⟩ := ih S'.card hS'card S' rfl hS'U hS'closed
            refine ⟨.iso v :: cs', ?_, ?_, ?_, ?_, ?_⟩
            · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
              · simp [ThinComp.verts, hvS]
              · exact (hcs'sub c hc').trans (erase_subset v S)
            · rw [List.pairwise_cons]
              refine ⟨fun c hc => ?_, hcs'disj⟩
              rw [Finset.disjoint_left]; intro x hx1 hx2
              have hxv : x = v := by simpa [ThinComp.verts] using hx1
              subst hxv; exact (mem_erase.mp (hcs'sub c hc hx2)).1 rfl
            · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
              · intro _ _ h; cases h
              · exact hcs'edge c hc'
            · intro g hg z hzS hadj
              rcases List.mem_cons.mp hg with h | hg'
              · cases h; exact hadj_ex ⟨z, hzS, hadj⟩
              · have hgS' : g ∈ S' := hcs'sub (.iso g) hg' (by simp [ThinComp.verts])
                have hzS' : z ∈ S' := hS'closed g hgS' z (hSU z hzS).1 (hSU z hzS).2 hadj
                exact hcs'iso g hg' z hzS' hadj
            · intro x
              rw [List.map_cons, List.sum_cons, hcs'wt x]
              have hhd : (ThinComp.iso v).weight x = if x = v then 1 else 0 := rfl
              rw [hhd]
              by_cases hxv : x = v
              · subst hxv; simp [S', hvS, hv1]
              · simp [S', hxv]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
        exact ⟨[], by simp, List.Pairwise.nil, by simp, by simp, by simp⟩
  -- Apply hbuild to supp = U.filter (fun v => 0 < u v)!
  let supp := U.filter (fun v => 0 < u v)
  obtain ⟨cs, hcs_sub, hcs_disj, hcs_edge, hcs_iso, hcs_wt⟩ :=
    hbuild supp (fun v hv => mem_filter.mp hv) (fun v _ w hwU hwpos _ => mem_filter.mpr ⟨hwU, hwpos⟩)
  have hwt_u : ∀ v : V, (cs.map (fun c => c.weight v)).sum = u v := by
    intro v
    rw [hcs_wt v]
    by_cases hv : v ∈ supp
    · rw [if_pos hv]
    · rw [if_neg hv]
      by_cases hvU : v ∈ U
      · have hnot : ¬ (0 < u v) := fun h => hv (mem_filter.mpr ⟨hvU, h⟩)
        omega
      · exact (hu.2 v hvU).symm
  -- Helper: each component's hitProb equals q * (sum of its weights on N[v])!
  have hhit_eq : ∀ (q : ℝ) (v : V) (c : ThinComp V),
      (∀ g₁ g₂, c = .edge g₁ g₂ → g₁ ≠ g₂) →
      c.hitProb G q v = q * ((∑ g ∈ closedNbhd G v, c.weight g : ℕ) : ℝ) := by
    intro q v c hcne
    cases c with
    | double a =>
      simp only [ThinComp.hitProb, ThinComp.weight]
      have hsum : ∑ g ∈ closedNbhd G v, (if g = a then 2 else 0) = if a ∈ closedNbhd G v then 2 else 0 := by
        by_cases ha : a ∈ closedNbhd G v
        · rw [if_pos ha, Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [hba]
          · intro h; exact absurd ha h
        · rw [if_neg ha]; apply Finset.sum_eq_zero; intro b hb
          have hba : b ≠ a := fun h => ha (h ▸ hb)
          simp [hba]
      rw [hsum]; split_ifs <;> push_cast <;> ring
    | iso a =>
      simp only [ThinComp.hitProb, ThinComp.weight]
      have hsum : ∑ g ∈ closedNbhd G v, (if g = a then 1 else 0) = if a ∈ closedNbhd G v then 1 else 0 := by
        by_cases ha : a ∈ closedNbhd G v
        · rw [if_pos ha, Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [hba]
          · intro h; exact absurd ha h
        · rw [if_neg ha]; apply Finset.sum_eq_zero; intro b hb
          have hba : b ≠ a := fun h => ha (h ▸ hb)
          simp [hba]
      rw [hsum]; split_ifs <;> push_cast <;> ring
    | edge a b =>
      simp only [ThinComp.hitProb, ThinComp.weight, Finset.sum_add_distrib]
      have hsum1 : ∑ g ∈ closedNbhd G v, (if g = a then 1 else 0) = if a ∈ closedNbhd G v then 1 else 0 := by
        by_cases ha : a ∈ closedNbhd G v
        · rw [if_pos ha, Finset.sum_eq_single a]
          · simp
          · intro x _ hxa; simp [hxa]
          · intro h; exact absurd ha h
        · rw [if_neg ha]; apply Finset.sum_eq_zero; intro x hx
          have hxa : x ≠ a := fun h => ha (h ▸ hx)
          simp [hxa]
      have hsum2 : ∑ g ∈ closedNbhd G v, (if g = b then 1 else 0) = if b ∈ closedNbhd G v then 1 else 0 := by
        by_cases hb : b ∈ closedNbhd G v
        · rw [if_pos hb, Finset.sum_eq_single b]
          · simp
          · intro x _ hxb; simp [hxb]
          · intro h; exact absurd hb h
        · rw [if_neg hb]; apply Finset.sum_eq_zero; intro x hx
          have hxb : x ≠ b := fun h => hb (h ▸ hx)
          simp [hxb]
      rw [hsum1, hsum2]
      by_cases ha : a ∈ closedNbhd G v <;> by_cases hb : b ∈ closedNbhd G v <;>
        simp [ha, hb] <;> ring
  -- Helper: algebraic product bound! For any list of reals p_i ∈ [0, 1] with ∑ p_i = S:
  -- 1 - ∏ (1 - p_i) ≥ S - (S^2 - ∑ p_i^2) / 2!
  -- Even simpler: here each hitProb is 0, q, or 2q, and their sum is q * μ ≤ 2q!
  -- We prove the exact bound (2q - q^2)*μ + q^2*u(v) ≤ 2*(1 - ∏(1 - hitProb)) directly by cases on μ ∈ {0, 1, 2}!
  have hcov_bound : ∀ (q : ℝ) (v : V), 0 ≤ q → q ≤ 1 / 2 →
      (2 * q - q ^ 2) * ((∑ g ∈ closedNbhd G v, u g : ℕ) : ℝ) + q ^ 2 * (u v : ℝ) ≤
        2 * (1 - (cs.map (fun c => 1 - c.hitProb G q v)).prod) := by
    intro q v hq0 hq1
    -- Define the integer contribution m(c) = ∑_{g ∈ N[v]} c.weight g so hitProb = q * m(c) and ∑ m(c) = μ!
    let m (c : ThinComp V) : ℕ := ∑ g ∈ closedNbhd G v, c.weight g
    have hm_sum : (cs.map m).sum = ∑ g ∈ closedNbhd G v, u g := by
      have h1 : ∀ l : List (ThinComp V),
          (l.map (fun c => ∑ g ∈ closedNbhd G v, c.weight g)).sum =
          ∑ g ∈ closedNbhd G v, (l.map (fun c => c.weight g)).sum := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ihl => simp [ihl, Finset.sum_add_distrib]
      rw [h1 cs]
      exact Finset.sum_congr rfl fun g _ => hwt_u g
    have hprod_eq : (cs.map (fun c => 1 - c.hitProb G q v)).prod =
        (cs.map (fun c => 1 - q * (m c : ℝ))).prod := by
      congr 1; apply List.map_congr_left
      intro c hc; rw [hhit_eq q v c (fun g₁ g₂ h => (hcs_edge c hc g₁ g₂ h).1)]
    rw [hprod_eq]
    set μ := ∑ g ∈ closedNbhd G v, u g
    have hμ_le2 : μ ≤ 2 := hu.1 v
    have huv_le : u v ≤ μ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (self_mem_closedNbhd G v)
    -- General product lemma for nonnegative integers ms with sum ≤ 2:
    have hprod_le_gen : ∀ (l : List ℕ), l.sum ≤ 2 →
        (l.map (fun (k : ℕ) => (1 : ℝ) - q * (k : ℝ))).prod ≤
          if l.sum = 0 then 1
          else if l.sum = 1 then 1 - q
          else if (∃ k ∈ l, k = 2) then 1 - 2 * q
          else (1 - q) ^ 2 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ihl =>
        intro hsum
        simp only [List.sum_cons] at hsum
        have htl_sum : tl.sum ≤ 2 := by omega
        have htl := ihl htl_sum
        simp only [List.map_cons, List.prod_cons]
        have h1q : 0 ≤ 1 - q := by linarith
        have h12q : 0 ≤ 1 - 2 * q := by linarith
        by_cases ha0 : a = 0
        · subst ha0
          have h1 : (1 - q * ((0 : ℕ) : ℝ)) = 1 := by simp
          rw [h1, one_mul]
          have hsum_eq : 0 + tl.sum = tl.sum := zero_add _
          have hex_eq : (∃ k ∈ (0 :: tl), k = 2) ↔ (∃ k ∈ tl, k = 2) := by
            constructor
            · rintro ⟨k, hk, rfl⟩
              rcases List.mem_cons.mp hk with h | hk'
              · omega
              · exact ⟨2, hk', rfl⟩
            · rintro ⟨k, hk, rfl⟩; exact ⟨2, List.mem_cons_of_mem _ hk, rfl⟩
          simp only [List.sum_cons, hsum_eq, hex_eq]
          exact htl
        · by_cases ha2 : a = 2
          · subst ha2
            have htl0 : tl.sum = 0 := by omega
            rw [if_pos htl0] at htl
            have hsum2 : (2 :: tl).sum = 2 := by simp [htl0]
            have hex2 : ∃ k ∈ (2 :: tl), k = 2 := ⟨2, List.mem_cons_self .., rfl⟩
            simp only [hsum2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hex2]
            have h2q : 1 - q * ((2 : ℕ) : ℝ) = 1 - 2 * q := by push_cast; ring
            rw [h2q]
            nlinarith
          · have ha1 : a = 1 := by omega
            subst ha1
            have h1q_eq : 1 - q * ((1 : ℕ) : ℝ) = 1 - q := by push_cast; ring
            rw [h1q_eq]
            by_cases htl0 : tl.sum = 0
            · rw [if_pos htl0] at htl
              have hsum1 : (1 :: tl).sum = 1 := by simp [htl0]
              simp only [hsum1, one_ne_zero, ↓reduceIte]
              nlinarith
            · have htl1 : tl.sum = 1 := by omega
              rw [if_neg htl0, if_pos htl1] at htl
              have hsum2 : (1 :: tl).sum = 2 := by simp [htl1]
              have hno2 : ¬ (∃ k ∈ (1 :: tl), k = 2) := by
                rintro ⟨k, hk, rfl⟩
                rcases List.mem_cons.mp hk with h | hk'
                · omega
                · have hle := List.le_sum_of_mem hk'; omega
              simp only [hsum2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hno2]
              nlinarith
    have hprod_le := hprod_le_gen (cs.map m) (by rw [hm_sum]; exact hμ_le2)
    rw [List.map_map] at hprod_le
    change (cs.map (fun c => 1 - q * (m c : ℝ))).prod ≤ _ at hprod_le
    rw [hm_sum] at hprod_le
    by_cases hμ0 : μ = 0
    · have huv0 : u v = 0 := by omega
      rw [if_pos hμ0] at hprod_le
      rw [hμ0, huv0]; simp only [Nat.cast_zero, mul_zero, add_zero]; linarith
    · by_cases hμ1 : μ = 1
      · rw [if_neg hμ0, if_pos hμ1] at hprod_le
        rw [hμ1]; push_cast
        have huv_r : (u v : ℝ) ≤ 1 := by exact_mod_cast (show u v ≤ 1 by omega)
        nlinarith [sq_nonneg q]
      · have hμ2 : μ = 2 := by omega
        rw [if_neg hμ0, if_neg hμ1] at hprod_le
        by_cases huv0 : u v = 0
        · -- Even if prod ≤ (1 - q)^2 (worst case, since 1 - 2q ≤ (1 - q)^2), we get 2(1 - (1 - q)^2) = 2(2q - q^2)!
          have hworst : (cs.map (fun c => 1 - q * (m c : ℝ))).prod ≤ (1 - q) ^ 2 := by
            split_ifs at hprod_le
            · nlinarith [sq_nonneg q]
            · exact hprod_le
          rw [hμ2, huv0]; push_cast; nlinarith
        · -- u v ≥ 1 AND μ = 2! Show there MUST exist c ∈ cs with m c = 2!
          have hex2 : ∃ k ∈ cs.map m, k = 2 := by
            -- Since u v > 0 and (cs.map weight v).sum = u v, some c ∈ cs has c.weight v > 0!
            have hne_wt : ∃ c ∈ cs, 0 < c.weight v := by
              by_contra hnone
              push Not at hnone
              have h0 : (cs.map (fun c => c.weight v)).sum = 0 := by
                apply List.sum_eq_zero; intro x hx
                rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
                have := hnone c hc; omega
              rw [hwt_u v] at h0; omega
            obtain ⟨c, hc, hcpos⟩ := hne_wt
            refine ⟨m c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
            cases hc_eq : c with
            | double g =>
              subst hc_eq
              have hvg : v = g := by
                by_contra hne; simp [ThinComp.weight, hne] at hcpos
              subst hvg
              dsimp only [m]
              have hmem : v ∈ closedNbhd G v := self_mem_closedNbhd G v
              have h2 : 2 ≤ m (.double v) := by
                dsimp only [m]
                calc 2 = (ThinComp.double v).weight v := by simp [ThinComp.weight]
                  _ ≤ ∑ x ∈ closedNbhd G v, (ThinComp.double v).weight x :=
                    Finset.single_le_sum (f := fun x => (ThinComp.double v).weight x) (fun _ _ => Nat.zero_le _) hmem
              have hle : m (.double v) ≤ μ := by
                rw [← hm_sum]; exact List.le_sum_of_mem (List.mem_map.mpr ⟨.double v, hc, rfl⟩)
              dsimp only [m] at h2 hle ⊢
              omega
            | edge g₁ g₂ =>
              subst hc_eq
              obtain ⟨hgne, hadj⟩ := hcs_edge (.edge g₁ g₂) hc g₁ g₂ rfl
              have hv_eq : v = g₁ ∨ v = g₂ := by
                by_contra hnot; push Not at hnot
                simp [ThinComp.weight, hnot.1, hnot.2] at hcpos
              have h1 : g₁ ∈ closedNbhd G v := by
                rcases hv_eq with h | h
                · rw [h]; exact self_mem_closedNbhd G g₁
                · rw [h]; exact mem_closedNbhd.mpr (Or.inr hadj.symm)
              have h2 : g₂ ∈ closedNbhd G v := by
                rcases hv_eq with h | h
                · rw [h]; exact mem_closedNbhd.mpr (Or.inr hadj)
                · rw [h]; exact self_mem_closedNbhd G g₂
              have hsub : ({g₁, g₂} : Finset V) ⊆ closedNbhd G v := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl; exact h1; exact h2
              have hsum2 : 2 ≤ m (.edge g₁ g₂) := by
                dsimp only [m]
                have h := Finset.sum_le_sum_of_subset (f := (ThinComp.edge g₁ g₂).weight) hsub
                rw [Finset.sum_pair hgne] at h
                simp [ThinComp.weight, hgne, hgne.symm] at h
                exact h
              have hle : m (.edge g₁ g₂) ≤ μ := by
                rw [← hm_sum]; exact List.le_sum_of_mem (List.mem_map.mpr ⟨.edge g₁ g₂, hc, rfl⟩)
              omega
            | iso g =>
              subst hc_eq
              have hvg : v = g := by
                by_contra hne; simp [ThinComp.weight, hne] at hcpos
              subst hvg
              -- Impossible for iso v to have μ = 2! Because μ = 2 and u v = 1 means some w ∈ N(v) has u w > 0,
              -- so G.Adj v w, contradicting that v was extracted as iso v!
              exfalso
              have huv1 : u v = 1 := by
                have hsum1 : ∀ l : List (ThinComp V), l.Pairwise (fun c₁ c₂ => Disjoint c₁.verts c₂.verts) →
                    .iso v ∈ l → (l.map (fun c => c.weight v)).sum = 1 := by
                  intro l
                  induction l with
                  | nil => intro _ h; cases h
                  | cons a l' ihl =>
                    intro hpw hmem
                    rw [List.pairwise_cons] at hpw
                    rcases List.mem_cons.mp hmem with rfl | hmem'
                    · rw [List.map_cons, List.sum_cons]
                      have hhd : (ThinComp.iso v).weight v = 1 := by simp [ThinComp.weight]
                      have h0 : (l'.map (fun c => c.weight v)).sum = 0 := by
                        apply List.sum_eq_zero; intro x hx
                        rcases List.mem_map.mp hx with ⟨c', hc', rfl⟩
                        have hnv : v ∉ c'.verts :=
                          Finset.disjoint_left.mp (hpw.1 c' hc') (by simp [ThinComp.verts])
                        cases c' with
                        | double a => simp [ThinComp.weight, ThinComp.verts] at hnv ⊢; exact hnv
                        | iso a => simp [ThinComp.weight, ThinComp.verts] at hnv ⊢; exact hnv
                        | edge a b =>
                          have ha : v ≠ a := fun h => hnv (by simp [ThinComp.verts, h])
                          have hb : v ≠ b := fun h => hnv (by simp [ThinComp.verts, h])
                          simp [ThinComp.weight, ha, hb]
                      rw [hhd, h0]
                    · have ha0 : a.weight v = 0 := by
                        have hnv : v ∉ a.verts :=
                          Finset.disjoint_right.mp (hpw.1 (.iso v) hmem') (by simp [ThinComp.verts])
                        cases a with
                        | double b => simp [ThinComp.weight, ThinComp.verts] at hnv ⊢; exact hnv
                        | iso b => simp [ThinComp.weight, ThinComp.verts] at hnv ⊢; exact hnv
                        | edge b₁ b₂ =>
                          have hb1 : v ≠ b₁ := fun h => hnv (by simp [ThinComp.verts, h])
                          have hb2 : v ≠ b₂ := fun h => hnv (by simp [ThinComp.verts, h])
                          simp [ThinComp.weight, hb1, hb2]
                      rw [List.map_cons, List.sum_cons, ha0, zero_add]
                      exact ihl hpw.2 hmem'
                have := hsum1 cs hcs_disj hc
                rw [hwt_u v] at this; exact this
              -- Since μ = 2 and u v = 1, every w ∈ N[v] \ {v} has u w = 0 by hcs_iso!
              have hall0 : ∀ w ∈ closedNbhd G v, w ≠ v → u w = 0 := by
                intro w hw hne
                by_contra hpos
                have hwpos : 0 < u w := Nat.pos_of_ne_zero hpos
                have hwU : w ∈ U := by
                  by_contra hnotU; exact hpos (hu.2 w hnotU)
                have hwsupp : w ∈ supp := mem_filter.mpr ⟨hwU, hwpos⟩
                have hadj : G.Adj v w := by
                  rcases mem_closedNbhd.mp hw with rfl | h
                  · exact absurd rfl hne
                  · exact h
                exact hcs_iso v hc w hwsupp hadj
              have hμ_eq : μ = u v := by
                dsimp only [μ]
                rw [Finset.sum_eq_single v]
                · intro w hw hne; exact hall0 w hw hne
                · intro hnot; exact absurd (self_mem_closedNbhd G v) hnot
              omega
          rw [if_pos hex2] at hprod_le
          rw [hμ2]; push_cast
          have huv_r : (u v : ℝ) ≤ 2 := by exact_mod_cast (show u v ≤ 2 by omega)
          nlinarith [sq_nonneg q]
  -- Also lower bound the non-coverage probability ∏(1 - hitProb) ≥ 1 - 2*q (union bound)!
  have hnoncov_lb : ∀ (q : ℝ) (v : V), 0 ≤ q → q ≤ 1 / 2 →
      1 - 2 * q ≤ (cs.map (fun c => 1 - c.hitProb G q v)).prod := by
    intro q v hq0 hq1
    let m (c : ThinComp V) : ℕ := ∑ g ∈ closedNbhd G v, c.weight g
    have hm_sum : (cs.map m).sum = ∑ g ∈ closedNbhd G v, u g := by
      have h1 : ∀ l : List (ThinComp V),
          (l.map (fun c => ∑ g ∈ closedNbhd G v, c.weight g)).sum =
          ∑ g ∈ closedNbhd G v, (l.map (fun c => c.weight g)).sum := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ihl => simp [ihl, Finset.sum_add_distrib]
      rw [h1 cs]
      exact Finset.sum_congr rfl fun g _ => hwt_u g
    have hprod_eq : (cs.map (fun c => 1 - c.hitProb G q v)).prod =
        (cs.map (fun c => (1 : ℝ) - q * (m c : ℝ))).prod := by
      congr 1; apply List.map_congr_left
      intro c hc; rw [hhit_eq q v c (fun g₁ g₂ h => (hcs_edge c hc g₁ g₂ h).1)]
    rw [hprod_eq]
    have hbernoulli : ∀ l : List ℕ, l.sum ≤ 2 →
        1 - q * (l.sum : ℝ) ≤ (l.map (fun (k : ℕ) => (1 : ℝ) - q * (k : ℝ))).prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ihl =>
        intro hsum
        simp only [List.sum_cons, Nat.cast_add, List.map_cons, List.prod_cons] at hsum ⊢
        have htl := ihl (by omega)
        have ha_le : (a : ℝ) ≤ 2 := by exact_mod_cast (show a ≤ 2 by omega)
        have h1qa : 0 ≤ 1 - q * (a : ℝ) := by nlinarith
        have hnn : 0 ≤ q ^ 2 * (a : ℝ) * (tl.sum : ℝ) := by positivity
        nlinarith
    have h1 := hbernoulli (cs.map m) (by rw [hm_sum]; exact hu.1 v)
    rw [List.map_map] at h1
    change 1 - q * ((cs.map m).sum : ℝ) ≤ (cs.map (fun c => (1 : ℝ) - q * (m c : ℝ))).prod at h1
    have hmu2 : ((cs.map m).sum : ℝ) ≤ 2 := by rw [hm_sum]; exact_mod_cast hu.1 v
    nlinarith
  exact ⟨cs, fun c hc => (hcs_sub c hc).trans (filter_subset _ U), hcs_disj, hcs_edge, hwt_u,
    hnoncov_lb, hcov_bound⟩

end Thinning

end Vizing
