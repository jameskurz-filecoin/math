module

public import StsE2E.ColoredSwitchConcentration

/-!
# Root-Triangle Variance, Two-Anchor Expectation, and Dense-Regime Ratio (`StsE2E.DenseRatioAndTriangles`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Complete Lean 4.37.0 formalization of Paper 18 v2 Appendix A.2 (`app:triangles`) and Section 4
Proposition 4.2 (`prop:dense-ratio`):
- Exact double-counting bijection `(i + 1) a_{i+1} = a_i E[tr A^3] / 6` (`exact_level_double_counting`)
  and nonemptiness propagation (`packingLevel_succ_nonempty_of_traceA3_pos`).
- Two-anchor path-flip fibre-averaging identity (`unifExp_eq_pathFlipAvg`) and Rademacher
  orthogonality (`rademacher_sum_single`, `rademacher_sum_pair`).
- **Proposition A.10 (`prop_A10_tau_var`):** Root-triangle variance
  `E[N⁻¹ ∑_x (τ_x - τ̄)^2] ≤ cTauVarConst * (h^2 + h^3 p^2)` across the entire range
  `h ≥ 1`, `kDegConst √(h log N) ≤ h`.
- **Proposition A.11 (`prop_A11_two_anchor_tr`):** Two-anchor triangle expectation
  `|E[tr A^3] - N (N - 1) (N - 2) p^3| ≤ cTwoAnchorConst * N * h`.
- **Proposition 4.2 (`prop_4_2_dense_ratio`):** Dense-regime consecutive level ratio
  `|q_i - 1| ≤ cDenseRatioConst / N` and nonemptiness propagation `a_i > 0 → a_{i+1} > 0`
  for all `p ≥ 1/10`.
-/

@[expose] public section

namespace StsE2E

open Finset BigOperators Matrix

/-! ### Part 1: Leave Adjacency, Root Triangles, and Exact Double-Counting -/

/-- `{0, 1}`-valued leave adjacency matrix for an ordinary packing `P : PackingLevel N i`. -/
def leaveAdj {N i : ℕ} (P : PackingLevel N i) (u v : Fin N) : ℝ :=
  if (leaveGraph N P.1).Adj u v then 1 else 0

lemma leaveAdj_eq_leaveAdjMat {N i : ℕ} (P : PackingLevel N i) (u v : Fin N) :
    leaveAdj P u v = leaveAdjMat ((packingLevelEquivColoredZero N i) P) u v := by
  simp [leaveAdj, leaveAdjMat, graphAdjMat, coloredLeaveGraph, packingLevelEquivColoredZero]

lemma leaveAdj_symm {N i : ℕ} (P : PackingLevel N i) (u v : Fin N) :
    leaveAdj P u v = leaveAdj P v u := by
  rw [leaveAdj_eq_leaveAdjMat, leaveAdj_eq_leaveAdjMat, leaveAdjMat_symm]

lemma leaveAdj_diag {N i : ℕ} (P : PackingLevel N i) (u : Fin N) :
    leaveAdj P u u = 0 := by
  simp [leaveAdj]

lemma leaveAdj_zero_or_one {N i : ℕ} (P : PackingLevel N i) (u v : Fin N) :
    leaveAdj P u v = 0 ∨ leaveAdj P u v = 1 := by
  unfold leaveAdj; split_ifs <;> simp

lemma leaveAdj_nonneg {N i : ℕ} (P : PackingLevel N i) (u v : Fin N) :
    0 ≤ leaveAdj P u v := by
  rcases leaveAdj_zero_or_one P u v with h | h
  · rw [h]
  · rw [h]; norm_num

lemma leaveAdj_le_one {N i : ℕ} (P : PackingLevel N i) (u v : Fin N) :
    leaveAdj P u v ≤ 1 := by
  rcases leaveAdj_zero_or_one P u v with h | h
  · rw [h]; norm_num
  · rw [h]

lemma leaveAdj_row_sum {N i : ℕ} (P : PackingLevel N i) (u : Fin N) :
    ∑ v : Fin N, leaveAdj P u v = ((leaveGraph N P.1).degree u : ℝ) := by
  have h1 := leaveAdjMat_row_sum ((packingLevelEquivColoredZero N i) P) u
  have h2 := coloredLeave_degree_eq ((packingLevelEquivColoredZero N i) P) u
  rw [Nat.add_zero] at h2
  simp_rw [leaveAdj_eq_leaveAdjMat]
  rw [h1, h2]; rfl

lemma leaveAdj_sum_all {N i : ℕ} (hi : 6 * i ≤ N * (N - 1)) (P : PackingLevel N i) :
    ∑ u : Fin N, ∑ v : Fin N, leaveAdj P u v = (N : ℝ) * ((N : ℝ) - 1) - 6 * (i : ℝ) := by
  simp_rw [leaveAdj_row_sum]
  have hsum := leaveGraph_sum_degrees P
  have h1 : 1 ≤ N ∨ N = 0 := by omega
  rcases h1 with hN1 | rfl
  · have hcast : ((∑ v : Fin N, (leaveGraph N P.1).degree v + 6 * i : ℕ) : ℝ) =
        ((N * (N - 1) : ℕ) : ℝ) := by exact_mod_cast hsum
    push_cast [Nat.cast_sub hN1] at hcast
    linarith
  · simp at hi; subst hi; simp

/-- Twice the number of leave triangles containing vertex `x`: `τ_x = 1_{N_A(x)}^T A 1_{N_A(x)}`. -/
def rootTriangles {N i : ℕ} (P : PackingLevel N i) (x : Fin N) : ℝ :=
  ∑ u : Fin N, ∑ v : Fin N, leaveAdj P x u * leaveAdj P u v * leaveAdj P x v

/-- Trace of the cube of the leave adjacency matrix: `tr(A^3) = ∑_x τ_x`. -/
def traceA3 {N i : ℕ} (P : PackingLevel N i) : ℝ :=
  ∑ x : Fin N, rootTriangles P x

/-- Mean root-triangle count `τ̄ = N⁻¹ tr(A^3)`. -/
noncomputable def avgRootTriangles {N i : ℕ} (P : PackingLevel N i) : ℝ :=
  (N : ℝ)⁻¹ * traceA3 P

lemma rootTriangles_nonneg {N i : ℕ} (P : PackingLevel N i) (x : Fin N) :
    0 ≤ rootTriangles P x :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (leaveAdj_nonneg P x u) (leaveAdj_nonneg P u v)) (leaveAdj_nonneg P x v)

lemma traceA3_nonneg {N i : ℕ} (P : PackingLevel N i) : 0 ≤ traceA3 P :=
  Finset.sum_nonneg fun x _ => rootTriangles_nonneg P x

lemma rootTriangles_le_deg_sq {N i : ℕ} (P : PackingLevel N i) (x : Fin N) :
    rootTriangles P x ≤ ((leaveGraph N P.1).degree x : ℝ) ^ 2 := by
  unfold rootTriangles
  calc ∑ u : Fin N, ∑ v : Fin N, leaveAdj P x u * leaveAdj P u v * leaveAdj P x v
      ≤ ∑ u : Fin N, ∑ v : Fin N, leaveAdj P x u * 1 * leaveAdj P x v := by
        apply Finset.sum_le_sum; intro u _; apply Finset.sum_le_sum; intro v _
        have h1 : leaveAdj P x u * leaveAdj P u v ≤ leaveAdj P x u * 1 :=
          mul_le_mul_of_nonneg_left (leaveAdj_le_one P u v) (leaveAdj_nonneg P x u)
        exact mul_le_mul_of_nonneg_right h1 (leaveAdj_nonneg P x v)
    _ = (∑ u : Fin N, leaveAdj P x u) * (∑ v : Fin N, leaveAdj P x v) := by
        simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ((leaveGraph N P.1).degree x : ℝ) ^ 2 := by
        rw [leaveAdj_row_sum, sq]

lemma rootTriangles_le_N_sq {N i : ℕ} (P : PackingLevel N i) (x : Fin N) :
    rootTriangles P x ≤ (N : ℝ) ^ 2 := by
  have hdeg : ((leaveGraph N P.1).degree x : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  exact (rootTriangles_le_deg_sq P x).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hdeg 2)

lemma traceA3_eq_matrix_trace {N i : ℕ} (P : PackingLevel N i) :
    traceA3 P = Matrix.trace ((Matrix.of (leaveAdj P)) ^ 3) := by
  rw [pow_succ, pow_two, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  unfold traceA3 rootTriangles
  apply Finset.sum_congr rfl; intro x _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  rw [leaveAdj_symm P x u]

/-- The finset of uncovered triangles (3-cliques) in `leaveGraph N P.1`. -/
def leaveTriangles {N i : ℕ} (P : PackingLevel N i) : Finset (Finset (Fin N)) :=
  Finset.univ.filter (fun B : Finset (Fin N) =>
    B.card = 3 ∧ ∀ u ∈ B, ∀ v ∈ B, u ≠ v → (leaveGraph N P.1).Adj u v)

/-- `tr(A^3) = 6 * |leaveTriangles P|`. -/
theorem traceA3_eq_six_mul_leaveTriangles {N i : ℕ} (P : PackingLevel N i) :
    traceA3 P = 6 * ((leaveTriangles P).card : ℝ) := by
  classical
  let Tord : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter (fun t =>
      (leaveGraph N P.1).Adj t.1 t.2.1 ∧
      (leaveGraph N P.1).Adj t.2.1 t.2.2 ∧
      (leaveGraph N P.1).Adj t.1 t.2.2)
  have htr : traceA3 P = (Tord.card : ℝ) := by
    unfold traceA3 rootTriangles
    have hprod : ∑ x : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        leaveAdj P x u * leaveAdj P u v * leaveAdj P x v =
        ∑ t : Fin N × Fin N × Fin N,
          if (leaveGraph N P.1).Adj t.1 t.2.1 ∧ (leaveGraph N P.1).Adj t.2.1 t.2.2 ∧
             (leaveGraph N P.1).Adj t.1 t.2.2 then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      unfold leaveAdj
      split_ifs <;> simp_all
    rw [hprod, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro t _
    split_ifs <;> simp
  rw [htr]
  norm_cast
  have hmaps : ∀ t ∈ Tord, ({t.1, t.2.1, t.2.2} : Finset (Fin N)) ∈ leaveTriangles P := by
    intro ⟨x, u, v⟩ ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨hxu, huv, hxv⟩
    have h1 : x ≠ u := (leaveGraph N P.1).ne_of_adj hxu
    have h2 : u ≠ v := (leaveGraph N P.1).ne_of_adj huv
    have h3 : x ≠ v := (leaveGraph N P.1).ne_of_adj hxv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [h1, h3]), Finset.card_pair h2]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hxu
      · exact hxv
      · exact hxu.symm
      · exact (hab rfl).elim
      · exact huv
      · exact hxv.symm
      · exact huv.symm
      · exact (hab rfl).elim
  have hfibre : ∀ B ∈ leaveTriangles P,
      (Tord.filter (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin N)) = B)).card = 6 := by
    intro B hB
    rcases (Finset.mem_filter.mp hB).2 with ⟨hcard3, hclq⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard3
    have hlist : Tord.filter (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin N)) = {a, b, c}) =
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
      ext ⟨x, u, v⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Tord,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxu, huv, hxv⟩, hset⟩
        have h1 : x ≠ u := (leaveGraph N P.1).ne_of_adj hxu
        have h2 : u ≠ v := (leaveGraph N P.1).ne_of_adj huv
        have h3 : x ≠ v := (leaveGraph N P.1).ne_of_adj hxv
        have hx : x ∈ ({a, b, c} : Finset (Fin N)) := by rw [← hset]; simp
        have hu : u ∈ ({a, b, c} : Finset (Fin N)) := by rw [← hset]; simp
        have hv : v ∈ ({a, b, c} : Finset (Fin N)) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hu hv
        rcases hx with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl <;> simp_all
      · rintro (⟨hx, hu, hv⟩ | ⟨hx, hu, hv⟩ | ⟨hx, hu, hv⟩ |
                ⟨hx, hu, hv⟩ | ⟨hx, hu, hv⟩ | ⟨hx, hu, hv⟩)
        · rw [hx, hu, hv]
          exact ⟨⟨hclq a (by simp) b (by simp) hab, hclq b (by simp) c (by simp) hbc,
            hclq a (by simp) c (by simp) hac⟩, rfl⟩
        · rw [hx, hu, hv]
          refine ⟨⟨hclq a (by simp) c (by simp) hac, hclq c (by simp) b (by simp) hbc.symm,
            hclq a (by simp) b (by simp) hab⟩, ?_⟩
          ext w; simp; tauto
        · rw [hx, hu, hv]
          refine ⟨⟨hclq b (by simp) a (by simp) hab.symm, hclq a (by simp) c (by simp) hac,
            hclq b (by simp) c (by simp) hbc⟩, ?_⟩
          ext w; simp; tauto
        · rw [hx, hu, hv]
          refine ⟨⟨hclq b (by simp) c (by simp) hbc, hclq c (by simp) a (by simp) hac.symm,
            hclq b (by simp) a (by simp) hab.symm⟩, ?_⟩
          ext w; simp; tauto
        · rw [hx, hu, hv]
          refine ⟨⟨hclq c (by simp) a (by simp) hac.symm, hclq a (by simp) b (by simp) hab,
            hclq c (by simp) b (by simp) hbc.symm⟩, ?_⟩
          ext w; simp; tauto
        · rw [hx, hu, hv]
          refine ⟨⟨hclq c (by simp) b (by simp) hbc.symm, hclq b (by simp) a (by simp) hab.symm,
            hclq c (by simp) a (by simp) hac.symm⟩, ?_⟩
          ext w; simp; tauto
    rw [hlist]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hac, hbc, hac.symm, hbc.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hbc, hac.symm, hbc.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hab.symm]),
        Finset.card_singleton]
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hpart]
  calc ∑ B ∈ leaveTriangles P,
        (Tord.filter (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin N)) = B)).card
      = ∑ _B ∈ leaveTriangles P, 6 := Finset.sum_congr rfl hfibre
    _ = 6 * (leaveTriangles P).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Adding a leave triangle `B ∈ leaveTriangles P` yields a valid `(i + 1)`-block packing. -/
lemma insert_leaveTriangle_packing {N i : ℕ} (P : PackingLevel N i) {B : Finset (Fin N)}
    (hB : B ∈ leaveTriangles P) :
    B ∉ P.1 ∧ IsPartialSTS N (insert B P.1) ∧ (insert B P.1).card = i + 1 := by
  rcases (Finset.mem_filter.mp hB).2 with ⟨hcard3, hclq⟩
  obtain ⟨a, b, c, hab, _, _, hBeq⟩ := Finset.card_eq_three.mp hcard3
  have hnotmem : B ∉ P.1 := by
    intro hmem
    have hadj := hclq a (by rw [hBeq]; simp) b (by rw [hBeq]; simp) hab
    exact hadj.2 B hmem ⟨by rw [hBeq]; simp, by rw [hBeq]; simp⟩
  refine ⟨hnotmem, ⟨fun B' hB' => ?_, fun u v huv => ?_⟩, ?_⟩
  · rcases Finset.mem_insert.mp hB' with rfl | hB'P
    · exact hcard3
    · exact P.2.1.1 B' hB'P
  · unfold pairBlockCount
    by_cases huvB : u ∈ B ∧ v ∈ B
    · have hadj := hclq u huvB.1 v huvB.2 huv
      have hflt : (insert B P.1).filter (fun C => u ∈ C ∧ v ∈ C) = {B} := by
        ext C; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hCP, huC, hvC⟩
          · rfl
          · exact (hadj.2 C hCP ⟨huC, hvC⟩).elim
        · rintro rfl; exact ⟨Or.inl rfl, huvB⟩
      rw [hflt, Finset.card_singleton]
    · have hflt : (insert B P.1).filter (fun C => u ∈ C ∧ v ∈ C) =
          P.1.filter (fun C => u ∈ C ∧ v ∈ C) := by
        ext C; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hCP, hC⟩
          · exact (huvB hC).elim
          · exact ⟨hCP, hC⟩
        · rintro ⟨hCP, hC⟩; exact ⟨Or.inr hCP, hC⟩
      rw [hflt]; exact P.2.1.2 u v huv
  · rw [Finset.card_insert_of_notMem hnotmem, P.2.2]

/-- Erasing a block `B ∈ P'.1` from an `(i + 1)`-block packing gives an `i`-block packing in which
    `B` is a leave triangle. -/
lemma erase_block_packing {N i : ℕ} (P' : PackingLevel N (i + 1)) {B : Finset (Fin N)}
    (hB : B ∈ P'.1) :
    IsPartialSTS N (P'.1.erase B) ∧ (P'.1.erase B).card = i ∧
    (∀ u ∈ B, ∀ v ∈ B, u ≠ v → (leaveGraph N (P'.1.erase B)).Adj u v) := by
  refine ⟨⟨fun C hC => P'.2.1.1 C (Finset.mem_of_mem_erase hC), fun u v huv => ?_⟩, ?_, ?_⟩
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset B P'.1))).trans
      (P'.2.1.2 u v huv)
  · rw [Finset.card_erase_of_mem hB, P'.2.2]; omega
  · intro u hu v hv huv
    refine ⟨huv, fun C hC ⟨huC, hvC⟩ => ?_⟩
    have hCB : C ≠ B := Finset.ne_of_mem_erase hC
    have hCP' : C ∈ P'.1 := Finset.mem_of_mem_erase hC
    exact hCB (isPartialSTS_unique_block P'.2.1 huv hCP' huC hvC hB hu hv)

/-- **Exact double-counting identity:**
    `∑_{P ∈ Ω_i(N)} |leaveTriangles P| = (i + 1) * |Ω_{i+1}(N)|`. -/
theorem sum_leaveTriangles_eq_succ_card (N i : ℕ) :
    ∑ P : PackingLevel N i, (leaveTriangles P).card =
      (i + 1) * Fintype.card (PackingLevel N (i + 1)) := by
  classical
  let LHS : Finset (PackingLevel N i × Finset (Fin N)) :=
    Finset.univ.filter (fun p => p.2 ∈ leaveTriangles p.1)
  let RHS : Finset (PackingLevel N (i + 1) × Finset (Fin N)) :=
    Finset.univ.filter (fun p => p.2 ∈ p.1.1)
  have hLHS : LHS.card = ∑ P : PackingLevel N i, (leaveTriangles P).card := by
    have h1 : LHS = Finset.univ.biUnion (fun P : PackingLevel N i =>
        (leaveTriangles P).image (fun B => (P, B))) := by
      ext ⟨P, B⟩
      simp only [LHS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · intro hB; exact ⟨P, B, hB, rfl⟩
      · rintro ⟨P', B', hB', hEq⟩; cases hEq; exact hB'
    rw [h1, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro P _
      exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    · intro P₁ _ P₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro p hA hB
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hB
      exact hne (Prod.mk.inj hEq).1.symm
  have hRHS : RHS.card = (i + 1) * Fintype.card (PackingLevel N (i + 1)) := by
    have h1 : RHS = Finset.univ.biUnion (fun P' : PackingLevel N (i + 1) =>
        P'.1.image (fun B => (P', B))) := by
      ext ⟨P', B⟩
      simp only [RHS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · intro hB; exact ⟨P', B, hB, rfl⟩
      · rintro ⟨P'', B'', hB'', hEq⟩; cases hEq; exact hB''
    rw [h1, Finset.card_biUnion]
    · calc ∑ P' : PackingLevel N (i + 1), (P'.1.image (fun B => (P', B))).card
          = ∑ P' : PackingLevel N (i + 1), P'.1.card := Finset.sum_congr rfl fun P' _ =>
              Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
        _ = ∑ _P' : PackingLevel N (i + 1), (i + 1) := Finset.sum_congr rfl fun P' _ => P'.2.2
        _ = (i + 1) * Fintype.card (PackingLevel N (i + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    · intro P₁ _ P₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro p hA hB
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hB
      exact hne (Prod.mk.inj hEq).1.symm
  rw [← hLHS, ← hRHS]
  refine Finset.card_bij
    (fun (p : PackingLevel N i × Finset (Fin N)) (hp : p ∈ LHS) =>
      let h := insert_leaveTriangle_packing p.1 (Finset.mem_filter.mp hp).2
      (⟨insert p.2 p.1.1, h.2.1, h.2.2⟩, p.2)) ?_ ?_ ?_
  · intro ⟨P, B⟩ hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self B P.1⟩
  · intro ⟨P₁, B₁⟩ hp1 ⟨P₂, B₂⟩ hp2 hEq
    have hB : B₁ = B₂ := (Prod.mk.inj hEq).2
    subst hB
    have hS : insert B₁ P₁.1 = insert B₁ P₂.1 := congrArg Subtype.val (Prod.mk.inj hEq).1
    have hnot1 := (insert_leaveTriangle_packing P₁ (Finset.mem_filter.mp hp1).2).1
    have hnot2 := (insert_leaveTriangle_packing P₂ (Finset.mem_filter.mp hp2).2).1
    have hP : P₁.1 = P₂.1 := by
      have := congrArg (fun S => S.erase B₁) hS
      simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
    exact Prod.ext (Subtype.ext hP) rfl
  · intro ⟨P', B⟩ hp'
    have hB : B ∈ P'.1 := (Finset.mem_filter.mp hp').2
    have h := erase_block_packing P' hB
    let P : PackingLevel N i := ⟨P'.1.erase B, h.1, h.2.1⟩
    have hB_tri : B ∈ leaveTriangles P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, P'.2.1.1 B hB, h.2.2⟩
    refine ⟨(P, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_tri⟩, ?_⟩
    exact Prod.ext (Subtype.ext (Finset.insert_erase hB)) rfl

/-- **Exact consecutive level identity:**
    `(i + 1) * a_{i+1} = a_i * E_{Ω_i}[tr A^3] / 6`. -/
theorem exact_level_double_counting (N i : ℕ) [Nonempty (PackingLevel N i)] :
    ((i + 1 : ℕ) : ℝ) * (Fintype.card (PackingLevel N (i + 1)) : ℝ) =
      (Fintype.card (PackingLevel N i) : ℝ) * unifExp (traceA3 (N := N) (i := i)) / 6 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (PackingLevel N i) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  unfold unifExp
  have hsum : ∑ P : PackingLevel N i, traceA3 P =
      6 * ((i + 1 : ℕ) : ℝ) * (Fintype.card (PackingLevel N (i + 1)) : ℝ) := by
    simp_rw [traceA3_eq_six_mul_leaveTriangles]
    rw [← Finset.mul_sum, ← Nat.cast_sum, sum_leaveTriangles_eq_succ_card, Nat.cast_mul]
    ring
  rw [hsum]
  field_simp [ne_of_gt hcard_pos]

/-- If `Ω_i(N)` is nonempty and `E_{Ω_i}[tr A^3] > 0`, then `Ω_{i+1}(N)` is nonempty! -/
theorem packingLevel_succ_nonempty_of_traceA3_pos {N i : ℕ} [Nonempty (PackingLevel N i)]
    (hpos : 0 < unifExp (traceA3 (N := N) (i := i))) :
    Nonempty (PackingLevel N (i + 1)) := by
  have h := exact_level_double_counting N i
  have hcard_pos : (0 : ℝ) < (Fintype.card (PackingLevel N i) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hrhs_pos : 0 < ((i + 1 : ℕ) : ℝ) * (Fintype.card (PackingLevel N (i + 1)) : ℝ) := by
    rw [h]; positivity
  have hsucc_pos : 0 < Fintype.card (PackingLevel N (i + 1)) := by
    by_contra h0
    have hzero : Fintype.card (PackingLevel N (i + 1)) = 0 := by omega
    rw [hzero, Nat.cast_zero, mul_zero] at hrhs_pos
    exact lt_irrefl 0 hrhs_pos
  exact Fintype.card_pos_iff.mp hsucc_pos

/-! ### Part 2: Two-Anchor Path-Flip Fibre Averaging & Rademacher Orthogonality -/

/-- Exact Rademacher first moment: for `γ ∈ S`, `∑_{T ⊆ S} (-1)^{1_{γ ∈ T}} = 0`. -/
lemma rademacher_sum_single {α : Type*} [DecidableEq α] {S : Finset α} {γ : α} (hγ : γ ∈ S) :
    ∑ T ∈ S.powerset, (if γ ∈ T then (-1 : ℝ) else 1) = 0 := by
  let S' := S.erase γ
  have hsplit : S.powerset = S'.powerset ∪ S'.powerset.image (insert γ) := by
    ext T; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image, S']
    constructor
    · intro hTS
      by_cases hγT : γ ∈ T
      · refine Or.inr ⟨T.erase γ, ?_, Finset.insert_erase hγT⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, hTS (Finset.mem_of_mem_erase hx)⟩
      · refine Or.inl (fun x hx => Finset.mem_erase.mpr ⟨fun h => hγT (h ▸ hx), hTS hx⟩)
    · rintro (hT | ⟨T', hT', rfl⟩)
      · exact hT.trans (Finset.erase_subset _ _)
      · exact Finset.insert_subset hγ (hT'.trans (Finset.erase_subset _ _))
  have hdisj : Disjoint S'.powerset (S'.powerset.image (insert γ)) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp h2
    have := (Finset.mem_powerset.mp h1) (Finset.mem_insert_self γ T')
    exact (Finset.notMem_erase γ S) this
  have hinj : Set.InjOn (insert γ) (S'.powerset : Set (Finset α)) := by
    intro T₁ h1 T₂ h2 heq
    have hnot1 : γ ∉ T₁ := fun h => (Finset.notMem_erase γ S) ((Finset.mem_powerset.mp h1) h)
    have hnot2 : γ ∉ T₂ := fun h => (Finset.notMem_erase γ S) ((Finset.mem_powerset.mp h2) h)
    have := congrArg (fun A => A.erase γ) heq
    simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro T' hT'
  have hnot : γ ∉ T' := fun h => (Finset.notMem_erase γ S) ((Finset.mem_powerset.mp hT') h)
  simp [hnot]

/-- Exact Rademacher orthogonality: for `γ₁, γ₂ ∈ S`,
    `∑_{T ⊆ S} ε_{γ₁}(T) ε_{γ₂}(T) = if γ₁ = γ₂ then 2^|S| else 0`. -/
lemma rademacher_sum_pair {α : Type*} [DecidableEq α] {S : Finset α} {γ₁ γ₂ : α}
    (h1 : γ₁ ∈ S) (_h2 : γ₂ ∈ S) :
    ∑ T ∈ S.powerset, (if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₂ ∈ T then (-1 : ℝ) else 1) =
      if γ₁ = γ₂ then (2 : ℝ) ^ S.card else 0 := by
  by_cases heq : γ₁ = γ₂
  · subst heq
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have hone : ∀ T ∈ S.powerset,
        (if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₁ ∈ T then (-1 : ℝ) else 1) = 1 := by
      intro T _; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
    let S' := S.erase γ₁
    have hsplit : S.powerset = S'.powerset ∪ S'.powerset.image (insert γ₁) := by
      ext T; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image, S']
      constructor
      · intro hTS
        by_cases hγT : γ₁ ∈ T
        · refine Or.inr ⟨T.erase γ₁, ?_, Finset.insert_erase hγT⟩
          intro x hx
          exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, hTS (Finset.mem_of_mem_erase hx)⟩
        · refine Or.inl (fun x hx => Finset.mem_erase.mpr ⟨fun h => hγT (h ▸ hx), hTS hx⟩)
      · rintro (hT | ⟨T', hT', rfl⟩)
        · exact hT.trans (Finset.erase_subset _ _)
        · exact Finset.insert_subset h1 (hT'.trans (Finset.erase_subset _ _))
    have hdisj : Disjoint S'.powerset (S'.powerset.image (insert γ₁)) := by
      rw [Finset.disjoint_left]
      intro T hA hB
      obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.notMem_erase γ₁ S) ((Finset.mem_powerset.mp hA) (Finset.mem_insert_self γ₁ T'))
    have hinj : Set.InjOn (insert γ₁) (S'.powerset : Set (Finset α)) := by
      intro T₁ hA T₂ hB hEq
      have hnot1 : γ₁ ∉ T₁ := fun h => (Finset.notMem_erase γ₁ S) ((Finset.mem_powerset.mp hA) h)
      have hnot2 : γ₁ ∉ T₂ := fun h => (Finset.notMem_erase γ₁ S) ((Finset.mem_powerset.mp hB) h)
      have := congrArg (fun A => A.erase γ₁) hEq
      simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro T' hT'
    have hnot : γ₁ ∉ T' := fun h => (Finset.notMem_erase γ₁ S) ((Finset.mem_powerset.mp hT') h)
    have hmem2 : γ₂ ∈ insert γ₁ T' ↔ γ₂ ∈ T' := by
      simp [Ne.symm heq]
    simp [hnot, hmem2]; split_ifs <;> norm_num

private lemma packingLevelEquivColoredZero_P {N i : ℕ} (ω : ColoredPacking N i 0) :
    (packingLevelEquivColoredZero N i) ω.P = ω := by
  apply ColoredPacking.eq_of_P_M
  · rfl
  · intro t; exact Fin.elim0 t

/-- Convenience wrapper flipping a subset `T ⊆ altPaths (toC P) x y` on an ordinary packing. -/
noncomputable def flipPackingPaths {N i : ℕ} (P : PackingLevel N i) {x y : Fin N} (hxy : x ≠ y)
    (T : Finset (Finset (AugV N 0))) : PackingLevel N i := by
  classical
  exact if hT : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P) x y then
    (flipPathSubset ((packingLevelEquivColoredZero N i) P) hxy T hT).P
  else P

lemma flipPackingPaths_eq {N i : ℕ} (P : PackingLevel N i) {x y : Fin N} (hxy : x ≠ y)
    {T : Finset (Finset (AugV N 0))}
    (hT : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P) x y) :
    flipPackingPaths P hxy T =
      (flipPathSubset ((packingLevelEquivColoredZero N i) P) hxy T hT).P := by
  unfold flipPackingPaths
  exact dite_eq_left_of_eq_true (eq_true hT)

lemma flipPackingPaths_altPaths {N i : ℕ} (P : PackingLevel N i) {x y : Fin N} (hxy : x ≠ y)
    {T : Finset (Finset (AugV N 0))}
    (hT : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P) x y) :
    altPaths ((packingLevelEquivColoredZero N i) (flipPackingPaths P hxy T)) x y =
      altPaths ((packingLevelEquivColoredZero N i) P) x y := by
  rw [flipPackingPaths_eq P hxy hT, packingLevelEquivColoredZero_P]
  exact flipPathSubset_altPaths _ hxy T hT

lemma flipPackingPaths_involutive {N i : ℕ} (P : PackingLevel N i) {x y : Fin N} (hxy : x ≠ y)
    {T : Finset (Finset (AugV N 0))}
    (hT : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P) x y) :
    flipPackingPaths (flipPackingPaths P hxy T) hxy T = P := by
  have hT' : T ⊆ altPaths ((packingLevelEquivColoredZero N i) (flipPackingPaths P hxy T)) x y := by
    rw [flipPackingPaths_altPaths P hxy hT]; exact hT
  rw [flipPackingPaths_eq _ hxy hT']
  have hcol1 : (packingLevelEquivColoredZero N i) (flipPackingPaths P hxy T) =
      flipPathSubset ((packingLevelEquivColoredZero N i) P) hxy T hT := by
    rw [flipPackingPaths_eq P hxy hT, packingLevelEquivColoredZero_P]
  have hinv := swapComponent_involutive ((packingLevelEquivColoredZero N i) P) hxy (T.biUnion id)
    (subset_biUnion_isSwitchClosed _ hxy hT)
  have hstep : flipPathSubset ((packingLevelEquivColoredZero N i) (flipPackingPaths P hxy T)) hxy T hT' =
      (packingLevelEquivColoredZero N i) P := by
    unfold flipPathSubset
    have heq1 : swapComponent ((packingLevelEquivColoredZero N i) (flipPackingPaths P hxy T)) hxy (T.biUnion id)
        (subset_biUnion_isSwitchClosed _ hxy hT') =
        swapComponent (swapComponent ((packingLevelEquivColoredZero N i) P) hxy (T.biUnion id)
        (subset_biUnion_isSwitchClosed _ hxy hT)) hxy (T.biUnion id)
        (swapComponent_isSwitchClosed _ hxy _ _) := by
      apply ColoredPacking.eq_of_P_M
      · simp [swapComponent, hcol1, flipPathSubset]
      · intro t; exact Fin.elim0 t
    rw [heq1, hinv]
  exact congrArg ColoredPacking.P hstep

/-- **Two-anchor path-flip fibre-averaging identity:**
    For any distinct `x ≠ y` and any `f : PackingLevel N i → ℝ`, `E[f(P)]` equals the expectation
    of the uniform average of `f` over all `2^{|Π_{xy}|}` alternating-path sign flips at `(x, y)`! -/
theorem unifExp_eq_pathFlipAvg {N i : ℕ} [Nonempty (PackingLevel N i)]
    {x y : Fin N} (hxy : x ≠ y) (f : PackingLevel N i → ℝ) :
    unifExp f =
      unifExp (fun P : PackingLevel N i =>
        let paths := altPaths ((packingLevelEquivColoredZero N i) P) x y
        (2 : ℝ) ^ (-(paths.card : ℤ)) * ∑ T ∈ paths.powerset, f (flipPackingPaths P hxy T)) := by
  classical
  unfold unifExp
  congr 1
  -- Partition `PackingLevel N i` by `paths(P) = altPaths (toC P) x y`.
  let key : PackingLevel N i → Finset (Finset (AugV N 0)) := fun P =>
    altPaths ((packingLevelEquivColoredZero N i) P) x y
  let keys : Finset (Finset (Finset (AugV N 0))) := Finset.univ.image key
  have hpart : ∀ g : PackingLevel N i → ℝ,
      ∑ P : PackingLevel N i, g P =
      ∑ paths ∈ keys, ∑ P ∈ Finset.univ.filter (fun P => key P = paths), g P := by
    intro g
    rw [← Finset.sum_biUnion]
    · congr 1; ext P
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff, keys,
        Finset.mem_image]
      exact ⟨key P, ⟨P, rfl⟩, rfl⟩
    · intro paths₁ _ paths₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro P h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart f, hpart _]
  apply Finset.sum_congr rfl; intro paths _
  -- On fibre `{P | key P = paths}`, each `T ∈ paths.powerset` induces an involution `P ↦ flipPackingPaths P hxy T`!
  have hfib_T : ∀ T ∈ paths.powerset,
      ∑ P ∈ Finset.univ.filter (fun P => key P = paths), f (flipPackingPaths P hxy T) =
      ∑ P ∈ Finset.univ.filter (fun P => key P = paths), f P := by
    intro T hT
    have hTsub : T ⊆ paths := Finset.mem_powerset.mp hT
    refine Finset.sum_bij (fun P _ => flipPackingPaths P hxy T) ?_ ?_ ?_ ?_
    · intro P hP
      have hk : key P = paths := (Finset.mem_filter.mp hP).2
      have hTsubP : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P) x y := by
        dsimp only [key] at hk; rw [hk]; exact hTsub
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [key] at hk ⊢
      rw [flipPackingPaths_altPaths P hxy hTsubP, hk]
    · intro P₁ h1 P₂ h2 heq
      have hk1 : key P₁ = paths := (Finset.mem_filter.mp h1).2
      have hk2 : key P₂ = paths := (Finset.mem_filter.mp h2).2
      have hTsub1 : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P₁) x y := by
        dsimp only [key] at hk1; rw [hk1]; exact hTsub
      have hTsub2 : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P₂) x y := by
        dsimp only [key] at hk2; rw [hk2]; exact hTsub
      have h1' := flipPackingPaths_involutive P₁ hxy hTsub1
      have h2' := flipPackingPaths_involutive P₂ hxy hTsub2
      rw [← h1', ← h2', heq]
    · intro P hP
      have hk : key P = paths := (Finset.mem_filter.mp hP).2
      have hTsubP : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P) x y := by
        dsimp only [key] at hk; rw [hk]; exact hTsub
      refine ⟨flipPackingPaths P hxy T, ?_, flipPackingPaths_involutive P hxy hTsubP⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [key] at hk ⊢
      rw [flipPackingPaths_altPaths P hxy hTsubP, hk]
    · intro _ _; rfl
  have hrew : ∑ P ∈ Finset.univ.filter (fun P => key P = paths),
      ((2 : ℝ) ^ (-(key P).card : ℤ) * ∑ T ∈ (key P).powerset, f (flipPackingPaths P hxy T)) =
      (2 : ℝ) ^ (-(paths.card : ℤ)) * ∑ T ∈ paths.powerset,
        ∑ P ∈ Finset.univ.filter (fun P => key P = paths), f (flipPackingPaths P hxy T) := by
    have h1 : ∑ P ∈ Finset.univ.filter (fun P => key P = paths),
        ((2 : ℝ) ^ (-(key P).card : ℤ) * ∑ T ∈ (key P).powerset, f (flipPackingPaths P hxy T)) =
        ∑ P ∈ Finset.univ.filter (fun P => key P = paths),
        ((2 : ℝ) ^ (-(paths.card : ℤ)) * ∑ T ∈ paths.powerset, f (flipPackingPaths P hxy T)) := by
      apply Finset.sum_congr rfl; intro P hP
      rw [(Finset.mem_filter.mp hP).2]
    rw [h1, ← Finset.mul_sum, Finset.sum_comm]
  rw [hrew]
  have hsumT : ∑ T ∈ paths.powerset,
      ∑ P ∈ Finset.univ.filter (fun P => key P = paths), f (flipPackingPaths P hxy T) =
      (2 : ℝ) ^ paths.card * ∑ P ∈ Finset.univ.filter (fun P => key P = paths), f P := by
    rw [Finset.sum_congr rfl hfib_T, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [hsumT, ← mul_assoc]
  have hcancel : (2 : ℝ) ^ (-(paths.card : ℤ)) * (2 : ℝ) ^ paths.card = 1 := by
    rw [← zpow_natCast (2 : ℝ) paths.card, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      neg_add_cancel, zpow_zero]
  rw [hcancel, one_mul]

/-- Exact transformation of `leaveAdj` under `flipPackingPaths`:
    - off `{x, y}`, unchanged;
    - at `{x, y}`, `A^{(T)}_{xw} + A^{(T)}_{yw}` is unchanged;
    - for `w ∈ activeEndpoints`, `A^{(T)}_{xw} - A^{(T)}_{yw}` flips sign iff `γ(w) ∈ T`! -/
lemma flipPackingPaths_leaveAdj_off {N i : ℕ} (P : PackingLevel N i) {x y : Fin N} (hxy : x ≠ y)
    {T : Finset (Finset (AugV N 0))}
    (hT : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P) x y)
    {u v : Fin N} (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    leaveAdj (flipPackingPaths P hxy T) u v = leaveAdj P u v := by
  rw [leaveAdj_eq_leaveAdjMat, leaveAdj_eq_leaveAdjMat, flipPackingPaths_eq P hxy hT,
    packingLevelEquivColoredZero_P, flipPathSubset, swapComponent_leaveAdjMat]
  simp [hux, huy, hvx, hvy]

lemma flipPackingPaths_leaveAdj_sum_anchors {N i : ℕ} (P : PackingLevel N i) {x y : Fin N}
    (hxy : x ≠ y) {T : Finset (Finset (AugV N 0))}
    (hT : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P) x y)
    {w : Fin N} (hwx : w ≠ x) (hwy : w ≠ y) :
    leaveAdj (flipPackingPaths P hxy T) x w + leaveAdj (flipPackingPaths P hxy T) y w =
      leaveAdj P x w + leaveAdj P y w := by
  rw [leaveAdj_eq_leaveAdjMat, leaveAdj_eq_leaveAdjMat, leaveAdj_eq_leaveAdjMat,
    leaveAdj_eq_leaveAdjMat, flipPackingPaths_eq P hxy hT, packingLevelEquivColoredZero_P,
    flipPathSubset, swapComponent_leaveAdjMat, swapComponent_leaveAdjMat]
  simp only [hwx, hwy, hxy, hxy.symm, true_and, false_and, ↓reduceIte]
  split_ifs <;> ring

lemma flipPackingPaths_leaveAdj_diff_eq {N i : ℕ} (P : PackingLevel N i) {x y : Fin N}
    (hxy : x ≠ y) {T : Finset (Finset (AugV N 0))}
    (hT : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P) x y)
    {γ : Finset (AugV N 0)} (hγ : γ ∈ altPaths ((packingLevelEquivColoredZero N i) P) x y)
    {w : Fin N} (hw : w ∈ pathEndpoints ((packingLevelEquivColoredZero N i) P) x y γ) :
    leaveAdj (flipPackingPaths P hxy T) x w - leaveAdj (flipPackingPaths P hxy T) y w =
      (if γ ∈ T then (-1 : ℝ) else 1) * (leaveAdj P x w - leaveAdj P y w) := by
  classical
  rcases Finset.mem_filter.mp hw with ⟨hw_act, hwγ⟩
  rcases Finset.mem_filter.mp hw_act with ⟨_, hwx, hwy, _⟩
  rw [leaveAdj_eq_leaveAdjMat, leaveAdj_eq_leaveAdjMat, leaveAdj_eq_leaveAdjMat,
    leaveAdj_eq_leaveAdjMat, flipPackingPaths_eq P hxy hT, packingLevelEquivColoredZero_P,
    flipPathSubset, swapComponent_leaveAdjMat, swapComponent_leaveAdjMat]
  by_cases hγT : γ ∈ T
  · have hmem : Sum.inl w ∈ T.biUnion id := Finset.mem_biUnion.mpr ⟨γ, hγT, hwγ⟩
    simp [hγT, hmem, hwx, hwy, hxy.symm]
  · have hnotmem : Sum.inl w ∉ T.biUnion id := by
      intro hmem
      obtain ⟨γ', hγ'T, hwγ'⟩ := Finset.mem_biUnion.mp hmem
      have hne : γ ≠ γ' := fun heq => hγT (heq ▸ hγ'T)
      exact Finset.disjoint_left.mp (altPaths_disjoint _ hxy hγ (hT hγ'T) hne) hwγ hwγ'
    simp [hγT, hnotmem, hwx, hwy, hxy, hxy.symm]

lemma flipPackingPaths_leaveAdj_diff_inactive {N i : ℕ} (P : PackingLevel N i) {x y : Fin N}
    (hxy : x ≠ y) {T : Finset (Finset (AugV N 0))}
    (hT : T ⊆ altPaths ((packingLevelEquivColoredZero N i) P) x y)
    {w : Fin N} (hwx : w ≠ x) (hwy : w ≠ y)
    (hinact : w ∉ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y) :
    leaveAdj (flipPackingPaths P hxy T) x w - leaveAdj (flipPackingPaths P hxy T) y w = 0 := by
  have heq : leaveAdj P x w = leaveAdj P y w := by
    by_contra hne
    apply hinact
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx, hwy, ?_⟩
    simpa [leaveAdj_eq_leaveAdjMat] using hne
  rw [leaveAdj_eq_leaveAdjMat, leaveAdj_eq_leaveAdjMat, flipPackingPaths_eq P hxy hT,
    packingLevelEquivColoredZero_P, flipPathSubset, swapComponent_leaveAdjMat,
    swapComponent_leaveAdjMat]
  rw [leaveAdj_eq_leaveAdjMat, leaveAdj_eq_leaveAdjMat] at heq
  simp [hwx, hwy, hxy, hxy.symm, heq]

/-- Partitioning a sum over `activeEndpoints` by `altPaths`. -/
lemma sum_activeEndpoints_eq_sum_altPaths {N i q : ℕ} (ω : ColoredPacking N i q)
    {x y : Fin N} (hxy : x ≠ y) (g : Fin N → ℝ) :
    ∑ w ∈ activeEndpoints ω x y, g w =
      ∑ γ ∈ altPaths ω x y, ∑ w ∈ pathEndpoints ω x y γ, g w := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1; ext w
    simp only [Finset.mem_biUnion]
    constructor
    · intro hw
      obtain ⟨γ, ⟨hγ, hwγ⟩, _⟩ := activeEndpoint_unique_path ω hxy hw
      exact ⟨γ, hγ, hwγ⟩
    · rintro ⟨γ, _, hwγ⟩
      exact (Finset.mem_filter.mp hwγ).1
  · intro γ₁ h1 γ₂ h2 hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact Finset.disjoint_left.mp (altPaths_disjoint ω hxy h1 h2 hne)
      (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2

/-! ### Part 3: Proposition A.10 (`prop:app-tau-var`) — Root-Triangle Variance -/

/-- Explicit root-triangle variance constant `C_τ = 32 C_spec^2 + 257`. -/
noncomputable def cTauVarConst : ℝ := 32 * cSpecConst ^ 2 + 257

lemma cTauVarConst_pos : 0 < cTauVarConst := by
  unfold cTauVarConst; positivity [cSpecConst_pos]

/-- First-line fibre-invariant spectral/degree event at anchors `x ≠ y` (valid for ALL `h ≤ L`,
    with no `h ≤ L/8` restriction!). -/
def FibreInvSpec {N i : ℕ} (h : ℝ) (P : PackingLevel N i) (x y : Fin N) : Prop :=
  let A' := principalOffTwo (Matrix.of (leaveAdj P)) x y
  let J' := principalOffTwo (Matrix.of (fun _ _ : Fin N => (1 : ℝ))) x y
  matOpNorm (A' - (h / (N : ℝ)) • J') ≤ cSpecConst * Real.sqrt h ∧
  ((leaveGraph N P.1).degree x : ℝ) + ((leaveGraph N P.1).degree y : ℝ) ≤ 4 * h

lemma fibreInvSpec_of_spec_good {N i : ℕ} (hN : 100 ≤ N) {h : ℝ} (_hh : 1 ≤ h)
    (hdeg_small : kDegConst * Real.sqrt (h * Real.log (N : ℝ)) ≤ h)
    {P : PackingLevel N i} {x y : Fin N}
    (hdeg : ∀ v : Fin N, |((leaveGraph N P.1).degree v : ℝ) - h| ≤ kDegConst * Real.sqrt (h * Real.log (N : ℝ)))
    (hspec : matOpNorm (Matrix.of (leaveAdj P) - h • uniformProj N) ≤ cSpecConst * Real.sqrt h) :
    FibreInvSpec h P x y := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of (leaveAdj P)
  let A' := principalOffTwo A x y
  let J' := principalOffTwo (Matrix.of (fun _ _ : Fin N => (1 : ℝ))) x y
  let D_off : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun u : Fin N => if u = x ∨ u = y then (0 : ℝ) else 1)
  have hD_op : matOpNorm D_off ≤ 1 := by
    rw [matOpNorm_eq_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum; intro u _
    have hDu : Matrix.toEuclideanCLM (𝕜 := ℝ) D_off z u =
        (if u = x ∨ u = y then (0 : ℝ) else 1) * z u := by
      change ∑ v : Fin N, D_off u v * z v = _
      rw [Finset.sum_eq_single u]
      · simp [D_off]
      · intro v _ hvu; simp [D_off, hvu.symm]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hDu]; split_ifs <;> simp [sq_nonneg]
  have hfac : A' - (h / (N : ℝ)) • J' = D_off * (A - h • uniformProj N) * D_off := by
    ext u v
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      D_off, Matrix.diagonal_apply, A', J', principalOffTwo, uniformProj, Matrix.of_apply]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single u]
      · by_cases hu : u = x ∨ u = y
        · rcases hu with rfl | rfl <;> simp
        · by_cases hv : v = x ∨ v = y
          · rcases hv with rfl | rfl <;> simp [hu]
          · simp [hu, hv]; ring
      · intro k _ hku; simp [hku.symm]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · intro j _ hjv; simp [hjv]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  refine ⟨?_, ?_⟩
  · change matOpNorm (A' - (h / (N : ℝ)) • J') ≤ cSpecConst * Real.sqrt h
    rw [hfac]
    have h1 : matOpNorm (D_off * (A - h • uniformProj N) * D_off) ≤
        matOpNorm (D_off * (A - h • uniformProj N)) :=
      (matOpNorm_mul_le _ D_off).trans
        ((mul_le_mul_of_nonneg_left hD_op (matOpNorm_nonneg _)).trans_eq (mul_one _))
    have h2 : matOpNorm (D_off * (A - h • uniformProj N)) ≤ matOpNorm (A - h • uniformProj N) :=
      (matOpNorm_mul_le D_off _).trans
        ((mul_le_mul_of_nonneg_right hD_op (matOpNorm_nonneg _)).trans_eq (one_mul _))
    exact (h1.trans h2).trans hspec
  · have hx : ((leaveGraph N P.1).degree x : ℝ) ≤ 2 * h := by
      have := (le_abs_self _).trans (hdeg x); linarith
    have hy : ((leaveGraph N P.1).degree y : ℝ) ≤ 2 * h := by
      have := (le_abs_self _).trans (hdeg y); linarith
    linarith

/-- Exact algebraic cancellation of triangles through `{x, y}`:
    `τ_x - τ_y = ∑_{w ∈ activeEndpoints x y} (a_w - b_w) * v_w` where
    `v_w = ∑_{u ∉ {x, y}} A'_{wu} (a_u + b_u)` is flip-invariant! -/
lemma rootTriangles_sub_eq_active_sum {N i : ℕ} (P : PackingLevel N i) {x y : Fin N}
    (hxy : x ≠ y) :
    let off : Finset (Fin N) := Finset.univ.filter (fun u => u ≠ x ∧ u ≠ y)
    let v : Fin N → ℝ := fun w => ∑ u ∈ off, leaveAdj P w u * (leaveAdj P x u + leaveAdj P y u)
    rootTriangles P x - rootTriangles P y =
      ∑ w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y,
        (leaveAdj P x w - leaveAdj P y w) * v w := by
  classical
  intro off v
  -- Step 1: In `τ_x`, split `u, v` into `off` vs `{x, y}`; terms with `u = x` or `v = x` vanish,
  -- and terms with `u = y` or `v = y` sum to `2 * A_{xy} * ∑_{w ∈ off} A_{xw} A_{yw}` — identical in `τ_y`!
  have hsplit_xy : ∀ (a b : Fin N), ({a, b} : Finset (Fin N)) = {x, y} → a ≠ b →
      rootTriangles P a =
        (∑ u ∈ off, ∑ w ∈ off, leaveAdj P a u * leaveAdj P u w * leaveAdj P a w) +
        2 * leaveAdj P x y * ∑ w ∈ off, leaveAdj P x w * leaveAdj P y w := by
    intro a b hab_set hab
    have hmem_off : ∀ u : Fin N, u ∈ off ↔ u ≠ a ∧ u ≠ b := by
      intro u
      have : (u = x ∨ u = y) ↔ (u = a ∨ u = b) := by
        have h := Finset.ext_iff.mp hab_set u
        simpa [Finset.mem_insert, Finset.mem_singleton] using h.symm
      simp only [off, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hcompl : ∀ g : Fin N → ℝ, ∑ u : Fin N, g u = (∑ u ∈ off, g u) + g a + g b := by
      intro g
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b),
          ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)]
      have hoff_eq : (Finset.univ.erase b).erase a = off := by
        ext u; simp only [hmem_off, Finset.mem_erase, Finset.mem_univ, and_true]
      rw [hoff_eq]
    unfold rootTriangles
    rw [hcompl]
    have hdiag_a : ∑ w : Fin N, leaveAdj P a a * leaveAdj P a w * leaveAdj P a w = 0 := by
      simp [leaveAdj_diag]
    rw [hdiag_a, add_zero]
    have houter : ∑ u ∈ off, ∑ w : Fin N, leaveAdj P a u * leaveAdj P u w * leaveAdj P a w =
        (∑ u ∈ off, ∑ w ∈ off, leaveAdj P a u * leaveAdj P u w * leaveAdj P a w) +
        ∑ u ∈ off, leaveAdj P a u * leaveAdj P u b * leaveAdj P a b := by
      have hinner : ∀ u ∈ off, ∑ w : Fin N, leaveAdj P a u * leaveAdj P u w * leaveAdj P a w =
          (∑ w ∈ off, leaveAdj P a u * leaveAdj P u w * leaveAdj P a w) +
          leaveAdj P a u * leaveAdj P u b * leaveAdj P a b := by
        intro u _; rw [hcompl]; simp [leaveAdj_diag]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    have hb_term : ∑ w : Fin N, leaveAdj P a b * leaveAdj P b w * leaveAdj P a w =
        ∑ w ∈ off, leaveAdj P a b * leaveAdj P b w * leaveAdj P a w := by
      rw [hcompl]; simp [leaveAdj_diag]
    rw [houter, hb_term]
    have hpair_eq : (∑ u ∈ off, leaveAdj P a u * leaveAdj P u b * leaveAdj P a b) +
        (∑ w ∈ off, leaveAdj P a b * leaveAdj P b w * leaveAdj P a w) =
        2 * leaveAdj P x y * ∑ w ∈ off, leaveAdj P x w * leaveAdj P y w := by
      have h1 : ∀ w ∈ off, leaveAdj P a w * leaveAdj P w b * leaveAdj P a b =
          leaveAdj P x y * (leaveAdj P x w * leaveAdj P y w) := by
        intro w _
        have ha : a = x ∨ a = y := by
          have := (Finset.ext_iff.mp hab_set a).mp (by simp); simpa using this
        have hb : b = x ∨ b = y := by
          have := (Finset.ext_iff.mp hab_set b).mp (by simp); simpa using this
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · rw [ha, hb] at hab; exact (hab rfl).elim
        · rw [ha, hb, leaveAdj_symm P w y]; ring
        · rw [ha, hb, leaveAdj_symm P y x, leaveAdj_symm P w x]; ring
        · rw [ha, hb] at hab; exact (hab rfl).elim
      have h2 : ∀ w ∈ off, leaveAdj P a b * leaveAdj P b w * leaveAdj P a w =
          leaveAdj P x y * (leaveAdj P x w * leaveAdj P y w) := by
        intro w _
        have ha : a = x ∨ a = y := by
          have := (Finset.ext_iff.mp hab_set a).mp (by simp); simpa using this
        have hb : b = x ∨ b = y := by
          have := (Finset.ext_iff.mp hab_set b).mp (by simp); simpa using this
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · rw [ha, hb] at hab; exact (hab rfl).elim
        · rw [ha, hb]; ring
        · rw [ha, hb, leaveAdj_symm P y x]; ring
        · rw [ha, hb] at hab; exact (hab rfl).elim
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum]; ring
    linarith
  have htx := hsplit_xy x y rfl hxy
  have hty := hsplit_xy y x (by ext w; simp; tauto) hxy.symm
  rw [htx, hty]
  have hsub_off : (∑ u ∈ off, ∑ w ∈ off, leaveAdj P x u * leaveAdj P u w * leaveAdj P x w) -
      (∑ u ∈ off, ∑ w ∈ off, leaveAdj P y u * leaveAdj P u w * leaveAdj P y w) =
      ∑ w ∈ off, (leaveAdj P x w - leaveAdj P y w) * v w := by
    have hsym : ∑ w ∈ off, (leaveAdj P x w - leaveAdj P y w) * v w =
        ∑ w ∈ off, ∑ u ∈ off, (leaveAdj P x w * leaveAdj P w u * leaveAdj P x u -
          leaveAdj P y w * leaveAdj P w u * leaveAdj P y u) +
        (∑ w ∈ off, ∑ u ∈ off, leaveAdj P x w * leaveAdj P w u * leaveAdj P y u -
          ∑ w ∈ off, ∑ u ∈ off, leaveAdj P y w * leaveAdj P w u * leaveAdj P x u) := by
      have hcancel : ∑ w ∈ off, ∑ u ∈ off, leaveAdj P x w * leaveAdj P w u * leaveAdj P y u =
          ∑ w ∈ off, ∑ u ∈ off, leaveAdj P y w * leaveAdj P w u * leaveAdj P x u := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro w _
        rw [leaveAdj_symm P u w]; ring
      rw [hcancel, sub_self, add_zero]
      -- Expand `v w` and use symmetry of `leaveAdj P w u`!
      have hexp : ∑ w ∈ off, (leaveAdj P x w - leaveAdj P y w) * v w =
          (∑ w ∈ off, ∑ u ∈ off, leaveAdj P x w * leaveAdj P w u * leaveAdj P x u) +
          (∑ w ∈ off, ∑ u ∈ off, leaveAdj P x w * leaveAdj P w u * leaveAdj P y u) -
          (∑ w ∈ off, ∑ u ∈ off, leaveAdj P y w * leaveAdj P w u * leaveAdj P x u) -
          (∑ w ∈ off, ∑ u ∈ off, leaveAdj P y w * leaveAdj P w u * leaveAdj P y u) := by
        dsimp only [v]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro w _
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro u _
        ring
      rw [hexp, hcancel]
      simp_rw [Finset.sum_sub_distrib]; ring
    rw [hsym]
    have hcancel : ∑ w ∈ off, ∑ u ∈ off, leaveAdj P x w * leaveAdj P w u * leaveAdj P y u =
        ∑ w ∈ off, ∑ u ∈ off, leaveAdj P y w * leaveAdj P w u * leaveAdj P x u := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro w _
      rw [leaveAdj_symm P u w]; ring
    rw [hcancel, sub_self, add_zero]
    simp_rw [Finset.sum_sub_distrib]
  rw [add_sub_add_right_eq_sub, hsub_off]
  -- Finally, restrict `w ∈ off` to `w ∈ activeEndpoints` (off `activeEndpoints`, `A_{xw} - A_{yw} = 0`)!
  symm
  refine Finset.sum_subset ?_ ?_
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hwx, hwy, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx, hwy⟩
  · intro w hwoff hwnot
    have heq : leaveAdj P x w = leaveAdj P y w := by
      rcases (Finset.mem_filter.mp hwoff).2 with ⟨hwx, hwy⟩
      by_contra hne
      apply hwnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx, hwy, ?_⟩
      simpa [leaveAdj_eq_leaveAdjMat] using hne
    rw [heq, sub_self, zero_mul]

private lemma unifExp_abs_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    |unifExp f| ≤ unifExp (fun x => |f x|) := by
  unfold unifExp
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_pos hcard_pos]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hcard_pos)

private lemma unifExp_split_of_event {α : Type*} [Fintype α] [Nonempty α]
    (E : α → Prop) (f : α → ℝ) (A B : ℝ) (hA : 0 ≤ A)
    (hgood : ∀ x : α, E x → f x ≤ A) (hall : ∀ x : α, f x ≤ B) :
    unifExp f ≤ A + B * unifProb (fun x => ¬E x) := by
  classical
  unfold unifExp unifProb
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_div_assoc', show A = (A * (Fintype.card α : ℝ)) / (Fintype.card α : ℝ) by
    field_simp [ne_of_gt hcard_pos], ← add_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt hcard_pos)
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum,
      show A * (Fintype.card α : ℝ) = ∑ _x : α, A by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm],
      ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro x _
  by_cases hE : E x
  · simp only [hE, not_true_eq_false, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
    exact hgood x hE
  · simp only [hE, not_false_eq_true, ↓reduceIte, Nat.cast_one, mul_one]
    linarith [hall x]

/-- **Proposition A.10 (`prop:app-tau-var` / Prop 4.2 first half):**
    Root-triangle variance bound on the ENTIRE range `h ≥ 1`, `kDegConst √(h log N) ≤ h` (no
    `h ≤ L/8` upper cap required!). -/
theorem prop_A10_tau_var {N i : ℕ} (hN : 100 ≤ N) (hi : 6 * i ≤ N * (N - 1))
    [Nonempty (PackingLevel N i)]
    (hh_ge1 : 1 ≤ ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p)
    (hdeg_regime : kDegConst * Real.sqrt (((N : ℝ) - 1) *
        (ordinarySwitchSystem N i (by omega) hi).p * Real.log (N : ℝ)) ≤
      ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p) :
    let p := (ordinarySwitchSystem N i (by omega) hi).p
    let h := ((N : ℝ) - 1) * p
    unifExp (fun P : PackingLevel N i =>
      (N : ℝ)⁻¹ * ∑ x : Fin N, (rootTriangles P x - avgRootTriangles P) ^ 2) ≤
      cTauVarConst * (h ^ 2 + h ^ 3 * p ^ 2) := by
  classical
  intro p h
  set S := ordinarySwitchSystem N i (by omega) hi
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_pos : 0 < h := by linarith
  have hmean := fun (u v : Fin N) (huv : u ≠ v) => ordinarySwitchSystem_edge_mean N i (by omega) hi huv
  have hspec_tail := prop_A6_degree_and_spectrum hN S hmean hh_ge1 (Or.inr hdeg_regime)
  -- Step 1: Pairwise difference identity:
  -- `(1/N) ∑_x (τ_x - τ̄)^2 = (1 / (2 N^2)) ∑_x ∑_y (τ_x - τ_y)^2`!
  have hpair_id : ∀ P : PackingLevel N i,
      (N : ℝ)⁻¹ * ∑ x : Fin N, (rootTriangles P x - avgRootTriangles P) ^ 2 =
      (2 * (N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N, ∑ y : Fin N, (rootTriangles P x - rootTriangles P y) ^ 2 := by
    intro P
    have hsum_t : ∑ x : Fin N, rootTriangles P x = (N : ℝ) * avgRootTriangles P := by
      unfold avgRootTriangles traceA3; field_simp [ne_of_gt hN_pos]
    have hL : ∑ x : Fin N, (rootTriangles P x - avgRootTriangles P) ^ 2 =
        (∑ x : Fin N, rootTriangles P x ^ 2) - (N : ℝ) * avgRootTriangles P ^ 2 := by
      have h1 : ∀ x : Fin N, (rootTriangles P x - avgRootTriangles P) ^ 2 =
          rootTriangles P x ^ 2 - 2 * avgRootTriangles P * rootTriangles P x + avgRootTriangles P ^ 2 :=
        fun x => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_t]
      ring
    have hR : ∑ x : Fin N, ∑ y : Fin N, (rootTriangles P x - rootTriangles P y) ^ 2 =
        2 * (N : ℝ) * (∑ x : Fin N, rootTriangles P x ^ 2) - 2 * (N : ℝ) ^ 2 * avgRootTriangles P ^ 2 := by
      have h1 : ∀ x y : Fin N, (rootTriangles P x - rootTriangles P y) ^ 2 =
          rootTriangles P x ^ 2 - 2 * rootTriangles P x * rootTriangles P y + rootTriangles P y ^ 2 :=
        fun x y => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have h2 : ∑ x : Fin N, 2 * rootTriangles P x * ((N : ℝ) * avgRootTriangles P) =
          2 * (N : ℝ) ^ 2 * avgRootTriangles P ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_t]; ring
      rw [hsum_t, h2]; ring
    rw [hL, hR]; field_simp [ne_of_gt hN_pos]
  -- Step 2: For any distinct `x ≠ y`, bound `E[(τ_x - τ_y)^2] ≤ 2 * cTauVarConst * (h^2 + h^3 p^2)`!
  have hpair_bound : ∀ x y : Fin N, x ≠ y →
      unifExp (fun P : PackingLevel N i => (rootTriangles P x - rootTriangles P y) ^ 2) ≤
        2 * cTauVarConst * (h ^ 2 + h ^ 3 * p ^ 2) := by
    intro x y hxy
    rw [unifExp_eq_pathFlipAvg hxy]
    -- Step 2a: Pointwise on `FibreInvSpec h P x y`, the flip-average is
    -- `≤ 32 C_spec^2 h^2 + 256 h^3 p^2`!
    have hon_good : ∀ P : PackingLevel N i, FibreInvSpec h P x y →
        let paths := altPaths ((packingLevelEquivColoredZero N i) P) x y
        (2 : ℝ) ^ (-(paths.card : ℤ)) * ∑ T ∈ paths.powerset,
          (rootTriangles (flipPackingPaths P hxy T) x - rootTriangles (flipPackingPaths P hxy T) y) ^ 2 ≤
          (64 * cSpecConst ^ 2) * h ^ 2 + 512 * h ^ 3 * p ^ 2 := by
      intro P hF paths
      let off : Finset (Fin N) := Finset.univ.filter (fun u => u ≠ x ∧ u ≠ y)
      let v : Fin N → ℝ := fun w => ∑ u ∈ off, leaveAdj P w u * (leaveAdj P x u + leaveAdj P y u)
      -- For every `T ∈ paths.powerset`, `v` is invariant under `flipPackingPaths P hxy T`!
      have hdiff_T : ∀ T ∈ paths.powerset,
          rootTriangles (flipPackingPaths P hxy T) x - rootTriangles (flipPackingPaths P hxy T) y =
          ∑ γ ∈ paths, (if γ ∈ T then (-1 : ℝ) else 1) *
            (∑ w ∈ pathEndpoints ((packingLevelEquivColoredZero N i) P) x y γ,
              (leaveAdj P x w - leaveAdj P y w) * v w) := by
        intro T hTmem
        have hT : T ⊆ paths := Finset.mem_powerset.mp hTmem
        rw [rootTriangles_sub_eq_active_sum (flipPackingPaths P hxy T) hxy]
        have hcol : (packingLevelEquivColoredZero N i) (flipPackingPaths P hxy T) =
            flipPathSubset ((packingLevelEquivColoredZero N i) P) hxy T hT := by
          rw [flipPackingPaths_eq P hxy hT, packingLevelEquivColoredZero_P]
        rw [hcol, flipPathSubset_activeEndpoints, sum_activeEndpoints_eq_sum_altPaths _ hxy]
        apply Finset.sum_congr rfl; intro γ hγ
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w hw
        have hw_act := (Finset.mem_filter.mp hw).1
        rcases Finset.mem_filter.mp hw_act with ⟨_, hwx, hwy, _⟩
        have hv_inv : ∑ u ∈ off, leaveAdj (flipPackingPaths P hxy T) w u *
            (leaveAdj (flipPackingPaths P hxy T) x u + leaveAdj (flipPackingPaths P hxy T) y u) = v w := by
          apply Finset.sum_congr rfl; intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨hux, huy⟩
          rw [flipPackingPaths_leaveAdj_off P hxy hT hwx hwy hux huy,
              flipPackingPaths_leaveAdj_sum_anchors P hxy hT hux huy]
        dsimp only
        rw [hv_inv, flipPackingPaths_leaveAdj_diff_eq P hxy hT hγ hw]; ring
      -- Apply Rademacher orthogonality to the squared sum over `T ∈ paths.powerset`!
      let c_path : Finset (AugV N 0) → ℝ := fun γ =>
        ∑ w ∈ pathEndpoints ((packingLevelEquivColoredZero N i) P) x y γ,
          (leaveAdj P x w - leaveAdj P y w) * v w
      have havg_eq : (2 : ℝ) ^ (-(paths.card : ℤ)) * ∑ T ∈ paths.powerset,
          (rootTriangles (flipPackingPaths P hxy T) x - rootTriangles (flipPackingPaths P hxy T) y) ^ 2 =
          ∑ γ ∈ paths, c_path γ ^ 2 := by
        have hsq : ∀ T ∈ paths.powerset,
            (rootTriangles (flipPackingPaths P hxy T) x - rootTriangles (flipPackingPaths P hxy T) y) ^ 2 =
            ∑ γ₁ ∈ paths, ∑ γ₂ ∈ paths,
              ((if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₂ ∈ T then (-1 : ℝ) else 1)) *
              (c_path γ₁ * c_path γ₂) := by
          intro T hT
          rw [hdiff_T T hT, sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro γ₁ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro γ₂ _
          ring
        rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
        have hcomm2 : ∑ γ₁ ∈ paths, ∑ T ∈ paths.powerset, ∑ γ₂ ∈ paths,
            ((if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₂ ∈ T then (-1 : ℝ) else 1)) * (c_path γ₁ * c_path γ₂) =
            ∑ γ₁ ∈ paths, ∑ γ₂ ∈ paths,
              (∑ T ∈ paths.powerset, (if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₂ ∈ T then (-1 : ℝ) else 1)) *
              (c_path γ₁ * c_path γ₂) := by
          apply Finset.sum_congr rfl; intro γ₁ _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro γ₂ _
          rw [← Finset.sum_mul]
        rw [hcomm2]
        have hrad : ∑ γ₁ ∈ paths, ∑ γ₂ ∈ paths,
            (∑ T ∈ paths.powerset, (if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₂ ∈ T then (-1 : ℝ) else 1)) *
            (c_path γ₁ * c_path γ₂) =
            (2 : ℝ) ^ paths.card * ∑ γ₁ ∈ paths, c_path γ₁ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro γ₁ h1
          have hinner : ∑ γ₂ ∈ paths,
              (∑ T ∈ paths.powerset, (if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₂ ∈ T then (-1 : ℝ) else 1)) *
              (c_path γ₁ * c_path γ₂) =
              ∑ γ₂ ∈ paths, if γ₁ = γ₂ then (2 : ℝ) ^ paths.card * (c_path γ₁ * c_path γ₂) else 0 := by
            apply Finset.sum_congr rfl; intro γ₂ h2
            rw [rademacher_sum_pair h1 h2]; split_ifs <;> ring
          rw [hinner, Finset.sum_ite_eq, ite_eq_left_of_eq_true _ _ (eq_true h1), sq]
        rw [hrad, ← mul_assoc]
        have hcancel : (2 : ℝ) ^ (-(paths.card : ℤ)) * (2 : ℝ) ^ paths.card = 1 := by
          rw [← zpow_natCast (2 : ℝ) paths.card, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            neg_add_cancel, zpow_zero]
        rw [hcancel, one_mul]
      rw [havg_eq]
      -- Each `γ ∈ paths` has 2 endpoints, so `c_path γ ^ 2 ≤ 2 ∑_{w ∈ pathEndpoints γ} v_w^2`!
      have hc_le : ∑ γ ∈ paths, c_path γ ^ 2 ≤
          2 * ∑ w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y, v w ^ 2 := by
        rw [sum_activeEndpoints_eq_sum_altPaths _ hxy, Finset.mul_sum]
        apply Finset.sum_le_sum; intro γ hγ
        obtain ⟨w₁, w₂, hne, hset⟩ := Finset.card_eq_two.mp (pathEndpoints_card_eq_two _ hxy hγ)
        dsimp only [c_path]
        rw [hset, Finset.sum_pair hne, Finset.sum_pair hne]
        have habs : ∀ w : Fin N, |(leaveAdj P x w - leaveAdj P y w)| ≤ 1 := fun w => by
          rcases leaveAdj_zero_or_one P x w with h1 | h1 <;>
          rcases leaveAdj_zero_or_one P y w with h2 | h2 <;> (rw [h1, h2]; norm_num)
        have hsq1 : ((leaveAdj P x w₁ - leaveAdj P y w₁) * v w₁) ^ 2 ≤ v w₁ ^ 2 := by
          rw [mul_pow]
          have h1 : (leaveAdj P x w₁ - leaveAdj P y w₁) ^ 2 ≤ 1 := by
            nlinarith [sq_abs (leaveAdj P x w₁ - leaveAdj P y w₁), habs w₁, abs_nonneg (leaveAdj P x w₁ - leaveAdj P y w₁)]
          nlinarith [sq_nonneg (v w₁)]
        have hsq2 : ((leaveAdj P x w₂ - leaveAdj P y w₂) * v w₂) ^ 2 ≤ v w₂ ^ 2 := by
          rw [mul_pow]
          have h2 : (leaveAdj P x w₂ - leaveAdj P y w₂) ^ 2 ≤ 1 := by
            nlinarith [sq_abs (leaveAdj P x w₂ - leaveAdj P y w₂), habs w₂, abs_nonneg (leaveAdj P x w₂ - leaveAdj P y w₂)]
          nlinarith [sq_nonneg (v w₂)]
        have h2ab : (∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2) := fun a b => by
          nlinarith [sq_nonneg (a - b)]
        linarith [h2ab ((leaveAdj P x w₁ - leaveAdj P y w₁) * v w₁) ((leaveAdj P x w₂ - leaveAdj P y w₂) * v w₂)]
      -- Decompose `v = E' z + (h/N) J' z` where `z_u = 1_{u ∈ off} (A_{xu} + A_{yu})`!
      let A' := principalOffTwo (Matrix.of (leaveAdj P)) x y
      let J' := principalOffTwo (Matrix.of (fun _ _ : Fin N => (1 : ℝ))) x y
      let E' := A' - (h / (N : ℝ)) • J'
      let z : EuclideanSpace ℝ (Fin N) :=
        (WithLp.equiv 2 (Fin N → ℝ)).symm (fun u => if u ∈ off then leaveAdj P x u + leaveAdj P y u else 0)
      have hz_l1 : ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u) ≤ 4 * h := by
        calc ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u)
            ≤ ∑ u : Fin N, (leaveAdj P x u + leaveAdj P y u) :=
              Finset.sum_le_univ_sum_of_nonneg fun u => add_nonneg (leaveAdj_nonneg P x u) (leaveAdj_nonneg P y u)
          _ = ((leaveGraph N P.1).degree x : ℝ) + ((leaveGraph N P.1).degree y : ℝ) := by
              rw [Finset.sum_add_distrib, leaveAdj_row_sum, leaveAdj_row_sum]
          _ ≤ 4 * h := hF.2
      have hz_norm_sq : ‖z‖ ^ 2 ≤ 8 * h := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc ∑ u : Fin N, ‖z u‖ ^ 2
            = ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u) ^ 2 := by
              have h1 : ∀ u : Fin N, ‖z u‖ ^ 2 = if u ∈ off then (leaveAdj P x u + leaveAdj P y u) ^ 2 else 0 := by
                intro u; dsimp only [z]
                change |(if u ∈ off then leaveAdj P x u + leaveAdj P y u else 0)| ^ 2 = _
                split_ifs <;> simp [sq_abs]
              simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
              congr 1; ext u; simp
          _ ≤ ∑ u ∈ off, 2 * (leaveAdj P x u + leaveAdj P y u) := by
              apply Finset.sum_le_sum; intro u _
              rcases leaveAdj_zero_or_one P x u with h1 | h1 <;>
              rcases leaveAdj_zero_or_one P y u with h2 | h2 <;> (rw [h1, h2]; norm_num)
          _ = 2 * ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u) := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * (4 * h) := by linarith
          _ = 8 * h := by ring
      have hv_split : ∀ w ∈ off,
          v w = Matrix.toEuclideanCLM (𝕜 := ℝ) E' z w +
            (h / (N : ℝ)) * ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u) := by
        intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨hwx, hwy⟩
        change v w = (∑ u : Fin N, E' w u * (if u ∈ off then leaveAdj P x u + leaveAdj P y u else 0)) + _
        rw [Finset.mul_sum]
        have hE' : ∑ u : Fin N, E' w u * (if u ∈ off then leaveAdj P x u + leaveAdj P y u else 0) =
            ∑ u ∈ off, (leaveAdj P w u - h / (N : ℝ)) * (leaveAdj P x u + leaveAdj P y u) := by
          have h1 : ∀ u : Fin N, E' w u * (if u ∈ off then leaveAdj P x u + leaveAdj P y u else 0) =
              if u ∈ off then (leaveAdj P w u - h / (N : ℝ)) * (leaveAdj P x u + leaveAdj P y u) else 0 := by
            intro u; split_ifs with hu
            · rcases (Finset.mem_filter.mp hu).2 with ⟨hux, huy⟩
              simp [E', A', J', principalOffTwo, hwx, hwy, hux, huy]
            · simp
          simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
          congr 1; ext u; simp
        rw [hE', ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _; ring
      have hEz_sq : ∑ w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y,
          (Matrix.toEuclideanCLM (𝕜 := ℝ) E' z w) ^ 2 ≤ 8 * cSpecConst ^ 2 * h ^ 2 := by
        calc ∑ w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y,
              (Matrix.toEuclideanCLM (𝕜 := ℝ) E' z w) ^ 2
            ≤ ∑ w : Fin N, (Matrix.toEuclideanCLM (𝕜 := ℝ) E' z w) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) E' z‖ ^ 2 := by
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              apply Finset.sum_congr rfl; intro w _; rw [Real.norm_eq_abs, sq_abs]
          _ ≤ (matOpNorm E' * ‖z‖) ^ 2 := by
              apply pow_le_pow_left₀ (norm_nonneg _)
              rw [matOpNorm_eq_toEuclideanCLM]; exact ContinuousLinearMap.le_opNorm _ z
          _ = matOpNorm E' ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
          _ ≤ (cSpecConst * Real.sqrt h) ^ 2 * (8 * h) := by
              have hE_sq : matOpNorm E' ^ 2 ≤ (cSpecConst * Real.sqrt h) ^ 2 :=
                pow_le_pow_left₀ (matOpNorm_nonneg _) hF.1 2
              exact mul_le_mul hE_sq hz_norm_sq (sq_nonneg _) (sq_nonneg _)
          _ = 8 * cSpecConst ^ 2 * h ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (le_of_lt hh_pos)]; ring
      have hact_card : ((activeEndpoints ((packingLevelEquivColoredZero N i) P) x y).card : ℝ) ≤ 4 * h := by
        calc ((activeEndpoints ((packingLevelEquivColoredZero N i) P) x y).card : ℝ)
            ≤ ∑ w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y,
                (leaveAdj P x w + leaveAdj P y w) := by
              have hc : ((activeEndpoints ((packingLevelEquivColoredZero N i) P) x y).card : ℝ) =
                  ∑ _w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y, (1 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [hc]; apply Finset.sum_le_sum; intro w hw
              rcases Finset.mem_filter.mp hw with ⟨_, _, _, hne⟩
              rw [← leaveAdj_eq_leaveAdjMat, ← leaveAdj_eq_leaveAdjMat] at hne
              rcases leaveAdj_zero_or_one P x w with h1 | h1 <;>
              rcases leaveAdj_zero_or_one P y w with h2 | h2 <;> simp_all
          _ ≤ ∑ w : Fin N, (leaveAdj P x w + leaveAdj P y w) :=
              Finset.sum_le_univ_sum_of_nonneg fun u => add_nonneg (leaveAdj_nonneg P x u) (leaveAdj_nonneg P y u)
          _ = ((leaveGraph N P.1).degree x : ℝ) + ((leaveGraph N P.1).degree y : ℝ) := by
              rw [Finset.sum_add_distrib, leaveAdj_row_sum, leaveAdj_row_sum]
          _ ≤ 4 * h := hF.2
      have hmean_sq : ((h / (N : ℝ)) * ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u)) ^ 2 ≤
          16 * h ^ 2 * p ^ 2 := by
        have hnn : 0 ≤ (h / (N : ℝ)) * ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ =>
            add_nonneg (leaveAdj_nonneg P x u) (leaveAdj_nonneg P y u))
        have hle : (h / (N : ℝ)) * ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u) ≤ 4 * h * p := by
          have hp_ge : h / (N : ℝ) ≤ p := by
            have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
            have hp_eq : p = h / ((N : ℝ) - 1) := by dsimp only [h]; field_simp [ne_of_gt hN1_pos]
            rw [hp_eq]
            exact div_le_div_of_nonneg_left (le_of_lt hh_pos) hN1_pos (by linarith)
          calc (h / (N : ℝ)) * ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u)
              ≤ p * (4 * h) := mul_le_mul hp_ge hz_l1
                (Finset.sum_nonneg fun u _ => add_nonneg (leaveAdj_nonneg P x u) (leaveAdj_nonneg P y u))
                (le_trans (by positivity) hp_ge)
            _ = 4 * h * p := by ring
        calc ((h / (N : ℝ)) * ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u)) ^ 2
            ≤ (4 * h * p) ^ 2 := pow_le_pow_left₀ hnn hle 2
          _ = 16 * h ^ 2 * p ^ 2 := by ring
      have hv_sum_le : ∑ w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y, v w ^ 2 ≤
          16 * cSpecConst ^ 2 * h ^ 2 + 128 * h ^ 3 * p ^ 2 := by
        calc ∑ w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y, v w ^ 2
            ≤ ∑ w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y,
                (2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) E' z w) ^ 2 +
                 2 * ((h / (N : ℝ)) * ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u)) ^ 2) := by
              apply Finset.sum_le_sum; intro w hw
              rcases Finset.mem_filter.mp hw with ⟨_, hwx, hwy, _⟩
              have hwoff : w ∈ off := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx, hwy⟩
              rw [hv_split w hwoff]
              nlinarith [sq_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) E' z w -
                (h / (N : ℝ)) * ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u))]
          _ = 2 * (∑ w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y,
                (Matrix.toEuclideanCLM (𝕜 := ℝ) E' z w) ^ 2) +
              2 * ((activeEndpoints ((packingLevelEquivColoredZero N i) P) x y).card : ℝ) *
                ((h / (N : ℝ)) * ∑ u ∈ off, (leaveAdj P x u + leaveAdj P y u)) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 2 * (8 * cSpecConst ^ 2 * h ^ 2) + 2 * (4 * h) * (16 * h ^ 2 * p ^ 2) := by
              have h2 := mul_le_mul hact_card hmean_sq (sq_nonneg _) (by positivity)
              linarith [hEz_sq, h2]
          _ = 16 * cSpecConst ^ 2 * h ^ 2 + 128 * h ^ 3 * p ^ 2 := by ring
      -- Wait: `2 * (16 C_spec^2 h^2 + 128 h^3 p^2) = 32 C_spec^2 h^2 + 256 h^3 p^2 ≤ 64 C_spec^2 h^2 + 512 h^3 p^2`!
      have hc_nonneg : 0 ≤ 32 * cSpecConst ^ 2 * h ^ 2 + 256 * h ^ 3 * p ^ 2 := by positivity
      linarith [hc_le, hv_sum_le]
    -- Step 2b: Pointwise on ANY `P`, the flip-average is `≤ N^4`!
    have hon_all : ∀ P : PackingLevel N i,
        let paths := altPaths ((packingLevelEquivColoredZero N i) P) x y
        (2 : ℝ) ^ (-(paths.card : ℤ)) * ∑ T ∈ paths.powerset,
          (rootTriangles (flipPackingPaths P hxy T) x - rootTriangles (flipPackingPaths P hxy T) y) ^ 2 ≤
          (N : ℝ) ^ 4 := by
      intro P paths
      have hterm : ∀ T ∈ paths.powerset,
          (rootTriangles (flipPackingPaths P hxy T) x - rootTriangles (flipPackingPaths P hxy T) y) ^ 2 ≤
          (N : ℝ) ^ 4 := by
        intro T _
        have hx0 := rootTriangles_nonneg (flipPackingPaths P hxy T) x
        have hy0 := rootTriangles_nonneg (flipPackingPaths P hxy T) y
        have hxN := rootTriangles_le_N_sq (flipPackingPaths P hxy T) x
        have hyN := rootTriangles_le_N_sq (flipPackingPaths P hxy T) y
        have habs : |rootTriangles (flipPackingPaths P hxy T) x - rootTriangles (flipPackingPaths P hxy T) y| ≤
            (N : ℝ) ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        calc (rootTriangles (flipPackingPaths P hxy T) x - rootTriangles (flipPackingPaths P hxy T) y) ^ 2
            = |rootTriangles (flipPackingPaths P hxy T) x - rootTriangles (flipPackingPaths P hxy T) y| ^ 2 :=
              (sq_abs _).symm
          _ ≤ ((N : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (N : ℝ) ^ 4 := by ring
      calc (2 : ℝ) ^ (-(paths.card : ℤ)) * ∑ T ∈ paths.powerset,
            (rootTriangles (flipPackingPaths P hxy T) x - rootTriangles (flipPackingPaths P hxy T) y) ^ 2
          ≤ (2 : ℝ) ^ (-(paths.card : ℤ)) * ∑ _T ∈ paths.powerset, (N : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = (2 : ℝ) ^ (-(paths.card : ℤ)) * ((2 : ℝ) ^ paths.card * (N : ℝ) ^ 4) := by
            rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = (N : ℝ) ^ 4 := by
            rw [← mul_assoc, ← zpow_natCast (2 : ℝ) paths.card, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              neg_add_cancel, zpow_zero, one_mul]
    -- Step 2c: Bound `P(¬FibreInvSpec h · x y) ≤ 6 * N^(-30)` using `prop_A6_degree_and_spectrum`!
    have hbad_prob : unifProb (fun P : PackingLevel N i => ¬FibreInvSpec h P x y) ≤
        6 * (N : ℝ) ^ (-30 : ℤ) := by
      refine (unifProb_mono ?_).trans hspec_tail
      intro P hnot hgood
      apply hnot
      have hrow : ∀ v : Fin N, ∑ w : Fin N, S.A P v w = ((leaveGraph N P.1).degree v : ℝ) := fun v => by
        change ∑ w : Fin N, leaveAdjMat ((packingLevelEquivColoredZero N i) P) v w = _
        simp_rw [← leaveAdj_eq_leaveAdjMat]; exact leaveAdj_row_sum P v
      have hA_eq : Matrix.of (S.A P) = Matrix.of (leaveAdj P) := by
        ext u v; simp only [Matrix.of_apply]; exact (leaveAdj_eq_leaveAdjMat P u v).symm
      exact fibreInvSpec_of_spec_good hN hh_ge1 hdeg_regime
        (fun v => by simpa [hrow v] using hgood.1 v)
        (by simpa [hA_eq] using hgood.2.1)
    -- Step 2d: Split `unifExp` on `FibreInvSpec` vs `¬FibreInvSpec`!
    let Mgood : ℝ := (64 * cSpecConst ^ 2) * h ^ 2 + 512 * h ^ 3 * p ^ 2
    have hsplit_exp : unifExp (fun P : PackingLevel N i =>
        let paths := altPaths ((packingLevelEquivColoredZero N i) P) x y
        (2 : ℝ) ^ (-(paths.card : ℤ)) * ∑ T ∈ paths.powerset,
          (rootTriangles (flipPackingPaths P hxy T) x - rootTriangles (flipPackingPaths P hxy T) y) ^ 2) ≤
        Mgood + (N : ℝ) ^ 4 * unifProb (fun P : PackingLevel N i => ¬FibreInvSpec h P x y) :=
      unifExp_split_of_event (fun P => FibreInvSpec h P x y) _ Mgood ((N : ℝ) ^ 4)
        (by dsimp only [Mgood]; positivity) hon_good hon_all
    have htail_le : (N : ℝ) ^ 4 * (6 * (N : ℝ) ^ (-30 : ℤ)) ≤ 2 * h ^ 2 := by
      have h1 : (N : ℝ) ^ 4 * (6 * (N : ℝ) ^ (-30 : ℤ)) = 6 * (N : ℝ) ^ (-26 : ℤ) := by
        rw [show (N : ℝ) ^ 4 = (N : ℝ) ^ (4 : ℤ) by norm_cast]
        ring_nf; rw [← zpow_add₀ (ne_of_gt hN_pos)]; norm_num
      rw [h1]
      have h26 : (N : ℝ) ^ (-26 : ℤ) ≤ (100 : ℝ) ^ (-1 : ℤ) := by
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
        calc (N : ℝ) ^ (-26 : ℤ)
            ≤ (N : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hN_ge1 (by omega)
          _ ≤ (100 : ℝ) ^ (-1 : ℤ) := by
              rw [_root_.zpow_neg_one, _root_.zpow_neg_one]; exact inv_anti₀ (by norm_num) hN100
      have h100 : 6 * (100 : ℝ) ^ (-1 : ℤ) ≤ 2 := by norm_num
      have hh2 : 1 ≤ h ^ 2 := by nlinarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hbad_prob (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 4)
    have hcomb := hsplit_exp.trans (add_le_add (le_refl Mgood) (hmul.trans htail_le))
    refine hcomb.trans ?_
    unfold cTauVarConst
    dsimp only [Mgood]
    have hdiff : 2 * (32 * cSpecConst ^ 2 + 257) * (h ^ 2 + h ^ 3 * p ^ 2) -
        (64 * cSpecConst ^ 2 * h ^ 2 + 512 * h ^ 3 * p ^ 2 + 2 * h ^ 2) =
        512 * h ^ 2 + 2 * h ^ 3 * p ^ 2 + 64 * cSpecConst ^ 2 * h ^ 3 * p ^ 2 := by ring
    have hpos : 0 ≤ 512 * h ^ 2 + 2 * h ^ 3 * p ^ 2 + 64 * cSpecConst ^ 2 * h ^ 3 * p ^ 2 := by
      positivity
    clear hspec_tail hbad_prob hsplit_exp hmul hcomb
    linarith
  -- Step 3: Average `hpair_bound` over all `(x, y) : Fin N × Fin N`!
  simp_rw [hpair_id]
  unfold unifExp
  rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm]
  have hcomm_y : ∑ x : Fin N, ∑ P : PackingLevel N i, ∑ y : Fin N, (rootTriangles P x - rootTriangles P y) ^ 2 =
      ∑ x : Fin N, ∑ y : Fin N, ∑ P : PackingLevel N i, (rootTriangles P x - rootTriangles P y) ^ 2 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hcomm_y, Finset.sum_div]
  have hdiv_inner : ∀ x : Fin N,
      (∑ y : Fin N, ∑ P : PackingLevel N i, (rootTriangles P x - rootTriangles P y) ^ 2) /
        (Fintype.card (PackingLevel N i) : ℝ) =
      ∑ y : Fin N, unifExp (fun P : PackingLevel N i => (rootTriangles P x - rootTriangles P y) ^ 2) := by
    intro x; rw [Finset.sum_div]; rfl
  simp_rw [hdiv_inner]
  calc (2 * (N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N, ∑ y : Fin N,
        unifExp (fun P : PackingLevel N i => (rootTriangles P x - rootTriangles P y) ^ 2)
      ≤ (2 * (N : ℝ) ^ 2)⁻¹ * ∑ _x : Fin N, ∑ _y : Fin N,
          (2 * cTauVarConst * (h ^ 2 + h ^ 3 * p ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro y _
        by_cases hxy : x = y
        · subst hxy
          have h0 : unifExp (fun P : PackingLevel N i => (rootTriangles P x - rootTriangles P x) ^ 2) = 0 := by
            unfold unifExp; simp
          rw [h0]; positivity [cTauVarConst_pos]
        · exact hpair_bound x y hxy
    _ = cTauVarConst * (h ^ 2 + h ^ 3 * p ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hN_pos]

/-! ### Part 4: Proposition A.11 (`prop:app-two-anchor-tr`) & Proposition 4.2 (`prop:dense-ratio`) -/

/-- The count `W_3` of ordered 3-edge walks `(x, u, v, y)` with all four vertices distinct:
    `W_3 = ∑_{x ≠ y} a^T A' b`. -/
def walk3Distinct {N i : ℕ} (P : PackingLevel N i) : ℝ :=
  ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
    ∑ u ∈ (Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y)),
      ∑ v ∈ (Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y)),
        leaveAdj P x u * leaveAdj P u v * leaveAdj P y v

/-- Two-anchor quadratic form `(a - b)^T A' (a - b)` for distinct anchors `x, y`. -/
def anchorDiffQuad {N i : ℕ} (P : PackingLevel N i) (x y : Fin N) : ℝ :=
  ∑ u ∈ (Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y)),
    ∑ v ∈ (Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y)),
      (leaveAdj P x u - leaveAdj P y u) * leaveAdj P u v * (leaveAdj P x v - leaveAdj P y v)

/-- Exact identity summing `(a - b)^T A' (a - b)` over all ordered distinct pairs `(x, y)`:
    `∑_{x ≠ y} (a - b)^T A' (a - b) = 2 (N - 3) tr(A^3) - 2 W_3`. -/
lemma sum_anchorDiffQuad_eq {N i : ℕ} (hN : 3 ≤ N) (P : PackingLevel N i) :
    ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x, anchorDiffQuad P x y =
      2 * ((N : ℝ) - 3) * traceA3 P - 2 * walk3Distinct P := by
  classical
  -- First, for any fixed `x ≠ y`, expand `(a - b)^T A' (a - b) = a^T A' a + b^T A' b - 2 a^T A' b`.
  have hexpand : ∀ x : Fin N, ∀ y ∈ Finset.univ.erase x,
      anchorDiffQuad P x y =
      (∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
        ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), leaveAdj P x u * leaveAdj P u v * leaveAdj P x v) +
      (∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
        ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), leaveAdj P y u * leaveAdj P u v * leaveAdj P y v) -
      2 * (∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
        ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), leaveAdj P x u * leaveAdj P u v * leaveAdj P y v) := by
    intro x y _
    set off := Finset.univ.filter (fun w : Fin N => w ≠ x ∧ w ≠ y)
    have hsym : ∑ u ∈ off, ∑ v ∈ off, leaveAdj P y u * leaveAdj P u v * leaveAdj P x v =
        ∑ u ∈ off, ∑ v ∈ off, leaveAdj P x u * leaveAdj P u v * leaveAdj P y v := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      apply Finset.sum_congr rfl; intro u _
      rw [leaveAdj_symm P v u]; ring
    unfold anchorDiffQuad
    change ∑ u ∈ off, ∑ v ∈ off, _ = _
    have h1 : ∀ u v : Fin N,
        (leaveAdj P x u - leaveAdj P y u) * leaveAdj P u v * (leaveAdj P x v - leaveAdj P y v) =
        leaveAdj P x u * leaveAdj P u v * leaveAdj P x v +
        leaveAdj P y u * leaveAdj P u v * leaveAdj P y v -
        leaveAdj P x u * leaveAdj P u v * leaveAdj P y v -
        leaveAdj P y u * leaveAdj P u v * leaveAdj P x v := fun u v => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith [hsym]
  -- Second, for fixed `x ≠ y`, `a^T A' a = τ_x - 2 A_{xy} ∑_w A_{xw} A_{yw}`!
  have ha_part : ∀ x : Fin N, ∀ y ∈ Finset.univ.erase x,
      (∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
        ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), leaveAdj P x u * leaveAdj P u v * leaveAdj P x v) =
      rootTriangles P x - 2 * ∑ w : Fin N, leaveAdj P x y * leaveAdj P y w * leaveAdj P x w := by
    intro x y hy
    have hne : y ≠ x := Finset.ne_of_mem_erase hy
    set off := Finset.univ.filter (fun w : Fin N => w ≠ x ∧ w ≠ y)
    have hcompl : ∀ g : Fin N → ℝ, ∑ u : Fin N, g u = (∑ u ∈ off, g u) + g x + g y := by
      intro g
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y),
          ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x⟩)]
      have hoff : (Finset.univ.erase y).erase x = off := by
        ext u; simp only [off, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
      rw [hoff]
    have htau : rootTriangles P x =
        (∑ u ∈ off, ∑ v ∈ off, leaveAdj P x u * leaveAdj P u v * leaveAdj P x v) +
        2 * ∑ w : Fin N, leaveAdj P x y * leaveAdj P y w * leaveAdj P x w := by
      unfold rootTriangles
      rw [hcompl]
      have hx0 : ∑ v : Fin N, leaveAdj P x x * leaveAdj P x v * leaveAdj P x v = 0 := by
        simp [leaveAdj_diag]
      rw [hx0, add_zero]
      have hinner : ∀ u ∈ off, ∑ v : Fin N, leaveAdj P x u * leaveAdj P u v * leaveAdj P x v =
          (∑ v ∈ off, leaveAdj P x u * leaveAdj P u v * leaveAdj P x v) +
          leaveAdj P x u * leaveAdj P u y * leaveAdj P x y := by
        intro u _; rw [hcompl]; simp [leaveAdj_diag]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have htail : ∑ u ∈ off, leaveAdj P x u * leaveAdj P u y * leaveAdj P x y =
          ∑ w : Fin N, leaveAdj P x y * leaveAdj P y w * leaveAdj P x w := by
        rw [hcompl (fun w => leaveAdj P x y * leaveAdj P y w * leaveAdj P x w)]
        simp only [leaveAdj_diag, mul_zero, zero_mul, add_zero]
        apply Finset.sum_congr rfl; intro u _
        rw [leaveAdj_symm P u y]; ring
      linarith
    linarith
  -- Third, sum `a^T A' a` over `y ∈ univ.erase x` to get `(N - 3) τ_x`!
  have hsum_a : ∀ x : Fin N,
      ∑ y ∈ Finset.univ.erase x,
        (∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
          ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), leaveAdj P x u * leaveAdj P u v * leaveAdj P x v) =
      ((N : ℝ) - 3) * rootTriangles P x := by
    intro x
    rw [Finset.sum_congr rfl (ha_part x), Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hrem : ∑ y ∈ Finset.univ.erase x, ∑ w : Fin N, leaveAdj P x y * leaveAdj P y w * leaveAdj P x w =
        rootTriangles P x := by
      unfold rootTriangles
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
      simp [leaveAdj_diag]
    rw [hrem]; ring
  -- Fourth, by symmetry `∑_{x ≠ y} b^T A' b = ∑_{x ≠ y} a^T A' a = (N - 3) tr(A^3)`!
  have hswap : ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
      (∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
        ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), leaveAdj P y u * leaveAdj P u v * leaveAdj P y v) =
      ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
      (∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
        ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), leaveAdj P x u * leaveAdj P u v * leaveAdj P x v) := by
    have h1 : ∀ f : Fin N → Fin N → ℝ,
        ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x, f x y =
        ∑ y : Fin N, ∑ x ∈ Finset.univ.erase y, f x y := by
      intro f
      have hite : ∀ x : Fin N, ∑ y ∈ Finset.univ.erase x, f x y =
          ∑ y : Fin N, if y ≠ x then f x y else 0 := fun x => by
        rw [← Finset.sum_filter]; congr 1; ext y; simp
      have hite2 : ∀ y : Fin N, ∑ x ∈ Finset.univ.erase y, f x y =
          ∑ x : Fin N, if x ≠ y then f x y else 0 := fun y => by
        rw [← Finset.sum_filter]; congr 1; ext x; simp
      simp_rw [hite, hite2]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro x _
      by_cases h : x = y <;> simp [h, Ne.symm]
    rw [h1]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro x _
    have heq : Finset.univ.filter (fun w : Fin N => w ≠ x ∧ w ≠ y) =
        Finset.univ.filter (fun w : Fin N => w ≠ y ∧ w ≠ x) := by ext w; simp; tauto
    rw [heq]
  have hsum_step : ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x, anchorDiffQuad P x y =
      (∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
        (∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
          ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), leaveAdj P x u * leaveAdj P u v * leaveAdj P x v)) +
      (∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
        (∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
          ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), leaveAdj P y u * leaveAdj P u v * leaveAdj P y v)) -
      2 * walk3Distinct P := by
    unfold walk3Distinct
    have hinner : ∀ x : Fin N, ∑ y ∈ Finset.univ.erase x, anchorDiffQuad P x y =
        (∑ y ∈ Finset.univ.erase x,
          (∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
            ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), leaveAdj P x u * leaveAdj P u v * leaveAdj P x v)) +
        (∑ y ∈ Finset.univ.erase x,
          (∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
            ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), leaveAdj P y u * leaveAdj P u v * leaveAdj P y v)) -
        2 * (∑ y ∈ Finset.univ.erase x,
          (∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
            ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), leaveAdj P x u * leaveAdj P u v * leaveAdj P y v)) := by
      intro x
      rw [Finset.sum_congr rfl (hexpand x), Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_step, hswap]
  simp_rw [hsum_a, ← Finset.mul_sum]
  unfold traceA3; ring

/-- Comparison between `W_3` and `∑_{u, v} A_{uv} d_u d_v`:
    `0 ≤ ∑_{u, v} A_{uv} d_u d_v - W_3 ≤ 2 ∑_u d_u^2 + tr(A^3)`. -/
lemma walk3Distinct_sub_adjDegProd {N i : ℕ} (P : PackingLevel N i) :
    let adjDegProd := ∑ u : Fin N, ∑ v : Fin N,
      leaveAdj P u v * ((leaveGraph N P.1).degree u : ℝ) * ((leaveGraph N P.1).degree v : ℝ)
    0 ≤ adjDegProd - walk3Distinct P ∧
    adjDegProd - walk3Distinct P ≤ 2 * (∑ u : Fin N, ((leaveGraph N P.1).degree u : ℝ) ^ 2) + traceA3 P := by
  classical
  intro adjDegProd
  -- Rewrite `adjDegProd` as a 4-fold sum `∑_{x,y,u,v} A_{xu} A_{uv} A_{vy}`!
  have hprod_eq : adjDegProd =
      ∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        leaveAdj P x u * leaveAdj P u v * leaveAdj P y v := by
    dsimp only [adjDegProd]
    have h1 : ∀ u v : Fin N,
        leaveAdj P u v * ((leaveGraph N P.1).degree u : ℝ) * ((leaveGraph N P.1).degree v : ℝ) =
        ∑ x : Fin N, ∑ y : Fin N, leaveAdj P x u * leaveAdj P u v * leaveAdj P y v := by
      intro u v
      rw [← leaveAdj_row_sum P u, ← leaveAdj_row_sum P v]
      calc leaveAdj P u v * (∑ x : Fin N, leaveAdj P u x) * (∑ y : Fin N, leaveAdj P v y)
          = (∑ x : Fin N, leaveAdj P u v * leaveAdj P u x) * (∑ y : Fin N, leaveAdj P v y) := by
              congr 1; exact Finset.mul_sum _ _ _
        _ = ∑ x : Fin N, (leaveAdj P u v * leaveAdj P u x) * (∑ y : Fin N, leaveAdj P v y) :=
              Finset.sum_mul _ _ _
        _ = ∑ x : Fin N, ∑ y : Fin N, leaveAdj P x u * leaveAdj P u v * leaveAdj P y v := by
              apply Finset.sum_congr rfl; intro x _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
              rw [leaveAdj_symm P u x, leaveAdj_symm P v y]; ring
    simp_rw [h1]
    have hswap1 : ∑ u : Fin N, ∑ v : Fin N, ∑ x : Fin N, ∑ y : Fin N,
        leaveAdj P x u * leaveAdj P u v * leaveAdj P y v =
        ∑ x : Fin N, ∑ u : Fin N, ∑ v : Fin N, ∑ y : Fin N,
        leaveAdj P x u * leaveAdj P u v * leaveAdj P y v := by
      have ha : ∑ u : Fin N, ∑ v : Fin N, ∑ x : Fin N, ∑ y : Fin N,
          leaveAdj P x u * leaveAdj P u v * leaveAdj P y v =
          ∑ u : Fin N, ∑ x : Fin N, ∑ v : Fin N, ∑ y : Fin N,
          leaveAdj P x u * leaveAdj P u v * leaveAdj P y v :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [ha, Finset.sum_comm]
    have h2 : ∑ x : Fin N, ∑ u : Fin N, ∑ v : Fin N, ∑ y : Fin N,
        leaveAdj P x u * leaveAdj P u v * leaveAdj P y v =
        ∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        leaveAdj P x u * leaveAdj P u v * leaveAdj P y v := by
      apply Finset.sum_congr rfl; intro x _
      have ha : ∑ u : Fin N, ∑ v : Fin N, ∑ y : Fin N, leaveAdj P x u * leaveAdj P u v * leaveAdj P y v =
          ∑ u : Fin N, ∑ y : Fin N, ∑ v : Fin N, leaveAdj P x u * leaveAdj P u v * leaveAdj P y v :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [ha, Finset.sum_comm]
    exact hswap1.trans h2
  -- Rewrite `walk3Distinct P` as the same 4-fold sum with indicator `x ≠ y ∧ u ≠ y ∧ v ≠ x`
  -- (since `A_{xu} = 0` for `u = x` and `A_{yv} = 0` for `v = y`)!
  have hwalk_eq : walk3Distinct P =
      ∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        if x ≠ y ∧ u ≠ y ∧ v ≠ x then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0 := by
    unfold walk3Distinct
    apply Finset.sum_congr rfl; intro x _
    have houter : ∀ f : Fin N → ℝ,
        ∑ y ∈ Finset.univ.erase x, f y = ∑ y : Fin N, if x ≠ y then f y else 0 := fun f => by
      rw [← Finset.sum_filter]; congr 1; ext y; simp [ne_comm]
    rw [houter]
    apply Finset.sum_congr rfl; intro y _
    by_cases hxy : x ≠ y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxy)]
      have hu : ∀ g : Fin N → ℝ,
          ∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y), g u =
          ∑ u : Fin N, if u ≠ x ∧ u ≠ y then g u else 0 := fun g => by
        rw [← Finset.sum_filter]
      rw [hu]
      apply Finset.sum_congr rfl; intro u _
      by_cases hux : u = x
      · subst hux; simp [leaveAdj_diag]
      · by_cases huy : u ≠ y
        · simp only [hux, huy, hxy, not_false_eq_true, and_self, true_and, ↓reduceIte, ne_eq]
          rw [hu]
          apply Finset.sum_congr rfl; intro v _
          by_cases hvy : v = y
          · subst hvy; simp [leaveAdj_diag]
          · by_cases hvx : v ≠ x <;> simp [hvy, hvx]
        · simp [huy]
    · simp [hxy]
  rw [hprod_eq, hwalk_eq]
  have hdiff : (∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        leaveAdj P x u * leaveAdj P u v * leaveAdj P y v) -
      (∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        if x ≠ y ∧ u ≠ y ∧ v ≠ x then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) =
      ∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        if ¬(x ≠ y ∧ u ≠ y ∧ v ≠ x) then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0 := by
    simp_rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> ring
  rw [hdiff]
  refine ⟨Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (leaveAdj_nonneg P x u) (leaveAdj_nonneg P u v)) (leaveAdj_nonneg P y v), ?_⟩
  -- Pointwise: `1_{¬(x ≠ y ∧ u ≠ y ∧ v ≠ x)} ≤ 1_{x = y} + 1_{u = y} + 1_{v = x}`!
  have hpoint : ∀ x y u v : Fin N,
      (if ¬(x ≠ y ∧ u ≠ y ∧ v ≠ x) then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) ≤
      (if x = y then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) +
      (if u = y then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) +
      (if v = x then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) := by
    intro x y u v
    have hnn : 0 ≤ leaveAdj P x u * leaveAdj P u v * leaveAdj P y v :=
      mul_nonneg (mul_nonneg (leaveAdj_nonneg P x u) (leaveAdj_nonneg P u v)) (leaveAdj_nonneg P y v)
    by_cases h1 : x = y <;> by_cases h2 : u = y <;> by_cases h3 : v = x <;> simp_all
  have hsum_le : (∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        if ¬(x ≠ y ∧ u ≠ y ∧ v ≠ x) then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) ≤
      (∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        if x = y then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) +
      (∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        if u = y then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) +
      (∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        if v = x then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpoint x y u v
  -- Evaluate the three sums cleanly!
  have hterm1 : (∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        if x = y then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) = traceA3 P := by
    unfold traceA3 rootTriangles
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx.symm]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hterm2 : (∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        if u = y then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) ≤
        ∑ u : Fin N, ((leaveGraph N P.1).degree u : ℝ) ^ 2 := by
    have hinner : ∀ x y : Fin N,
        (∑ u : Fin N, ∑ v : Fin N, if u = y then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) =
        ∑ v : Fin N, leaveAdj P x y * leaveAdj P y v * leaveAdj P y v := by
      intro x y
      rw [Finset.sum_eq_single y]
      · simp
      · intro u _ huy; simp [huy]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    simp_rw [hinner]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro y _
    calc ∑ x : Fin N, ∑ v : Fin N, leaveAdj P x y * leaveAdj P y v * leaveAdj P y v
        ≤ ∑ x : Fin N, ∑ v : Fin N, leaveAdj P x y * leaveAdj P y v * 1 := by
          apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro v _
          exact mul_le_mul_of_nonneg_left (leaveAdj_le_one P y v)
            (mul_nonneg (leaveAdj_nonneg P x y) (leaveAdj_nonneg P y v))
      _ = (∑ x : Fin N, leaveAdj P y x) * (∑ v : Fin N, leaveAdj P y v) := by
          simp_rw [mul_one, leaveAdj_symm P _ y, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = ((leaveGraph N P.1).degree y : ℝ) ^ 2 := by rw [leaveAdj_row_sum, sq]
  have hterm3 : (∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        if v = x then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) ≤
        ∑ u : Fin N, ((leaveGraph N P.1).degree u : ℝ) ^ 2 := by
    have hinner : ∀ x y u : Fin N,
        (∑ v : Fin N, if v = x then leaveAdj P x u * leaveAdj P u v * leaveAdj P y v else 0) =
        leaveAdj P x u * leaveAdj P u x * leaveAdj P y x := by
      intro x y u
      rw [Finset.sum_eq_single x]
      · simp
      · intro v _ hvx; simp [hvx]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    simp_rw [hinner]
    apply Finset.sum_le_sum; intro x _
    calc ∑ y : Fin N, ∑ u : Fin N, leaveAdj P x u * leaveAdj P u x * leaveAdj P y x
        ≤ ∑ y : Fin N, ∑ u : Fin N, leaveAdj P x u * 1 * leaveAdj P y x := by
          apply Finset.sum_le_sum; intro y _; apply Finset.sum_le_sum; intro u _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (leaveAdj_le_one P u x) (leaveAdj_nonneg P x u))
            (leaveAdj_nonneg P y x)
      _ = (∑ y : Fin N, leaveAdj P x y) * (∑ u : Fin N, leaveAdj P x u) := by
          simp_rw [mul_one, leaveAdj_symm P _ x, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = ((leaveGraph N P.1).degree x : ℝ) ^ 2 := by rw [leaveAdj_row_sum, sq]
  linarith [hsum_le, hterm1, hterm2, hterm3]

/-- Exact expansion `∑_{u, v} A_{uv} d_u d_v = N h^3 + 2 h ∑ δ_u^2 + δ^T (A - h Π) δ`. -/
lemma adjDegProd_expand {N i : ℕ} (hN : 2 ≤ N) (hi : 6 * i ≤ N * (N - 1)) (P : PackingLevel N i) :
    let h := ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p
    let δ : Fin N → ℝ := fun u => ((leaveGraph N P.1).degree u : ℝ) - h
    ∑ u : Fin N, ∑ v : Fin N,
      leaveAdj P u v * ((leaveGraph N P.1).degree u : ℝ) * ((leaveGraph N P.1).degree v : ℝ) =
    (N : ℝ) * h ^ 3 + 2 * h * (∑ u : Fin N, δ u ^ 2) +
      ∑ u : Fin N, ∑ v : Fin N, δ u * (Matrix.of (leaveAdj P) - h • uniformProj N) u v * δ v := by
  intro h δ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsum_deg : ∑ u : Fin N, ((leaveGraph N P.1).degree u : ℝ) = (N : ℝ) * h := by
    have h1 := leaveAdj_sum_all hi P
    simp_rw [leaveAdj_row_sum] at h1
    rw [h1]
    dsimp only [h, ordinarySwitchSystem]
    have hcast : ((N * (N - 1) - 6 * i : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) - 6 * (i : ℝ) := by
      rw [Nat.cast_sub hi, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_mul]; norm_num
    rw [hcast]
    have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    field_simp [ne_of_gt hN_pos, hN1_ne]
  have hsum_delta : ∑ u : Fin N, δ u = 0 := by
    dsimp only [δ]
    rw [Finset.sum_sub_distrib, hsum_deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_self]
  have hPi_zero : ∑ u : Fin N, ∑ v : Fin N, δ u * (h • uniformProj N) u v * δ v = 0 := by
    simp only [Matrix.smul_apply, smul_eq_mul, uniformProj, Matrix.of_apply]
    have h1 : ∑ u : Fin N, ∑ v : Fin N, δ u * (h * (1 / (N : ℝ))) * δ v =
        (h * (1 / (N : ℝ))) * (∑ u : Fin N, δ u) * (∑ v : Fin N, δ v) := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; ring
    rw [h1, hsum_delta]; ring
  have hd_eq : ∀ u : Fin N, ((leaveGraph N P.1).degree u : ℝ) = h + δ u := fun u => by dsimp only [δ]; ring
  simp_rw [hd_eq]
  have hexp : ∀ u v : Fin N,
      leaveAdj P u v * (h + δ u) * (h + δ v) =
      h ^ 2 * leaveAdj P u v + h * (δ u * leaveAdj P u v) + h * (δ v * leaveAdj P u v) +
      δ u * leaveAdj P u v * δ v := fun u v => by ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : ∑ u : Fin N, ∑ v : Fin N, h ^ 2 * leaveAdj P u v = (N : ℝ) * h ^ 3 := by
    simp_rw [← Finset.mul_sum, leaveAdj_row_sum]; rw [hsum_deg]; ring
  have h2 : ∑ u : Fin N, ∑ v : Fin N, h * (δ u * leaveAdj P u v) = h * ∑ u : Fin N, δ u ^ 2 := by
    simp_rw [← Finset.mul_sum]
    congr 1
    have ha : ∀ u : Fin N, δ u * ∑ v : Fin N, leaveAdj P u v = h * δ u + δ u ^ 2 := fun u => by
      rw [leaveAdj_row_sum, hd_eq]; ring
    simp_rw [ha, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_delta, mul_zero, zero_add]
  have h3 : ∑ u : Fin N, ∑ v : Fin N, h * (δ v * leaveAdj P u v) = h * ∑ u : Fin N, δ u ^ 2 := by
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have ha : ∀ v : Fin N, ∑ u : Fin N, δ v * leaveAdj P u v = h * δ v + δ v ^ 2 := fun v => by
      simp_rw [leaveAdj_symm P _ v]
      rw [← Finset.mul_sum, leaveAdj_row_sum, hd_eq]; ring
    simp_rw [ha, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_delta, mul_zero, zero_add]
  have h4 : ∑ u : Fin N, ∑ v : Fin N, δ u * (Matrix.of (leaveAdj P) - h • uniformProj N) u v * δ v =
      ∑ u : Fin N, ∑ v : Fin N, δ u * leaveAdj P u v * δ v := by
    have hs : ∀ u v : Fin N,
        δ u * (Matrix.of (leaveAdj P) - h • uniformProj N) u v * δ v =
        δ u * leaveAdj P u v * δ v - δ u * (h • uniformProj N) u v * δ v := fun u v => by
      simp [Matrix.sub_apply]; ring
    simp_rw [hs, Finset.sum_sub_distrib, hPi_zero, sub_zero]
  rw [h1, h2, h3, h4]; ring

/-- Explicit two-anchor triangle expectation error constant. -/
noncomputable def cTwoAnchorConst : ℝ := 2 * (2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 12) + 8

lemma cTwoAnchorConst_pos : 0 < cTwoAnchorConst := by
  unfold cTwoAnchorConst; positivity [cSpecConst_pos]

private lemma anchorDiffQuad_unifExp_abs_le {N i : ℕ} (hN : 100 ≤ N) (hi : 6 * i ≤ N * (N - 1))
    [Nonempty (PackingLevel N i)] {x y : Fin N} (hxy : x ≠ y) :
    let p := (ordinarySwitchSystem N i (by omega) hi).p
    let h := ((N : ℝ) - 1) * p
    |unifExp (fun P : PackingLevel N i => anchorDiffQuad P x y)| ≤ 2 * h := by
  classical
  intro p h
  set S := ordinarySwitchSystem N i (by omega) hi
  have hmean := fun (u v : Fin N) (huv : u ≠ v) => ordinarySwitchSystem_edge_mean N i (by omega) hi huv
  rw [unifExp_eq_pathFlipAvg hxy]
  -- Show pointwise that `|(2^-|paths|) ∑_{T ⊆ paths} anchorDiffQuad (flip T P) x y| ≤ d_x + d_y`!
  have hpt : ∀ P : PackingLevel N i,
        let paths := altPaths ((packingLevelEquivColoredZero N i) P) x y
        |(2 : ℝ) ^ (-(paths.card : ℤ)) * ∑ T ∈ paths.powerset, anchorDiffQuad (flipPackingPaths P hxy T) x y| ≤
          ((leaveGraph N P.1).degree x : ℝ) + ((leaveGraph N P.1).degree y : ℝ) := by
      intro P paths
      let off : Finset (Fin N) := Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y)
      -- For every `T ∈ paths.powerset`, rewrite `anchorDiffQuad` as a double sum over `paths`!
      have hquad_T : ∀ T ∈ paths.powerset,
          anchorDiffQuad (flipPackingPaths P hxy T) x y =
          ∑ γ₁ ∈ paths, ∑ γ₂ ∈ paths,
            ((if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₂ ∈ T then (-1 : ℝ) else 1)) *
            (∑ u ∈ pathEndpoints ((packingLevelEquivColoredZero N i) P) x y γ₁,
              ∑ v ∈ pathEndpoints ((packingLevelEquivColoredZero N i) P) x y γ₂,
                (leaveAdj P x u - leaveAdj P y u) * leaveAdj P u v * (leaveAdj P x v - leaveAdj P y v)) := by
        intro T hTmem
        have hT : T ⊆ paths := Finset.mem_powerset.mp hTmem
        unfold anchorDiffQuad
        -- Restrict `u, v ∈ off` to `activeEndpoints`:
        have hact_sub : activeEndpoints ((packingLevelEquivColoredZero N i) P) x y ⊆ off := by
          intro w hw; rcases Finset.mem_filter.mp hw with ⟨_, hwx, hwy, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx, hwy⟩
        have hrestrict : ∑ u ∈ off, ∑ v ∈ off,
              (leaveAdj (flipPackingPaths P hxy T) x u - leaveAdj (flipPackingPaths P hxy T) y u) *
              leaveAdj (flipPackingPaths P hxy T) u v *
              (leaveAdj (flipPackingPaths P hxy T) x v - leaveAdj (flipPackingPaths P hxy T) y v) =
            ∑ u ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y,
              ∑ v ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y,
                (leaveAdj (flipPackingPaths P hxy T) x u - leaveAdj (flipPackingPaths P hxy T) y u) *
                leaveAdj P u v *
                (leaveAdj (flipPackingPaths P hxy T) x v - leaveAdj (flipPackingPaths P hxy T) y v) := by
          symm
          refine (Finset.sum_congr rfl fun u hu => ?_).trans (Finset.sum_subset hact_sub ?_)
          · rcases Finset.mem_filter.mp hu with ⟨_, hux, huy, _⟩
            refine (Finset.sum_congr rfl fun v hv => ?_).trans (Finset.sum_subset hact_sub ?_)
            · rcases Finset.mem_filter.mp hv with ⟨_, hvx, hvy, _⟩
              rw [flipPackingPaths_leaveAdj_off P hxy hT hux huy hvx hvy]
            · intro v hvoff hvnot
              rcases (Finset.mem_filter.mp hvoff).2 with ⟨hvx, hvy⟩
              rw [flipPackingPaths_leaveAdj_diff_inactive P hxy hT hvx hvy hvnot, mul_zero]
          · intro u huoff hunot
            rcases (Finset.mem_filter.mp huoff).2 with ⟨hux, huy⟩
            apply Finset.sum_eq_zero; intro v _
            rw [flipPackingPaths_leaveAdj_diff_inactive P hxy hT hux huy hunot, zero_mul, zero_mul]
        rw [hrestrict, sum_activeEndpoints_eq_sum_altPaths _ hxy]
        apply Finset.sum_congr rfl; intro γ₁ h1
        have hinner : ∀ u ∈ pathEndpoints ((packingLevelEquivColoredZero N i) P) x y γ₁,
            ∑ v ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y,
              (leaveAdj (flipPackingPaths P hxy T) x u - leaveAdj (flipPackingPaths P hxy T) y u) *
              leaveAdj P u v *
              (leaveAdj (flipPackingPaths P hxy T) x v - leaveAdj (flipPackingPaths P hxy T) y v) =
            ∑ γ₂ ∈ paths, ∑ v ∈ pathEndpoints ((packingLevelEquivColoredZero N i) P) x y γ₂,
              ((if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₂ ∈ T then (-1 : ℝ) else 1)) *
              ((leaveAdj P x u - leaveAdj P y u) * leaveAdj P u v * (leaveAdj P x v - leaveAdj P y v)) := by
          intro u hu
          rw [sum_activeEndpoints_eq_sum_altPaths _ hxy]
          apply Finset.sum_congr rfl; intro γ₂ h2
          apply Finset.sum_congr rfl; intro v hv
          rw [flipPackingPaths_leaveAdj_diff_eq P hxy hT h1 hu,
              flipPackingPaths_leaveAdj_diff_eq P hxy hT h2 hv]; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro γ₂ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]
      -- Average over `T ∈ paths.powerset` using `rademacher_sum_pair`!
      let q_block : Finset (AugV N 0) → Finset (AugV N 0) → ℝ := fun γ₁ γ₂ =>
        ∑ u ∈ pathEndpoints ((packingLevelEquivColoredZero N i) P) x y γ₁,
          ∑ v ∈ pathEndpoints ((packingLevelEquivColoredZero N i) P) x y γ₂,
            (leaveAdj P x u - leaveAdj P y u) * leaveAdj P u v * (leaveAdj P x v - leaveAdj P y v)
      have havg_eq : (2 : ℝ) ^ (-(paths.card : ℤ)) * ∑ T ∈ paths.powerset, anchorDiffQuad (flipPackingPaths P hxy T) x y =
          ∑ γ ∈ paths, q_block γ γ := by
        rw [Finset.sum_congr rfl hquad_T, Finset.sum_comm]
        have hcomm2 : ∑ γ₁ ∈ paths, ∑ T ∈ paths.powerset, ∑ γ₂ ∈ paths,
            ((if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₂ ∈ T then (-1 : ℝ) else 1)) * q_block γ₁ γ₂ =
            ∑ γ₁ ∈ paths, ∑ γ₂ ∈ paths,
              (∑ T ∈ paths.powerset, (if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₂ ∈ T then (-1 : ℝ) else 1)) *
              q_block γ₁ γ₂ := by
          apply Finset.sum_congr rfl; intro γ₁ _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro γ₂ _
          rw [← Finset.sum_mul]
        rw [hcomm2]
        have hrad : ∑ γ₁ ∈ paths, ∑ γ₂ ∈ paths,
            (∑ T ∈ paths.powerset, (if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₂ ∈ T then (-1 : ℝ) else 1)) *
            q_block γ₁ γ₂ =
            (2 : ℝ) ^ paths.card * ∑ γ₁ ∈ paths, q_block γ₁ γ₁ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro γ₁ h1
          have hinner : ∑ γ₂ ∈ paths,
              (∑ T ∈ paths.powerset, (if γ₁ ∈ T then (-1 : ℝ) else 1) * (if γ₂ ∈ T then (-1 : ℝ) else 1)) *
              q_block γ₁ γ₂ =
              ∑ γ₂ ∈ paths, if γ₁ = γ₂ then (2 : ℝ) ^ paths.card * q_block γ₁ γ₂ else 0 := by
            apply Finset.sum_congr rfl; intro γ₂ h2
            rw [rademacher_sum_pair h1 h2]; split_ifs <;> ring
          rw [hinner, Finset.sum_ite_eq, ite_eq_left_of_eq_true _ _ (eq_true h1)]
        rw [hrad, ← mul_assoc]
        have hcancel : (2 : ℝ) ^ (-(paths.card : ℤ)) * (2 : ℝ) ^ paths.card = 1 := by
          rw [← zpow_natCast (2 : ℝ) paths.card, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            neg_add_cancel, zpow_zero]
        rw [hcancel, one_mul]
      rw [havg_eq]
      -- Each `|q_block γ γ| ≤ 2` since `pathEndpoints γ = {w₁, w₂}` and `leaveAdj P w w = 0`!
      have hq_le : ∀ γ ∈ paths, |q_block γ γ| ≤ 2 := by
        intro γ hγ
        obtain ⟨w₁, w₂, hne, hset⟩ := Finset.card_eq_two.mp (pathEndpoints_card_eq_two _ hxy hγ)
        dsimp only [q_block]
        rw [hset, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne,
          leaveAdj_diag, leaveAdj_diag]
        have hsimp : (leaveAdj P x w₁ - leaveAdj P y w₁) * 0 * (leaveAdj P x w₁ - leaveAdj P y w₁) +
            (leaveAdj P x w₁ - leaveAdj P y w₁) * leaveAdj P w₁ w₂ * (leaveAdj P x w₂ - leaveAdj P y w₂) +
            ((leaveAdj P x w₂ - leaveAdj P y w₂) * leaveAdj P w₂ w₁ * (leaveAdj P x w₁ - leaveAdj P y w₁) +
            (leaveAdj P x w₂ - leaveAdj P y w₂) * 0 * (leaveAdj P x w₂ - leaveAdj P y w₂)) =
            2 * ((leaveAdj P x w₁ - leaveAdj P y w₁) * leaveAdj P w₁ w₂ * (leaveAdj P x w₂ - leaveAdj P y w₂)) := by
          rw [leaveAdj_symm P w₂ w₁]; ring
        rw [hsimp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : |leaveAdj P x w₁ - leaveAdj P y w₁| ≤ 1 := by
          rcases leaveAdj_zero_or_one P x w₁ with ha | ha <;>
          rcases leaveAdj_zero_or_one P y w₁ with hb | hb <;> (rw [ha, hb]; norm_num)
        have h2 : |leaveAdj P w₁ w₂| ≤ 1 := by
          rw [abs_of_nonneg (leaveAdj_nonneg P w₁ w₂)]; exact leaveAdj_le_one P w₁ w₂
        have h3 : |leaveAdj P x w₂ - leaveAdj P y w₂| ≤ 1 := by
          rcases leaveAdj_zero_or_one P x w₂ with ha | ha <;>
          rcases leaveAdj_zero_or_one P y w₂ with hb | hb <;> (rw [ha, hb]; norm_num)
        have hprod : |(leaveAdj P x w₁ - leaveAdj P y w₁) * leaveAdj P w₁ w₂ * (leaveAdj P x w₂ - leaveAdj P y w₂)| ≤ 1 := by
          rw [abs_mul, abs_mul]
          have h12 : |leaveAdj P x w₁ - leaveAdj P y w₁| * |leaveAdj P w₁ w₂| ≤ 1 := by
            nlinarith [abs_nonneg (leaveAdj P x w₁ - leaveAdj P y w₁), abs_nonneg (leaveAdj P w₁ w₂)]
          nlinarith [abs_nonneg (leaveAdj P x w₂ - leaveAdj P y w₂),
            mul_nonneg (abs_nonneg (leaveAdj P x w₁ - leaveAdj P y w₁)) (abs_nonneg (leaveAdj P w₁ w₂))]
        linarith
      calc |∑ γ ∈ paths, q_block γ γ|
          ≤ ∑ γ ∈ paths, |q_block γ γ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _γ ∈ paths, (2 : ℝ) := Finset.sum_le_sum hq_le
        _ = ((activeEndpoints ((packingLevelEquivColoredZero N i) P) x y).card : ℝ) := by
            have hcard : ∑ γ ∈ paths, ((pathEndpoints ((packingLevelEquivColoredZero N i) P) x y γ).card : ℝ) =
                ((activeEndpoints ((packingLevelEquivColoredZero N i) P) x y).card : ℝ) := by
              have h1 := sum_activeEndpoints_eq_sum_altPaths ((packingLevelEquivColoredZero N i) P) hxy (fun _ => (1 : ℝ))
              simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using h1.symm
            rw [← hcard]
            apply Finset.sum_congr rfl; intro γ hγ
            rw [pathEndpoints_card_eq_two _ hxy hγ]; norm_num
        _ ≤ ((leaveGraph N P.1).degree x : ℝ) + ((leaveGraph N P.1).degree y : ℝ) := by
            have hc : ((activeEndpoints ((packingLevelEquivColoredZero N i) P) x y).card : ℝ) =
                ∑ _w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y, (1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hc]
            calc ∑ _w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y, (1 : ℝ)
                ≤ ∑ w ∈ activeEndpoints ((packingLevelEquivColoredZero N i) P) x y,
                    (leaveAdj P x w + leaveAdj P y w) := Finset.sum_le_sum fun w hw => by
                  rcases Finset.mem_filter.mp hw with ⟨_, _, _, hne⟩
                  rw [← leaveAdj_eq_leaveAdjMat, ← leaveAdj_eq_leaveAdjMat] at hne
                  rcases leaveAdj_zero_or_one P x w with h1 | h1 <;>
                  rcases leaveAdj_zero_or_one P y w with h2 | h2 <;> simp_all
              _ ≤ ∑ w : Fin N, (leaveAdj P x w + leaveAdj P y w) :=
                  Finset.sum_le_univ_sum_of_nonneg fun u => add_nonneg (leaveAdj_nonneg P x u) (leaveAdj_nonneg P y u)
              _ = ((leaveGraph N P.1).degree x : ℝ) + ((leaveGraph N P.1).degree y : ℝ) := by
                  rw [Finset.sum_add_distrib, leaveAdj_row_sum, leaveAdj_row_sum]
  have hE_deg : unifExp (fun P : PackingLevel N i =>
      ((leaveGraph N P.1).degree x : ℝ) + ((leaveGraph N P.1).degree y : ℝ)) = 2 * h := by
    have hdeg_e : ∀ z : Fin N, unifExp (fun P : PackingLevel N i => ((leaveGraph N P.1).degree z : ℝ)) = h := by
      intro z
      have hrow : ∀ P : PackingLevel N i, ((leaveGraph N P.1).degree z : ℝ) = ∑ w : Fin N, S.A P z w := fun P => by
        rw [← leaveAdj_row_sum P z]; apply Finset.sum_congr rfl; intro w _; exact leaveAdj_eq_leaveAdjMat P z w
      simp_rw [hrow]
      unfold unifExp
      rw [Finset.sum_comm, Finset.sum_div]
      have hterm : ∀ w : Fin N, (∑ P : PackingLevel N i, S.A P z w) / (Fintype.card (PackingLevel N i) : ℝ) =
          if w = z then 0 else p := by
        intro w; by_cases hw : w = z
        · subst hw; simp [S.A_diag]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]; exact hmean z w (Ne.symm hw)
      simp_rw [hterm]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z), ite_eq_left_of_eq_true _ _ (eq_true rfl), add_zero]
      have heq : ∑ w ∈ Finset.univ.erase z, (if w = z then (0 : ℝ) else p) = ∑ _w ∈ Finset.univ.erase z, p :=
        Finset.sum_congr rfl fun w hw => ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hw))
      rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hlin : unifExp (fun P : PackingLevel N i =>
        ((leaveGraph N P.1).degree x : ℝ) + ((leaveGraph N P.1).degree y : ℝ)) =
        unifExp (fun P : PackingLevel N i => ((leaveGraph N P.1).degree x : ℝ)) +
        unifExp (fun P : PackingLevel N i => ((leaveGraph N P.1).degree y : ℝ)) := by
      unfold unifExp; rw [Finset.sum_add_distrib, add_div]
    rw [hlin, hdeg_e x, hdeg_e y]; ring
  rw [← hE_deg]
  unfold unifExp
  have hcard_pos : (0 : ℝ) < (Fintype.card (PackingLevel N i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_pos hcard_pos]
  exact div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ => hpt P)) (le_of_lt hcard_pos)

private lemma walk3Distinct_unifExp_sub_le {N i : ℕ} (hN : 100 ≤ N) (hi : 6 * i ≤ N * (N - 1))
    [Nonempty (PackingLevel N i)]
    (hh_ge1 : 1 ≤ ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p)
    (hdeg_regime : kDegConst * Real.sqrt (((N : ℝ) - 1) *
        (ordinarySwitchSystem N i (by omega) hi).p * Real.log (N : ℝ)) ≤
      ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p) :
    let p := (ordinarySwitchSystem N i (by omega) hi).p
    let h := ((N : ℝ) - 1) * p
    |unifExp (walk3Distinct (N := N) (i := i)) - (N : ℝ) * h ^ 3| ≤
      (2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 11) * (N : ℝ) * h ^ 2 := by
  classical
  intro p h
  set S := ordinarySwitchSystem N i (by omega) hi
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_pos : 0 < h := by linarith
  have hp_le1 : p ≤ 1 := by
    dsimp only [p, S, ordinarySwitchSystem]
    have hden_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
    have hcast : ((N * (N - 1) - 6 * i : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) - 6 * (i : ℝ) := by
      rw [Nat.cast_sub hi, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_mul]; norm_num
    rw [div_le_one hden_pos, hcast]; linarith
  have hp_nonneg : 0 ≤ p := by
    have h1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    by_contra hlt; push Not at hlt
    have : h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1) (le_of_lt hlt)
    linarith
  have hh_le_N : h ≤ (N : ℝ) := by dsimp only [h]; nlinarith
  have hmean := fun (u v : Fin N) (huv : u ≠ v) => ordinarySwitchSystem_edge_mean N i (by omega) hi huv
  let goodSpec : PackingLevel N i → Prop := fun P =>
    (∀ v : Fin N, |∑ w : Fin N, S.A P v w - h| ≤ kDegConst * Real.sqrt (h * Real.log (N : ℝ))) ∧
    matOpNorm (Matrix.of (S.A P) - h • uniformProj N) ≤ cSpecConst * Real.sqrt h ∧
    ∑ v : Fin N, (∑ w : Fin N, S.A P v w - h) ^ 2 ≤ cSpecConst ^ 2 * (N : ℝ) * h
  have hon_goodW : ∀ P : PackingLevel N i, goodSpec P →
      |walk3Distinct P - (N : ℝ) * h ^ 3| ≤ (2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 10) * (N : ℝ) * h ^ 2 := by
    intro P hG
    have hrow : ∀ v : Fin N, ∑ w : Fin N, S.A P v w = ((leaveGraph N P.1).degree v : ℝ) := fun v => by
      rw [← leaveAdj_row_sum P v]; apply Finset.sum_congr rfl; intro w _; exact (leaveAdj_eq_leaveAdjMat P v w).symm
    have hA_eq : Matrix.of (S.A P) = Matrix.of (leaveAdj P) := by
      ext u v; simp only [Matrix.of_apply]; exact (leaveAdj_eq_leaveAdjMat P u v).symm
    have hdeg_le : ∀ v : Fin N, ((leaveGraph N P.1).degree v : ℝ) ≤ 2 * h := fun v => by
      have h1 := hG.1 v; rw [hrow v] at h1; linarith [(le_abs_self _).trans h1]
    have hsum_deg_sq : ∑ u : Fin N, ((leaveGraph N P.1).degree u : ℝ) ^ 2 ≤ 4 * (N : ℝ) * h ^ 2 := by
      calc ∑ u : Fin N, ((leaveGraph N P.1).degree u : ℝ) ^ 2
          ≤ ∑ _u : Fin N, (2 * h) ^ 2 := Finset.sum_le_sum fun u _ =>
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg_le u) 2
        _ = 4 * (N : ℝ) * h ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have htr_le : traceA3 P ≤ 2 * (N : ℝ) * h ^ 2 := by
      calc traceA3 P
          = ∑ x : Fin N, ∑ u : Fin N, leaveAdj P x u * (∑ v : Fin N, leaveAdj P u v * leaveAdj P x v) := by
            unfold traceA3 rootTriangles
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
        _ ≤ ∑ x : Fin N, ∑ u : Fin N, leaveAdj P x u * (2 * h) := by
            apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro u _
            apply mul_le_mul_of_nonneg_left _ (leaveAdj_nonneg P x u)
            calc ∑ v : Fin N, leaveAdj P u v * leaveAdj P x v
                ≤ ∑ v : Fin N, leaveAdj P u v * 1 := Finset.sum_le_sum fun v _ =>
                  mul_le_mul_of_nonneg_left (leaveAdj_le_one P x v) (leaveAdj_nonneg P u v)
              _ = ((leaveGraph N P.1).degree u : ℝ) := by simp_rw [mul_one]; exact leaveAdj_row_sum P u
              _ ≤ 2 * h := hdeg_le u
        _ = (2 * h) * ∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) := by
            simp_rw [← Finset.sum_mul, leaveAdj_row_sum]; ring
        _ = 2 * (N : ℝ) * h ^ 2 := by
            have hsd : ∑ x : Fin N, ((leaveGraph N P.1).degree x : ℝ) = (N : ℝ) * h := by
              have h1 := leaveAdj_sum_all hi P; simp_rw [leaveAdj_row_sum] at h1; rw [h1]
              dsimp only [h, p, S, ordinarySwitchSystem]
              have hcast : ((N * (N - 1) - 6 * i : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) - 6 * (i : ℝ) := by
                rw [Nat.cast_sub hi, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_mul]; norm_num
              rw [hcast]
              have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
              field_simp [ne_of_gt hN_pos, hN1_ne]
            rw [hsd]; ring
    have hcmp := walk3Distinct_sub_adjDegProd P
    have hexp := adjDegProd_expand (by omega : 2 ≤ N) hi P
    let δ : Fin N → ℝ := fun u => ((leaveGraph N P.1).degree u : ℝ) - h
    have hδ_sq : ∑ u : Fin N, δ u ^ 2 ≤ cSpecConst ^ 2 * (N : ℝ) * h := by
      have h1 := hG.2.2; simp_rw [hrow] at h1; exact h1
    have hquad_δ : |∑ u : Fin N, ∑ v : Fin N, δ u * (Matrix.of (leaveAdj P) - h • uniformProj N) u v * δ v| ≤
        cSpecConst ^ 3 * (N : ℝ) * h ^ 2 := by
      let δv : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm δ
      let M := Matrix.of (leaveAdj P) - h • uniformProj N
      have hinner : ∑ u : Fin N, ∑ v : Fin N, δ u * M u v * δ v =
          @inner ℝ _ _ δv (Matrix.toEuclideanCLM (𝕜 := ℝ) M δv) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        change ∑ u : Fin N, ∑ v : Fin N, δ u * M u v * δ v =
          ∑ u : Fin N, (∑ v : Fin N, M u v * δ v) * δ u
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro v _; ring
      rw [hinner]
      have hcs := abs_real_inner_le_norm δv (Matrix.toEuclideanCLM (𝕜 := ℝ) M δv)
      have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M δv‖ ≤ matOpNorm M * ‖δv‖ := by
        rw [matOpNorm_eq_toEuclideanCLM]; exact ContinuousLinearMap.le_opNorm _ δv
      have hnorm_sq : ‖δv‖ ^ 2 = ∑ u : Fin N, δ u ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        apply Finset.sum_congr rfl; intro u _; change |δ u| ^ 2 = δ u ^ 2; exact sq_abs _
      have hM_le : matOpNorm M ≤ cSpecConst * Real.sqrt h := by
        have := hG.2.1; rwa [hA_eq] at this
      have hsh_le : Real.sqrt h ≤ h := by
        have : 1 ≤ Real.sqrt h := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh_ge1
        nlinarith [Real.sq_sqrt (le_of_lt hh_pos)]
      calc |@inner ℝ _ _ δv (Matrix.toEuclideanCLM (𝕜 := ℝ) M δv)|
          ≤ ‖δv‖ * (matOpNorm M * ‖δv‖) := hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
        _ = matOpNorm M * ‖δv‖ ^ 2 := by ring
        _ ≤ (cSpecConst * Real.sqrt h) * (cSpecConst ^ 2 * (N : ℝ) * h) := by
            rw [hnorm_sq]
            exact mul_le_mul hM_le hδ_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (by positivity [cSpecConst_pos])
        _ ≤ (cSpecConst * h) * (cSpecConst ^ 2 * (N : ℝ) * h) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity [cSpecConst_pos])
            exact mul_le_mul_of_nonneg_left hsh_le (le_of_lt cSpecConst_pos)
        _ = cSpecConst ^ 3 * (N : ℝ) * h ^ 2 := by ring
    -- Combine `|adjDegProd - N h^3| ≤ (2 C_spec^2 + C_spec^3) N h^2` and `|adjDegProd - W_3| ≤ 10 N h^2`!
    have hdiff1 : |(∑ u : Fin N, ∑ v : Fin N,
          leaveAdj P u v * ((leaveGraph N P.1).degree u : ℝ) * ((leaveGraph N P.1).degree v : ℝ)) -
          (N : ℝ) * h ^ 3| ≤ (2 * cSpecConst ^ 2 + cSpecConst ^ 3) * (N : ℝ) * h ^ 2 := by
      have hrew : (∑ u : Fin N, ∑ v : Fin N,
            leaveAdj P u v * ((leaveGraph N P.1).degree u : ℝ) * ((leaveGraph N P.1).degree v : ℝ)) -
            (N : ℝ) * h ^ 3 =
          2 * h * (∑ u : Fin N, δ u ^ 2) +
            ∑ u : Fin N, ∑ v : Fin N, δ u * (Matrix.of (leaveAdj P) - h • uniformProj N) u v * δ v := by
        linarith [hexp]
      rw [hrew]
      have h1 : |2 * h * ∑ u : Fin N, δ u ^ 2| ≤ 2 * cSpecConst ^ 2 * (N : ℝ) * h ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
        nlinarith [hδ_sq]
      exact (abs_add_le _ _).trans (by linarith [h1, hquad_δ])
    have hdiff2 : |(∑ u : Fin N, ∑ v : Fin N,
          leaveAdj P u v * ((leaveGraph N P.1).degree u : ℝ) * ((leaveGraph N P.1).degree v : ℝ)) -
          walk3Distinct P| ≤ 10 * (N : ℝ) * h ^ 2 := by
      rw [abs_of_nonneg hcmp.1]; linarith [hcmp.2, hsum_deg_sq, htr_le]
    have htri : |walk3Distinct P - (N : ℝ) * h ^ 3| ≤
        |(∑ u : Fin N, ∑ v : Fin N,
          leaveAdj P u v * ((leaveGraph N P.1).degree u : ℝ) * ((leaveGraph N P.1).degree v : ℝ)) -
          walk3Distinct P| +
        |(∑ u : Fin N, ∑ v : Fin N,
          leaveAdj P u v * ((leaveGraph N P.1).degree u : ℝ) * ((leaveGraph N P.1).degree v : ℝ)) -
          (N : ℝ) * h ^ 3| := by
      have h1 := abs_sub_le (walk3Distinct P) (∑ u : Fin N, ∑ v : Fin N,
        leaveAdj P u v * ((leaveGraph N P.1).degree u : ℝ) * ((leaveGraph N P.1).degree v : ℝ)) ((N : ℝ) * h ^ 3)
      rw [abs_sub_comm (walk3Distinct P) (∑ u : Fin N, ∑ v : Fin N,
        leaveAdj P u v * ((leaveGraph N P.1).degree u : ℝ) * ((leaveGraph N P.1).degree v : ℝ))] at h1
      exact h1
    linarith
  have hon_allW : ∀ P : PackingLevel N i, |walk3Distinct P - (N : ℝ) * h ^ 3| ≤ 2 * (N : ℝ) ^ 4 := by
    intro P
    have hw_nn : 0 ≤ walk3Distinct P :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (mul_nonneg (leaveAdj_nonneg P _ _) (leaveAdj_nonneg P _ _)) (leaveAdj_nonneg P _ _)
    have hw_le : walk3Distinct P ≤ (N : ℝ) ^ 4 := by
      unfold walk3Distinct
      calc ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
            ∑ u ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
              ∑ v ∈ Finset.univ.filter (fun w => w ≠ x ∧ w ≠ y),
                leaveAdj P x u * leaveAdj P u v * leaveAdj P y v
          ≤ ∑ _x : Fin N, ∑ _y : Fin N, ∑ _u : Fin N, ∑ _v : Fin N, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro x _
            refine (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (leaveAdj_nonneg P _ _) (leaveAdj_nonneg P _ _))
                (leaveAdj_nonneg P _ _)).trans (Finset.sum_le_sum fun y _ => ?_)
            refine (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
              mul_nonneg (mul_nonneg (leaveAdj_nonneg P _ _) (leaveAdj_nonneg P _ _))
                (leaveAdj_nonneg P _ _)).trans (Finset.sum_le_sum fun u _ => ?_)
            refine (Finset.sum_le_univ_sum_of_nonneg fun _ =>
              mul_nonneg (mul_nonneg (leaveAdj_nonneg P _ _) (leaveAdj_nonneg P _ _))
                (leaveAdj_nonneg P _ _)).trans (Finset.sum_le_sum fun v _ => ?_)
            have h12 : leaveAdj P x u * leaveAdj P u v ≤ 1 :=
              (mul_le_mul_of_nonneg_left (leaveAdj_le_one P u v) (leaveAdj_nonneg P x u)).trans
                (by linarith [leaveAdj_le_one P x u])
            exact (mul_le_mul_of_nonneg_left (leaveAdj_le_one P y v)
              (mul_nonneg (leaveAdj_nonneg P x u) (leaveAdj_nonneg P u v))).trans (by linarith)
        _ = (N : ℝ) ^ 4 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
    have hNh3 : (N : ℝ) * h ^ 3 ≤ (N : ℝ) ^ 4 := by
      have : h ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hh_pos) hh_le_N 3
      have := mul_le_mul_of_nonneg_left this (le_of_lt hN_pos)
      linarith
    have hNh3_nn : 0 ≤ (N : ℝ) * h ^ 3 := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (PackingLevel N i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsub_eq : unifExp (walk3Distinct (N := N) (i := i)) - (N : ℝ) * h ^ 3 =
      unifExp (fun P : PackingLevel N i => walk3Distinct P - (N : ℝ) * h ^ 3) := by
    unfold unifExp
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ (ne_of_gt hcard_pos)]
  rw [hsub_eq]
  have habs_le : |unifExp (fun P : PackingLevel N i => walk3Distinct P - (N : ℝ) * h ^ 3)| ≤
      (2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 10) * (N : ℝ) * h ^ 2 +
      2 * (N : ℝ) ^ 4 * unifProb (fun P : PackingLevel N i => ¬goodSpec P) :=
    (unifExp_abs_le _).trans (unifExp_split_of_event goodSpec _ _ _
      (by positivity [cSpecConst_pos]) hon_goodW hon_allW)
  have htail : 2 * (N : ℝ) ^ 4 * (6 * (N : ℝ) ^ (-30 : ℤ)) ≤ (N : ℝ) * h ^ 2 := by
    have h1 : 2 * (N : ℝ) ^ 4 * (6 * (N : ℝ) ^ (-30 : ℤ)) = 12 * (N : ℝ) ^ (-26 : ℤ) := by
      rw [show (N : ℝ) ^ 4 = (N : ℝ) ^ (4 : ℤ) by norm_cast]
      ring_nf; rw [← zpow_add₀ (ne_of_gt hN_pos)]; norm_num
    rw [h1]
    have h26 : (N : ℝ) ^ (-26 : ℤ) ≤ (100 : ℝ) ^ (-1 : ℤ) := by
      calc (N : ℝ) ^ (-26 : ℤ) ≤ (N : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith) (by omega)
        _ ≤ (100 : ℝ) ^ (-1 : ℤ) := by
            rw [_root_.zpow_neg_one, _root_.zpow_neg_one]; exact inv_anti₀ (by norm_num) hN100
    have hh2 : 1 ≤ h ^ 2 := by nlinarith
    nlinarith [show 12 * (100 : ℝ) ^ (-1 : ℤ) ≤ 1 by norm_num]
  have hspec_tail := prop_A6_degree_and_spectrum hN S hmean hh_ge1 (Or.inr hdeg_regime)
  have hmul := mul_le_mul_of_nonneg_left hspec_tail (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ 4)
  have hcomb := habs_le.trans (add_le_add (le_refl _) (hmul.trans htail))
  exact hcomb.trans (by clear habs_le hspec_tail hmul hcomb; linarith)

/-- **Proposition A.11 (`prop:app-two-anchor-tr` / Prop 4.2 second half):**
    `|E[tr A^3] - N (N - 1) (N - 2) p^3| ≤ cTwoAnchorConst * N * h` on the entire range
    `h ≥ 1`, `kDegConst √(h log N) ≤ h`! -/
theorem prop_A11_two_anchor_tr {N i : ℕ} (hN : 100 ≤ N) (hi : 6 * i ≤ N * (N - 1))
    [Nonempty (PackingLevel N i)]
    (hh_ge1 : 1 ≤ ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p)
    (hdeg_regime : kDegConst * Real.sqrt (((N : ℝ) - 1) *
        (ordinarySwitchSystem N i (by omega) hi).p * Real.log (N : ℝ)) ≤
      ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p) :
    let p := (ordinarySwitchSystem N i (by omega) hi).p
    let h := ((N : ℝ) - 1) * p
    |unifExp (traceA3 (N := N) (i := i)) -
      (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p ^ 3| ≤
      cTwoAnchorConst * (N : ℝ) * h := by
  classical
  intro p h
  set S := ordinarySwitchSystem N i (by omega) hi
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_pos : 0 < h := by linarith
  have hp_le1 : p ≤ 1 := by
    dsimp only [p, S, ordinarySwitchSystem]
    have hden_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
    have hcast : ((N * (N - 1) - 6 * i : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) - 6 * (i : ℝ) := by
      rw [Nat.cast_sub hi, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_mul]; norm_num
    rw [div_le_one hden_pos, hcast]; linarith
  have hp_nonneg : 0 ≤ p := by
    have h1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    by_contra hlt; push Not at hlt
    have : h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1) (le_of_lt hlt)
    linarith
  have hh_le_N : h ≤ (N : ℝ) := by dsimp only [h]; nlinarith
  have hquad_bound : ∀ x y : Fin N, x ≠ y →
      |unifExp (fun P : PackingLevel N i => anchorDiffQuad P x y)| ≤ 2 * h :=
    fun x y hxy => anchorDiffQuad_unifExp_abs_le hN hi hxy
  have hEW_bound : |unifExp (walk3Distinct (N := N) (i := i)) - (N : ℝ) * h ^ 3| ≤
      (2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 11) * (N : ℝ) * h ^ 2 :=
    walk3Distinct_unifExp_sub_le hN hi hh_ge1 hdeg_regime
  -- Step 3: Combine `sum_anchorDiffQuad_eq`, `hquad_bound`, and `hEW_bound`!
  have hE_sum_quad : |2 * ((N : ℝ) - 3) * unifExp (traceA3 (N := N) (i := i)) -
      2 * unifExp (walk3Distinct (N := N) (i := i))| ≤ 2 * (N : ℝ) * ((N : ℝ) - 1) * h := by
    have heq : 2 * ((N : ℝ) - 3) * unifExp (traceA3 (N := N) (i := i)) -
        2 * unifExp (walk3Distinct (N := N) (i := i)) =
        ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
          unifExp (fun P : PackingLevel N i => anchorDiffQuad P x y) := by
      unfold unifExp
      have h1' : (∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
          (∑ P : PackingLevel N i, anchorDiffQuad P x y) / (Fintype.card (PackingLevel N i) : ℝ)) =
          (∑ P : PackingLevel N i, ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x, anchorDiffQuad P x y) /
          (Fintype.card (PackingLevel N i) : ℝ) := by
        simp_rw [← Finset.sum_div]
        refine congrArg (fun t => t / (Fintype.card (PackingLevel N i) : ℝ)) ?_
        have ha : ∀ x : Fin N, ∑ y ∈ Finset.univ.erase x, ∑ P : PackingLevel N i, anchorDiffQuad P x y =
            ∑ P : PackingLevel N i, ∑ y ∈ Finset.univ.erase x, anchorDiffQuad P x y := fun _ => Finset.sum_comm
        simp_rw [ha]; rw [Finset.sum_comm]
      rw [h1']
      simp_rw [sum_anchorDiffQuad_eq (by omega : 3 ≤ N)]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [heq]
    calc |∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
            unifExp (fun P : PackingLevel N i => anchorDiffQuad P x y)|
        ≤ ∑ x : Fin N, ∑ y ∈ Finset.univ.erase x,
            |unifExp (fun P : PackingLevel N i => anchorDiffQuad P x y)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ x : Fin N, ∑ _y ∈ Finset.univ.erase x, (2 * h) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy =>
            hquad_bound x y (Finset.ne_of_mem_erase hy).symm
      _ = 2 * (N : ℝ) * ((N : ℝ) - 1) * h := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          ring
  -- Step 4: Divide by `2 * (N - 3)` and absorb `(N / (N - 3)) h^3 - N (N - 1) (N - 2) p^3`!
  have hN3_pos : (0 : ℝ) < (N : ℝ) - 3 := by linarith
  have htr_Nh3 : |unifExp (traceA3 (N := N) (i := i)) - (N : ℝ) * h ^ 3 / ((N : ℝ) - 3)| ≤
      (2 * (2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 12)) * (N : ℝ) * h := by
    have hnum : |2 * ((N : ℝ) - 3) * unifExp (traceA3 (N := N) (i := i)) - 2 * (N : ℝ) * h ^ 3| ≤
        2 * (2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 12) * (N : ℝ) ^ 2 * h := by
      have htri : |2 * ((N : ℝ) - 3) * unifExp (traceA3 (N := N) (i := i)) - 2 * (N : ℝ) * h ^ 3| ≤
          |2 * ((N : ℝ) - 3) * unifExp (traceA3 (N := N) (i := i)) - 2 * unifExp (walk3Distinct (N := N) (i := i))| +
          2 * |unifExp (walk3Distinct (N := N) (i := i)) - (N : ℝ) * h ^ 3| := by
        have h1 := abs_sub_le (2 * ((N : ℝ) - 3) * unifExp (traceA3 (N := N) (i := i)))
          (2 * unifExp (walk3Distinct (N := N) (i := i))) (2 * (N : ℝ) * h ^ 3)
        have h2 : |2 * unifExp (walk3Distinct (N := N) (i := i)) - 2 * (N : ℝ) * h ^ 3| =
            2 * |unifExp (walk3Distinct (N := N) (i := i)) - (N : ℝ) * h ^ 3| := by
          rw [show 2 * unifExp (walk3Distinct (N := N) (i := i)) - 2 * (N : ℝ) * h ^ 3 =
            2 * (unifExp (walk3Distinct (N := N) (i := i)) - (N : ℝ) * h ^ 3) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hNh2_le : (N : ℝ) * h ^ 2 ≤ (N : ℝ) ^ 2 * h := by
        have := mul_le_mul_of_nonneg_left hh_le_N (mul_nonneg (le_of_lt hN_pos) (le_of_lt hh_pos))
        linarith
      have hC_pos : 0 ≤ 2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 11 := by positivity [cSpecConst_pos]
      have hEW2 : 2 * |unifExp (walk3Distinct (N := N) (i := i)) - (N : ℝ) * h ^ 3| ≤
          2 * ((2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 11) * ((N : ℝ) ^ 2 * h)) := by
        have h1 := mul_le_mul_of_nonneg_left hEW_bound (by norm_num : (0 : ℝ) ≤ 2)
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNh2_le hC_pos) (by norm_num : (0 : ℝ) ≤ 2)
        refine h1.trans (le_trans (le_of_eq (by ring)) h2)
      have hE_le : 2 * (N : ℝ) * ((N : ℝ) - 1) * h ≤ 2 * (N : ℝ) ^ 2 * h := by
        have h1 : (N : ℝ) - 1 ≤ (N : ℝ) := by linarith
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) * h)
        linarith
      refine htri.trans ((add_le_add (hE_sum_quad.trans hE_le) hEW2).trans (le_of_eq (by ring)))
    have hfac : 2 * ((N : ℝ) - 3) * (unifExp (traceA3 (N := N) (i := i)) - (N : ℝ) * h ^ 3 / ((N : ℝ) - 3)) =
        2 * ((N : ℝ) - 3) * unifExp (traceA3 (N := N) (i := i)) - 2 * (N : ℝ) * h ^ 3 := by
      field_simp [ne_of_gt hN3_pos]
    have hdiv : |unifExp (traceA3 (N := N) (i := i)) - (N : ℝ) * h ^ 3 / ((N : ℝ) - 3)| ≤
        (2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 12) * (N : ℝ) ^ 2 * h / ((N : ℝ) - 3) := by
      rw [le_div_iff₀ hN3_pos]
      have h2 := hnum
      rw [← hfac, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ((N : ℝ) - 3))] at h2
      have h2' : 2 * (|unifExp (traceA3 (N := N) (i := i)) - (N : ℝ) * h ^ 3 / ((N : ℝ) - 3)| * ((N : ℝ) - 3)) ≤
          2 * ((2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 12) * (N : ℝ) ^ 2 * h) := by
        calc 2 * (|unifExp (traceA3 (N := N) (i := i)) - (N : ℝ) * h ^ 3 / ((N : ℝ) - 3)| * ((N : ℝ) - 3))
            = 2 * ((N : ℝ) - 3) * |unifExp (traceA3 (N := N) (i := i)) - (N : ℝ) * h ^ 3 / ((N : ℝ) - 3)| := by ring
          _ ≤ 2 * (2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 12) * (N : ℝ) ^ 2 * h := h2
          _ = 2 * ((2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 12) * (N : ℝ) ^ 2 * h) := by ring
      exact le_of_mul_le_mul_left h2' (by norm_num : (0 : ℝ) < 2)
    have hN_over : (N : ℝ) / ((N : ℝ) - 3) ≤ 2 := by
      rw [div_le_iff₀ hN3_pos]; linarith
    have hC2_nn : 0 ≤ (2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 12) * (N : ℝ) * h := by positivity [cSpecConst_pos]
    have hrew : (2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 12) * (N : ℝ) ^ 2 * h / ((N : ℝ) - 3) =
        ((2 * cSpecConst ^ 2 + cSpecConst ^ 3 + 12) * (N : ℝ) * h) * ((N : ℝ) / ((N : ℝ) - 3)) := by ring
    rw [hrew] at hdiv
    exact hdiv.trans ((mul_le_mul_of_nonneg_left hN_over hC2_nn).trans (le_of_eq (by ring)))
  -- Step 5: Exact cancellation `(N / (N - 3)) h^3 - N (N - 1) (N - 2) p^3 = (N (N - 1) (3 N - 5) / (N - 3)) p^3 ≤ 8 N h`!
  have hmain_diff : |(N : ℝ) * h ^ 3 / ((N : ℝ) - 3) - (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p ^ 3| ≤
      8 * (N : ℝ) * h := by
    clear htr_Nh3 hE_sum_quad hEW_bound hquad_bound
    have halg : (N : ℝ) * h ^ 3 / ((N : ℝ) - 3) - (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p ^ 3 =
        (N : ℝ) * h * p ^ 2 * ((3 * (N : ℝ) - 5) / ((N : ℝ) - 3)) := by
      dsimp only [h]; field_simp [ne_of_gt hN3_pos]; ring
    have h3N5 : 0 ≤ 3 * (N : ℝ) - 5 := by linarith
    rw [halg, abs_of_nonneg (by positivity)]
    have hfrac : (3 * (N : ℝ) - 5) / ((N : ℝ) - 3) ≤ 8 := by
      rw [div_le_iff₀ hN3_pos]; linarith
    have hp2 : p ^ 2 ≤ 1 := by nlinarith
    have hNh_nn : 0 ≤ (N : ℝ) * h := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ (N : ℝ) * h * p ^ 2)]
  unfold cTwoAnchorConst
  exact (abs_sub_le _ ((N : ℝ) * h ^ 3 / ((N : ℝ) - 3)) _).trans
    ((add_le_add htr_Nh3 hmain_diff).trans (le_of_eq (by ring)))

/-- Explicit dense-regime level ratio constant `C_dense = 200 * cTwoAnchorConst`. -/
noncomputable def cDenseRatioConst : ℝ := 200 * cTwoAnchorConst

lemma cDenseRatioConst_pos : 0 < cDenseRatioConst := by
  unfold cDenseRatioConst; positivity [cTwoAnchorConst_pos]

/-- **Section 4, Proposition 4.2 (`prop:dense-ratio`):**
    In the dense regime `p ≥ 1/10`, for sufficiently large `N` (`N ≥ 100` and
    `cDenseRatioConst / N < 1`, plus `kDegConst √(h log N) ≤ h` which holds automatically for all
    large `N` when `p ≥ 1/10`), nonemptiness propagates (`Ω_i ≠ ∅ ⇒ Ω_{i+1} ≠ ∅`) and
    `|q_i - 1| ≤ cDenseRatioConst / N`! -/
theorem prop_4_2_dense_ratio {N i : ℕ} (hN : 100 ≤ N) (hi : 6 * i ≤ N * (N - 1))
    [Nonempty (PackingLevel N i)]
    (hp_dense : (1 / 10 : ℝ) ≤ (ordinarySwitchSystem N i (by omega) hi).p)
    (hdeg_regime : kDegConst * Real.sqrt (((N : ℝ) - 1) *
        (ordinarySwitchSystem N i (by omega) hi).p * Real.log (N : ℝ)) ≤
      ((N : ℝ) - 1) * (ordinarySwitchSystem N i (by omega) hi).p)
    (hN_large : cDenseRatioConst < (N : ℝ)) :
    let p := (ordinarySwitchSystem N i (by omega) hi).p
    Nonempty (PackingLevel N (i + 1)) ∧
    |((i + 1 : ℕ) : ℝ) * (Fintype.card (PackingLevel N (i + 1)) : ℝ) /
      ((Fintype.card (PackingLevel N i) : ℝ) *
        (((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6) * p ^ 3)) - 1| ≤
      cDenseRatioConst / (N : ℝ) := by
  intro p
  set h := ((N : ℝ) - 1) * p
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_ge1 : 1 ≤ h := by dsimp only [h]; nlinarith
  have hp_pos : 0 < p := by linarith
  have htwo := prop_A11_two_anchor_tr hN hi hh_ge1 hdeg_regime
  dsimp only at htwo
  set M := (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p ^ 3
  have hM_pos : 0 < M := by
    dsimp only [M]
    have h1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
    positivity
  have hrel : |unifExp (traceA3 (N := N) (i := i)) / M - 1| ≤ cDenseRatioConst / (N : ℝ) := by
    have hsub : unifExp (traceA3 (N := N) (i := i)) / M - 1 =
        (unifExp (traceA3 (N := N) (i := i)) - M) / M := by field_simp [ne_of_gt hM_pos]
    rw [hsub, abs_div, abs_of_pos hM_pos]
    calc |unifExp (traceA3 (N := N) (i := i)) - M| / M
        ≤ (cTwoAnchorConst * (N : ℝ) * h) / M := div_le_div_of_nonneg_right htwo (le_of_lt hM_pos)
      _ = cTwoAnchorConst / (((N : ℝ) - 2) * p ^ 2) := by
          dsimp only [M, h]
          have h1 : (N : ℝ) - 1 ≠ 0 := by linarith
          have h2 : (N : ℝ) - 2 ≠ 0 := by linarith
          field_simp [ne_of_gt hN_pos, h1, h2, ne_of_gt hp_pos]
      _ ≤ cDenseRatioConst / (N : ℝ) := by
          unfold cDenseRatioConst
          have hN2_ge : (N : ℝ) / 2 ≤ (N : ℝ) - 2 := by linarith
          have hp2_ge : (1 / 100 : ℝ) ≤ p ^ 2 := by nlinarith
          have hden_ge : (N : ℝ) / 200 ≤ ((N : ℝ) - 2) * p ^ 2 := by nlinarith
          have hden_pos : 0 < ((N : ℝ) - 2) * p ^ 2 := by linarith
          rw [div_le_div_iff₀ hden_pos hN_pos]
          nlinarith [cTwoAnchorConst_pos]
  have htr_pos : 0 < unifExp (traceA3 (N := N) (i := i)) := by
    have hlt1 : cDenseRatioConst / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hN_large
    have hlow : 0 < unifExp (traceA3 (N := N) (i := i)) / M := by
      have := (abs_le.mp hrel).1; linarith
    exact (div_pos_iff_of_pos_right hM_pos).mp hlow
  refine ⟨packingLevel_succ_nonempty_of_traceA3_pos htr_pos, ?_⟩
  have hdc := exact_level_double_counting N i
  have hcard_pos : (0 : ℝ) < (Fintype.card (PackingLevel N i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_eq : ((i + 1 : ℕ) : ℝ) * (Fintype.card (PackingLevel N (i + 1)) : ℝ) /
      ((Fintype.card (PackingLevel N i) : ℝ) *
        (((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6) * p ^ 3)) =
      unifExp (traceA3 (N := N) (i := i)) / M := by
    rw [hdc]; dsimp only [M]; field_simp [ne_of_gt hcard_pos, ne_of_gt hM_pos]
  rwa [hq_eq]

end StsE2E
