module

public import ChiGnpE2E.Engine1MajorArcRatio

/-!
# Engine 1: Sequential Row-Exposure Bridge, Under-Cap Column MGF, & Single-Row Step

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves the three core building blocks for the Engine 1 backward Doob DP recursion
(Paper 13, Theorem 3.6):
1. **Sequential Row-Exposure Bridge (`tableExp`, `avg_perm_overlap_le_tableExp`):**
   Exact equality between the uniform permutation overlap MGF over arbitrary row-ordered
   disjoint vertex blocks and the recursive multivariate-hypergeometric expectation `tableExp`.
2. **Under-Cap Single-Column MGF & Mean-Match Jensen Dominance:**
   - `tiltedColZ_mean_match_le_zero`: 4-line convexity/Jensen bound `exp(α* a_i) ∏ Z_j(α*) ≤ ∏ Z_j(0)`.
   - `engine1_actual_exp_le_colExp`: pointwise domination `E_actual(m) ≤ C_0(b) + engine1ColExp ... m`.
   - `engine1_under_cap_col_mgf_le`: 3rd-order Krawtchouk–Walsh under-cap column MGF bound.
3. **Single-Row Inductive Step Closures:**
   - `engine1_row_step_zero`, `engine1_row_step_one`, `engine1_row_step_full`,
   - `engine1_row_step_top` (cap-free top rows `a_i < s_max / 4`),
   - `engine1_row_step_bottom` (exhaustive Cases 0, B', A on bottom rows `a_i ≥ s_max / 4`,
     with exact `-(2 h x(1-x) / n_i) ∑ C(b_j, 2)` variance-shift cancellation in both Case 0 and Case B').

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

@[expose] public section

open Finset BigOperators Real
open scoped Classical

namespace ChiGnpE2E

/-- Helper: membership in `List.foldr (· ∪ ·) ∅`. -/
private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] (L : List (Finset α)) (v : α) :
    v ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ T ∈ L, v ∈ T := by
  induction L with
  | nil => simp
  | cons S ts ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨T, hT, hv⟩)
      · exact ⟨S, Or.inl rfl, h⟩
      · exact ⟨T, Or.inr hT, hv⟩
    · rintro ⟨T, rfl | hT, hv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨T, hT, hv⟩

/-- Helper: `∑ m ∈ Fintype.piFinset t, ∏ j, f j (m j) = ∏ j, ∑ r ∈ t j, f j r` on `ℝ`. -/
private lemma sum_piFinset_prod_eq_prod_sum {k : ℕ} (t : Fin k → Finset ℕ) (f : Fin k → ℕ → ℝ) :
    ∑ m ∈ Fintype.piFinset t, ∏ j : Fin k, f j (m j) = ∏ j : Fin k, ∑ r ∈ t j, f j r := by
  have h1 : ∏ j : Fin k, ∑ r ∈ t j, f j r = ∏ j : Fin k, ∑ r : {x // x ∈ t j}, f j r.1 :=
    Finset.prod_congr rfl fun j _ => (Finset.sum_coe_sort (t j) (f j)).symm
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_bij (fun m hm j => ⟨m j, Fintype.mem_piFinset.mp hm j⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro m₁ _ m₂ _ h; funext j; exact congrArg Subtype.val (congrFun h j)
  · intro g _; exact ⟨fun j => (g j).1, Fintype.mem_piFinset.mpr fun j => (g j).2, by funext j; rfl⟩
  · intro _ _; rfl

/-! ### Part 1: Sequential Row-Exposure Bridge (`tableExp` & `avg_perm_overlap_le_tableExp`) -/

/-- Recursive sequential row-exposure expectation of `∏_{i, j} exp(t * C(min M_{i,j} ρ, 2))`
over a list of remaining row sizes `rows` and remaining column capacities `b : Fin k → ℕ`. -/
public noncomputable def tableExp (k : ℕ) (t : ℝ) (ρ : ℕ) : List ℕ → (Fin k → ℕ) → ℝ
  | [], _ => 1
  | a :: rest, b =>
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = a)
    ∑ m ∈ slice,
      multivarHypergeomPMF b a m
        * (∏ j : Fin k, Real.exp (t * ((min (m j) ρ).choose 2 : ℝ)))
        * tableExp k t ρ rest (fun j => b j - m j)

/-- Maps `f : U → Fin k` on a vertex subset `U : Finset (Fin n)` with exact class-size profile `b`. -/
private noncomputable def mapsWithProfileOn {n k : ℕ} (U : Finset (Fin n)) (b : Fin k → ℕ) :
    Finset (U → Fin k) :=
  (Finset.univ : Finset (U → Fin k)).filter
    (fun f => ∀ j : Fin k, (Finset.univ.filter (fun u : U => f u = j)).card = b j)

/-- Exact multinomial cardinality of `mapsWithProfileOn U b`. -/
private lemma card_mapsWithProfileOn_mul_prod_factorial {n k : ℕ} (U : Finset (Fin n))
    (b : Fin k → ℕ) (hsum : ∑ j : Fin k, b j = U.card) :
    (mapsWithProfileOn U b).card * ∏ j : Fin k, (b j).factorial = U.card.factorial := by
  let eU : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  have hcard_eq : (mapsWithProfileOn U b).card = (mapsWithProfile (n := U.card) b).card := by
    refine Finset.card_bij (fun f _ v => f (eU.symm v)) ?_ ?_ ?_
    · intro f hf
      have hfb := (Finset.mem_filter.mp hf).2
      rw [mapsWithProfile, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      rw [← hfb j]
      refine Finset.card_bij (fun v _ => eU.symm v) ?_ ?_ ?_
      · intro v hv
        simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv
      · intro v₁ _ v₂ _ h; exact eU.symm.injective h
      · intro u hu
        refine ⟨eU u, ?_, eU.symm_apply_apply u⟩
        simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        simpa using hu
    · intro f₁ _ f₂ _ h
      funext u
      have := congrFun h (eU u)
      simpa using this
    · intro g hg
      have hgb := (Finset.mem_filter.mp hg).2
      refine ⟨fun u => g (eU u), ?_, by funext v; simp⟩
      rw [mapsWithProfileOn, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      rw [← hgb j]
      refine Finset.card_bij (fun u _ => eU u) ?_ ?_ ?_
      · intro u hu
        simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu
      · intro u₁ _ u₂ _ h; exact eU.injective h
      · intro v hv
        refine ⟨eU.symm v, ?_, eU.apply_symm_apply v⟩
        simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        simpa using hv
  rw [hcard_eq]
  exact card_maps_with_profile_mul_prod_factorial b hsum

/-- Exact block-product weight `∏_{S ∈ L} ∏_j exp(t * C(min |{u ∈ S : f u = j}| ρ, 2))` on `U → Fin k`. -/
private noncomputable def blockProdOn {n k : ℕ} (t : ℝ) (ρ : ℕ) (U : Finset (Fin n))
    (f : U → Fin k) : List (Finset (Fin n)) → ℝ
  | [] => 1
  | S :: rest =>
    (∏ j : Fin k, Real.exp (t * ((min (Finset.univ.filter (fun u : U => u.1 ∈ S ∧ f u = j)).card ρ).choose 2 : ℝ)))
      * blockProdOn t ρ U f rest

/-- Exact sequential row-exposure identity: averaging `blockProdOn` over uniform `f ∈ mapsWithProfileOn U b`
equals `tableExp k t ρ (L.map Finset.card) b` whenever `L` is a pairwise-disjoint partition of `U`. -/
private theorem avg_mapsWithProfileOn_eq_tableExp {n k : ℕ} (t : ℝ) (ρ : ℕ) :
    ∀ (L : List (Finset (Fin n))) (U : Finset (Fin n)) (b : Fin k → ℕ),
      L.Pairwise Disjoint →
      L.foldr (· ∪ ·) ∅ = U →
      ∑ j : Fin k, b j = U.card →
      (∑ f ∈ mapsWithProfileOn U b, blockProdOn t ρ U f L) / ((mapsWithProfileOn U b).card : ℝ)
        = tableExp k t ρ (L.map Finset.card) b
  | [], U, b, _, hfold, hsum => by
    have hU : U = ∅ := hfold.symm
    subst hU
    simp only [List.map_nil, tableExp, blockProdOn, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (mapsWithProfileOn (∅ : Finset (Fin n)) b).card = 1 := by
      have h := card_mapsWithProfileOn_mul_prod_factorial (∅ : Finset (Fin n)) b hsum
      simp only [Finset.card_empty, Nat.factorial_zero] at h
      have hpos : 0 < ∏ j : Fin k, (b j).factorial := Finset.prod_pos fun j _ => Nat.factorial_pos _
      have h1 : (mapsWithProfileOn (∅ : Finset (Fin n)) b).card ≠ 0 := by
        intro hc; rw [hc, zero_mul] at h; omega
      nlinarith
    rw [hcard]; simp
  | S :: rest, U, b, hpw, hfold, hsum => by
    set U' : Finset (Fin n) := rest.foldr (· ∪ ·) ∅
    have hU_eq : S ∪ U' = U := hfold
    have hpw_rest : rest.Pairwise Disjoint := (List.pairwise_cons.mp hpw).2
    have hdisj_list : ∀ T ∈ rest, Disjoint S T := (List.pairwise_cons.mp hpw).1
    have hdisj_SU' : Disjoint S U' := by
      rw [Finset.disjoint_left]
      intro v hvS hvU'
      obtain ⟨T, hT, hvT⟩ := (mem_foldr_union_iff rest v).mp hvU'
      exact Finset.disjoint_left.mp (hdisj_list T hT) hvS hvT
    have hcard_U : U.card = S.card + U'.card := by
      rw [← hU_eq, Finset.card_union_of_disjoint hdisj_SU']
    have hS_sub : S ⊆ U := by rw [← hU_eq]; exact Finset.subset_union_left
    have hU'_sub : U' ⊆ U := by rw [← hU_eq]; exact Finset.subset_union_right
    -- Partition `mapsWithProfileOn U b` by the row-`S` class-size vector `m : Fin k → ℕ`.
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = S.card)
    let rowVec : (U → Fin k) → (Fin k → ℕ) :=
      fun f j => (Finset.univ.filter (fun u : U => u.1 ∈ S ∧ f u = j)).card
    have hmaps_to : ∀ f ∈ mapsWithProfileOn U b, rowVec f ∈ slice := fun f hf => by
      have hfb := (Finset.mem_filter.mp hf).2
      rw [Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ?_), ?_⟩
      · rw [← hfb j]
        exact Finset.card_le_card fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.2
      · dsimp only [rowVec]
        have hfib := (Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter (fun u : U => u.1 ∈ S))
          (t := (Finset.univ : Finset (Fin k))) (f := f) (fun _ _ => Finset.mem_univ _)).symm
        have hcongr : ∑ j : Fin k, (Finset.univ.filter (fun u : U => u.1 ∈ S ∧ f u = j)).card
            = ∑ j : Fin k, ((Finset.univ.filter (fun u : U => u.1 ∈ S)).filter (fun u => f u = j)).card := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; ext u; simp
        rw [hcongr, hfib]
        refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
        · intro u hu; exact (Finset.mem_filter.mp hu).2
        · intro u₁ _ u₂ _ h; exact Subtype.ext h
        · intro v hv; exact ⟨⟨v, hS_sub hv⟩, by simp [hv], rfl⟩
    -- Helper: `blockProdOn` on `rest` depends only on the restriction of `f` to `U'`.
    have hblock_rest : ∀ (L' : List (Finset (Fin n))),
        (∀ T ∈ L', T ⊆ U') →
        ∀ (f : U → Fin k),
          blockProdOn t ρ U f L' = blockProdOn t ρ U' (fun u : U' => f ⟨u.1, hU'_sub u.2⟩) L' := by
      intro L' hL' f
      induction L' with
      | nil => rfl
      | cons T ts ih =>
        dsimp only [blockProdOn]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hTsub : T ⊆ U' := hL' T (List.mem_cons_self ..)
          have hcard : (Finset.univ.filter (fun u : U => u.1 ∈ T ∧ f u = j)).card
              = (Finset.univ.filter (fun u : U' => u.1 ∈ T ∧ f ⟨u.1, hU'_sub u.2⟩ = j)).card := by
            refine Finset.card_bij (fun (u : U) hu => (⟨u.1, hTsub (Finset.mem_filter.mp hu).2.1⟩ : U')) ?_ ?_ ?_
            · intro u hu
              have h := (Finset.mem_filter.mp hu).2
              simp [h.1, h.2]
            · intro u₁ _ u₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro u hu
              have h := (Finset.mem_filter.mp hu).2
              exact ⟨⟨u.1, hU'_sub u.2⟩, by simp [h.1, h.2], Subtype.ext rfl⟩
          rw [hcard]
        · exact ih fun T hT => hL' T (List.mem_cons_of_mem _ hT)
    have hrest_sub : ∀ T ∈ rest, T ⊆ U' := fun T hT v hv =>
      (mem_foldr_union_iff rest v).mpr ⟨T, hT, hv⟩
    -- Fiber sum over `m ∈ slice`: bijection between `{f ∈ mapsWithProfileOn U b | rowVec f = m}`
    -- and `mapsWithProfileOn S m × mapsWithProfileOn U' (fun j => b j - m j)`.
    have hfiber_sum : ∀ m ∈ slice,
        ∑ f ∈ (mapsWithProfileOn U b).filter (fun f => rowVec f = m), blockProdOn t ρ U f (S :: rest)
          = (∏ j : Fin k, Real.exp (t * ((min (m j) ρ).choose 2 : ℝ)))
              * ((mapsWithProfileOn S m).card : ℝ)
              * ∑ g ∈ mapsWithProfileOn U' (fun j => b j - m j), blockProdOn t ρ U' g rest := by
      intro m hm
      have hmb : ∀ j : Fin k, m j ≤ b j := fun j =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1 j))
      have hfactor : ∀ f ∈ (mapsWithProfileOn U b).filter (fun f => rowVec f = m),
          blockProdOn t ρ U f (S :: rest)
            = (∏ j : Fin k, Real.exp (t * ((min (m j) ρ).choose 2 : ℝ)))
                * blockProdOn t ρ U' (fun u : U' => f ⟨u.1, hU'_sub u.2⟩) rest := fun f hf => by
        have hrm : rowVec f = m := (Finset.mem_filter.mp hf).2
        dsimp only [blockProdOn]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hj : (Finset.univ.filter (fun u : U => u.1 ∈ S ∧ f u = j)).card = m j := congrFun hrm j
          rw [hj]
        · exact hblock_rest rest hrest_sub f
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, mul_assoc]
      congr 1
      -- Biject the fiber with `mapsWithProfileOn S m ×ˢ mapsWithProfileOn U' (b - m)`.
      have hbij : ∑ f ∈ (mapsWithProfileOn U b).filter (fun f => rowVec f = m),
            blockProdOn t ρ U' (fun u : U' => f ⟨u.1, hU'_sub u.2⟩) rest
          = ∑ p ∈ (mapsWithProfileOn S m) ×ˢ (mapsWithProfileOn U' (fun j => b j - m j)),
              blockProdOn t ρ U' p.2 rest := by
        refine Finset.sum_bij
          (fun f _ => ((fun u : S => f ⟨u.1, hS_sub u.2⟩), (fun u : U' => f ⟨u.1, hU'_sub u.2⟩)))
          ?_ ?_ ?_ ?_
        · intro f hf
          have hfb := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hrm := (Finset.mem_filter.mp hf).2
          rw [Finset.mem_product]
          constructor
          · rw [mapsWithProfileOn, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun j => ?_⟩
            dsimp only
            rw [← congrFun hrm j]
            refine Finset.card_bij (fun (u : S) _ => (⟨u.1, hS_sub u.2⟩ : U)) ?_ ?_ ?_
            · intro u hu
              have h : f ⟨u.1, hS_sub u.2⟩ = j := (Finset.mem_filter.mp hu).2
              simp [u.2, h]
            · intro u₁ _ u₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro u hu
              have h := (Finset.mem_filter.mp hu).2
              exact ⟨⟨u.1, h.1⟩, by simp [h.2], Subtype.ext rfl⟩
          · rw [mapsWithProfileOn, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun j => ?_⟩
            dsimp only
            have hU_split : (Finset.univ.filter (fun u : U => f u = j)).card
                = (Finset.univ.filter (fun u : U => u.1 ∈ S ∧ f u = j)).card
                  + (Finset.univ.filter (fun u : U => u.1 ∈ U' ∧ f u = j)).card := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                have hu : u.1 ∈ S ∨ u.1 ∈ U' := Finset.mem_union.mp (by rw [hU_eq]; exact u.2)
                tauto
              · rw [Finset.disjoint_left]
                intro u h1 h2
                exact Finset.disjoint_left.mp hdisj_SU'
                  (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
            have hU'_eq : (Finset.univ.filter (fun u : U' => f ⟨u.1, hU'_sub u.2⟩ = j)).card
                = (Finset.univ.filter (fun u : U => u.1 ∈ U' ∧ f u = j)).card := by
              refine Finset.card_bij (fun (u : U') _ => (⟨u.1, hU'_sub u.2⟩ : U)) ?_ ?_ ?_
              · intro u hu; have h : f ⟨u.1, hU'_sub u.2⟩ = j := (Finset.mem_filter.mp hu).2; simp [u.2, h]
              · intro u₁ _ u₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
              · intro u hu; have h := (Finset.mem_filter.mp hu).2
                exact ⟨⟨u.1, h.1⟩, by simp [h.2], Subtype.ext rfl⟩
            have hmj : (Finset.univ.filter (fun u : U => u.1 ∈ S ∧ f u = j)).card = m j := congrFun hrm j
            have hbj := hfb j
            omega
        · intro f₁ _ f₂ _ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          funext u
          rcases Finset.mem_union.mp (by rw [hU_eq]; exact u.2 : u.1 ∈ S ∪ U') with huS | huU'
          · exact congrFun h1 ⟨u.1, huS⟩
          · exact congrFun h2 ⟨u.1, huU'⟩
        · intro ⟨fS, fU'⟩ hp
          have hfS : ∀ j : Fin k, (Finset.univ.filter (fun u : S => fS u = j)).card = m j :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          have hfU' : ∀ j : Fin k, (Finset.univ.filter (fun u : U' => fU' u = j)).card = b j - m j :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
          let f : U → Fin k := fun u =>
            if huS : u.1 ∈ S then fS ⟨u.1, huS⟩
            else fU' ⟨u.1, by
              rcases Finset.mem_union.mp (by rw [hU_eq]; exact u.2 : u.1 ∈ S ∪ U') with h | h
              · exact False.elim (huS h)
              · exact h⟩
          have hf_S : ∀ u : S, f ⟨u.1, hS_sub u.2⟩ = fS u := fun u => by simp only [f, u.2, ↓reduceDIte]
          have hf_U' : ∀ u : U', f ⟨u.1, hU'_sub u.2⟩ = fU' u := fun u => by
            have hnot : u.1 ∉ S := fun h => Finset.disjoint_left.mp hdisj_SU' h u.2
            simp only [f, hnot, ↓reduceDIte]
          have hrm_f : rowVec f = m := by
            funext j
            dsimp only [rowVec]
            rw [← hfS j]
            refine Finset.card_bij (fun (u : U) hu => (⟨u.1, (Finset.mem_filter.mp hu).2.1⟩ : S)) ?_ ?_ ?_
            · intro u hu
              have h := (Finset.mem_filter.mp hu).2
              have hEq : f ⟨u.1, hS_sub h.1⟩ = fS ⟨u.1, h.1⟩ := hf_S ⟨u.1, h.1⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← hEq]; exact h.2
            · intro u₁ _ u₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro u hu
              have h : fS u = j := (Finset.mem_filter.mp hu).2
              exact ⟨⟨u.1, hS_sub u.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, u.2, hf_S u, h], Subtype.ext rfl⟩
          refine ⟨f, ?_, Prod.ext (funext hf_S) (funext hf_U')⟩
          rw [Finset.mem_filter]
          refine ⟨?_, hrm_f⟩
          rw [mapsWithProfileOn, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun j => ?_⟩
          have hU_split : (Finset.univ.filter (fun u : U => f u = j)).card
              = (Finset.univ.filter (fun u : U => u.1 ∈ S ∧ f u = j)).card
                + (Finset.univ.filter (fun u : U => u.1 ∈ U' ∧ f u = j)).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              have hu : u.1 ∈ S ∨ u.1 ∈ U' := Finset.mem_union.mp (by rw [hU_eq]; exact u.2)
              tauto
            · rw [Finset.disjoint_left]
              intro u h1 h2
              exact Finset.disjoint_left.mp hdisj_SU'
                (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
          have hU'_cnt : (Finset.univ.filter (fun u : U => u.1 ∈ U' ∧ f u = j)).card = b j - m j := by
            rw [← hfU' j]
            refine Finset.card_bij (fun (u : U) hu => (⟨u.1, (Finset.mem_filter.mp hu).2.1⟩ : U')) ?_ ?_ ?_
            · intro u hu
              have h := (Finset.mem_filter.mp hu).2
              have hEq : f ⟨u.1, hU'_sub h.1⟩ = fU' ⟨u.1, h.1⟩ := hf_U' ⟨u.1, h.1⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← hEq]; exact h.2
            · intro u₁ _ u₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro u hu
              have h : fU' u = j := (Finset.mem_filter.mp hu).2
              exact ⟨⟨u.1, hU'_sub u.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, u.2, hf_U' u, h], Subtype.ext rfl⟩
          have hS_cnt : (Finset.univ.filter (fun u : U => u.1 ∈ S ∧ f u = j)).card = m j := congrFun hrm_f j
          have := hmb j
          omega
        · intro _ _; rfl
      rw [hbij, Finset.sum_product]
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
    -- Assemble by fiberwise sum + IH on `rest`!
    have hcard_U_pos : (0 : ℝ) < ((mapsWithProfileOn U b).card : ℝ) := by
      have h := card_mapsWithProfileOn_mul_prod_factorial U b hsum
      have hpos : 0 < (mapsWithProfileOn U b).card := by
        by_contra hc; push Not at hc
        have h0 : (mapsWithProfileOn U b).card = 0 := Nat.eq_zero_of_le_zero hc
        rw [h0, zero_mul] at h; exact (Nat.factorial_pos U.card).ne' h.symm
      exact_mod_cast hpos
    rw [← Finset.sum_fiberwise_of_maps_to (g := rowVec) (t := slice) hmaps_to, Finset.sum_div]
    simp only [List.map_cons, tableExp]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hfiber_sum m hm]
    have hmb : ∀ j : Fin k, m j ≤ b j := fun j =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1 j))
    have hsum_m : ∑ j : Fin k, m j = S.card := (Finset.mem_filter.mp hm).2
    have hsum_bm : ∑ j : Fin k, (b j - m j) = U'.card := by
      have h1 : (∑ j : Fin k, (b j - m j)) + ∑ j : Fin k, m j = ∑ j : Fin k, b j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hmb j)
      omega
    have hIH := avg_mapsWithProfileOn_eq_tableExp t ρ rest U' (fun j => b j - m j) hpw_rest rfl hsum_bm
    have hcard_U'_pos : (0 : ℝ) < ((mapsWithProfileOn U' (fun j => b j - m j)).card : ℝ) := by
      have h := card_mapsWithProfileOn_mul_prod_factorial U' (fun j => b j - m j) hsum_bm
      have hpos : 0 < (mapsWithProfileOn U' (fun j => b j - m j)).card := by
        by_contra hc; push Not at hc
        have h0 : (mapsWithProfileOn U' (fun j => b j - m j)).card = 0 := Nat.eq_zero_of_le_zero hc
        rw [h0, zero_mul] at h; exact (Nat.factorial_pos U'.card).ne' h.symm
      exact_mod_cast hpos
    have hsum_eq_mul : ∑ g ∈ mapsWithProfileOn U' (fun j => b j - m j), blockProdOn t ρ U' g rest
        = ((mapsWithProfileOn U' (fun j => b j - m j)).card : ℝ)
            * tableExp k t ρ (rest.map Finset.card) (fun j => b j - m j) := by
      rw [← hIH, mul_div_cancel₀ _ hcard_U'_pos.ne']
    rw [hsum_eq_mul]
    -- Card ratio equals `multivarHypergeomPMF b S.card m`!
    have hratio : ((mapsWithProfileOn S m).card : ℝ) * ((mapsWithProfileOn U' (fun j => b j - m j)).card : ℝ)
          / ((mapsWithProfileOn U b).card : ℝ)
        = multivarHypergeomPMF b S.card m := by
      unfold multivarHypergeomPMF
      rw [hsum]
      have h1 : ((mapsWithProfileOn S m).card : ℝ) * ∏ j : Fin k, ((m j).factorial : ℝ) = (S.card.factorial : ℝ) := by
        exact_mod_cast card_mapsWithProfileOn_mul_prod_factorial S m hsum_m
      have h2 : ((mapsWithProfileOn U' (fun j => b j - m j)).card : ℝ) * ∏ j : Fin k, (((b j - m j).factorial : ℕ) : ℝ)
          = (U'.card.factorial : ℝ) := by
        exact_mod_cast card_mapsWithProfileOn_mul_prod_factorial U' (fun j => b j - m j) hsum_bm
      have h3 : ((mapsWithProfileOn U b).card : ℝ) * ∏ j : Fin k, ((b j).factorial : ℝ) = (U.card.factorial : ℝ) := by
        exact_mod_cast card_mapsWithProfileOn_mul_prod_factorial U b hsum
      have hch_U : (U.card.choose S.card : ℝ) * (S.card.factorial : ℝ) * (U'.card.factorial : ℝ)
          = (U.card.factorial : ℝ) := by
        have hsub : U.card - S.card = U'.card := by omega
        have h := Nat.choose_mul_factorial_mul_factorial (show S.card ≤ U.card by omega)
        rw [hsub] at h; exact_mod_cast h
      have hch_b : (∏ j : Fin k, ((b j).choose (m j) : ℝ))
            * (∏ j : Fin k, ((m j).factorial : ℝ))
            * (∏ j : Fin k, (((b j - m j).factorial : ℕ) : ℝ))
          = ∏ j : Fin k, ((b j).factorial : ℝ) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hmb j)
      have hne1 : (U.card.choose S.card : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.choose_pos (show S.card ≤ U.card by omega))).ne'
      have hne2 : (∏ j : Fin k, ((m j).factorial : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have hne3 : (∏ j : Fin k, (((b j - m j).factorial : ℕ) : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have hne4 : (∏ j : Fin k, ((b j).factorial : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      rw [div_eq_div_iff hcard_U_pos.ne' hne1]
      -- Multiply both sides by `∏ m_j! * ∏ (b_j - m_j)! * ∏ b_j!` and simplify!
      have hmul_ne : (∏ j : Fin k, ((m j).factorial : ℝ)) * (∏ j : Fin k, (((b j - m j).factorial : ℕ) : ℝ))
            * (∏ j : Fin k, ((b j).factorial : ℝ)) ≠ 0 := by positivity
      apply mul_right_cancel₀ hmul_ne
      calc ((mapsWithProfileOn S m).card : ℝ) * ((mapsWithProfileOn U' (fun j => b j - m j)).card : ℝ)
              * (U.card.choose S.card : ℝ)
              * ((∏ j : Fin k, ((m j).factorial : ℝ)) * (∏ j : Fin k, (((b j - m j).factorial : ℕ) : ℝ))
                  * (∏ j : Fin k, ((b j).factorial : ℝ)))
          = (U.card.choose S.card : ℝ)
              * (((mapsWithProfileOn S m).card : ℝ) * ∏ j : Fin k, ((m j).factorial : ℝ))
              * (((mapsWithProfileOn U' (fun j => b j - m j)).card : ℝ) * ∏ j : Fin k, (((b j - m j).factorial : ℕ) : ℝ))
              * (∏ j : Fin k, ((b j).factorial : ℝ)) := by ring
        _ = ((U.card.choose S.card : ℝ) * (S.card.factorial : ℝ) * (U'.card.factorial : ℝ))
              * (∏ j : Fin k, ((b j).factorial : ℝ)) := by rw [h1, h2]
        _ = (U.card.factorial : ℝ) * (∏ j : Fin k, ((b j).factorial : ℝ)) := by rw [hch_U]
        _ = (((mapsWithProfileOn U b).card : ℝ) * ∏ j : Fin k, ((b j).factorial : ℝ))
              * ((∏ j : Fin k, ((b j).choose (m j) : ℝ))
                  * (∏ j : Fin k, ((m j).factorial : ℝ))
                  * (∏ j : Fin k, (((b j - m j).factorial : ℕ) : ℝ))) := by rw [← h3, hch_b]
        _ = (∏ j : Fin k, ((b j).choose (m j) : ℝ)) * ((mapsWithProfileOn U b).card : ℝ)
              * ((∏ j : Fin k, ((m j).factorial : ℝ)) * (∏ j : Fin k, (((b j - m j).factorial : ℕ) : ℝ))
                  * (∏ j : Fin k, ((b j).factorial : ℝ))) := by ring
    rw [← hratio]; ring

/-- **Sequential Row-Exposure Bridge (Paper 13 §3.1):**
For ANY base colorings `σ₀, τ₀ : Fin n' → Fin k`, ANY row-ordering equivalence `e : Fin k ≃ Fin k`,
and ANY `r₀ ≤ ρ + 1`, the uniform permutation expectation of the Region I (`∀ i j, M_{i,j} < r₀`)
indicator-weighted overlap exponential MGF is bounded above by `tableExp` along row order `e`. -/
public theorem avg_perm_overlap_le_tableExp {n' k r₀ ρ : ℕ} {t : ℝ}
    (hr₀ : r₀ ≤ ρ + 1)
    (σ₀ τ₀ : Fin n' → Fin k) (e : Fin k ≃ Fin k) :
    let a : Fin k → ℕ := fun i => (colorClassFinset σ₀ i).card
    let b : Fin k → ℕ := fun j => (colorClassFinset τ₀ j).card
    (∑ p : Equiv.Perm (Fin n'),
        if isRegionI r₀ σ₀ (fun v => τ₀ (p v)) then
          Real.exp (t * (overlapBadEdges σ₀ (fun v => τ₀ (p v)) : ℝ))
        else 0) / (n'.factorial : ℝ)
      ≤ tableExp k t ρ (List.ofFn (fun r : Fin k => a (e r))) b := by
  intro a b
  have hτ₀_mem : τ₀ ∈ mapsWithProfile (n := n') b := by
    rw [mapsWithProfile, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun _ => rfl⟩
  let Φ : (Fin n' → Fin k) → ℝ := fun τ =>
    if isRegionI r₀ σ₀ τ then Real.exp (t * (overlapBadEdges σ₀ τ : ℝ)) else 0
  rw [← avg_mapsWithProfile_eq_avg_perm b τ₀ hτ₀_mem Φ]
  let L : List (Finset (Fin n')) := List.ofFn (fun r : Fin k => colorClassFinset σ₀ (e r))
  have hL_map : L.map Finset.card = List.ofFn (fun r : Fin k => a (e r)) := by
    dsimp only [L, a]; rw [List.map_ofFn]; rfl
  have hL_pw : L.Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    dsimp only [L]
    simp only [List.getElem_ofFn]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 : σ₀ v = e ⟨i, by simpa [L] using hi⟩ := (Finset.mem_filter.mp hv1).2
    have h2 : σ₀ v = e ⟨j, by simpa [L] using hj⟩ := (Finset.mem_filter.mp hv2).2
    have heq : (⟨i, by simpa [L] using hi⟩ : Fin k) = ⟨j, by simpa [L] using hj⟩ := e.injective (h1.symm.trans h2)
    have : i = j := congrArg Fin.val heq
    omega
  have hL_fold : L.foldr (· ∪ ·) ∅ = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true, mem_foldr_union_iff]
    refine ⟨colorClassFinset σ₀ (e (e.symm (σ₀ v))), ?_, by simp [colorClassFinset]⟩
    dsimp only [L]; rw [List.mem_ofFn]; exact ⟨e.symm (σ₀ v), rfl⟩
  have hsum_b : ∑ j : Fin k, b j = (Finset.univ : Finset (Fin n')).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact sum_card_colorClassFinset τ₀
  rw [← hL_map, ← avg_mapsWithProfileOn_eq_tableExp t ρ L Finset.univ b hL_pw hL_fold hsum_b]
  -- Biject `mapsWithProfile b` with `mapsWithProfileOn Finset.univ b` and compare pointwise!
  let toOn : (Fin n' → Fin k) → (↥(Finset.univ : Finset (Fin n')) → Fin k) := fun τ u => τ u.1
  have hcard_eq : (mapsWithProfile (n := n') b).card = (mapsWithProfileOn (Finset.univ : Finset (Fin n')) b).card := by
    refine Finset.card_bij (fun τ _ => toOn τ) ?_ ?_ ?_
    · intro τ hτ
      have hτb := (Finset.mem_filter.mp hτ).2
      rw [mapsWithProfileOn, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      rw [← hτb j]
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro v hv; exact ⟨⟨v, Finset.mem_univ v⟩, by simpa [colorClassFinset, toOn] using hv, rfl⟩
    · intro τ₁ _ τ₂ _ h; funext v; exact congrFun h ⟨v, Finset.mem_univ v⟩
    · intro f hf
      have hfb := (Finset.mem_filter.mp hf).2
      refine ⟨fun v => f ⟨v, Finset.mem_univ v⟩, ?_, by funext u; rfl⟩
      rw [mapsWithProfile, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      rw [← hfb j]
      refine Finset.card_bij (fun v _ => ⟨v, Finset.mem_univ v⟩) ?_ ?_ ?_
      · intro v hv; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
      · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
      · intro u hu; exact ⟨u.1, by simpa [colorClassFinset] using hu, Subtype.ext rfl⟩
  rw [hcard_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsum_on : ∑ τ ∈ mapsWithProfile (n := n') b, blockProdOn t ρ Finset.univ (toOn τ) L
      = ∑ f ∈ mapsWithProfileOn (Finset.univ : Finset (Fin n')) b, blockProdOn t ρ Finset.univ f L := by
    refine Finset.sum_bij (fun τ _ => toOn τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      have hτb := (Finset.mem_filter.mp hτ).2
      rw [mapsWithProfileOn, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      rw [← hτb j]
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro v hv; exact ⟨⟨v, Finset.mem_univ v⟩, by simpa [colorClassFinset, toOn] using hv, rfl⟩
    · intro τ₁ _ τ₂ _ h; funext v; exact congrFun h ⟨v, Finset.mem_univ v⟩
    · intro f hf
      have hfb := (Finset.mem_filter.mp hf).2
      refine ⟨fun v => f ⟨v, Finset.mem_univ v⟩, ?_, by funext u; rfl⟩
      rw [mapsWithProfile, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      rw [← hfb j]
      refine Finset.card_bij (fun v _ => ⟨v, Finset.mem_univ v⟩) ?_ ?_ ?_
      · intro v hv; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
      · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
      · intro u hu; exact ⟨u.1, by simpa [colorClassFinset] using hu, Subtype.ext rfl⟩
    · intro _ _; rfl
  rw [← hsum_on]
  refine Finset.sum_le_sum fun τ _ => ?_
  have hbp_nn : ∀ L' : List (Finset (Fin n')), 0 ≤ blockProdOn t ρ Finset.univ (toOn τ) L' := fun L' => by
    induction L' with
    | nil => simp [blockProdOn]
    | cons S ts ih =>
      dsimp only [blockProdOn]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) ih
  dsimp only [Φ]
  split_ifs with hreg
  · -- When `isRegionI r₀ σ₀ τ`, every `M_{i, j} < r₀ ≤ ρ + 1`, so `min M_{i, j} ρ = M_{i, j}`!
    have hbp_eq : ∀ (m : ℕ) (f : Fin m → Fin k),
        blockProdOn t ρ Finset.univ (toOn τ) (List.ofFn (fun r : Fin m => colorClassFinset σ₀ (f r)))
          = ∏ r : Fin m, ∏ j : Fin k, Real.exp (t * ((min (overlapMatrix σ₀ τ (f r) j) ρ).choose 2 : ℝ)) := by
      intro m
      induction m with
      | zero => intro _; simp [blockProdOn]
      | succ m ih =>
        intro f
        rw [List.ofFn_succ, blockProdOn, Fin.prod_univ_succ, ih (fun r => f r.succ)]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hcard : (Finset.univ.filter (fun u : ↥(Finset.univ : Finset (Fin n')) => u.1 ∈ colorClassFinset σ₀ (f 0) ∧ toOn τ u = j)).card
            = overlapMatrix σ₀ τ (f 0) j := by
          unfold overlapMatrix colorClassFinset
          refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
          · intro u hu
            have h := (Finset.mem_filter.mp hu).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
            exact ⟨h.1, h.2⟩
          · intro u₁ _ u₂ _ h; exact Subtype.ext h
          · intro v hv
            have h := (Finset.mem_filter.mp hv).2
            exact ⟨⟨v, Finset.mem_univ v⟩, by simp [toOn, h.1, h.2], rfl⟩
        rw [hcard]
    rw [hbp_eq k e]
    have hmin_eq : ∀ r j : Fin k, min (overlapMatrix σ₀ τ (e r) j) ρ = overlapMatrix σ₀ τ (e r) j := fun r j => by
      have hlt := hreg (e r) j; omega
    simp_rw [hmin_eq, ← Real.exp_sum, ← Finset.mul_sum]
    have hperm_sum : ∑ r : Fin k, ∑ j : Fin k, ((overlapMatrix σ₀ τ (e r) j).choose 2 : ℝ)
        = (overlapBadEdges σ₀ τ : ℝ) := by
      unfold overlapBadEdges
      push_cast
      exact Equiv.sum_comp e (fun i => ∑ j : Fin k, ((overlapMatrix σ₀ τ i j).choose 2 : ℝ))
    rw [hperm_sum]
  · exact hbp_nn L

/-! ### Part 2: Mean-Match Jensen Dominance & Under-Cap Single-Column MGF Bound -/

/-- **4-Line Mean-Match Jensen Dominance:**
Whenever `α*` matches the row mean `∑_j μ̃_j(α*) = a_i`, convexity of `exp` gives
`exp(α* * a_i) * ∏_j Z_j(α*) ≤ ∏_j Z_j(0)` with zero derivatives! -/
public theorem tiltedColZ_mean_match_le_zero {k a_i : ℕ} {b : Fin k → ℕ}
    {x α_star : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (A : Fin k → ℕ → ℝ)
    (hmean_match : ∑ j : Fin k, (∑ m ∈ range (b j + 1),
        tiltedColPMF (b j) x (A j) α_star m * (m : ℝ)) = (a_i : ℝ)) :
    Real.exp (α_star * (a_i : ℝ)) * (∏ j : Fin k, tiltedColZ (b j) x (A j) α_star)
      ≤ ∏ j : Fin k, tiltedColZ (b j) x (A j) 0 := by
  let μ_til : Fin k → ℝ := fun j => ∑ m ∈ range (b j + 1), tiltedColPMF (b j) x (A j) α_star m * (m : ℝ)
  have hcol : ∀ j : Fin k,
      Real.exp (α_star * μ_til j) * tiltedColZ (b j) x (A j) α_star ≤ tiltedColZ (b j) x (A j) 0 := fun j => by
    have hZ_pos : 0 < tiltedColZ (b j) x (A j) α_star := tiltedColZ_pos (b j) hx0 hx1 (A j) α_star
    have hpmf_nn : ∀ m, 0 ≤ tiltedColPMF (b j) x (A j) α_star m := fun m =>
      tiltedColPMF_nonneg (b j) hx0 hx1 (A j) α_star m
    have hpmf_sum : ∑ m ∈ range (b j + 1), tiltedColPMF (b j) x (A j) α_star m = 1 :=
      tiltedColPMF_sum_eq_one (b j) hx0 hx1 (A j) α_star
    have hZ0_eq : tiltedColZ (b j) x (A j) 0
        = tiltedColZ (b j) x (A j) α_star * Real.exp (α_star * μ_til j)
            * ∑ m ∈ range (b j + 1), tiltedColPMF (b j) x (A j) α_star m
                * Real.exp (α_star * ((m : ℝ) - μ_til j)) := by
      rw [Finset.mul_sum]
      change ∑ m ∈ range (b j + 1), binomPMF (b j) x m * Real.exp (A j m - 0 * (m : ℝ)) = _
      refine Finset.sum_congr rfl fun m _ => ?_
      have htp : tiltedColPMF (b j) x (A j) α_star m
          = binomPMF (b j) x m * Real.exp (A j m - α_star * (m : ℝ)) / tiltedColZ (b j) x (A j) α_star := rfl
      rw [htp]
      have hne : tiltedColZ (b j) x (A j) α_star ≠ 0 := hZ_pos.ne'
      have hexp : Real.exp (A j m - 0 * (m : ℝ))
          = Real.exp (A j m - α_star * (m : ℝ)) * Real.exp (α_star * μ_til j)
              * Real.exp (α_star * ((m : ℝ) - μ_til j)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp]; field_simp [hne]
    have hjensen : 1 ≤ ∑ m ∈ range (b j + 1), tiltedColPMF (b j) x (A j) α_star m
        * Real.exp (α_star * ((m : ℝ) - μ_til j)) := by
      have h1 : ∑ m ∈ range (b j + 1), tiltedColPMF (b j) x (A j) α_star m
            * (1 + α_star * ((m : ℝ) - μ_til j))
          ≤ ∑ m ∈ range (b j + 1), tiltedColPMF (b j) x (A j) α_star m
              * Real.exp (α_star * ((m : ℝ) - μ_til j)) :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
          (by linarith only [Real.add_one_le_exp (α_star * ((m : ℝ) - μ_til j))]) (hpmf_nn m)
      have h2 : ∑ m ∈ range (b j + 1), tiltedColPMF (b j) x (A j) α_star m
            * (1 + α_star * ((m : ℝ) - μ_til j)) = 1 := by
        have hsp : ∀ m, tiltedColPMF (b j) x (A j) α_star m * (1 + α_star * ((m : ℝ) - μ_til j))
            = tiltedColPMF (b j) x (A j) α_star m
              + α_star * (tiltedColPMF (b j) x (A j) α_star m * (m : ℝ))
              - (α_star * μ_til j) * tiltedColPMF (b j) x (A j) α_star m := fun m => by ring
        simp_rw [hsp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hpmf_sum]
        dsimp only [μ_til]; ring
      linarith only [h1, h2]
    rw [hZ0_eq]
    have hmul := mul_le_mul_of_nonneg_left hjensen (mul_nonneg hZ_pos.le (Real.exp_pos (α_star * μ_til j)).le)
    linarith only [hmul, show Real.exp (α_star * μ_til j) * tiltedColZ (b j) x (A j) α_star
        = tiltedColZ (b j) x (A j) α_star * Real.exp (α_star * μ_til j) by ring]
  have hprod : ∏ j : Fin k, (Real.exp (α_star * μ_til j) * tiltedColZ (b j) x (A j) α_star)
      ≤ ∏ j : Fin k, tiltedColZ (b j) x (A j) 0 := by
    gcongr with j _
    · intro j _
      exact mul_nonneg (Real.exp_pos _).le (tiltedColZ_pos (b j) hx0 hx1 (A j) α_star).le
    · exact hcol j
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum] at hprod
  have hμ_eq : ∑ j : Fin k, μ_til j = (a_i : ℝ) := hmean_match
  rwa [hμ_eq] at hprod

/-- Pointwise domination of the actual under-cap single-column excess energy by
`C_0(b) + engine1ColExp b x h δ_lin R_star M_A m` for ALL `m ≤ b`. -/
public lemma engine1_actual_exp_le_colExp {b B B_i ρ : ℕ} {x t θ' γ' γ_i R_star M_A μ_i : ℝ}
    (hb_B : b ≤ B) (hB_Bi : B ≤ B_i)
    (hx0 : 0 ≤ x) (_hx1 : x ≤ 1)
    (ht0 : 0 ≤ t) (ht_θ' : t ≤ θ') (hγ'0 : 0 ≤ γ')
    (hγ'_x : γ' ≤ (25 / 4 : ℝ) * θ' * x)
    (hμ_ge : x * (b : ℝ) ≤ μ_i)
    (hMA_ge : (1 / 2 : ℝ) * t * (ρ : ℝ) ^ 2 + (25 / 4 : ℝ) * θ' * μ_i ^ 2 ≤ M_A)
    {m : ℕ} (hmb : m ≤ b) :
    let h : ℝ := (t + γ') / 2
    let δ_lin : ℝ := t * x - γ' * (1 - x)
    let C0 : ℝ := (t * x ^ 2 + γ' * (1 - x) ^ 2 - γ_i) * (b.choose 2 : ℝ)
    t * ((min m ρ).choose 2 : ℝ) + γ' * (psi2Cap B (b - m) : ℝ) - γ_i * (psi2Cap B_i b : ℝ)
      ≤ C0 + engine1ColExp b x h δ_lin R_star M_A m := by
  intro h δ_lin C0
  have hpsi1 : psi2Cap B (b - m) = (b - m).choose 2 := by
    unfold psi2Cap; simp only [show b - m ≤ B by omega, ↓reduceIte]
  have hpsi2 : psi2Cap B_i b = b.choose 2 := by
    unfold psi2Cap; simp only [show b ≤ B_i by omega, ↓reduceIte]
  rw [hpsi1, hpsi2]
  have hmin_le : ((min m ρ).choose 2 : ℝ) ≤ (m.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 (min_le_left m ρ)
  unfold engine1ColExp
  split_ifs with hcore
  · -- On the core, exact square completion + `min m ρ ≤ m`!
    have hsq := doob_square_completion_general t γ' x b m
    have hbm_cast : ((b - m : ℕ) : ℝ) = (b : ℝ) - (m : ℝ) := Nat.cast_sub hmb
    have hch_m : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := choose_two_cast m
    have hch_bm : ((b - m).choose 2 : ℝ) = ((b : ℝ) - (m : ℝ)) * ((b : ℝ) - (m : ℝ) - 1) / 2 := by
      rw [choose_two_cast, hbm_cast]
    have hch_b : (b.choose 2 : ℝ) = (b : ℝ) * ((b : ℝ) - 1) / 2 := choose_two_cast b
    have htm := mul_le_mul_of_nonneg_left hmin_le ht0
    dsimp only [C0, h, δ_lin]
    rw [hch_bm, hch_b]
    rw [hch_m] at htm
    linarith only [htm, hsq]
  · -- On the tail, `C(min m ρ, 2) ≤ ρ^2 / 2` and `C(b - m, 2) - (1-x)^2 C(b, 2) ≤ x b^2`!
    have hρ2 : ((min m ρ).choose 2 : ℝ) ≤ (ρ : ℝ) ^ 2 / 2 := by
      have h1 : ((min m ρ).choose 2 : ℝ) ≤ (ρ.choose 2 : ℝ) := by
        exact_mod_cast Nat.choose_le_choose 2 (min_le_right m ρ)
      have h2 : (ρ.choose 2 : ℝ) ≤ (ρ : ℝ) ^ 2 / 2 := by
        rw [choose_two_cast]; nlinarith only [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]
      linarith only [h1, h2]
    have hbm_le : ((b - m).choose 2 : ℝ) ≤ (b.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le b m)
    have hch_b : (b.choose 2 : ℝ) ≤ (b : ℝ) ^ 2 / 2 := by
      rw [choose_two_cast]; nlinarith only [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    have hterm1 : t * ((min m ρ).choose 2 : ℝ) ≤ (1 / 2 : ℝ) * t * (ρ : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hρ2 ht0; linarith only [this]
    have hterm2 : γ' * ((b - m).choose 2 : ℝ) - γ' * (1 - x) ^ 2 * (b.choose 2 : ℝ)
        ≤ (25 / 4 : ℝ) * θ' * μ_i ^ 2 := by
      have h1 : γ' * ((b - m).choose 2 : ℝ) - γ' * (1 - x) ^ 2 * (b.choose 2 : ℝ)
          ≤ γ' * (2 * x - x ^ 2) * (b.choose 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hbm_le hγ'0
        linarith only [this, show γ' * (b.choose 2 : ℝ) - γ' * (1 - x) ^ 2 * (b.choose 2 : ℝ)
            = γ' * (2 * x - x ^ 2) * (b.choose 2 : ℝ) by ring]
      have h2x : 2 * x - x ^ 2 ≤ 2 * x := by nlinarith only [sq_nonneg x]
      have h2 : γ' * (2 * x - x ^ 2) * (b.choose 2 : ℝ) ≤ γ' * x * (b : ℝ) ^ 2 := by
        have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2x hγ'0) (Nat.cast_nonneg (b.choose 2))
        have hb' := mul_le_mul_of_nonneg_left hch_b (show 0 ≤ γ' * (2 * x) by positivity)
        linarith only [ha, hb', show γ' * (2 * x) * ((b : ℝ) ^ 2 / 2) = γ' * x * (b : ℝ) ^ 2 by ring]
      have hθ'0 : 0 ≤ θ' := le_trans ht0 ht_θ'
      have h3 : γ' * x * (b : ℝ) ^ 2 ≤ (25 / 4 : ℝ) * θ' * (x * (b : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hγ'_x (show 0 ≤ x * (b : ℝ) ^ 2 by positivity)
        linarith only [this, show (25 / 4 : ℝ) * θ' * x * (x * (b : ℝ) ^ 2) = (25 / 4 : ℝ) * θ' * (x * (b : ℝ)) ^ 2 by ring]
      have h4 : (x * (b : ℝ)) ^ 2 ≤ μ_i ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hx0 (Nat.cast_nonneg b)) hμ_ge 2
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (25 / 4 : ℝ) * θ' by positivity)
      linarith only [h1, h2, h3, h5]
    have htx2 : 0 ≤ t * x ^ 2 * (b.choose 2 : ℝ) := by positivity
    dsimp only [C0]
    linarith only [hterm1, hterm2, htx2, hMA_ge]

/-- **Under-Cap Single-Column MGF Bound (3rd-order Krawtchouk–Walsh):**
For any under-cap column `b ≤ B_eff`, bounds `log Z_j(0)` with exact cancellation of the
quadratic `(1/2) t^2 x^2 C(b, 2)` term and explicit 3rd-order & tail remainders. -/
public theorem engine1_under_cap_col_mgf_le {b B_eff : ℕ} {x t γ' R_star M_A μ_i τ_tail : ℝ}
    (hb_Beff : b ≤ B_eff)
    (hx0 : 0 < x) (hx45 : x ≤ 4 / 5)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 10000)
    (hγ'0 : 0 ≤ γ') (hh_le : (t + γ') / 2 ≤ 3 * t / 2)
    (_hμ_nn : 0 ≤ μ_i) (hμ_ge : x * (b : ℝ) ≤ μ_i)
    (hδ_sr : |(t * x - γ' * (1 - x)) * ((b : ℝ) - 1)| * (1 + Real.sqrt μ_i) ≤ 1 / 100)
    (hMA0 : 0 ≤ M_A) (hMA_le : M_A ≤ 1 / 10)
    (hcore_h : ((t + γ') / 2) * (R_star ^ 2 + R_star + μ_i) ≤ 1 / 20)
    (hcore_δ : |(t * x - γ' * (1 - x)) * ((b : ℝ) - 1)| * R_star ≤ 1 / 20)
    (_hτ_nn : 0 ≤ τ_tail)
    (htail : ∑ m ∈ (range (b + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x * (b : ℝ)|),
        binomPMF b x m ≤ τ_tail) :
    let h : ℝ := (t + γ') / 2
    let δ_lin : ℝ := t * x - γ' * (1 - x)
    Real.log (tiltedColZ b x (engine1ColExp b x h δ_lin R_star M_A) 0)
      ≤ ((1 / 2 : ℝ) * t ^ 2 * x ^ 2
          + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
          + 2 * δ_lin ^ 2 * x * (1 - x) * (B_eff : ℝ)
          + 350000 * t ^ 3 * (1 + μ_i) * x ^ 2) * (b.choose 2 : ℝ)
        + 4 * ((b : ℝ) ^ 2 + 1) * τ_tail := by
  intro h δ_lin
  have hx1 : x < 1 := by linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have hh0 : 0 < h := by dsimp only [h]; linarith
  have hpmf_nn : ∀ m, 0 ≤ binomPMF b x m := fun m => by unfold binomPMF; positivity
  set A : ℕ → ℝ := engine1ColExp b x h δ_lin R_star M_A
  set U : ℕ → ℝ := fun m => h * kwQ b x m + δ_lin * ((b : ℝ) - 1) * ((m : ℝ) - x * (b : ℝ))
  have hZ0_pos : 0 < tiltedColZ b x A 0 := tiltedColZ_pos b hx0 hx1 A 0
  have hlog_le : Real.log (tiltedColZ b x A 0) ≤ tiltedColZ b x A 0 - 1 :=
    Real.log_le_sub_one_of_pos hZ0_pos
  refine le_trans hlog_le ?_
  -- Bound `tiltedColZ b x A 0` by splitting `S_core` and `S_tail`!
  set S_core : Finset ℕ := (range (b + 1)).filter (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star)
  set S_tail : Finset ℕ := (range (b + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x * (b : ℝ)|)
  have hZ0_eq : tiltedColZ b x A 0 = ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (A m) := by
    unfold tiltedColZ; refine Finset.sum_congr rfl fun m _ => by simp
  rw [hZ0_eq]
  have hA10 : ∀ m ∈ range (b + 1), |A m| ≤ 1 / 10 := fun m _ =>
    engine1ColExp_abs_le hx0.le hx1.le hh0.le hμ_ge hcore_h hcore_δ hMA0 hMA_le m
  have hsplit_fn : ∀ f : ℕ → ℝ, ∑ m ∈ range (b + 1), f m = (∑ m ∈ S_core, f m) + (∑ m ∈ S_tail, f m) := fun f => by
    have h1 := (Finset.sum_filter_add_sum_filter_not (range (b + 1)) (fun m : ℕ => |(m : ℝ) - x * (b : ℝ)| ≤ R_star) f).symm
    have h2 : (range (b + 1)).filter (fun m : ℕ => ¬ |(m : ℝ) - x * (b : ℝ)| ≤ R_star) = S_tail := by
      ext m; simp [S_tail, not_le]
    rw [h1, h2]
  have hδ_le1 : |δ_lin * ((b : ℝ) - 1)| ≤ 1 / 100 := by
    have hsr : 1 ≤ 1 + Real.sqrt μ_i := by linarith [Real.sqrt_nonneg μ_i]
    nlinarith only [hδ_sr, hsr, abs_nonneg (δ_lin * ((b : ℝ) - 1))]
  have hU_bd : ∀ m ∈ range (b + 1), |U m| ≤ (b : ℝ) ^ 2 + (b : ℝ) := fun m hm => by
    have hmb : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hb_nn : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
    have hz : |(m : ℝ) - x * (b : ℝ)| ≤ (b : ℝ) := by
      rw [abs_le]; constructor <;> nlinarith only [hmb, hx0, hx1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m), hb_nn]
    have hq : |kwQ b x m| ≤ (b : ℝ) ^ 2 + 2 * (b : ℝ) := by
      have hid : kwQ b x m = ((m : ℝ) - x * (b : ℝ)) ^ 2 - (1 - 2 * x) * ((m : ℝ) - x * (b : ℝ))
          - x * (1 - x) * (b : ℝ) := by unfold kwQ; ring
      rw [hid]
      have h1 := abs_sub (((m : ℝ) - x * (b : ℝ)) ^ 2 - (1 - 2 * x) * ((m : ℝ) - x * (b : ℝ))) (x * (1 - x) * (b : ℝ))
      have h2 := abs_sub (((m : ℝ) - x * (b : ℝ)) ^ 2) ((1 - 2 * x) * ((m : ℝ) - x * (b : ℝ)))
      have ha : |((m : ℝ) - x * (b : ℝ)) ^ 2| ≤ (b : ℝ) ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
      have hb' : |(1 - 2 * x) * ((m : ℝ) - x * (b : ℝ))| ≤ (b : ℝ) := by
        rw [abs_mul]; have h12 : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith only [h12, hz, abs_nonneg ((m : ℝ) - x * (b : ℝ)), hb_nn]
      have hc' : |x * (1 - x) * (b : ℝ)| ≤ (b : ℝ) := by
        have hnn : 0 ≤ x * (1 - x) * (b : ℝ) := by positivity
        rw [abs_of_nonneg hnn]
        have hx1x : x * (1 - x) ≤ 1 := by nlinarith only [hx0, hx1]
        nlinarith only [hx1x, hb_nn]
      linarith only [h1, h2, ha, hb', hc']
    have htri := abs_add_le (h * kwQ b x m) (δ_lin * ((b : ℝ) - 1) * ((m : ℝ) - x * (b : ℝ)))
    rw [abs_mul, abs_mul, abs_of_pos hh0] at htri
    have ht1 : h * |kwQ b x m| ≤ (b : ℝ) ^ 2 + (1 / 2 : ℝ) * (b : ℝ) := by
      have hh10 : h ≤ 1 / 100 := by dsimp only [h]; linarith only [hh_le, ht1]
      nlinarith only [hq, hh10, hh0, sq_nonneg (b : ℝ), hb_nn]
    have ht2 : |δ_lin * ((b : ℝ) - 1)| * |(m : ℝ) - x * (b : ℝ)| ≤ (1 / 2 : ℝ) * (b : ℝ) := by
      nlinarith only [hδ_le1, hz, abs_nonneg ((m : ℝ) - x * (b : ℝ)), hb_nn]
    dsimp only [U]; linarith only [htri, ht1, ht2]
  -- Pointwise bound: on `S_core`, `exp(A m) ≤ 1 + U m + (U m)^2 / 2 + |U m|^3`;
  -- on `S_tail`, `exp(A m) ≤ (1 + U m + (U m)^2 / 2 + |U m|^3) + 4 * (b^2 + 1)`!
  have hZ0_le : ∑ m ∈ range (b + 1), binomPMF b x m * Real.exp (A m)
      ≤ (∑ m ∈ range (b + 1), binomPMF b x m * (1 + U m + (U m) ^ 2 / 2 + |U m| ^ 3))
        + 4 * ((b : ℝ) ^ 2 + 1) * τ_tail := by
    rw [hsplit_fn (fun m => binomPMF b x m * Real.exp (A m)),
        hsplit_fn (fun m => binomPMF b x m * (1 + U m + (U m) ^ 2 / 2 + |U m| ^ 3))]
    have hcore_sum : ∑ m ∈ S_core, binomPMF b x m * Real.exp (A m)
        ≤ ∑ m ∈ S_core, binomPMF b x m * (1 + U m + (U m) ^ 2 / 2 + |U m| ^ 3) := by
      refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (hpmf_nn m)
      have hcm := (Finset.mem_filter.mp hm).2
      have hAm_eq : A m = U m := by dsimp only [A, U]; unfold engine1ColExp; simp only [hcm, ↓reduceIte]
      rw [hAm_eq]
      exact exp_le_quad_abs_cube (by rw [← hAm_eq]; linarith only [hA10 m (Finset.mem_filter.mp hm).1])
    have htail_sum : ∑ m ∈ S_tail, binomPMF b x m * Real.exp (A m)
        ≤ (∑ m ∈ S_tail, binomPMF b x m * (1 + U m + (U m) ^ 2 / 2 + |U m| ^ 3))
          + 4 * ((b : ℝ) ^ 2 + 1) * τ_tail := by
      have hpt : ∀ m ∈ S_tail,
          binomPMF b x m * Real.exp (A m)
            ≤ binomPMF b x m * (1 + U m + (U m) ^ 2 / 2 + |U m| ^ 3)
              + 4 * ((b : ℝ) ^ 2 + 1) * binomPMF b x m := fun m hm => by
        have hm_r := (Finset.mem_filter.mp hm).1
        have he2 : Real.exp (A m) ≤ 2 := by
          have h1 := (abs_le.mp (abs_exp_sub_one_sub_le (u := A m) (by linarith only [hA10 m hm_r]))).2
          have hlo := (abs_le.mp (hA10 m hm_r)).1
          have hhi := (abs_le.mp (hA10 m hm_r)).2
          nlinarith only [h1, hlo, hhi]
        have hUb := hU_bd m hm_r
        have hUm_lo : -((b : ℝ) ^ 2 + (b : ℝ)) ≤ U m := (abs_le.mp hUb).1
        have hb_le : (b : ℝ) ≤ (b : ℝ) ^ 2 + 1 := by nlinarith only [sq_nonneg ((b : ℝ) - 1)]
        have h1 : Real.exp (A m) ≤ (1 + U m + (U m) ^ 2 / 2 + |U m| ^ 3) + 4 * ((b : ℝ) ^ 2 + 1) := by
          have hsq : 0 ≤ (U m) ^ 2 / 2 := by positivity
          have hcb : 0 ≤ |U m| ^ 3 := by positivity
          linarith only [he2, hUm_lo, hb_le, hsq, hcb]
        have hmul := mul_le_mul_of_nonneg_left h1 (hpmf_nn m)
        linarith only [hmul]
      calc ∑ m ∈ S_tail, binomPMF b x m * Real.exp (A m)
          ≤ ∑ m ∈ S_tail, (binomPMF b x m * (1 + U m + (U m) ^ 2 / 2 + |U m| ^ 3)
              + 4 * ((b : ℝ) ^ 2 + 1) * binomPMF b x m) := Finset.sum_le_sum hpt
        _ = (∑ m ∈ S_tail, binomPMF b x m * (1 + U m + (U m) ^ 2 / 2 + |U m| ^ 3))
              + 4 * ((b : ℝ) ^ 2 + 1) * ∑ m ∈ S_tail, binomPMF b x m := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left htail (show 0 ≤ 4 * ((b : ℝ) ^ 2 + 1) by positivity)
            linarith only [this]
    linarith only [hcore_sum, htail_sum]
  -- Evaluate the exact Binomial moments `E[1] = 1`, `E[U] = 0`, `E[U^2 / 2]`, and bound `E[|U|^3]`!
  have hEU : ∑ m ∈ range (b + 1), binomPMF b x m * U m = 0 := by
    have hsp : ∀ m, binomPMF b x m * U m
        = h * (binomPMF b x m * kwQ b x m)
          + (δ_lin * ((b : ℝ) - 1)) * (binomPMF b x m * (m : ℝ) - (x * (b : ℝ)) * binomPMF b x m) := fun m => by
      dsimp only [U]; ring
    have hEX : ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) = x * (b : ℝ) := by
      have := binom_falling_moment 1 b x; simp only [fallingReal, mul_one, pow_one] at this; linarith only [this]
    simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      binom_expect_Q_eq_zero, hEX, binomPMF_sum_eq_one]
    ring
  have hEU2 : ∑ m ∈ range (b + 1), binomPMF b x m * ((U m) ^ 2 / 2)
      = ((1 / 2 : ℝ) * t ^ 2 * x ^ 2 + (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2) * (b.choose 2 : ℝ)
        + δ_lin ^ 2 * x * (1 - x) * ((b : ℝ) - 1) * (b.choose 2 : ℝ) := by
    have hsp : ∀ m, binomPMF b x m * ((U m) ^ 2 / 2)
        = (h ^ 2 / 2) * (binomPMF b x m * (kwQ b x m) ^ 2)
          + (h * δ_lin * ((b : ℝ) - 1)) * (binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * kwQ b x m)
          + (δ_lin ^ 2 * ((b : ℝ) - 1) ^ 2 / 2) * (binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2) := fun m => by
      dsimp only [U]; ring
    simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum,
      binom_var_Q_exact, binom_cov_Y_Q_eq_zero, binom_central_pow_2]
    rw [choose_two_cast]
    dsimp only [h, δ_lin]; ring
  have hEU3 : ∑ m ∈ range (b + 1), binomPMF b x m * |U m| ^ 3
      ≤ (350000 * t ^ 3 * (1 + μ_i) * x ^ 2 + δ_lin ^ 2 * x * (1 - x) * ((b : ℝ) - 1)) * (b.choose 2 : ℝ) := by
    have hpt : ∀ m, |U m| ^ 3 ≤ 4 * h ^ 3 * |kwQ b x m| ^ 3
        + 4 * |δ_lin * ((b : ℝ) - 1)| ^ 3 * |(m : ℝ) - x * (b : ℝ)| ^ 3 := fun m => by
      dsimp only [U]
      have htri := abs_add_le (h * kwQ b x m) (δ_lin * ((b : ℝ) - 1) * ((m : ℝ) - x * (b : ℝ)))
      rw [abs_mul, abs_mul, abs_of_pos hh0] at htri
      set u1 := h * |kwQ b x m|
      set u2 := |δ_lin * ((b : ℝ) - 1)| * |(m : ℝ) - x * (b : ℝ)|
      have hu1 : 0 ≤ u1 := by dsimp only [u1]; positivity
      have hu2 : 0 ≤ u2 := by dsimp only [u2]; positivity
      have hc1 := pow_le_pow_left₀ (abs_nonneg _) htri 3
      have hc2 : (u1 + u2) ^ 3 ≤ 4 * (u1 ^ 3 + u2 ^ 3) := by
        have hnn : 0 ≤ (u1 + u2) * (u1 - u2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        nlinarith only [hnn]
      have hrew : 4 * (u1 ^ 3 + u2 ^ 3) = 4 * h ^ 3 * |kwQ b x m| ^ 3
          + 4 * |δ_lin * ((b : ℝ) - 1)| ^ 3 * |(m : ℝ) - x * (b : ℝ)| ^ 3 := by dsimp only [u1, u2]; ring
      linarith only [hc1, hc2, hrew]
    have hsum_split : ∑ m ∈ range (b + 1), binomPMF b x m * |U m| ^ 3
        ≤ 4 * h ^ 3 * (∑ m ∈ range (b + 1), binomPMF b x m * |kwQ b x m| ^ 3)
          + 4 * |δ_lin * ((b : ℝ) - 1)| ^ 3 * (∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3) := by
      calc ∑ m ∈ range (b + 1), binomPMF b x m * |U m| ^ 3
          ≤ ∑ m ∈ range (b + 1), binomPMF b x m
              * (4 * h ^ 3 * |kwQ b x m| ^ 3 + 4 * |δ_lin * ((b : ℝ) - 1)| ^ 3 * |(m : ℝ) - x * (b : ℝ)| ^ 3) :=
            Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hpt m) (hpmf_nn m)
        _ = _ := by
            have hcongr : ∀ m, binomPMF b x m * (4 * h ^ 3 * |kwQ b x m| ^ 3
                  + 4 * |δ_lin * ((b : ℝ) - 1)| ^ 3 * |(m : ℝ) - x * (b : ℝ)| ^ 3)
                = (4 * h ^ 3) * (binomPMF b x m * |kwQ b x m| ^ 3)
                  + (4 * |δ_lin * ((b : ℝ) - 1)| ^ 3) * (binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3) := fun m => by ring
            simp_rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hQ3 : 4 * h ^ 3 * (∑ m ∈ range (b + 1), binomPMF b x m * |kwQ b x m| ^ 3)
        ≤ 350000 * t ^ 3 * (1 + μ_i) * x ^ 2 * (b.choose 2 : ℝ) := by
      have h1 := binom_abs_kwQ_cube_le b hx0.le hx45
      have h2 : 4 * h ^ 3 ≤ 14 * t ^ 3 := by
        have hc := pow_le_pow_left₀ hh0.le hh_le 3
        have ht3 : 0 ≤ t ^ 3 := by positivity
        linarith only [hc, ht3, show (3 * t / 2) ^ 3 = (27 / 8 : ℝ) * t ^ 3 by ring]
      have h3 : 25000 * (1 + x * (b : ℝ)) * x ^ 2 * (b.choose 2 : ℝ)
          ≤ 25000 * (1 + μ_i) * x ^ 2 * (b.choose 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_right (show 1 + x * (b : ℝ) ≤ 1 + μ_i by linarith only [hμ_ge])
          (show 0 ≤ 25000 * x ^ 2 * (b.choose 2 : ℝ) by positivity)
        linarith only [this]
      have hm := mul_le_mul h2 (le_trans h1 h3) (Finset.sum_nonneg fun m _ => mul_nonneg (hpmf_nn m) (by positivity))
        (by positivity)
      linarith only [hm,
        show 14 * t ^ 3 * (25000 * (1 + μ_i) * x ^ 2 * (b.choose 2 : ℝ))
            = 350000 * t ^ 3 * (1 + μ_i) * x ^ 2 * (b.choose 2 : ℝ) by ring]
    have hZ3 : 4 * |δ_lin * ((b : ℝ) - 1)| ^ 3 * (∑ m ∈ range (b + 1), binomPMF b x m * |(m : ℝ) - x * (b : ℝ)| ^ 3)
        ≤ δ_lin ^ 2 * x * (1 - x) * ((b : ℝ) - 1) * (b.choose 2 : ℝ) := by
      rcases le_or_gt b 1 with hb1 | hb2
      · interval_cases b
        · simp [binomPMF]
        · simp
      · have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
        have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb_ge2]
        have h1 := binom_abs_Z_cube_le b hx0.le hx1.le
        have hsr_le : 1 + Real.sqrt (x * (b : ℝ)) ≤ 1 + Real.sqrt μ_i := by
          linarith only [Real.sqrt_le_sqrt hμ_ge]
        have h2 : 5 * (1 + Real.sqrt (x * (b : ℝ))) * ((b : ℝ) * x * (1 - x))
            ≤ 5 * (1 + Real.sqrt μ_i) * ((b : ℝ) * x * (1 - x)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hsr_le]) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (show 0 ≤ 4 * |δ_lin * ((b : ℝ) - 1)| ^ 3 by positivity)
        have hrew : 4 * |δ_lin * ((b : ℝ) - 1)| ^ 3 * (5 * (1 + Real.sqrt μ_i) * ((b : ℝ) * x * (1 - x)))
            = (40 * (|δ_lin * ((b : ℝ) - 1)| * (1 + Real.sqrt μ_i)))
                * (δ_lin ^ 2 * x * (1 - x) * ((b : ℝ) - 1) * (b.choose 2 : ℝ)) := by
          rw [choose_two_cast]
          have hpow3 : |δ_lin * ((b : ℝ) - 1)| ^ 3 = |δ_lin * ((b : ℝ) - 1)| * (δ_lin * ((b : ℝ) - 1)) ^ 2 := by
            rw [pow_succ', sq_abs]
          rw [hpow3]; ring
        have hcoef : 40 * (|δ_lin * ((b : ℝ) - 1)| * (1 + Real.sqrt μ_i)) ≤ 1 := by
          dsimp only [δ_lin]; linarith only [hδ_sr]
        have hnn : 0 ≤ δ_lin ^ 2 * x * (1 - x) * ((b : ℝ) - 1) * (b.choose 2 : ℝ) := by
          exact mul_nonneg (mul_nonneg (by positivity) hb1_pos.le) (Nat.cast_nonneg _)
        rw [hrew] at h3
        nlinarith only [h3, hcoef, hnn]
    linarith only [hsum_split, hQ3, hZ3]
  -- Combine `E[1] + E[U] + E[U^2 / 2] + E[|U|^3]` and subtract `1`!
  have hsum_expand : ∑ m ∈ range (b + 1), binomPMF b x m * (1 + U m + (U m) ^ 2 / 2 + |U m| ^ 3)
      = 1 + (∑ m ∈ range (b + 1), binomPMF b x m * U m)
        + (∑ m ∈ range (b + 1), binomPMF b x m * ((U m) ^ 2 / 2))
        + (∑ m ∈ range (b + 1), binomPMF b x m * |U m| ^ 3) := by
    have hsp : ∀ m, binomPMF b x m * (1 + U m + (U m) ^ 2 / 2 + |U m| ^ 3)
        = binomPMF b x m + binomPMF b x m * U m + binomPMF b x m * ((U m) ^ 2 / 2)
          + binomPMF b x m * |U m| ^ 3 := fun m => by ring
    simp_rw [hsp, Finset.sum_add_distrib, binomPMF_sum_eq_one]
  have hmax : (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2 * (b.choose 2 : ℝ)
      ≤ max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2 * (b.choose 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x)) (Nat.cast_nonneg _)
  have hBeff : 2 * δ_lin ^ 2 * x * (1 - x) * ((b : ℝ) - 1) * (b.choose 2 : ℝ)
      ≤ 2 * δ_lin ^ 2 * x * (1 - x) * (B_eff : ℝ) * (b.choose 2 : ℝ) := by
    have hle : (b : ℝ) - 1 ≤ (B_eff : ℝ) := by
      have : (b : ℝ) ≤ (B_eff : ℝ) := by exact_mod_cast hb_Beff
      linarith only [this]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * δ_lin ^ 2 * x * (1 - x) by positivity))
      (Nat.cast_nonneg (b.choose 2))
    linarith only [this]
  linarith only [hZ0_le, hsum_expand, hEU, hEU2, hEU3, hmax, hBeff]

/-! ### Part 3: Single-Row Inductive Step Closures -/

/-- Elementary algebraic identity: for `n_i = a_i + n1` (`2 ≤ n_i`), `x = a_i / n_i`:
`θ' x^2 + γ' (1 - x)^2 - (γ' C(n1, 2)/C(n_i, 2) + θ' C(a_i, 2)/C(n_i, 2)) = (θ' + γ') x (1 - x) / (n_i - 1)`. -/
public lemma doob_tel_excess_exact {a_i n1 n_i : ℕ} (hn_eq : n_i = a_i + n1) (hn2 : 2 ≤ n_i)
    (θ' γ' : ℝ) :
    let x : ℝ := (a_i : ℝ) / (n_i : ℝ)
    (θ' * x ^ 2 + γ' * (1 - x) ^ 2)
        - (γ' * ((n1.choose 2 : ℝ) / (n_i.choose 2 : ℝ)) + θ' * ((a_i.choose 2 : ℝ) / (n_i.choose 2 : ℝ)))
      = (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) := by
  intro x
  have hn_cast : (n_i : ℝ) = (a_i : ℝ) + (n1 : ℝ) := by exact_mod_cast hn_eq
  have hn_pos : (0 : ℝ) < (n_i : ℝ) := by exact_mod_cast (by omega : 0 < n_i)
  have hn1_pos : (0 : ℝ) < (n_i : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n_i : ℝ) := by exact_mod_cast hn2
    linarith only [this]
  have h1x : 1 - x = (n1 : ℝ) / (n_i : ℝ) := by
    dsimp only [x]; field_simp [hn_pos.ne']; linarith only [hn_cast]
  rw [choose_two_cast, choose_two_cast, choose_two_cast, h1x]
  dsimp only [x]
  field_simp [hn_pos.ne', hn1_pos.ne']
  rw [hn_cast]; ring

/-- Trivial single-row step when `a_i = 0`. -/
public theorem engine1_row_step_zero {k B' B_i ρ : ℕ} {b : Fin k → ℕ} {t γ' γ_i : ℝ}
    (hγ : γ' ≤ γ_i) (hB : B' ≤ B_i) (hγ'0 : 0 ≤ γ') :
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = 0)
    let E : Fin k → ℕ → ℝ := fun j m =>
      t * ((min m ρ).choose 2 : ℝ) + γ' * (psi2Cap B' (b j - m) : ℝ) - γ_i * (psi2Cap B_i (b j) : ℝ)
    ∑ m ∈ slice, multivarHypergeomPMF b 0 m * Real.exp (∑ j : Fin k, E j (m j)) ≤ 1 := by
  intro box slice E
  have hslice_eq : slice = {fun _ => 0} := by
    ext m
    simp only [slice, box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hsum⟩
      funext j
      exact (Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ j)
    · rintro rfl; exact ⟨fun _ => Nat.succ_pos _, by simp⟩
  rw [hslice_eq, Finset.sum_singleton]
  have hpmf1 : multivarHypergeomPMF b 0 (fun _ => 0) = 1 := by
    unfold multivarHypergeomPMF; simp
  rw [hpmf1, one_mul, Real.exp_le_one_iff]
  refine Finset.sum_nonpos fun j _ => ?_
  dsimp only [E]
  have h0 : min 0 ρ = 0 := Nat.zero_min ρ
  rw [h0, Nat.sub_zero]; simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, zero_add]
  have hpsi_le : (psi2Cap B' (b j) : ℝ) ≤ (psi2Cap B_i (b j) : ℝ) := by
    have hnat : psi2Cap B' (b j) ≤ psi2Cap B_i (b j) := by
      unfold psi2Cap
      split_ifs with h1 h2 h3
      · exact le_rfl
      · omega
      · -- `B' < b j ≤ B_i`: `B'.choose 2 + (B' - 1) * (b j - B') ≤ (b j).choose 2`
        rcases Nat.eq_zero_or_pos B' with rfl | hB'1
        · simp
        · have h := psi2Cap_eq_choose_sub hB'1 (b j)
          unfold psi2Cap at h; simp only [h1, ↓reduceIte] at h
          have hR : ((B'.choose 2 + (B' - 1) * (b j - B') : ℕ) : ℝ) ≤ ((b j).choose 2 : ℝ) := by
            linarith only [h, (Nat.cast_nonneg (((b j - B') + 1).choose 2) : (0 : ℝ) ≤ _)]
          exact_mod_cast hR
      · -- `B' ≤ B_i < b j`: use `psi2Cap_eq_choose_sub`
        rcases Nat.eq_zero_or_pos B' with rfl | hB'1
        · simp
        · have hB_i1 : 1 ≤ B_i := by omega
          have ha := psi2Cap_eq_choose_sub hB'1 (b j)
          have hb' := psi2Cap_eq_choose_sub hB_i1 (b j)
          unfold psi2Cap at ha hb'; simp only [h1, h3, ↓reduceIte] at ha hb'
          have hch : (((b j - B_i) + 1).choose 2 : ℝ) ≤ (((b j - B') + 1).choose 2 : ℝ) := by
            exact_mod_cast Nat.choose_le_choose 2 (by omega)
          have hR : ((B'.choose 2 + (B' - 1) * (b j - B') : ℕ) : ℝ)
              ≤ ((B_i.choose 2 + (B_i - 1) * (b j - B_i) : ℕ) : ℝ) := by linarith only [ha, hb', hch]
          exact_mod_cast hR
    exact_mod_cast hnat
  nlinarith only [hγ, hpsi_le, hγ'0, (Nat.cast_nonneg (psi2Cap B_i (b j)) : (0 : ℝ) ≤ _)]

/-- Single-row step when `a_i = 1` on a cap-free top row (`∀ j, b j ≤ B'`, `B' ≤ B_i`, `∑ b_j = n_i ≥ 2`). -/
public theorem engine1_row_step_one {k n_i B' B_i s_max ρ : ℕ} {b : Fin k → ℕ} {t γ' γ_i : ℝ}
    (hn_eq : ∑ j : Fin k, b j = n_i) (hn2 : 2 ≤ n_i)
    (hb_B' : ∀ j : Fin k, b j ≤ B') (hB_Bi : B' ≤ B_i)
    (hb_smax : ∀ j : Fin k, b j ≤ s_max)
    (hγ'0 : 0 ≤ γ')
    (hγ_ge : γ' * (((n_i - 1).choose 2 : ℝ) / (n_i.choose 2 : ℝ)) ≤ γ_i) :
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = 1)
    let E : Fin k → ℕ → ℝ := fun j m =>
      t * ((min m ρ).choose 2 : ℝ) + γ' * (psi2Cap B' (b j - m) : ℝ) - γ_i * (psi2Cap B_i (b j) : ℝ)
    ∑ m ∈ slice, multivarHypergeomPMF b 1 m * Real.exp (∑ j : Fin k, E j (m j))
      ≤ Real.exp (γ' * (s_max : ℝ)) := by
  intro box slice E
  have hsum_pmf : ∑ m ∈ slice, multivarHypergeomPMF b 1 m = 1 := by
    have hid := cond_sum_tilt_identity b (a := 1) (by omega) (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (fun _ _ => 0) 0
    dsimp only at hid
    have hZ1 : ∀ j : Fin k, ∑ r ∈ range (b j + 1), binomPMF (b j) (1 / 2 : ℝ) r * Real.exp (0 - 0 * (r : ℝ)) = 1 := by
      intro j; simp [binomPMF_sum_eq_one]
    simp_rw [hZ1, div_one, Finset.sum_const_zero, zero_mul, sub_self, Real.exp_zero, mul_one,
      one_mul, Finset.prod_const_one, one_mul] at hid
    have hsp := sum_prod_binomPMF_eq_binomPMF b (1 / 2 : ℝ) 1
    dsimp only at hsp
    have hrew : ∑ m ∈ slice, ∏ j : Fin k, binomPMF (b j) (1 / 2) (m j) = binomPMF (∑ j : Fin k, b j) (1 / 2) 1 := by
      simpa only [box, slice] using hsp
    have hden_pos : 0 < binomPMF (∑ j : Fin k, b j) (1 / 2) 1 := by
      unfold binomPMF; rw [hn_eq]
      have hch : (0 : ℝ) < (n_i.choose 1 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      positivity
    rw [hid, hrew, div_self hden_pos.ne']
  have hpmf_nn : ∀ m ∈ slice, 0 ≤ multivarHypergeomPMF b 1 m := fun m _ => by
    unfold multivarHypergeomPMF; positivity
  have hpt : ∀ m ∈ slice, ∑ j : Fin k, E j (m j) ≤ γ' * (s_max : ℝ) := fun m hm => by
    have hsum_m : ∑ j : Fin k, m j = 1 := (Finset.mem_filter.mp hm).2
    have hmj_le1 : ∀ j : Fin k, m j ≤ 1 := fun j => by
      have := Finset.single_le_sum (fun l _ => Nat.zero_le (m l)) (Finset.mem_univ j)
      omega
    have hEj : ∀ j : Fin k, E j (m j) ≤ (γ' - γ_i) * ((b j).choose 2 : ℝ) := fun j => by
      dsimp only [E]
      have hmin : (min (m j) ρ).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by have := hmj_le1 j; omega)
      have hpsi1 : psi2Cap B' (b j - m j) = (b j - m j).choose 2 := by
        unfold psi2Cap; simp only [le_trans (Nat.sub_le _ _) (hb_B' j), ↓reduceIte]
      have hpsi2 : psi2Cap B_i (b j) = (b j).choose 2 := by
        unfold psi2Cap; simp only [le_trans (hb_B' j) hB_Bi, ↓reduceIte]
      rw [hmin, hpsi1, hpsi2]; simp only [Nat.cast_zero, mul_zero, zero_add]
      have hch_le : ((b j - m j).choose 2 : ℝ) ≤ ((b j).choose 2 : ℝ) := by
        exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le _ _)
      nlinarith only [hch_le, hγ'0]
    have hsum_le : ∑ j : Fin k, E j (m j) ≤ (γ' - γ_i) * ∑ j : Fin k, ((b j).choose 2 : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hEj j
    have hγ_diff : γ' - γ_i ≤ (2 / (n_i : ℝ)) * γ' := by
      have hrat : ((n_i - 1).choose 2 : ℝ) / (n_i.choose 2 : ℝ) = 1 - 2 / (n_i : ℝ) := by
        rw [choose_two_cast, choose_two_cast, Nat.cast_sub (by omega : 1 ≤ n_i), Nat.cast_one]
        have hn_pos : (0 : ℝ) < (n_i : ℝ) := by exact_mod_cast (by omega : 0 < n_i)
        have hn1_pos : (0 : ℝ) < (n_i : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n_i : ℝ) := by exact_mod_cast hn2
          linarith only [this]
        field_simp [hn_pos.ne', hn1_pos.ne']; ring
      rw [hrat] at hγ_ge; linarith only [hγ_ge]
    have hsum_C2 : ∑ j : Fin k, ((b j).choose 2 : ℝ) ≤ (n_i : ℝ) * (s_max : ℝ) / 2 := by
      have h1 : ∑ j : Fin k, ((b j).choose 2 : ℝ) ≤ ∑ j : Fin k, (b j : ℝ) * (s_max : ℝ) / 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [choose_two_cast]
        have hbj : (b j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hb_smax j
        nlinarith only [hbj, (Nat.cast_nonneg (b j) : (0 : ℝ) ≤ b j)]
      have h2 : ∑ j : Fin k, (b j : ℝ) * (s_max : ℝ) / 2 = (n_i : ℝ) * (s_max : ℝ) / 2 := by
        rw [← Finset.sum_div, ← Finset.sum_mul, show ∑ j : Fin k, (b j : ℝ) = (n_i : ℝ) by exact_mod_cast hn_eq]
      linarith only [h1, h2]
    have hn_pos : (0 : ℝ) < (n_i : ℝ) := by exact_mod_cast (by omega : 0 < n_i)
    have hprod : (2 / (n_i : ℝ)) * γ' * ((n_i : ℝ) * (s_max : ℝ) / 2) = γ' * (s_max : ℝ) := by
      field_simp [hn_pos.ne']
    have hsum_nn : (0 : ℝ) ≤ ∑ j : Fin k, ((b j).choose 2 : ℝ) :=
      Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hγ_diff hsum_nn
    have h2 := mul_le_mul_of_nonneg_left hsum_C2 (show 0 ≤ (2 / (n_i : ℝ)) * γ' by positivity)
    linarith only [hsum_le, h1, h2, hprod]
  calc ∑ m ∈ slice, multivarHypergeomPMF b 1 m * Real.exp (∑ j : Fin k, E j (m j))
      ≤ ∑ m ∈ slice, multivarHypergeomPMF b 1 m * Real.exp (γ' * (s_max : ℝ)) :=
        Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hpt m hm)) (hpmf_nn m hm)
    _ = (∑ m ∈ slice, multivarHypergeomPMF b 1 m) * Real.exp (γ' * (s_max : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ = Real.exp (γ' * (s_max : ℝ)) := by rw [hsum_pmf, one_mul]

/-- Final-row single-row step when `a_i = n_i` (`n_{i+1} = 0`): the unique vector `m = b` gives `≤ 1`. -/
public theorem engine1_row_step_full {k n_i B' B_i ρ : ℕ} {b : Fin k → ℕ} {t γ' γ_i : ℝ}
    (hn_eq : ∑ j : Fin k, b j = n_i)
    (ht0 : 0 ≤ t) (ht_γi : t ≤ γ_i) (hρ_Bi : ρ ≤ B_i) :
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = n_i)
    let E : Fin k → ℕ → ℝ := fun j m =>
      t * ((min m ρ).choose 2 : ℝ) + γ' * (psi2Cap B' (b j - m) : ℝ) - γ_i * (psi2Cap B_i (b j) : ℝ)
    ∑ m ∈ slice, multivarHypergeomPMF b n_i m * Real.exp (∑ j : Fin k, E j (m j)) ≤ 1 := by
  intro box slice E
  have hslice_eq : slice = {b} := by
    ext m
    simp only [slice, box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hle, hsum⟩
      have hle' : ∀ j : Fin k, m j ≤ b j := fun j => Nat.lt_succ_iff.mp (hle j)
      have hdiff0 : ∑ j : Fin k, (b j - m j) = 0 := by
        have h1 : (∑ j : Fin k, (b j - m j)) + ∑ j : Fin k, m j = ∑ j : Fin k, b j := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle' j)
        omega
      funext j
      have h0 := (Finset.sum_eq_zero_iff.mp hdiff0) j (Finset.mem_univ j)
      have := hle' j; omega
    · rintro rfl; exact ⟨fun j => Nat.lt_succ_self (m j), hn_eq⟩
  rw [hslice_eq, Finset.sum_singleton]
  have hpmf1 : multivarHypergeomPMF b n_i b = 1 := by
    unfold multivarHypergeomPMF; rw [hn_eq]; simp
  rw [hpmf1, one_mul, Real.exp_le_one_iff]
  refine Finset.sum_nonpos fun j _ => ?_
  dsimp only [E]
  have hpsi0 : psi2Cap B' (b j - b j) = 0 := by rw [Nat.sub_self]; unfold psi2Cap; simp
  rw [hpsi0, Nat.cast_zero, mul_zero, add_zero]
  have hch_le : (min (b j) ρ).choose 2 ≤ psi2Cap B_i (b j) := by
    unfold psi2Cap
    split_ifs with h
    · exact Nat.choose_le_choose 2 (min_le_left _ _)
    · exact le_trans (Nat.choose_le_choose 2 (le_trans (min_le_right _ _) hρ_Bi)) (Nat.le_add_right _ _)
  have hchR : ((min (b j) ρ).choose 2 : ℝ) ≤ (psi2Cap B_i (b j) : ℝ) := by exact_mod_cast hch_le
  nlinarith only [ht0, ht_γi, hchR, (Nat.cast_nonneg ((min (b j) ρ).choose 2) : (0 : ℝ) ≤ _)]

/-- **Cap-Free Top-Row Step (`i < k_top`, `2 ≤ a_i < n_i`, `∀ j, b j ≤ s_max ≤ B' ≤ B_i`):**
Uses `cond_sum_tilt_identity` at `α = 0`, `P(∑ Ỹ_j = a_i) ≤ 1`, `(binomPMF_peak_lower_simple).1`,
and `engine1_under_cap_col_mgf_le`, putting the entire top-row error into `Δc_top` (`ΔΛ = 0`). -/
public theorem engine1_row_step_top {k a_i n1 n_i B' B_i s_max ρ : ℕ} {b : Fin k → ℕ}
    {t θ' γ' γ_i R_star M_A μ_top τ_tail : ℝ}
    (hn_eq : n_i = a_i + n1) (hsum_b : ∑ j : Fin k, b j = n_i)
    (ha2 : 2 ≤ a_i) (han : a_i < n_i) (hx45 : (a_i : ℝ) / (n_i : ℝ) ≤ 4 / 5)
    (hb_smax : ∀ j : Fin k, b j ≤ s_max) (hs_B' : s_max ≤ B') (hB'_Bi : B' ≤ B_i)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 10000) (ht_θ' : t + t ^ 2 / 2 ≤ θ')
    (hγ'0 : 0 ≤ γ') (hh_le : (t + γ') / 2 ≤ 3 * t / 2)
    (hγ'_x : γ' ≤ (25 / 4 : ℝ) * θ' * ((a_i : ℝ) / (n_i : ℝ)) ∨
        ∀ j : Fin k, (1 / 2 : ℝ) * t * (ρ : ℝ) ^ 2 + γ' * ((a_i : ℝ) / (n_i : ℝ)) * (b j : ℝ) ^ 2 ≤ M_A)
    (hγi_ge : γ' * ((n1.choose 2 : ℝ) / (n_i.choose 2 : ℝ))
        + θ' * ((a_i.choose 2 : ℝ) / (n_i.choose 2 : ℝ)) ≤ γ_i)
    (hμ_nn : 0 ≤ μ_top) (hμ_ge : ((a_i : ℝ) / (n_i : ℝ)) * (s_max : ℝ) ≤ μ_top)
    (hδ_sr : |((t * ((a_i : ℝ) / (n_i : ℝ)) - γ' * (1 - (a_i : ℝ) / (n_i : ℝ))) * ((s_max : ℝ)))|
        * (1 + Real.sqrt μ_top) ≤ 1 / 100)
    (hMA0 : 0 ≤ M_A) (hMA_le : M_A ≤ 1 / 10)
    (hMA_ge : (1 / 2 : ℝ) * t * (ρ : ℝ) ^ 2 + (25 / 4 : ℝ) * θ' * μ_top ^ 2 ≤ M_A)
    (hcore_h : ((t + γ') / 2) * (R_star ^ 2 + R_star + μ_top) ≤ 1 / 20)
    (hcore_δ : |((t * ((a_i : ℝ) / (n_i : ℝ)) - γ' * (1 - (a_i : ℝ) / (n_i : ℝ))) * (s_max : ℝ))| * R_star ≤ 1 / 20)
    (hτ_nn : 0 ≤ τ_tail)
    (htail : ∀ j : Fin k,
      ∑ m ∈ (range (b j + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - ((a_i : ℝ) / (n_i : ℝ)) * (b j : ℝ)|),
        binomPMF (b j) ((a_i : ℝ) / (n_i : ℝ)) m ≤ τ_tail) :
    let x : ℝ := (a_i : ℝ) / (n_i : ℝ)
    let δ_lin : ℝ := t * x - γ' * (1 - x)
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = a_i)
    let E : Fin k → ℕ → ℝ := fun j m =>
      t * ((min m ρ).choose 2 : ℝ) + γ' * (psi2Cap B' (b j - m) : ℝ) - γ_i * (psi2Cap B_i (b j) : ℝ)
    ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, E j (m j))
      ≤ Real.exp (
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * (a_i : ℝ)) + 1
          + ((θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
              + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
              + 2 * δ_lin ^ 2 * x * (1 - x) * (s_max : ℝ)
              + 350000 * t ^ 3 * (1 + μ_top) * x ^ 2) * ((n_i : ℝ) * (s_max : ℝ) / 2)
          + 4 * ((k : ℝ) * ((s_max : ℝ) ^ 2 + 1)) * τ_tail) := by
  intro x δ_lin box slice E
  set h : ℝ := (t + γ') / 2
  have hn_pos : (0 : ℝ) < (n_i : ℝ) := by exact_mod_cast (by omega : 0 < n_i)
  have ha_pos : (0 : ℝ) < (a_i : ℝ) := by exact_mod_cast (by omega : 0 < a_i)
  have hx0 : 0 < x := div_pos ha_pos hn_pos
  have hx1 : x < 1 := by linarith
  have hθ'_ge : t ≤ θ' := by nlinarith only [ht_θ', sq_nonneg t]
  -- Pointwise bound `E j m ≤ C0 j + A j m` for every `j` and `m ≤ b j`.
  let C0 : Fin k → ℝ := fun j => (t * x ^ 2 + γ' * (1 - x) ^ 2 - γ_i) * ((b j).choose 2 : ℝ)
  let A : Fin k → ℕ → ℝ := fun j => engine1ColExp (b j) x h δ_lin R_star M_A
  have hE_le : ∀ j : Fin k, ∀ m ≤ b j, E j m ≤ C0 j + A j m := fun j m hmb => by
    rcases hγ'_x with hγx | hγm
    · exact engine1_actual_exp_le_colExp (le_trans (hb_smax j) hs_B') hB'_Bi hx0.le hx1.le ht0.le hθ'_ge hγ'0
        hγx (le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hb_smax j) hx0.le) hμ_ge) hMA_ge hmb
    · -- Direct check for the general top-row case where `γ' x b_j^2 + (1/2) t ρ^2 ≤ M_A`:
      dsimp only [E, C0, A]
      have hpsi1 : psi2Cap B' (b j - m) = (b j - m).choose 2 := by
        unfold psi2Cap; simp only [le_trans (Nat.sub_le _ _) (le_trans (hb_smax j) hs_B'), ↓reduceIte]
      have hpsi2 : psi2Cap B_i (b j) = (b j).choose 2 := by
        unfold psi2Cap; simp only [le_trans (hb_smax j) (le_trans hs_B' hB'_Bi), ↓reduceIte]
      rw [hpsi1, hpsi2]
      unfold engine1ColExp
      split_ifs with hcore
      · have hsq := doob_square_completion_general t γ' x (b j) m
        have hbm_cast : ((b j - m : ℕ) : ℝ) = (b j : ℝ) - (m : ℝ) := Nat.cast_sub hmb
        have hch_m : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := choose_two_cast m
        have hch_bm : ((b j - m).choose 2 : ℝ) = ((b j : ℝ) - (m : ℝ)) * ((b j : ℝ) - (m : ℝ) - 1) / 2 := by
          rw [choose_two_cast, hbm_cast]
        have hch_b : ((b j).choose 2 : ℝ) = (b j : ℝ) * ((b j : ℝ) - 1) / 2 := choose_two_cast (b j)
        have hmin_le : ((min m ρ).choose 2 : ℝ) ≤ (m.choose 2 : ℝ) := by
          exact_mod_cast Nat.choose_le_choose 2 (min_le_left m ρ)
        have htm := mul_le_mul_of_nonneg_left hmin_le ht0.le
        rw [hch_bm, hch_b]; rw [hch_m] at htm; dsimp only [h, δ_lin]; linarith only [htm, hsq]
      · have hρ2 : ((min m ρ).choose 2 : ℝ) ≤ (ρ : ℝ) ^ 2 / 2 := by
          have h1 : ((min m ρ).choose 2 : ℝ) ≤ (ρ.choose 2 : ℝ) := by
            exact_mod_cast Nat.choose_le_choose 2 (min_le_right m ρ)
          have h2 : (ρ.choose 2 : ℝ) ≤ (ρ : ℝ) ^ 2 / 2 := by
            rw [choose_two_cast]; nlinarith only [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]
          linarith only [h1, h2]
        have hbm_le : ((b j - m).choose 2 : ℝ) ≤ ((b j).choose 2 : ℝ) := by
          exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le _ _)
        have hch_b : ((b j).choose 2 : ℝ) ≤ (b j : ℝ) ^ 2 / 2 := by
          rw [choose_two_cast]; nlinarith only [(Nat.cast_nonneg (b j) : (0 : ℝ) ≤ b j)]
        have hterm1 : t * ((min m ρ).choose 2 : ℝ) ≤ (1 / 2 : ℝ) * t * (ρ : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hρ2 ht0.le; linarith only [this]
        have hterm2 : γ' * ((b j - m).choose 2 : ℝ) - γ' * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
            ≤ γ' * x * (b j : ℝ) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hbm_le hγ'0
          have h2x : 2 * x - x ^ 2 ≤ 2 * x := by nlinarith only [sq_nonneg x]
          have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2x hγ'0) (Nat.cast_nonneg ((b j).choose 2))
          have hb' := mul_le_mul_of_nonneg_left hch_b (show 0 ≤ γ' * (2 * x) by positivity)
          linarith only [h1, ha, hb',
            show γ' * ((b j).choose 2 : ℝ) - γ' * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
                = γ' * (2 * x - x ^ 2) * ((b j).choose 2 : ℝ) by ring,
            show γ' * (2 * x) * ((b j : ℝ) ^ 2 / 2) = γ' * x * (b j : ℝ) ^ 2 by ring]
        have htx2 : 0 ≤ t * x ^ 2 * ((b j).choose 2 : ℝ) := by positivity
        linarith only [hterm1, hterm2, htx2, hγm j]
  -- Replace `E` by `C0 + A` and apply `cond_sum_tilt_identity` at `α = 0`!
  have hstep1 : ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, E j (m j))
      ≤ ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, (C0 j + A j (m j))) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hmb : ∀ j, m j ≤ b j := fun j =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1 j))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ => hE_le j (m j) (hmb j))) ?_
    unfold multivarHypergeomPMF; positivity
  have hid := cond_sum_tilt_identity b (a := a_i) (by omega) hx0 hx1 (fun j m => C0 j + A j m) 0
  dsimp only at hid
  rw [zero_mul, Real.exp_zero, one_mul, hsum_b] at hid
  -- Factor `exp(C0 j)` out of `Z_j` and bound `P(∑ Ỹ_j = a_i) ≤ 1`!
  set tildeP : Fin k → ℕ → ℝ := fun j r =>
    binomPMF (b j) x r * Real.exp (C0 j + A j r - 0 * (r : ℝ))
      / ∑ r' ∈ range (b j + 1), binomPMF (b j) x r' * Real.exp (C0 j + A j r' - 0 * (r' : ℝ))
  have hP_le1 : ∑ m ∈ slice, ∏ j : Fin k, tildeP j (m j) ≤ 1 := by
    have htp_nn : ∀ j r, 0 ≤ tildeP j r := fun j r => by
      dsimp only [tildeP]
      have hpos : 0 < ∑ r' ∈ range (b j + 1), binomPMF (b j) x r' * Real.exp (C0 j + A j r' - 0 * (r' : ℝ)) := by
        refine Finset.sum_pos' (fun r' _ => by unfold binomPMF; positivity)
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by unfold binomPMF; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]; positivity⟩
      exact div_nonneg (mul_nonneg (by unfold binomPMF; positivity) (Real.exp_pos _).le) hpos.le
    have htp_sum : ∀ j, ∑ r ∈ range (b j + 1), tildeP j r = 1 := fun j => by
      dsimp only [tildeP]; rw [← Finset.sum_div]
      have hpos : 0 < ∑ r' ∈ range (b j + 1), binomPMF (b j) x r' * Real.exp (C0 j + A j r' - 0 * (r' : ℝ)) := by
        refine Finset.sum_pos' (fun r' _ => by unfold binomPMF; positivity)
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by unfold binomPMF; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]; positivity⟩
      exact div_self hpos.ne'
    calc ∑ m ∈ slice, ∏ j : Fin k, tildeP j (m j)
        ≤ ∑ m ∈ box, ∏ j : Fin k, tildeP j (m j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ =>
            Finset.prod_nonneg fun j _ => htp_nn j (m j)
      _ = ∏ j : Fin k, ∑ r ∈ range (b j + 1), tildeP j r := sum_piFinset_prod_eq_prod_sum _ _
      _ = 1 := by simp_rw [htp_sum, Finset.prod_const_one]
  have hZ_eq : ∀ j : Fin k,
      ∑ r ∈ range (b j + 1), binomPMF (b j) x r * Real.exp (C0 j + A j r - 0 * (r : ℝ))
        = Real.exp (C0 j) * tiltedColZ (b j) x (A j) 0 := fun j => by
    unfold tiltedColZ; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by simp only [zero_mul, sub_zero, Real.exp_add]; ring
  have hden_lo := (binomPMF_peak_lower_simple (by omega : 1 ≤ a_i) han).1
  have hden_pos : 0 < binomPMF n_i x a_i := lt_of_lt_of_le (Real.exp_pos _) hden_lo
  have hZ_pos : ∀ j, 0 < tiltedColZ (b j) x (A j) 0 := fun j => tiltedColZ_pos (b j) hx0 hx1 (A j) 0
  have hstep2 : ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, (C0 j + A j (m j)))
      ≤ Real.exp ((1 / 2 : ℝ) * Real.log (2 * Real.pi * (a_i : ℝ)) + 1)
          * Real.exp (∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0))) := by
    rw [hid]
    have hprod_Z : ∏ j : Fin k, ∑ r ∈ range (b j + 1), binomPMF (b j) x r * Real.exp (C0 j + A j r - 0 * (r : ℝ))
        = Real.exp (∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0))) := by
      simp_rw [hZ_eq, Real.exp_sum, Real.exp_add]
      refine Finset.prod_congr rfl fun j _ => by rw [Real.exp_log (hZ_pos j)]
    rw [hprod_Z]
    have hnum_le : Real.exp (∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0)))
          * (∑ m ∈ slice, ∏ j : Fin k, tildeP j (m j))
        ≤ Real.exp (∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0))) := by
      have := mul_le_mul_of_nonneg_left hP_le1 (Real.exp_pos (∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0)))).le
      linarith only [this]
    have hdiv1 := div_le_div_of_nonneg_right hnum_le hden_pos.le
    have hdiv2 := div_le_div_of_nonneg_left
      (Real.exp_pos (∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0)))).le (Real.exp_pos _) hden_lo
    have hrew : Real.exp (∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0)))
          / Real.exp (-((1 / 2 : ℝ) * Real.log (2 * Real.pi * (a_i : ℝ)) + 1))
        = Real.exp ((1 / 2 : ℝ) * Real.log (2 * Real.pi * (a_i : ℝ)) + 1)
            * Real.exp (∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0))) := by
      rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
    linarith only [hdiv1, hdiv2, hrew]
  refine le_trans (le_trans hstep1 hstep2) ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  -- Apply `engine1_under_cap_col_mgf_le` to every column `j : Fin k`!
  have hs_ge1 : (1 : ℝ) ≤ (s_max : ℝ) := by
    have hs_posN : 1 ≤ s_max := by
      by_contra h0; push Not at h0
      have hs0 : s_max = 0 := by omega
      have hzero : ∑ j : Fin k, b j = 0 := Finset.sum_eq_zero fun j _ => by have := hb_smax j; omega
      omega
    exact_mod_cast hs_posN
  have hcol_mgf : ∀ j : Fin k,
      C0 j + Real.log (tiltedColZ (b j) x (A j) 0)
        ≤ ((θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
            + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
            + 2 * δ_lin ^ 2 * x * (1 - x) * (s_max : ℝ)
            + 350000 * t ^ 3 * (1 + μ_top) * x ^ 2) * ((b j).choose 2 : ℝ)
          + 4 * ((s_max : ℝ) ^ 2 + 1) * τ_tail := fun j => by
    have hbj_le : (b j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hb_smax j
    have hbj1_le : |(b j : ℝ) - 1| ≤ (s_max : ℝ) := by
      rw [abs_le]; constructor <;> linarith only [hbj_le, hs_ge1, (Nat.cast_nonneg (b j) : (0 : ℝ) ≤ b j)]
    have hδj_le : |δ_lin * ((b j : ℝ) - 1)| ≤ |δ_lin * (s_max : ℝ)| := by
      have hs_abs : |(s_max : ℝ)| = (s_max : ℝ) := abs_of_nonneg (Nat.cast_nonneg s_max)
      rw [abs_mul, abs_mul, hs_abs]
      exact mul_le_mul_of_nonneg_left hbj1_le (abs_nonneg δ_lin)
    have hcore_δj : |δ_lin * ((b j : ℝ) - 1)| * R_star ≤ 1 / 20 := by
      rcases le_or_gt 0 R_star with hRnn | hRneg
      · exact le_trans (mul_le_mul_of_nonneg_right hδj_le hRnn) hcore_δ
      · have : |δ_lin * ((b j : ℝ) - 1)| * R_star ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hRneg.le
        linarith only [this]
    have hmgf := engine1_under_cap_col_mgf_le (hb_Beff := hb_smax j) hx0 hx45 ht0 ht1 hγ'0 hh_le hμ_nn
      (le_trans (mul_le_mul_of_nonneg_left hbj_le hx0.le) hμ_ge)
      (le_trans (mul_le_mul_of_nonneg_right hδj_le (by positivity)) hδ_sr)
      hMA0 hMA_le hcore_h hcore_δj hτ_nn (htail j)
    dsimp only at hmgf
    have htel := doob_tel_excess_exact hn_eq (by omega : 2 ≤ n_i) θ' γ'
    dsimp only at htel
    have hC0_add : C0 j + (1 / 2 : ℝ) * t ^ 2 * x ^ 2 * ((b j).choose 2 : ℝ)
        ≤ (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) * ((b j).choose 2 : ℝ) := by
      dsimp only [C0]
      have h1 : (t * x ^ 2 + γ' * (1 - x) ^ 2 - γ_i) + (1 / 2 : ℝ) * t ^ 2 * x ^ 2
          ≤ (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) := by
        have htx : (t + t ^ 2 / 2) * x ^ 2 ≤ θ' * x ^ 2 := mul_le_mul_of_nonneg_right ht_θ' (sq_nonneg x)
        linarith only [htel, hγi_ge, htx]
      have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg ((b j).choose 2))
      linarith only [this]
    have hτ_le : 4 * ((b j : ℝ) ^ 2 + 1) * τ_tail ≤ 4 * ((s_max : ℝ) ^ 2 + 1) * τ_tail := by
      have hsq : (b j : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbj_le 2
      exact mul_le_mul_of_nonneg_right (show 4 * ((b j : ℝ) ^ 2 + 1) ≤ 4 * ((s_max : ℝ) ^ 2 + 1) by linarith only [hsq]) hτ_nn
    linarith only [hmgf, hC0_add, hτ_le]
  have hsum_all : ∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0))
      ≤ ((θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
          + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
          + 2 * δ_lin ^ 2 * x * (1 - x) * (s_max : ℝ)
          + 350000 * t ^ 3 * (1 + μ_top) * x ^ 2) * (∑ j : Fin k, ((b j).choose 2 : ℝ))
        + 4 * ((k : ℝ) * ((s_max : ℝ) ^ 2 + 1)) * τ_tail := by
    calc ∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0))
        ≤ ∑ j : Fin k, (((θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
            + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
            + 2 * δ_lin ^ 2 * x * (1 - x) * (s_max : ℝ)
            + 350000 * t ^ 3 * (1 + μ_top) * x ^ 2) * ((b j).choose 2 : ℝ)
          + 4 * ((s_max : ℝ) ^ 2 + 1) * τ_tail) := Finset.sum_le_sum fun j _ => hcol_mgf j
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hsum_C2 : ∑ j : Fin k, ((b j).choose 2 : ℝ) ≤ (n_i : ℝ) * (s_max : ℝ) / 2 := by
    have h1 : ∑ j : Fin k, ((b j).choose 2 : ℝ) ≤ ∑ j : Fin k, (b j : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [choose_two_cast]
      have hbj : (b j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hb_smax j
      nlinarith only [hbj, (Nat.cast_nonneg (b j) : (0 : ℝ) ≤ b j)]
    have h2 : ∑ j : Fin k, (b j : ℝ) * (s_max : ℝ) / 2 = (n_i : ℝ) * (s_max : ℝ) / 2 := by
      rw [← Finset.sum_div, ← Finset.sum_mul, show ∑ j : Fin k, (b j : ℝ) = (n_i : ℝ) by exact_mod_cast hsum_b]
    linarith only [h1, h2]
  have hcoef_nn : 0 ≤ (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
      + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
      + 2 * δ_lin ^ 2 * x * (1 - x) * (s_max : ℝ)
      + 350000 * t ^ 3 * (1 + μ_top) * x ^ 2 := by
    have hn1_pos : (0 : ℝ) < (n_i : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n_i : ℝ) := by exact_mod_cast (show 2 ≤ n_i by omega)
      linarith only [this]
    have h1x_pos : 0 < 1 - x := by linarith
    have hθ'_pos : 0 < θ' := lt_of_lt_of_le ht0 hθ'_ge
    have h1 : 0 ≤ (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) := by positivity
    have h2 : 0 ≤ max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2 := mul_nonneg (le_max_left _ _) (sq_nonneg x)
    have h3 : 0 ≤ 2 * δ_lin ^ 2 * x * (1 - x) * (s_max : ℝ) := by positivity
    have h4 : 0 ≤ 350000 * t ^ 3 * (1 + μ_top) * x ^ 2 := by positivity
    linarith only [h1, h2, h3, h4]
  have hm := mul_le_mul_of_nonneg_left hsum_C2 hcoef_nn
  linarith only [hsum_all, hm,
    show (k : ℝ) * (4 * ((s_max : ℝ) ^ 2 + 1) * τ_tail) = 4 * ((k : ℝ) * ((s_max : ℝ) ^ 2 + 1)) * τ_tail by ring]

/-- Elementary log bound: `-(1/2) * log (1 - u) ≤ u` for all `u ∈ [0, 1/2]`. -/
private lemma neg_half_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2) :
    -(1 / 2 : ℝ) * Real.log (1 - u) ≤ u := by
  have h1u_pos : 0 < 1 - u := by linarith
  have h1 : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith only [hu0, hu12]
  have h2 : (1 - u) * (1 + 2 * u) ≤ (1 - u) * Real.exp (2 * u) :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (2 * u)]) h1u_pos.le
  have h3 : Real.exp (-2 * u) ≤ 1 - u := by
    have hm := mul_le_mul_of_nonneg_right (le_trans h1 h2) (Real.exp_pos (-2 * u)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, show 2 * u + -2 * u = 0 by ring, Real.exp_zero, mul_one] at hm
    exact hm
  have hlog := Real.log_le_log (Real.exp_pos _) h3
  rw [Real.log_exp] at hlog
  linarith only [hlog]

/-- Subset variance-shift lower bound at `α = 0` for Case B' (`J_≤` with `n_i / 2 ≤ n_≤ ≤ n_i`). -/
private lemma engine1_caseB_var_shift_le {k n_i : ℕ} {J : Finset (Fin k)} {b : Fin k → ℕ}
    {x t h δ_lin R_star M_A μ_i τ_tail : ℝ}
    (hx0 : 0 < x) (hx45 : x ≤ 4 / 5) (ht0 : 0 < t) (hμ_nn : 0 ≤ μ_i)
    (htμ : t * μ_i ≤ 1 / 10000) (ht1μ : t * (1 + μ_i) ≤ 1 / 100000)
    (hn_pos : (0 : ℝ) < (n_i : ℝ))
    (hJ_lo : (n_i : ℝ) / 2 ≤ ∑ j ∈ J, (b j : ℝ))
    (hJ_hi : ∑ j ∈ J, (b j : ℝ) ≤ (n_i : ℝ))
    (hτ_nn : 0 ≤ τ_tail)
    (hT4_small : 400 * (∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail ≤ (1 / 100 : ℝ) * ((n_i : ℝ) * x * (1 - x)))
    (hS : ∀ j ∈ J, 1 ≤ b j → Engine1ColSetup (b j) x t h δ_lin 0 R_star M_A μ_i τ_tail) :
    let p : Fin k → ℕ → ℝ := fun j => tiltedColPMF (b j) x (engine1ColExp (b j) x h δ_lin R_star M_A) 0
    let μ_til : Fin k → ℝ := fun j => ∑ m ∈ range (b j + 1), p j m * (m : ℝ)
    let Si : ℝ := (n_i : ℝ) * x * (1 - x)
    let Si_le : ℝ := ∑ j ∈ J, (b j : ℝ) * x * (1 - x)
    let Si_til_le : ℝ := ∑ j ∈ J, ∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2
    let T4 : ℝ := (∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail
    Si_le / 2 ≤ Si_til_le
    ∧ Si_til_le ≤ 2 * Si_le
    ∧ -(1 / 2 : ℝ) * Real.log (Si_til_le / Si_le)
        ≤ -(2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J, ((b j).choose 2 : ℝ))
          + 400000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J, ((b j).choose 2 : ℝ))
          + 8 * t * μ_i + (2000 / Si) * T4 := by
  intro p μ_til Si Si_le Si_til_le T4
  have hx1 : x < 1 := by linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have hSi_pos : 0 < Si := by dsimp only [Si]; positivity
  set n_le : ℝ := ∑ j ∈ J, (b j : ℝ)
  have hn_le_pos : 0 < n_le := by linarith only [hJ_lo, hn_pos]
  have hSi_le_eq : Si_le = n_le * x * (1 - x) := by
    dsimp only [Si_le, n_le]; rw [Finset.sum_mul, Finset.sum_mul]
  have hSi_le_pos : 0 < Si_le := by rw [hSi_le_eq]; positivity
  have hSi_le_half : Si / 2 ≤ Si_le := by
    rw [hSi_le_eq]; dsimp only [Si]
    have := mul_le_mul_of_nonneg_right hJ_lo (show 0 ≤ x * (1 - x) by positivity)
    linarith only [this]
  have hT4_nn : 0 ≤ T4 := mul_nonneg (Finset.sum_nonneg fun j _ => by positivity) hτ_nn
  have hT4_J : (∑ j ∈ J, ((b j : ℝ) ^ 4 + 1)) * τ_tail ≤ T4 :=
    mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ => by positivity) hτ_nn
  -- Per-column `σ2_til_j - σ2_j` split for `j ∈ J`:
  have h12x : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcol_abs : ∀ j ∈ J,
      |(∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x * (1 - x)|
        ≤ 25 * t * μ_i * ((b j : ℝ) * x * (1 - x)) + 200 * ((b j : ℝ) ^ 4 + 1) * τ_tail := fun j hj => by
    by_cases hbj : 1 ≤ b j
    · set S := hS j hj hbj
      have h1 := tiltedCol_var_abs_diff_of_setup S ht1μ
      dsimp only at h1
      have hsp : (∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x * (1 - x)
          = ((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * S.x_til * (1 - S.x_til))
            + (1 - 2 * x) * ((S.x_til - x) * (b j : ℝ)) - (b j : ℝ) * (S.x_til - x) ^ 2 := by ring
      rw [hsp]
      have ht1 := abs_sub (((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * S.x_til * (1 - S.x_til))
          + (1 - 2 * x) * ((S.x_til - x) * (b j : ℝ))) ((b j : ℝ) * (S.x_til - x) ^ 2)
      have ht2 := abs_add_le ((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * S.x_til * (1 - S.x_til))
        ((1 - 2 * x) * ((S.x_til - x) * (b j : ℝ)))
      have hxt : |(1 - 2 * x) * ((S.x_til - x) * (b j : ℝ))| ≤ 12 * t * μ_i * ((b j : ℝ) * x * (1 - x)) := by
        have hbj_abs : |(b j : ℝ)| = (b j : ℝ) := abs_of_nonneg (Nat.cast_nonneg (b j))
        rw [abs_mul, abs_mul, hbj_abs]
        have hm := mul_le_mul h12x (mul_le_mul_of_nonneg_right S.hxt_diff (Nat.cast_nonneg (b j))) (by positivity) zero_le_one
        linarith only [hm, show 1 * (12 * t * μ_i * x * (1 - x) * (b j : ℝ)) = 12 * t * μ_i * ((b j : ℝ) * x * (1 - x)) by ring]
      have hxt2 : |(b j : ℝ) * (S.x_til - x) ^ 2| ≤ t * μ_i * ((b j : ℝ) * x * (1 - x)) := by
        rw [abs_of_nonneg (by positivity)]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) S.hxt_diff 2; rw [sq_abs] at hsq
        have hx1x : x * (1 - x) ≤ 1 := by nlinarith only [hx0, hx1]
        have h1a := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (b j))
        have h2a : 144 * t ^ 2 * μ_i ^ 2 * (x * (1 - x)) ≤ t * μ_i := by
          have ha : 144 * t ^ 2 * μ_i ^ 2 * (x * (1 - x)) ≤ 144 * t ^ 2 * μ_i ^ 2 := by
            have := mul_le_mul_of_nonneg_left hx1x (show 0 ≤ 144 * t ^ 2 * μ_i ^ 2 by positivity); linarith only [this]
          have hb' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htμ (by norm_num : (0 : ℝ) ≤ 144)) (show 0 ≤ t * μ_i by positivity)
          have hnn : 0 ≤ t * μ_i := by positivity
          linarith only [ha, hb', hnn, show 144 * (t * μ_i) * (t * μ_i) = 144 * t ^ 2 * μ_i ^ 2 by ring]
        have h3a := mul_le_mul_of_nonneg_right h2a (show 0 ≤ (b j : ℝ) * x * (1 - x) by positivity)
        linarith only [h1a, h3a, show (b j : ℝ) * (12 * t * μ_i * x * (1 - x)) ^ 2
            = 144 * t ^ 2 * μ_i ^ 2 * (x * (1 - x)) * ((b j : ℝ) * x * (1 - x)) by ring]
      have hnn : 0 ≤ t * μ_i * ((b j : ℝ) * x * (1 - x)) := by positivity
      linarith only [ht1, ht2, h1, hxt, hxt2, hnn]
    · have hb0 : b j = 0 := by omega
      have h0 : (∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x * (1 - x) = 0 := by
        dsimp only [μ_til]; rw [hb0]; simp
      rw [h0, abs_zero, hb0]; simp only [Nat.cast_zero, zero_mul, mul_zero]; positivity
  have hcol_lo : ∀ j ∈ J,
      4 * h * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
        - 300000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * ((b j).choose 2 : ℝ)
        - 14 * t * μ_i * ((b j : ℝ) * x * (1 - x)) - 200 * ((b j : ℝ) ^ 4 + 1) * τ_tail
        ≤ (∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x * (1 - x) := fun j hj => by
    by_cases hbj : 1 ≤ b j
    · set S := hS j hj hbj
      have h1 := (abs_le.mp (tiltedCol_var_shift_of_setup S)).1
      have hsp : (∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x * (1 - x)
          = ((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * S.x_til * (1 - S.x_til))
            + (1 - 2 * x) * ((S.x_til - x) * (b j : ℝ)) - (b j : ℝ) * (S.x_til - x) ^ 2 := by ring
      rw [hsp]
      have hxt : |(1 - 2 * x) * ((S.x_til - x) * (b j : ℝ))| ≤ 12 * t * μ_i * ((b j : ℝ) * x * (1 - x)) := by
        have hbj_abs : |(b j : ℝ)| = (b j : ℝ) := abs_of_nonneg (Nat.cast_nonneg (b j))
        rw [abs_mul, abs_mul, hbj_abs]
        have hm := mul_le_mul h12x (mul_le_mul_of_nonneg_right S.hxt_diff (Nat.cast_nonneg (b j))) (by positivity) zero_le_one
        linarith only [hm, show 1 * (12 * t * μ_i * x * (1 - x) * (b j : ℝ)) = 12 * t * μ_i * ((b j : ℝ) * x * (1 - x)) by ring]
      have hxt2 : (b j : ℝ) * (S.x_til - x) ^ 2 ≤ t * μ_i * ((b j : ℝ) * x * (1 - x)) := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) S.hxt_diff 2; rw [sq_abs] at hsq
        have hx1x : x * (1 - x) ≤ 1 := by nlinarith only [hx0, hx1]
        have h1a := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (b j))
        have h2a : 144 * t ^ 2 * μ_i ^ 2 * (x * (1 - x)) ≤ t * μ_i := by
          have ha : 144 * t ^ 2 * μ_i ^ 2 * (x * (1 - x)) ≤ 144 * t ^ 2 * μ_i ^ 2 := by
            have := mul_le_mul_of_nonneg_left hx1x (show 0 ≤ 144 * t ^ 2 * μ_i ^ 2 by positivity); linarith only [this]
          have hb' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htμ (by norm_num : (0 : ℝ) ≤ 144)) (show 0 ≤ t * μ_i by positivity)
          have hnn : 0 ≤ t * μ_i := by positivity
          linarith only [ha, hb', hnn, show 144 * (t * μ_i) * (t * μ_i) = 144 * t ^ 2 * μ_i ^ 2 by ring]
        have h3a := mul_le_mul_of_nonneg_right h2a (show 0 ≤ (b j : ℝ) * x * (1 - x) by positivity)
        linarith only [h1a, h3a, show (b j : ℝ) * (12 * t * μ_i * x * (1 - x)) ^ 2
            = 144 * t ^ 2 * μ_i ^ 2 * (x * (1 - x)) * ((b j : ℝ) * x * (1 - x)) by ring]
      have h1000 : 1000 * t ^ 2 * μ_i ^ 2 * ((b j : ℝ) * x * (1 - x)) ≤ t * μ_i * ((b j : ℝ) * x * (1 - x)) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htμ (by norm_num : (0 : ℝ) ≤ 1000)) (show 0 ≤ t * μ_i * ((b j : ℝ) * x * (1 - x)) by positivity)
        have hnn : 0 ≤ t * μ_i * ((b j : ℝ) * x * (1 - x)) := by positivity
        linarith only [this, hnn, show 1000 * (t * μ_i) * (t * μ_i * ((b j : ℝ) * x * (1 - x))) = 1000 * t ^ 2 * μ_i ^ 2 * ((b j : ℝ) * x * (1 - x)) by ring]
      linarith only [h1, (abs_le.mp hxt).1, hxt2, h1000]
    · have hb0 : b j = 0 := by omega
      have h0 : (∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x * (1 - x) = 0 := by
        dsimp only [μ_til]; rw [hb0]; simp
      rw [h0, hb0]; simp only [Nat.cast_zero, zero_mul, mul_zero, Nat.choose_zero_succ, zero_add, sub_zero, zero_pow (by norm_num : 4 ≠ 0), mul_one]
      linarith only [hτ_nn]
  -- Sum over `J` to bound `u := (Si_til_le - Si_le) / Si_le`:
  have hdiff_abs : |Si_til_le - Si_le| ≤ 25 * t * μ_i * Si_le + 200 * T4 := by
    have hrew : Si_til_le - Si_le = ∑ j ∈ J, ((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x * (1 - x)) := by
      dsimp only [Si_til_le, Si_le]; rw [← Finset.sum_sub_distrib]
    rw [hrew]
    calc _ ≤ ∑ j ∈ J, |(∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x * (1 - x)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ J, (25 * t * μ_i * ((b j : ℝ) * x * (1 - x)) + 200 * ((b j : ℝ) ^ 4 + 1) * τ_tail) :=
            Finset.sum_le_sum hcol_abs
      _ = 25 * t * μ_i * Si_le + 200 * ((∑ j ∈ J, ((b j : ℝ) ^ 4 + 1)) * τ_tail) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have h2 : ∑ j ∈ J, 200 * ((b j : ℝ) ^ 4 + 1) * τ_tail = 200 * ((∑ j ∈ J, ((b j : ℝ) ^ 4 + 1)) * τ_tail) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
            rw [h2]
      _ ≤ 25 * t * μ_i * Si_le + 200 * T4 := by linarith only [hT4_J]
  set u : ℝ := (Si_til_le - Si_le) / Si_le
  have hu_abs : |u| ≤ 25 * t * μ_i + 200 * T4 / Si_le := by
    dsimp only [u]; rw [abs_div, abs_of_pos hSi_le_pos, div_le_iff₀ hSi_le_pos]
    have hrew : (25 * t * μ_i + 200 * T4 / Si_le) * Si_le = 25 * t * μ_i * Si_le + 200 * T4 := by field_simp [hSi_le_pos.ne']
    linarith only [hdiff_abs, hrew]
  have hT4_div : 200 * T4 / Si_le ≤ 1 / 100 := by
    rw [div_le_iff₀ hSi_le_pos]
    have h1 : 200 * T4 ≤ (1 / 200 : ℝ) * Si := by
      dsimp only [T4, Si]
      linarith only [hT4_small, show 400 * ((∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail)
          = 400 * (∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail by ring]
    linarith only [h1, hSi_le_half]
  have hu_half : |u| ≤ 1 / 2 := by linarith only [hu_abs, htμ, hT4_div]
  have hpart1 : Si_le / 2 ≤ Si_til_le := by
    have := (abs_le.mp hu_half).1; dsimp only [u] at this; rw [le_div_iff₀ hSi_le_pos] at this; linarith only [this]
  have hpart2 : Si_til_le ≤ 2 * Si_le := by
    have := (abs_le.mp hu_half).2; dsimp only [u] at this; rw [div_le_iff₀ hSi_le_pos] at this; linarith only [this, hSi_le_pos]
  refine ⟨hpart1, hpart2, ?_⟩
  -- Apply `u - 2 u^2 ≤ log (1 + u)` (proved inline from `log_le_sub_one_of_pos`):
  have hlog_ge : u - 2 * u ^ 2 ≤ Real.log (Si_til_le / Si_le) := by
    have h1u : 1 / 2 ≤ 1 + u := by linarith only [(abs_le.mp hu_half).1]
    have hpos : 0 < 1 + u := by linarith only [h1u]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hrew : Si_til_le / Si_le = 1 + u := by dsimp only [u]; field_simp [hSi_le_pos.ne']; ring
    have hdiv : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by rw [div_le_iff₀ hpos]; nlinarith only [h1u, sq_nonneg u]
    have halg : u - u ^ 2 / (1 + u) = 1 - (1 + u)⁻¹ := by field_simp [hpos.ne']; ring
    rw [hrew]; linarith only [hlog, hdiv, halg]
  -- Sum `hcol_lo` over `J`:
  have hsum_lo : 4 * h * x ^ 2 * (1 - x) ^ 2 * (∑ j ∈ J, ((b j).choose 2 : ℝ))
      - 300000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (∑ j ∈ J, ((b j).choose 2 : ℝ))
      - 14 * t * μ_i * Si_le - 200 * T4 ≤ Si_til_le - Si_le := by
    have h1 := Finset.sum_le_sum hcol_lo
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 : ∑ j ∈ J, 200 * ((b j : ℝ) ^ 4 + 1) * τ_tail = 200 * ((∑ j ∈ J, ((b j : ℝ) ^ 4 + 1)) * τ_tail) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    have hrew : ∑ j ∈ J, ((∑ m ∈ range (b j + 1), p j m * ((m : ℝ) - μ_til j) ^ 2) - (b j : ℝ) * x * (1 - x))
        = Si_til_le - Si_le := by dsimp only [Si_til_le, Si_le]; rw [Finset.sum_sub_distrib]
    rw [h2, hrew] at h1
    dsimp only [Si_le] at h1 ⊢
    linarith only [h1, hT4_J]
  have hneg_u : -(1 / 2 : ℝ) * u
      ≤ -(2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J, ((b j).choose 2 : ℝ))
        + 400000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J, ((b j).choose 2 : ℝ))
        + 7 * t * μ_i + (200 / Si) * T4 := by
    have hdiv := div_le_div_of_nonneg_right hsum_lo (show 0 ≤ 2 * Si_le by positivity)
    have hrew1 : (4 * h * x ^ 2 * (1 - x) ^ 2 * (∑ j ∈ J, ((b j).choose 2 : ℝ))
          - 300000 * t ^ 2 * (1 + μ_i) * x ^ 2 * (1 - x) ^ 2 * (∑ j ∈ J, ((b j).choose 2 : ℝ))
          - 14 * t * μ_i * Si_le - 200 * T4) / (2 * Si_le)
        = (2 * h * x * (1 - x) / n_le) * (∑ j ∈ J, ((b j).choose 2 : ℝ))
          - 150000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / n_le) * (∑ j ∈ J, ((b j).choose 2 : ℝ))
          - 7 * t * μ_i - (100 / Si_le) * T4 := by
      rw [hSi_le_eq]; field_simp [hn_le_pos.ne', hx0.ne', h1x_pos.ne']; ring
    have hrew2 : (Si_til_le - Si_le) / (2 * Si_le) = (1 / 2 : ℝ) * u := by dsimp only [u]; ring
    have h_inv_ge : 1 / (n_i : ℝ) ≤ 1 / n_le := one_div_le_one_div_of_le hn_le_pos hJ_hi
    have h_inv_le : 1 / n_le ≤ 2 / (n_i : ℝ) := by
      rw [div_le_div_iff₀ hn_le_pos hn_pos]; linarith only [hJ_lo]
    have h1 : (2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J, ((b j).choose 2 : ℝ))
        ≤ (2 * h * x * (1 - x) / n_le) * (∑ j ∈ J, ((b j).choose 2 : ℝ)) := by
      have hh0 : 0 ≤ h := by
        by_cases hJ_ne : ∃ j ∈ J, 1 ≤ b j
        · rcases hJ_ne with ⟨j, hj, hbj⟩; exact (hS j hj hbj).hh0.le
        · push Not at hJ_ne
          have h0 : n_le = 0 := Finset.sum_eq_zero fun j hj => by
            have := hJ_ne j hj
            have hb0 : b j = 0 := by omega
            rw [hb0, Nat.cast_zero]
          linarith only [h0, hn_le_pos]
      have hm := mul_le_mul_of_nonneg_left h_inv_ge (show 0 ≤ 2 * h * x * (1 - x) * (∑ j ∈ J, ((b j).choose 2 : ℝ)) by
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _))
      linarith only [hm,
        show 2 * h * x * (1 - x) * (∑ j ∈ J, ((b j).choose 2 : ℝ)) * (1 / (n_i : ℝ))
            = (2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J, ((b j).choose 2 : ℝ)) by ring,
        show 2 * h * x * (1 - x) * (∑ j ∈ J, ((b j).choose 2 : ℝ)) * (1 / n_le)
            = (2 * h * x * (1 - x) / n_le) * (∑ j ∈ J, ((b j).choose 2 : ℝ)) by ring]
    have h2 : 150000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / n_le) * (∑ j ∈ J, ((b j).choose 2 : ℝ))
        ≤ 400000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J, ((b j).choose 2 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left h_inv_le (show 0 ≤ 150000 * t ^ 2 * (1 + μ_i) * (x * (1 - x)) * (∑ j ∈ J, ((b j).choose 2 : ℝ)) by
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _))
      have hnn : 0 ≤ t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J, ((b j).choose 2 : ℝ)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)
      linarith only [hm, hnn,
        show 150000 * t ^ 2 * (1 + μ_i) * (x * (1 - x)) * (∑ j ∈ J, ((b j).choose 2 : ℝ)) * (1 / n_le)
            = 150000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / n_le) * (∑ j ∈ J, ((b j).choose 2 : ℝ)) by ring,
        show 150000 * t ^ 2 * (1 + μ_i) * (x * (1 - x)) * (∑ j ∈ J, ((b j).choose 2 : ℝ)) * (2 / (n_i : ℝ))
            = 300000 * (t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J, ((b j).choose 2 : ℝ))) by ring]
    have h3 : (100 / Si_le) * T4 ≤ (200 / Si) * T4 := by
      have : 100 / Si_le ≤ 200 / Si := by rw [div_le_div_iff₀ hSi_le_pos hSi_pos]; linarith only [hSi_le_half]
      exact mul_le_mul_of_nonneg_right this hT4_nn
    linarith only [hdiv, hrew1, hrew2, h1, h2, h3]
  have hu2_le : u ^ 2 ≤ t * μ_i + (1800 / Si) * T4 := by
    have hsq : u ^ 2 ≤ (25 * t * μ_i + 200 * T4 / Si_le) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    have h2sq : (25 * t * μ_i + 200 * T4 / Si_le) ^ 2 ≤ 2 * (25 * t * μ_i) ^ 2 + 2 * (200 * T4 / Si_le) ^ 2 := by
      nlinarith only [sq_nonneg (25 * t * μ_i - 200 * T4 / Si_le)]
    have ht1 : 2 * (25 * t * μ_i) ^ 2 ≤ t * μ_i := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htμ (by norm_num : (0 : ℝ) ≤ 1250)) (show 0 ≤ t * μ_i by positivity)
      have hnn : 0 ≤ t * μ_i := by positivity
      linarith only [this, hnn, show 1250 * (t * μ_i) * (t * μ_i) = 2 * (25 * t * μ_i) ^ 2 by ring]
    have ht2 : 2 * (200 * T4 / Si_le) ^ 2 ≤ (1800 / Si) * T4 := by
      have h1 : (200 * T4 / Si_le) ^ 2 ≤ 200 * T4 / Si_le := by
        have hnn : 0 ≤ 200 * T4 / Si_le := div_nonneg (by positivity) hSi_le_pos.le
        nlinarith only [hT4_div, hnn]
      have h2 : 400 / Si_le ≤ 1800 / Si := by rw [div_le_div_iff₀ hSi_le_pos hSi_pos]; linarith only [hSi_le_half, hSi_pos]
      have h3 := mul_le_mul_of_nonneg_right h2 hT4_nn
      linarith only [h1, h3, show 2 * (200 * T4 / Si_le) = (400 / Si_le) * T4 by ring]
    linarith only [hsq, h2sq, ht1, ht2]
  linarith only [hlog_ge, hneg_u, hu2_le,
    show (200 / Si) * T4 + (1800 / Si) * T4 = (2000 / Si) * T4 by ring]

set_option maxHeartbeats 1200000 in
/-- **Master Bottom-Row Single-Row Step (Cases 0, B', A unified):**
For any bottom row (`s_max / 4 ≤ a_i ≤ s_max`, `s_max / 4 ≤ n1`, `n_i = a_i + n1`),
exhaustively closes all three over-cap regimes:
- **Case 0 (`J_> = ∅`):** IVT mean-matching `α*` (`exists_engine1_alpha_star`) + Jensen `F(α*) ≤ F(0)`
  + `engine1_under_cap_col_mgf_le` + `engine1_major_arc_ratio_le` + `engine1_variance_shift_le`;
- **Case B' (`0 < n_> < n_i / 2`):** `α = 0` + `engine1_caseB_ratio_le` + `engine1_caseB_var_shift_le`
  + `engine1_overcap_contraction`;
- **Case A (`n_> ≥ n_i / 2`):** `α = 0` + `P(∑ Ỹ_j = a_i) ≤ 1` + `(binomPMF_peak_lower_simple).2`
  + `engine1_overcap_contraction`.
All three cases deliver the exact same single-row exponential bound `≤ Real.exp Δc_i`! -/
public theorem engine1_row_step_bottom {k s_max a_i n1 n_i B' B_i ρ : ℕ} {b : Fin k → ℕ}
    {t θ' γ' γ_i ΔΛ_i Δc_i R_star M_A μ_i τ_tail δ_i : ℝ}
    (hn_eq : n_i = a_i + n1) (hsum_b : ∑ j : Fin k, b j = n_i)
    (hs_max : 100000 ≤ s_max)
    (ha_lo : (s_max : ℝ) / 4 ≤ (a_i : ℝ)) (ha_hi : a_i ≤ s_max)
    (hn1_lo : (s_max : ℝ) / 4 ≤ (n1 : ℝ))
    (hρ : 1000 ≤ ρ)
    (hB'_eq : B' = Nat.ceil (12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ)))
    (hBi_eq : B_i = Nat.ceil (12 * (ρ : ℝ) * (n_i : ℝ) / (s_max : ℝ)))
    (hb_smax : ∀ j : Fin k, b j ≤ s_max)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 10000)
    (ht_θ'_lo : t + t ^ 2 / 2 ≤ θ') (ht_θ'_hi : θ' - t ≤ t ^ 2)
    (hγ'0 : 0 ≤ γ')
    (hγ'_rel : γ' * (1 - (a_i : ℝ) / (n_i : ℝ)) ≤ (5 / 4 : ℝ) * θ' * ((a_i : ℝ) / (n_i : ℝ)))
    (hγ'_le_2t : γ' ≤ 2 * t)
    (hD0 : γ' * ((B' : ℝ) - 1) ≤ 36 * (ρ : ℝ) * θ')
    (hsmall : (ρ : ℝ) ^ 2 * θ' ≤ 1 / (10 ^ 10 : ℝ))
    (hγi_ge : γ' * ((n1.choose 2 : ℝ) / (n_i.choose 2 : ℝ))
        + θ' * ((a_i.choose 2 : ℝ) / (n_i.choose 2 : ℝ)) + ΔΛ_i ≤ γ_i)
    (hΔΛ_nn : 0 ≤ ΔΛ_i)
    (hΔΛ_ge : (t ^ 2 + 3 * t / (n_i : ℝ)) * (((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)) / ((n_i : ℝ) - 1))
        + 400000 * t ^ 2 * (1 + μ_i) * (((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)) / (n_i : ℝ))
        + max 0 (-t * (t * ((a_i : ℝ) / (n_i : ℝ)) - γ' * (1 - (a_i : ℝ) / (n_i : ℝ)))
            + (t * ((a_i : ℝ) / (n_i : ℝ)) - γ' * (1 - (a_i : ℝ) / (n_i : ℝ))) ^ 2 / 2) * ((a_i : ℝ) / (n_i : ℝ)) ^ 2
        + 2 * (t * ((a_i : ℝ) / (n_i : ℝ)) - γ' * (1 - (a_i : ℝ) / (n_i : ℝ))) ^ 2
            * ((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ)) * ((min B' s_max : ℕ) : ℝ)
        + 350000 * t ^ 3 * (1 + μ_i) * ((a_i : ℝ) / (n_i : ℝ)) ^ 2 ≤ ΔΛ_i)
    (hμ_nn : 0 ≤ μ_i) (hμ_ge : ((a_i : ℝ) / (n_i : ℝ)) * ((min B' s_max : ℕ) : ℝ) ≤ μ_i) (hμ_hi : μ_i ≤ 13 * (ρ : ℝ))
    (htμ : t * μ_i ≤ 1 / 10000) (htμ2 : t * μ_i ^ 2 ≤ 1 / 10000) (ht1μ : t * (1 + μ_i) ≤ 1 / 100000)
    (htμ_sr : t * μ_i * (1 + Real.sqrt μ_i) ≤ 1 / 1000000)
    (hMA0 : 0 ≤ M_A) (hMA_le : M_A ≤ 1 / 10)
    (hMA_ge : (1 / 2 : ℝ) * t * (ρ : ℝ) ^ 2 + (25 / 4 : ℝ) * θ' * μ_i ^ 2 ≤ M_A)
    (hcore_h : ((t + γ') / 2) * (R_star ^ 2 + R_star + μ_i) ≤ 1 / 20)
    (hcore_δ : t * μ_i * R_star ≤ 1 / 20)
    (hτ_nn : 0 ≤ τ_tail)
    (hτ_col : (((min B' s_max : ℕ) : ℝ) ^ 4 + 1) * τ_tail ≤ 1 / 100000)
    (hT3_small : 30 * (∑ j : Fin k, ((b j : ℝ) ^ 3 + 1)) * τ_tail
        ≤ (1 / 10 : ℝ) * t * μ_i * ((n_i : ℝ) * ((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ))))
    (hT4_small : 400 * (∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail
        ≤ (1 / 100 : ℝ) * ((n_i : ℝ) * ((a_i : ℝ) / (n_i : ℝ)) * (1 - (a_i : ℝ) / (n_i : ℝ))))
    (hT5_small : 20000 * (∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail ≤ 1 / 100)
    (htail : ∀ j : Fin k, b j ≤ B' → ∀ y : ℝ, 0 < y → y ≤ 9 / 10 →
      |y - (a_i : ℝ) / (n_i : ℝ)| * (b j : ℝ) ≤ 1 / 2 →
      ∑ m ∈ (range (b j + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - ((a_i : ℝ) / (n_i : ℝ)) * (b j : ℝ)|),
        binomPMF (b j) y m ≤ τ_tail)
    (hδ0 : 0 < δ_i) (hδ_le : δ_i ≤ 1 / (80 * Real.sqrt (12 * (ρ : ℝ))))
    (hδ_quad : 12 * (ρ : ℝ) * (2 * δ_i) ^ 2 ≤ 1 / 20)
    (hδ_quartic : 500 * (ρ : ℝ) * ((a_i : ℝ) * (1 - (a_i : ℝ) / (n_i : ℝ))) * δ_i ^ 4 ≤ 1 / 2)
    (hcaseB_dom : 1000001 * (ρ : ℝ) / ((a_i : ℝ) * (1 - (a_i : ℝ) / (n_i : ℝ))) ≤ 0.10 * θ' * (ρ : ℝ) ^ 2)
    (hcaseA_dom : Real.log (3 * Real.sqrt ((a_i : ℝ) * (1 - (a_i : ℝ) / (n_i : ℝ)))) ≤ 0.015 * (ρ : ℝ) * θ' * (a_i : ℝ))
    (hρθa : 1 ≤ 0.019 * (ρ : ℝ) * θ' * (a_i : ℝ))
    (hΔc_ge :
      let x : ℝ := (a_i : ℝ) / (n_i : ℝ)
      let Si : ℝ := (n_i : ℝ) * x * (1 - x)
      let T5 : ℝ := (∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail
      3000 * t ^ 2 * μ_i ^ 2
        + 10 ^ 8 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si + t * μ_i ^ 2 / Si)
        + 2 * 10 ^ 8 * Real.sqrt Si * (T5 + Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
            + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)) ≤ Δc_i) :
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = a_i)
    let E : Fin k → ℕ → ℝ := fun j m =>
      t * ((min m ρ).choose 2 : ℝ) + γ' * (psi2Cap B' (b j - m) : ℝ) - γ_i * (psi2Cap B_i (b j) : ℝ)
    ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, E j (m j))
      ≤ Real.exp Δc_i := by
  intro box slice E
  dsimp only at hΔc_ge
  set x : ℝ := (a_i : ℝ) / (n_i : ℝ)
  set h : ℝ := (t + γ') / 2
  set δ_lin : ℝ := t * x - γ' * (1 - x)
  set Si : ℝ := (n_i : ℝ) * x * (1 - x)
  set T5 : ℝ := (∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail
  set T4 : ℝ := (∑ j : Fin k, ((b j : ℝ) ^ 4 + 1)) * τ_tail
  set T2 : ℝ := (∑ j : Fin k, ((b j : ℝ) ^ 2 + 1)) * τ_tail
  -- Basic parameter inequalities:
  have hs_ge : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
  have ha_ge : (25000 : ℝ) ≤ (a_i : ℝ) := by linarith only [ha_lo, hs_ge]
  have hn1_ge : (25000 : ℝ) ≤ (n1 : ℝ) := by linarith only [hn1_lo, hs_ge]
  have ha1 : 1 ≤ a_i := by
    have : (1 : ℝ) ≤ (a_i : ℝ) := by linarith only [ha_ge]
    exact_mod_cast this
  have hn1_posN : 1 ≤ n1 := by
    have : (1 : ℝ) ≤ (n1 : ℝ) := by linarith only [hn1_ge]
    exact_mod_cast this
  have han : a_i < n_i := by omega
  have hn_cast : (n_i : ℝ) = (a_i : ℝ) + (n1 : ℝ) := by exact_mod_cast hn_eq
  have hn_pos : (0 : ℝ) < (n_i : ℝ) := by linarith only [hn_cast, ha_ge, hn1_ge]
  have ha_pos : (0 : ℝ) < (a_i : ℝ) := by linarith only [ha_ge]
  have hn1_pos : (0 : ℝ) < (n1 : ℝ) := by linarith only [hn1_ge]
  have hx0 : 0 < x := div_pos ha_pos hn_pos
  have h1x_eq : 1 - x = (n1 : ℝ) / (n_i : ℝ) := by dsimp only [x]; rw [hn_cast]; field_simp [hn_pos.ne']; ring
  have hx45 : x ≤ 4 / 5 := by
    dsimp only [x]; rw [div_le_iff₀ hn_pos, hn_cast]
    have ha_le_R : (a_i : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_hi
    linarith only [ha_le_R, hn1_lo]
  have hx1 : x < 1 := by linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have hSi_eq_a : Si = (a_i : ℝ) * (1 - x) := by dsimp only [Si, x]; field_simp [hn_pos.ne']
  have hSi_ge1 : 1 ≤ Si := by rw [hSi_eq_a]; nlinarith only [ha_ge, hx45]
  have hSi_pos : 0 < Si := by linarith only [hSi_ge1]
  have hSi_sr_ge1 : 1 ≤ Real.sqrt Si := by have := Real.sqrt_le_sqrt hSi_ge1; rwa [Real.sqrt_one] at this
  have hθ'_ge : t ≤ θ' := by nlinarith only [ht_θ'_lo, sq_nonneg t]
  have hθ'_pos : 0 < θ' := lt_of_lt_of_le ht0 hθ'_ge
  have hθ'_le : θ' ≤ (11 / 10 : ℝ) * t := by nlinarith only [ht_θ'_hi, ht0, ht1]
  have hh0 : 0 < h := by dsimp only [h]; linarith
  have hh_le : h ≤ 3 * t / 2 := by dsimp only [h]; linarith only [hγ'_le_2t]
  have hB'_Bi : B' ≤ B_i := by
    rw [hB'_eq, hBi_eq]
    refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (by positivity))
    have : (n1 : ℝ) ≤ (n_i : ℝ) := by linarith only [hn_cast, ha_pos]
    nlinarith only [this, (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]
  have hρ_ge : (1000 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ_ge]
  have hγ'_x : γ' ≤ (25 / 4 : ℝ) * θ' * x := by
    have h1x_ge : 1 / 5 ≤ 1 - x := by linarith only [hx45]
    nlinarith only [hγ'_rel, h1x_ge, hγ'0]
  -- `|δ_lin| ≤ t * x`!
  have hδ_abs : |δ_lin| ≤ t * x := by
    dsimp only [δ_lin]; rw [abs_le]
    have h1 : γ' * (1 - x) ≤ 2 * t * x := by
      have : (5 / 4 : ℝ) * θ' * x ≤ 2 * t * x := by nlinarith only [hθ'_le, hx0, ht0]
      linarith only [hγ'_rel, this]
    constructor <;> nlinarith only [h1, hγ'0, h1x_pos]
  -- Under-cap column bounds for any `j` with `b j ≤ B'` (automatically `b j ≤ min B' s_max`):
  set B_eff : ℕ := min B' s_max
  have hB'_ge1 : (1 : ℝ) ≤ (B' : ℝ) := by
    have hs_pos : (0 : ℝ) < (s_max : ℝ) := by linarith only [hs_ge]
    have h1 : (1 : ℝ) ≤ 12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ) := by
      rw [le_div_iff₀ hs_pos]; nlinarith only [hn1_lo, hρ_ge, hs_ge]
    rw [hB'_eq]; exact le_trans h1 (Nat.le_ceil _)
  have hBeff_ge1 : (1 : ℝ) ≤ (B_eff : ℝ) := by
    have h1 : 1 ≤ B' := by exact_mod_cast hB'_ge1
    have h2 : 1 ≤ B_eff := le_min h1 (by omega)
    exact_mod_cast h2
  have hδb_le : ∀ j : Fin k, b j ≤ B' → |δ_lin * ((b j : ℝ) - 1)| ≤ t * μ_i := fun j hbj => by
    have hbjBeff : b j ≤ B_eff := le_min hbj (hb_smax j)
    have hbjR : (b j : ℝ) ≤ (B_eff : ℝ) := by exact_mod_cast hbjBeff
    have hb1_le : |(b j : ℝ) - 1| ≤ (B_eff : ℝ) := by
      rw [abs_le]; constructor <;> linarith only [hbjR, hBeff_ge1, (Nat.cast_nonneg (b j) : (0 : ℝ) ≤ b j)]
    rw [abs_mul]
    have h1 := mul_le_mul hδ_abs hb1_le (abs_nonneg _) (by positivity)
    have h2 : t * x * (B_eff : ℝ) ≤ t * μ_i := by nlinarith only [hμ_ge, ht0]
    linarith only [h1, h2]
  have hxb_ρ : ∀ j : Fin k, b j ≤ B' → (b j : ℝ) * x * (1 - x) ≤ 12 * (ρ : ℝ) := fun j hbj => by
    have hB'_lt : (B' : ℝ) ≤ 12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ) + 1 := by
      rw [hB'_eq]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hbjR : (b j : ℝ) ≤ (B' : ℝ) := by exact_mod_cast hbj
    have hs_pos : (0 : ℝ) < (s_max : ℝ) := by linarith only [hs_ge]
    have hha : (a_i : ℝ) / (s_max : ℝ) ≤ 1 := by rw [div_le_one hs_pos]; exact_mod_cast ha_hi
    have h1 : (12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ)) * (x * (1 - x)) ≤ 12 * (ρ : ℝ) * (1 - x) ^ 2 := by
      have heq : (12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ)) * (x * (1 - x))
          = 12 * (ρ : ℝ) * ((a_i : ℝ) / (s_max : ℝ)) * (1 - x) ^ 2 := by
        rw [h1x_eq]; dsimp only [x]; field_simp [hn_pos.ne', hs_pos.ne']
      rw [heq]
      have hm1 : 12 * (ρ : ℝ) * ((a_i : ℝ) / (s_max : ℝ)) ≤ 12 * (ρ : ℝ) := by
        have := mul_le_mul_of_nonneg_left hha (show 0 ≤ 12 * (ρ : ℝ) by positivity); linarith only [this]
      exact mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
    -- Exact cancellation `12 ρ (1 - x)^2 + x (1 - x) ≤ 12 ρ (1 - x) + x ≤ 12 ρ`!
    have h2 : (12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ) + 1) * (x * (1 - x)) ≤ 12 * (ρ : ℝ) := by
      have ha : 12 * (ρ : ℝ) * (1 - x) ^ 2 ≤ 12 * (ρ : ℝ) * (1 - x) := by
        have hsq : (1 - x) ^ 2 ≤ 1 - x := by nlinarith only [hx0, hx1]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      have hb' : x * (1 - x) ≤ x := by nlinarith only [hx0, hx1]
      nlinarith only [h1, ha, hb', hρ_ge, hx0]
    have h3 := mul_le_mul_of_nonneg_right (le_trans hbjR hB'_lt) (show 0 ≤ x * (1 - x) by positivity)
    linarith only [h2, h3]
  have hT2_le_T5 : T2 ≤ 2 * T5 := by
    dsimp only [T2, T5]
    rw [show 2 * ((∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail) = (2 * ∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail by ring]
    refine mul_le_mul_of_nonneg_right ?_ hτ_nn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h0 : b j = 0
    · rw [h0]; norm_num
    · have h1 : (1 : ℝ) ≤ (b j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have h2 : (b j : ℝ) ^ 2 ≤ (b j : ℝ) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
      have h5nn : (0 : ℝ) ≤ (b j : ℝ) ^ 5 := by positivity
      linarith only [h2, h5nn]
  have hT4_le_T5 : T4 ≤ 2 * T5 := by
    dsimp only [T4, T5]
    rw [show 2 * ((∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail) = (2 * ∑ j : Fin k, ((b j : ℝ) ^ 5 + 1)) * τ_tail by ring]
    refine mul_le_mul_of_nonneg_right ?_ hτ_nn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h0 : b j = 0
    · rw [h0]; norm_num
    · have h1 : (1 : ℝ) ≤ (b j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have h2 : (b j : ℝ) ^ 4 ≤ (b j : ℝ) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
      have h5nn : (0 : ℝ) ≤ (b j : ℝ) ^ 5 := by positivity
      linarith only [h2, h5nn]
  have hT5_nn : 0 ≤ T5 := mul_nonneg (Finset.sum_nonneg fun j _ => by positivity) hτ_nn
  have hcore_δ_col : ∀ j : Fin k, b j ≤ B' → |δ_lin * ((b j : ℝ) - 1)| * R_star ≤ 1 / 20 := fun j hbj => by
    rcases le_or_gt 0 R_star with hRnn | hRneg
    · exact le_trans (mul_le_mul_of_nonneg_right (hδb_le j hbj) hRnn) hcore_δ
    · have : |δ_lin * ((b j : ℝ) - 1)| * R_star ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hRneg.le
      linarith only [this]
  -- Partition columns into under-cap `J_le` and over-cap `J_gt`!
  set J_le : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => b j ≤ B')
  set J_gt : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => B' < b j)
  have hJ_disj : Disjoint J_le J_gt := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hJ_union : J_le ∪ J_gt = Finset.univ := by
    ext j; simp only [J_le, J_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  set n_le : ℕ := ∑ j ∈ J_le, b j
  set n_gt : ℕ := ∑ j ∈ J_gt, b j
  have hn_split : n_le + n_gt = n_i := by
    dsimp only [n_le, n_gt]; rw [← Finset.sum_union hJ_disj, hJ_union, hsum_b]
  -- Under-cap column energy `C0 j + A j m` and setup builder:
  let C0 : Fin k → ℝ := fun j => (t * x ^ 2 + γ' * (1 - x) ^ 2 - γ_i) * ((b j).choose 2 : ℝ)
  let A : Fin k → ℕ → ℝ := fun j => engine1ColExp (b j) x h δ_lin R_star M_A
  have hunder_E : ∀ j ∈ J_le, ∀ m ≤ b j, E j m ≤ C0 j + A j m := fun j hj m hmb =>
    engine1_actual_exp_le_colExp (Finset.mem_filter.mp hj).2 hB'_Bi hx0.le hx1.le ht0.le hθ'_ge hγ'0 hγ'_x
      (le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le_min (Finset.mem_filter.mp hj).2 (hb_smax j)) hx0.le) hμ_ge)
      hMA_ge hmb
  have hmkSetup : ∀ (α : ℝ), |α| ≤ 2 * t * μ_i → ∀ j ∈ J_le, 1 ≤ b j →
      Engine1ColSetup (b j) x t h δ_lin α R_star M_A μ_i τ_tail := fun α hα j hj hbj1 => by
    have hbjB : b j ≤ B' := (Finset.mem_filter.mp hj).2
    have hbjR : (b j : ℝ) ≤ (B_eff : ℝ) := by exact_mod_cast le_min hbjB (hb_smax j)
    exact mkEngine1ColSetup hbj1 hx0 hx45 ht0 ht1 hh0 hh_le hμ_nn
      (le_trans (mul_le_mul_of_nonneg_left hbjR hx0.le) hμ_ge)
      (hδb_le j hbjB) hα hMA0 hMA_le (by linarith only [htμ]) htμ2 hcore_h (hcore_δ_col j hbjB)
      hτ_nn (le_trans (mul_le_mul_of_nonneg_right (by
        have h4 : (b j : ℝ) ^ 4 ≤ (B_eff : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbjR 4
        linarith only [h4]) hτ_nn) hτ_col) (htail j hbjB)
  have hmkLrtv : ∀ (α : ℝ), |α| ≤ 2 * t * μ_i → ∀ j ∈ J_le,
      let x_α := x * Real.exp (-α) / (1 - x + x * Real.exp (-α))
      let p_j := tiltedColPMF (b j) x (A j) α
      (∀ m ∈ range (b j + 1), Real.exp (-(1 / 2 : ℝ)) * binomPMF (b j) x_α m ≤ p_j m
          ∧ p_j m ≤ Real.exp (1 / 2 : ℝ) * binomPMF (b j) x_α m)
        ∧ ∑ m ∈ range (b j + 1), |p_j m - binomPMF (b j) x_α m| ≤ 1 / 20000 := fun α hα j hj => by
    have hbjB : b j ≤ B' := (Finset.mem_filter.mp hj).2
    have hbjR : (b j : ℝ) ≤ (B_eff : ℝ) := by exact_mod_cast le_min hbjB (hb_smax j)
    have hlr := tiltedCol_lr_and_tv (b := b j) (x := x) (t := t) (h := h) (δ_lin := δ_lin) (α := α)
      (R_star := R_star) (M_A := M_A) (μ_i := μ_i) (τ_tail := τ_tail)
      hx0 hx45 ht0 hh0 hh_le hμ_nn
      (le_trans (mul_le_mul_of_nonneg_left hbjR hx0.le) hμ_ge)
      (hδb_le j hbjB) hα hMA0 hMA_le (by linarith only [htμ]) htμ2 hcore_h (hcore_δ_col j hbjB)
      hτ_nn (htail j hbjB)
    dsimp only at hlr
    refine ⟨hlr.1, le_trans hlr.2 ?_⟩
    have hτ_tiny : 20000 * τ_tail ≤ 1 / 100 := by
      have h1 : (1 : ℝ) ≤ ∑ l : Fin k, ((b l : ℝ) ^ 5 + 1) := by
        have hle := Finset.single_le_sum (f := fun l : Fin k => (b l : ℝ) ^ 5 + 1)
          (fun l _ => by positivity) (Finset.mem_univ j)
        have : (0 : ℝ) ≤ (b j : ℝ) ^ 5 := by positivity
        linarith only [hle, this]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 20000)) hτ_nn
      linarith only [hm, hT5_small]
    linarith only [htμ_sr, hτ_tiny]
  -- Under-cap single-column MGF bound for every `j ∈ J_le`:
  have hunder_mgf : ∀ j ∈ J_le,
      C0 j + Real.log (tiltedColZ (b j) x (A j) 0)
        ≤ (-ΔΛ_i + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
            + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
            + 2 * δ_lin ^ 2 * x * (1 - x) * (B_eff : ℝ)
            + 350000 * t ^ 3 * (1 + μ_i) * x ^ 2) * ((b j).choose 2 : ℝ)
          + 4 * ((b j : ℝ) ^ 2 + 1) * τ_tail := fun j hj => by
    have hbjB : b j ≤ B' := (Finset.mem_filter.mp hj).2
    have hbjBeff : b j ≤ B_eff := le_min hbjB (hb_smax j)
    have hbjR : (b j : ℝ) ≤ (B_eff : ℝ) := by exact_mod_cast hbjBeff
    have hmgf := engine1_under_cap_col_mgf_le (hb_Beff := hbjBeff) hx0 hx45 ht0 ht1 hγ'0 hh_le hμ_nn
      (le_trans (mul_le_mul_of_nonneg_left hbjR hx0.le) hμ_ge)
      (le_trans (mul_le_mul_of_nonneg_right (hδb_le j hbjB) (by positivity)) (by linarith only [htμ_sr]))
      hMA0 hMA_le hcore_h (hcore_δ_col j hbjB) hτ_nn (htail j hbjB x hx0 (by linarith only [hx45]) (by simp))
    dsimp only at hmgf
    have htel := doob_tel_excess_exact hn_eq (by omega : 2 ≤ n_i) θ' γ'
    dsimp only at htel
    have hC0_add : C0 j + (1 / 2 : ℝ) * t ^ 2 * x ^ 2 * ((b j).choose 2 : ℝ)
        ≤ (-ΔΛ_i + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))) * ((b j).choose 2 : ℝ) := by
      dsimp only [C0]
      have h1 : (t * x ^ 2 + γ' * (1 - x) ^ 2 - γ_i) + (1 / 2 : ℝ) * t ^ 2 * x ^ 2
          ≤ -ΔΛ_i + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) := by
        have htx : (t + t ^ 2 / 2) * x ^ 2 ≤ θ' * x ^ 2 := mul_le_mul_of_nonneg_right ht_θ'_lo (sq_nonneg x)
        linarith only [htel, hγi_ge, htx]
      have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg ((b j).choose 2))
      linarith only [this]
    linarith only [hmgf, hC0_add]
  -- Over-cap contraction for every `j ∈ J_gt`:
  have hover_mgf : ∀ j ∈ J_gt,
      Real.log (∑ m ∈ range (b j + 1), binomPMF (b j) x m * Real.exp (E j m))
        ≤ -θ' * (0.5 * (ρ : ℝ) ^ 2)
      ∧ Real.log (∑ m ∈ range (b j + 1), binomPMF (b j) x m * Real.exp (E j m))
        ≤ -0.038 * (ρ : ℝ) * θ' * x * (b j : ℝ) := fun j hj => by
    have hcon := engine1_overcap_contraction (γ_i := γ_i) hn_eq hs_max ha_lo ha_hi hn1_lo hρ hB'_eq hBi_eq
      (Finset.mem_filter.mp hj).2 (hb_smax j) ht0 hθ'_ge hγ'0 hγ'_rel hD0
      (by linarith only [hγi_ge, hΔΛ_nn]) hsmall
    dsimp only at hcon
    refine ⟨le_trans hcon.1 ?_, le_trans hcon.1 hcon.2⟩
    have hnn : 0 ≤ 1.5 * (ρ : ℝ) * x * ((b j - B_i : ℕ) : ℝ) := by positivity
    nlinarith only [hnn, hθ'_pos]
  -- Exact coefficient cancellation for `J_le` after subtracting `-(2 h x(1-x)/n_i) C(b_j, 2)`:
  have hcancel_C2 :
      -ΔΛ_i + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
        - (2 * h * x * (1 - x) / (n_i : ℝ))
        + 400000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ))
        + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
        + 2 * δ_lin ^ 2 * x * (1 - x) * (B_eff : ℝ)
        + 350000 * t ^ 3 * (1 + μ_i) * x ^ 2 ≤ 0 := by
    have hn1_pos' : (0 : ℝ) < (n_i : ℝ) - 1 := by linarith only [hn_cast, ha_ge, hn1_ge]
    have hdiff : (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) - (2 * h * x * (1 - x) / (n_i : ℝ))
        ≤ (t ^ 2 + 3 * t / (n_i : ℝ)) * (x * (1 - x) / ((n_i : ℝ) - 1)) := by
      have hid : (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1)) - (2 * h * x * (1 - x) / (n_i : ℝ))
          = ((θ' - t) + (t + γ') / (n_i : ℝ)) * (x * (1 - x) / ((n_i : ℝ) - 1)) := by
        dsimp only [h]; field_simp [hn_pos.ne', hn1_pos'.ne']; ring
      rw [hid]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h1 : (t + γ') / (n_i : ℝ) ≤ 3 * t / (n_i : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hγ'_le_2t]) hn_pos.le
      linarith only [ht_θ'_hi, h1]
    linarith only [hdiff, hΔΛ_ge]
  -- Now split into the three exhaustive cases:
  -- Case 0 (`J_gt = ∅`), Case B' (`J_gt.Nonempty` & `2 * n_gt < n_i`), Case A (`n_i ≤ 2 * n_gt`)!
  by_cases hJgt_empty : J_gt = ∅
  · -- ================= CASE 0 (`J_> = ∅`, all columns under-cap) =================
    have hJle_all : J_le = Finset.univ := by rw [← hJ_union, hJgt_empty, Finset.union_empty]
    have hsum_bR : ∑ j : Fin k, (b j : ℝ) = (n_i : ℝ) := by exact_mod_cast hsum_b
    have hsum_xb : ∑ j : Fin k, x * (b j : ℝ) = (a_i : ℝ) := by
      rw [← Finset.mul_sum, hsum_bR]; dsimp only [x]; field_simp [hn_pos.ne']
    have hSi_eq_sum : ∑ j : Fin k, (b j : ℝ) * x * (1 - x) = Si := by
      dsimp only [Si]; rw [← hsum_bR, Finset.sum_mul, Finset.sum_mul]
    -- Find mean-matching `α_star ∈ [-2 t μ_i, 2 t μ_i]` via `exists_engine1_alpha_star`!
    have hJle_mem : ∀ j : Fin k, j ∈ J_le := fun j => hJle_all.symm ▸ Finset.mem_univ j
    obtain ⟨α_star, hα_le, hmean_match⟩ := exists_engine1_alpha_star hx0 hx45 ht0 hμ_nn htμ ht1μ
      hτ_nn hsum_xb (fun j _ => hδb_le j (Finset.mem_filter.mp (hJle_mem j)).2)
      (by rw [hSi_eq_sum]; exact hT3_small)
      (fun j hbj1 => hmkSetup (-(2 * t * μ_i)) (by rw [abs_neg, abs_of_nonneg (by positivity)]) j (hJle_mem j) hbj1)
      (fun j hbj1 => hmkSetup (2 * t * μ_i) (by rw [abs_of_nonneg (by positivity)]) j (hJle_mem j) hbj1)
    have hS_star : ∀ j : Fin k, 1 ≤ b j → Engine1ColSetup (b j) x t h δ_lin α_star R_star M_A μ_i τ_tail :=
      fun j hbj1 => hmkSetup α_star hα_le j (hJle_all.symm ▸ Finset.mem_univ j) hbj1
    -- Step 1: replace `E` by `C0 + A` and apply `cond_sum_tilt_identity` at `α_star`!
    have hstep1 : ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, E j (m j))
        ≤ ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, (C0 j + A j (m j))) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hmb : ∀ j, m j ≤ b j := fun j =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1 j))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ =>
        hunder_E j (hJle_all.symm ▸ Finset.mem_univ j) (m j) (hmb j))) ?_
      unfold multivarHypergeomPMF; positivity
    have hid := cond_sum_tilt_identity b (a := a_i) (by omega) hx0 hx1 (fun j m => C0 j + A j m) α_star
    dsimp only at hid; rw [hsum_b] at hid
    -- Factor `exp(C0 j)` out of `Z_j(α_star)` and identify `tildeP j = tiltedColPMF (b j) x (A j) α_star`!
    have hZ_fac : ∀ j : Fin k,
        ∑ r ∈ range (b j + 1), binomPMF (b j) x r * Real.exp (C0 j + A j r - α_star * (r : ℝ))
          = Real.exp (C0 j) * tiltedColZ (b j) x (A j) α_star := fun j => by
      unfold tiltedColZ; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show C0 j + A j r - α_star * (r : ℝ) = C0 j + (A j r - α_star * (r : ℝ)) by ring, Real.exp_add]; ring
    have htp_eq : ∀ j r,
        binomPMF (b j) x r * Real.exp (C0 j + A j r - α_star * (r : ℝ))
          / (∑ r' ∈ range (b j + 1), binomPMF (b j) x r' * Real.exp (C0 j + A j r' - α_star * (r' : ℝ)))
          = tiltedColPMF (b j) x (A j) α_star r := fun j r => by
      rw [hZ_fac j]
      change binomPMF (b j) x r * Real.exp (C0 j + A j r - α_star * (r : ℝ)) / (Real.exp (C0 j) * tiltedColZ (b j) x (A j) α_star)
        = binomPMF (b j) x r * Real.exp (A j r - α_star * (r : ℝ)) / tiltedColZ (b j) x (A j) α_star
      rw [show C0 j + A j r - α_star * (r : ℝ) = C0 j + (A j r - α_star * (r : ℝ)) by ring, Real.exp_add]
      have hne1 : Real.exp (C0 j) ≠ 0 := (Real.exp_pos _).ne'
      have hne2 : tiltedColZ (b j) x (A j) α_star ≠ 0 := (tiltedColZ_pos (b j) hx0 hx1 (A j) α_star).ne'
      field_simp [hne1, hne2]
    simp_rw [htp_eq, hZ_fac, Finset.prod_mul_distrib, ← Real.exp_sum] at hid
    -- Apply `tiltedColZ_mean_match_le_zero`, `engine1_major_arc_ratio_le`, `engine1_variance_shift_le`!
    have hjensen := tiltedColZ_mean_match_le_zero hx0 hx1 A hmean_match
    have hδ_60 : δ_i ≤ 1 / 60 := by
      have h1 : (100 : ℝ) ≤ Real.sqrt (12 * (ρ : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith only [hρ_ge]
      have h2 : 1 / (80 * Real.sqrt (12 * (ρ : ℝ))) ≤ 1 / 60 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h1]
      exact le_trans hδ_le h2
    have hmaj := engine1_major_arc_ratio_le ha1 han hρ rfl hx45 hsum_b hSi_ge1 ht0 hμ_nn htμ htμ2 ht1μ htμ_sr
      hα_le hτ_nn hδ0 hδ_60
      (fun j => hxb_ρ j (Finset.mem_filter.mp (hJle_mem j)).2)
      (fun j => le_trans (mul_le_mul_of_nonneg_right (hxb_ρ j (Finset.mem_filter.mp (hJle_mem j)).2) (sq_nonneg _)) hδ_quad)
      hT4_small hT5_small hmean_match hS_star
      (fun j => hmkLrtv α_star hα_le j (hJle_all.symm ▸ Finset.mem_univ j))
    dsimp only at hmaj
    have hvs := engine1_variance_shift_le hx0 hx45 ht0 hμ_nn htμ ht1μ hsum_bR hn_pos hsum_xb
      hmean_match hτ_nn hT4_small hS_star
    dsimp only at hvs
    set p_star : Fin k → ℕ → ℝ := fun j => tiltedColPMF (b j) x (A j) α_star
    set μ_star : Fin k → ℝ := fun j => ∑ m ∈ range (b j + 1), p_star j m * (m : ℝ)
    set S_til : ℝ := ∑ j : Fin k, ∑ m ∈ range (b j + 1), p_star j m * ((m : ℝ) - μ_star j) ^ 2
    have hSit_pos : 0 < S_til := by linarith only [hvs.2.1, hSi_pos]
    have hden_pos : 0 < binomPMF n_i x a_i := lt_of_lt_of_le (by positivity) (binomPMF_peak_lower_simple ha1 han).2
    -- Combine into exponential upper bound:
    set errF : ℝ := 10 ^ 8 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si + t * μ_i ^ 2 / Si)
        + 10 ^ 8 * Real.sqrt Si * (T5 + Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
            + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))
    have hratio_exp : (∑ m ∈ slice, ∏ j : Fin k, p_star j (m j)) / binomPMF n_i x a_i
        ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (S_til / Si) + errF) := by
      have h1 : (∑ m ∈ slice, ∏ j : Fin k, p_star j (m j)) / binomPMF n_i x a_i
          ≤ Real.sqrt (Si / S_til) * (1 + errF) := by
        rw [div_le_iff₀ hden_pos]
        have hmaj' : ∑ m ∈ slice, ∏ j : Fin k, p_star j (m j)
            ≤ Real.sqrt (Si / S_til) * binomPMF n_i x a_i * (1 + errF) := by
          refine le_trans hmaj (le_of_eq ?_)
          dsimp only [Si, errF, T5, x]; ring
        linarith only [hmaj', show Real.sqrt (Si / S_til) * binomPMF n_i x a_i * (1 + errF)
            = Real.sqrt (Si / S_til) * (1 + errF) * binomPMF n_i x a_i by ring]
      have hsr_eq : Real.sqrt (Si / S_til) = Real.exp (-(1 / 2 : ℝ) * Real.log (S_til / Si)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hSi_pos hSit_pos)]
        congr 1; rw [Real.log_div hSi_pos.ne' hSit_pos.ne', Real.log_div hSit_pos.ne' hSi_pos.ne']; ring
      have he2 : 1 + errF ≤ Real.exp errF := by linarith only [Real.add_one_le_exp errF]
      rw [Real.exp_add, ← hsr_eq]
      exact le_trans h1 (mul_le_mul_of_nonneg_left he2 (Real.sqrt_nonneg _))
    have hZ0_pos : ∀ j, 0 < tiltedColZ (b j) x (A j) 0 := fun j => tiltedColZ_pos (b j) hx0 hx1 (A j) 0
    have hprod_exp : Real.exp (∑ j : Fin k, C0 j) * (∏ j : Fin k, tiltedColZ (b j) x (A j) 0)
        = Real.exp (∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0))) := by
      rw [Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by rw [Real.exp_add, Real.exp_log (hZ0_pos j)]
    have hstep2 : ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, (C0 j + A j (m j)))
        ≤ Real.exp ((∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0)))
            + (-(1 / 2 : ℝ) * Real.log (S_til / Si) + errF)) := by
      rw [hid, mul_div_assoc]
      have h1 : Real.exp (α_star * (a_i : ℝ)) * (Real.exp (∑ j : Fin k, C0 j) * ∏ j : Fin k, tiltedColZ (b j) x (A j) α_star)
          ≤ Real.exp (∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0))) := by
        rw [← hprod_exp]
        have := mul_le_mul_of_nonneg_left hjensen (Real.exp_pos (∑ j : Fin k, C0 j)).le
        linarith only [this, show Real.exp (α_star * (a_i : ℝ)) * (Real.exp (∑ j : Fin k, C0 j) * ∏ j : Fin k, tiltedColZ (b j) x (A j) α_star)
            = Real.exp (∑ j : Fin k, C0 j) * (Real.exp (α_star * (a_i : ℝ)) * ∏ j : Fin k, tiltedColZ (b j) x (A j) α_star) by ring]
      have hP_nn : 0 ≤ (∑ m ∈ slice, ∏ j : Fin k, p_star j (m j)) / binomPMF n_i x a_i :=
        div_nonneg (Finset.sum_nonneg fun m _ => Finset.prod_nonneg fun j _ => tiltedColPMF_nonneg _ hx0 hx1 _ _ _) hden_pos.le
      rw [Real.exp_add]
      exact mul_le_mul h1 hratio_exp hP_nn (Real.exp_pos _).le
    refine le_trans (le_trans hstep1 hstep2) (Real.exp_le_exp.mpr ?_)
    -- Sum `hunder_mgf` over `j : Fin k`, add `hvs.2.2.2.2`, and cancel `∑ C(b_j, 2)`!
    have hsum_mgf : ∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0))
        ≤ (-ΔΛ_i + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
            + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
            + 2 * δ_lin ^ 2 * x * (1 - x) * (B_eff : ℝ)
            + 350000 * t ^ 3 * (1 + μ_i) * x ^ 2) * (∑ j : Fin k, ((b j).choose 2 : ℝ))
          + 4 * T2 := by
      calc ∑ j : Fin k, (C0 j + Real.log (tiltedColZ (b j) x (A j) 0))
          ≤ ∑ j : Fin k, ((-ΔΛ_i + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
              + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
              + 2 * δ_lin ^ 2 * x * (1 - x) * (B_eff : ℝ)
              + 350000 * t ^ 3 * (1 + μ_i) * x ^ 2) * ((b j).choose 2 : ℝ)
            + 4 * ((b j : ℝ) ^ 2 + 1) * τ_tail) :=
            Finset.sum_le_sum fun j _ => hunder_mgf j (hJle_mem j)
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have h2 : ∑ j : Fin k, 4 * ((b j : ℝ) ^ 2 + 1) * τ_tail = 4 * T2 := by
              dsimp only [T2]; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
            rw [h2]
    have hC2_sum_nonpos :
        (-ΔΛ_i + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
            - (2 * h * x * (1 - x) / (n_i : ℝ))
            + 200000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ))
            + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
            + 2 * δ_lin ^ 2 * x * (1 - x) * (B_eff : ℝ)
            + 350000 * t ^ 3 * (1 + μ_i) * x ^ 2) * (∑ j : Fin k, ((b j).choose 2 : ℝ)) ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)
      have hnn : 0 ≤ t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) := by positivity
      linarith only [hcancel_C2, hnn]
    have hT_absorb : (1000 / Si) * T4 + 4 * T2 ≤ 10 ^ 8 * (Real.sqrt Si * T5) := by
      have h1 : 1000 / Si ≤ 1000 * Real.sqrt Si := by
        rw [div_le_iff₀ hSi_pos]; nlinarith only [hSi_ge1, hSi_sr_ge1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ T4)
      have h3 : 4 * T2 ≤ 8 * (Real.sqrt Si * T5) := by nlinarith only [hT2_le_T5, hT5_nn, hSi_sr_ge1]
      nlinarith only [h2, h3, hT4_le_T5, hT5_nn, hSi_sr_ge1]
    have hvs5 : -(1 / 2 : ℝ) * Real.log (S_til / Si)
        ≤ -(2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j : Fin k, ((b j).choose 2 : ℝ))
          + 200000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * (∑ j : Fin k, ((b j).choose 2 : ℝ))
          + 3000 * t ^ 2 * μ_i ^ 2 + (1000 / Si) * T4 := hvs.2.2.2.2
    have herrF_eq : errF = 10 ^ 8 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si + t * μ_i ^ 2 / Si)
        + 10 ^ 8 * (Real.sqrt Si * T5)
        + 10 ^ 8 * (Real.sqrt Si * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
            + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))) := by
      dsimp only [errF]; ring
    have hΔc_rew : 2 * 10 ^ 8 * Real.sqrt Si * (T5 + Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
          + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))
        = 2 * 10 ^ 8 * (Real.sqrt Si * T5)
          + 2 * 10 ^ 8 * (Real.sqrt Si * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
              + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))) := by ring
    have hM_nn : 0 ≤ Real.sqrt Si * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
        + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)) := by positivity
    linarith only [hsum_mgf, hvs5, hC2_sum_nonpos, hT_absorb, hΔc_ge, herrF_eq, hΔc_rew, hM_nn]
  · -- `J_gt.Nonempty`: split into Case B' (`2 * n_gt < n_i`) and Case A (`n_i ≤ 2 * n_gt`)!
    have hJgt_ne : J_gt.Nonempty := Finset.ne_empty_iff_nonempty.mp hJgt_empty
    -- Common `α = 0` setup: replace `E j` by `C0 j + A j` on `J_le` and keep `E j` on `J_gt`!
    let E' : Fin k → ℕ → ℝ := fun j m => if j ∈ J_le then C0 j + A j m else E j m
    have hE_le' : ∀ j : Fin k, ∀ m ≤ b j, E j m ≤ E' j m := fun j m hmb => by
      dsimp only [E']; split_ifs with hj
      · exact hunder_E j hj m hmb
      · exact le_rfl
    have hstep1 : ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, E j (m j))
        ≤ ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, E' j (m j)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hmb : ∀ j, m j ≤ b j := fun j =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1 j))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ => hE_le' j (m j) (hmb j))) ?_
      unfold multivarHypergeomPMF; positivity
    have hid := cond_sum_tilt_identity b (a := a_i) (by omega) hx0 hx1 E' 0
    dsimp only at hid; rw [zero_mul, Real.exp_zero, one_mul, hsum_b] at hid
    set Z' : Fin k → ℝ := fun j => ∑ r ∈ range (b j + 1), binomPMF (b j) x r * Real.exp (E' j r - 0 * (r : ℝ))
    set p' : Fin k → ℕ → ℝ := fun j r => binomPMF (b j) x r * Real.exp (E' j r - 0 * (r : ℝ)) / Z' j
    have hZ'_pos : ∀ j : Fin k, 0 < Z' j := fun j => by
      dsimp only [Z']
      refine Finset.sum_pos' (fun r _ => by unfold binomPMF; positivity)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by unfold binomPMF; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]; positivity⟩
    have hZ'_Jle : ∀ j ∈ J_le, Real.log (Z' j) = C0 j + Real.log (tiltedColZ (b j) x (A j) 0) := fun j hj => by
      have heq : Z' j = Real.exp (C0 j) * tiltedColZ (b j) x (A j) 0 := by
        dsimp only [Z', E']; simp only [hj, ↓reduceIte, zero_mul, sub_zero]
        unfold tiltedColZ; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by simp only [zero_mul, sub_zero, Real.exp_add]; ring
      rw [heq, Real.log_mul (Real.exp_pos _).ne' (tiltedColZ_pos (b j) hx0 hx1 (A j) 0).ne', Real.log_exp]
    have hp'_Jle : ∀ j ∈ J_le, ∀ r, p' j r = tiltedColPMF (b j) x (A j) 0 r := fun j hj r => by
      have heq : Z' j = Real.exp (C0 j) * tiltedColZ (b j) x (A j) 0 := by
        dsimp only [Z', E']; simp only [hj, ↓reduceIte, zero_mul, sub_zero]
        unfold tiltedColZ; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ => by simp only [zero_mul, sub_zero, Real.exp_add]; ring
      dsimp only [p', E']; simp only [hj, ↓reduceIte, zero_mul, sub_zero]; rw [heq]
      change binomPMF (b j) x r * Real.exp (C0 j + A j r) / (Real.exp (C0 j) * tiltedColZ (b j) x (A j) 0)
        = binomPMF (b j) x r * Real.exp (A j r - 0 * (r : ℝ)) / tiltedColZ (b j) x (A j) 0
      simp only [zero_mul, sub_zero, Real.exp_add]
      have hne1 : Real.exp (C0 j) ≠ 0 := (Real.exp_pos _).ne'
      have hne2 : tiltedColZ (b j) x (A j) 0 ≠ 0 := (tiltedColZ_pos (b j) hx0 hx1 (A j) 0).ne'
      field_simp [hne1, hne2]
    have hZ'_Jgt : ∀ j ∈ J_gt, Real.log (Z' j) ≤ -θ' * (0.5 * (ρ : ℝ) ^ 2)
        ∧ Real.log (Z' j) ≤ -0.038 * (ρ : ℝ) * θ' * x * (b j : ℝ) := fun j hj => by
      have hnot : j ∉ J_le := fun h => Finset.disjoint_left.mp hJ_disj h hj
      have heq : Z' j = ∑ m ∈ range (b j + 1), binomPMF (b j) x m * Real.exp (E j m) := by
        dsimp only [Z', E']; simp only [hnot, ↓reduceIte, zero_mul, sub_zero]
      rw [heq]; exact hover_mgf j hj
    have hp'_nn : ∀ j, ∀ r ∈ range (b j + 1), 0 ≤ p' j r := fun j r _ =>
      div_nonneg (mul_nonneg (by unfold binomPMF; positivity) (Real.exp_pos _).le) (hZ'_pos j).le
    have hp'_sum : ∀ j, ∑ r ∈ range (b j + 1), p' j r = 1 := fun j => by
      dsimp only [p']; rw [← Finset.sum_div, div_self (hZ'_pos j).ne']
    have hprod_Z' : ∏ j : Fin k, Z' j = Real.exp ((∑ j ∈ J_le, Real.log (Z' j)) + ∑ j ∈ J_gt, Real.log (Z' j)) := by
      rw [← Finset.sum_union hJ_disj, hJ_union, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => (Real.exp_log (hZ'_pos j)).symm
    have hsum_Jle_mgf : ∑ j ∈ J_le, Real.log (Z' j)
        ≤ (-ΔΛ_i + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
            + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
            + 2 * δ_lin ^ 2 * x * (1 - x) * (B_eff : ℝ)
            + 350000 * t ^ 3 * (1 + μ_i) * x ^ 2) * (∑ j ∈ J_le, ((b j).choose 2 : ℝ))
          + 4 * T2 := by
      have h1 : ∑ j ∈ J_le, Real.log (Z' j) ≤ ∑ j ∈ J_le,
          ((-ΔΛ_i + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
              + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
              + 2 * δ_lin ^ 2 * x * (1 - x) * (B_eff : ℝ)
              + 350000 * t ^ 3 * (1 + μ_i) * x ^ 2) * ((b j).choose 2 : ℝ)
            + 4 * ((b j : ℝ) ^ 2 + 1) * τ_tail) :=
        Finset.sum_le_sum fun j hj => by rw [hZ'_Jle j hj]; exact hunder_mgf j hj
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at h1
      have hT2_sub : (∑ j ∈ J_le, ((b j : ℝ) ^ 2 + 1)) * τ_tail ≤ T2 :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J_le) fun _ _ _ => by positivity) hτ_nn
      linarith only [h1, hT2_sub]
    have hden_pos : 0 < binomPMF n_i x a_i := lt_of_lt_of_le (by positivity) (binomPMF_peak_lower_simple ha1 han).2
    by_cases hcaseB : 2 * n_gt < n_i
    · -- ================= CASE B' (`0 < n_> < n_i / 2`, `n_≤ > n_i / 2`) =================
      have hn_le_half : (n_i : ℝ) / 2 ≤ (n_le : ℝ) := by
        have hnat : n_i ≤ 2 * n_le := by omega
        have hR : (n_i : ℝ) ≤ 2 * (n_le : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      have hn_le_le : (n_le : ℝ) ≤ (n_i : ℝ) := by exact_mod_cast (show n_le ≤ n_i by omega)
      have hn_le_cast : ∑ j ∈ J_le, (b j : ℝ) = (n_le : ℝ) := by exact_mod_cast (rfl : ∑ j ∈ J_le, b j = n_le)
      have hn_gt_cast : ∑ j ∈ J_gt, (b j : ℝ) = (n_gt : ℝ) := by exact_mod_cast (rfl : ∑ j ∈ J_gt, b j = n_gt)
      set Si_le : ℝ := ∑ j ∈ J_le, (b j : ℝ) * x * (1 - x)
      set Si_til_le : ℝ := ∑ j ∈ J_le, ∑ m ∈ range (b j + 1),
          p' j m * ((m : ℝ) - ∑ r ∈ range (b j + 1), p' j r * (r : ℝ)) ^ 2
      have hSi_le_eq : Si_le = (n_le : ℝ) * x * (1 - x) := by
        dsimp only [Si_le]; rw [← Finset.sum_mul, ← Finset.sum_mul, hn_le_cast]
      have hSi_le_half : Si / 2 ≤ Si_le := by
        rw [hSi_le_eq]; dsimp only [Si]
        have := mul_le_mul_of_nonneg_right hn_le_half (show 0 ≤ x * (1 - x) by positivity); linarith only [this]
      have hSi_le_le : Si_le ≤ Si := by
        rw [hSi_le_eq]; dsimp only [Si]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn_le_le hx0.le) h1x_pos.le
      have hSi_le_pos : 0 < Si_le := by linarith only [hSi_le_half, hSi_pos]
      -- Apply `engine1_caseB_var_shift_le` at `α = 0` on `J_le`!
      have hvsB := engine1_caseB_var_shift_le hx0 hx45 ht0 hμ_nn htμ ht1μ hn_pos
        (by rw [hn_le_cast]; exact hn_le_half) (by rw [hn_le_cast]; exact hn_le_le) hτ_nn hT4_small
        (fun j hj hbj1 => hmkSetup 0 (by rw [abs_zero]; positivity) j hj hbj1)
      dsimp only at hvsB
      have hSi_til_eq : Si_til_le = ∑ j ∈ J_le, ∑ m ∈ range (b j + 1),
          tiltedColPMF (b j) x (A j) 0 m * ((m : ℝ) - ∑ r ∈ range (b j + 1), tiltedColPMF (b j) x (A j) 0 r * (r : ℝ)) ^ 2 := by
        dsimp only [Si_til_le]
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun m _ => ?_
        rw [hp'_Jle j hj m]; congr 3
        exact Finset.sum_congr rfl fun r _ => by rw [hp'_Jle j hj r]
      rw [← hSi_til_eq] at hvsB
      change Si_le / 2 ≤ Si_til_le ∧ Si_til_le ≤ 2 * Si_le
        ∧ -(1 / 2 : ℝ) * Real.log (Si_til_le / Si_le)
            ≤ -(2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J_le, ((b j).choose 2 : ℝ))
              + 400000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J_le, ((b j).choose 2 : ℝ))
              + 8 * t * μ_i + (2000 / Si) * T4 at hvsB
      have hSi_til_pos : 0 < Si_til_le := by linarith only [hvsB.1, hSi_le_pos]
      -- Apply `engine1_caseB_ratio_le` with `J = J_le`!
      have hratioB := engine1_caseB_ratio_le (J := J_le) ha1 han hρ hsum_b
        (fun j hj m hm => by
          rw [hp'_Jle j hj m]
          have h := (hmkLrtv 0 (by rw [abs_zero]; positivity) j hj).1 m hm
          have hx0_eq : x * Real.exp (-0) / (1 - x + x * Real.exp (-0)) = x := by simp
          rw [hx0_eq] at h; exact h.1)
        (fun j hj m hm => by
          rw [hp'_Jle j hj m]
          have h := (hmkLrtv 0 (by rw [abs_zero]; positivity) j hj).1 m hm
          have hx0_eq : x * Real.exp (-0) / (1 - x + x * Real.exp (-0)) = x := by simp
          rw [hx0_eq] at h; exact h.2)
        hp'_nn hp'_sum
        (fun j hj => by
          have h := (hmkLrtv 0 (by rw [abs_zero]; positivity) j hj).2
          have hx0_eq : x * Real.exp (-0) / (1 - x + x * Real.exp (-0)) = x := by simp
          rw [hx0_eq] at h
          have hcongr : ∑ m ∈ range (b j + 1), |p' j m - binomPMF (b j) x m|
              = ∑ m ∈ range (b j + 1), |tiltedColPMF (b j) x (A j) 0 m - binomPMF (b j) x m| :=
            Finset.sum_congr rfl fun m _ => by rw [hp'_Jle j hj m]
          rw [hcongr]; exact h)
        (fun j hj => by
          have := hxb_ρ j (Finset.mem_filter.mp hj).2
          linarith only [this, (by positivity : (0 : ℝ) ≤ (ρ : ℝ))])
        (by rw [← hSi_eq_a]; exact hSi_le_half)
        hδ0 hδ_le
        (by
          have h1 : 500 * (ρ : ℝ) * Si_le * δ_i ^ 4 ≤ 500 * (ρ : ℝ) * Si * δ_i ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSi_le_le (by positivity)) (by positivity)
          rw [hSi_eq_a] at h1; exact le_trans h1 hδ_quartic)
      dsimp only at hratioB
      rw [← hSi_eq_a] at hratioB
      -- Bound `∑_{J_gt} log Z' j ≤ -0.25 θ' ρ^2 - 0.019 ρ θ' x n_gt`!
      have hJgt_sum : ∑ j ∈ J_gt, Real.log (Z' j) ≤ -0.25 * θ' * (ρ : ℝ) ^ 2 - 0.019 * (ρ : ℝ) * θ' * x * (n_gt : ℝ) := by
        obtain ⟨j₀, hj₀⟩ := hJgt_ne
        rw [← Finset.add_sum_erase _ _ hj₀]
        have hj₀_bd : Real.log (Z' j₀) ≤ -0.25 * θ' * (ρ : ℝ) ^ 2 - 0.019 * (ρ : ℝ) * θ' * x * (b j₀ : ℝ) := by
          have h1 := (hZ'_Jgt j₀ hj₀).1
          have h2 := (hZ'_Jgt j₀ hj₀).2
          linarith only [h1, h2]
        have hrest_bd : ∑ j ∈ J_gt.erase j₀, Real.log (Z' j)
            ≤ ∑ j ∈ J_gt.erase j₀, (-0.019 * (ρ : ℝ) * θ' * x * (b j : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h2 := (hZ'_Jgt j (Finset.mem_of_mem_erase hj)).2
          have hnn : 0 ≤ (ρ : ℝ) * θ' * x * (b j : ℝ) := by positivity
          linarith only [h2, hnn]
        have hsum_er : (b j₀ : ℝ) + ∑ j ∈ J_gt.erase j₀, (b j : ℝ) = (n_gt : ℝ) := by
          rw [Finset.add_sum_erase J_gt (fun j => (b j : ℝ)) hj₀, hn_gt_cast]
        rw [← Finset.mul_sum] at hrest_bd
        have hcomb : -0.019 * (ρ : ℝ) * θ' * x * (b j₀ : ℝ) + -0.019 * (ρ : ℝ) * θ' * x * ∑ j ∈ J_gt.erase j₀, (b j : ℝ)
            = -0.019 * (ρ : ℝ) * θ' * x * (n_gt : ℝ) := by
          rw [← hsum_er]; ring
        linarith only [hj₀_bd, hrest_bd, hcomb]
      -- Turn `hratioB` into a single `Real.exp (...)` bound using `√(Si / Si_til_le) ≥ 1 / 2`!
      set M_tailB : ℝ := Real.exp (-(1 / 400000) * Si * δ_i ^ 2) + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)
      set errB : ℝ := 1 / (12 * (a_i : ℝ)) + 1 / (12 * ((n_i - a_i : ℕ) : ℝ)) + 500000 * (ρ : ℝ) / Si_le
      have hsr_ge_half : (1 / 2 : ℝ) ≤ Real.sqrt (Si / Si_til_le) := by
        have h1 : (1 / 4 : ℝ) ≤ Si / Si_til_le := by
          rw [div_le_div_iff₀ (by norm_num) hSi_til_pos]; linarith only [hvsB.2.1, hSi_le_le, hSi_pos]
        have h2 := Real.sqrt_le_sqrt h1
        rw [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num] at h2; exact h2
      have hratio_exp : (∑ m ∈ slice, ∏ j : Fin k, p' j (m j)) / binomPMF n_i x a_i
          ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (Si_le / Si) - (1 / 2 : ℝ) * Real.log (Si_til_le / Si_le)
              + errB + 6 * Real.sqrt Si * M_tailB) := by
        have hsr_eq : Real.sqrt (Si / Si_til_le)
            = Real.exp (-(1 / 2 : ℝ) * Real.log (Si_le / Si) - (1 / 2 : ℝ) * Real.log (Si_til_le / Si_le)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hSi_pos hSi_til_pos)]
          congr 1
          rw [Real.log_div hSi_pos.ne' hSi_til_pos.ne', Real.log_div hSi_le_pos.ne' hSi_pos.ne',
              Real.log_div hSi_til_pos.ne' hSi_le_pos.ne']; ring
        have hMt_le : 3 * Real.sqrt Si * M_tailB
            ≤ Real.sqrt (Si / Si_til_le) * Real.exp errB * (6 * Real.sqrt Si * M_tailB) := by
          have herr_nn : 0 ≤ errB := by dsimp only [errB]; positivity
          have he1 : 1 ≤ Real.exp errB := Real.one_le_exp herr_nn
          have h1 : 1 / 2 ≤ Real.sqrt (Si / Si_til_le) * Real.exp errB := by nlinarith only [hsr_ge_half, he1]
          have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 6 * Real.sqrt Si * M_tailB by dsimp only [M_tailB]; positivity)
          linarith only [h2]
        have hcomb : Real.sqrt (Si / Si_til_le) * Real.exp errB + 3 * Real.sqrt Si * M_tailB
            ≤ Real.sqrt (Si / Si_til_le) * Real.exp errB * Real.exp (6 * Real.sqrt Si * M_tailB) := by
          have h1 : Real.sqrt (Si / Si_til_le) * Real.exp errB + 3 * Real.sqrt Si * M_tailB
              ≤ Real.sqrt (Si / Si_til_le) * Real.exp errB * (1 + 6 * Real.sqrt Si * M_tailB) := by
            linarith only [hMt_le]
          have h2 : Real.sqrt (Si / Si_til_le) * Real.exp errB * (1 + 6 * Real.sqrt Si * M_tailB)
              ≤ Real.sqrt (Si / Si_til_le) * Real.exp errB * Real.exp (6 * Real.sqrt Si * M_tailB) :=
            mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (6 * Real.sqrt Si * M_tailB)])
              (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
          exact le_trans h1 h2
        refine le_trans hratioB (le_trans hcomb ?_)
        rw [hsr_eq, ← Real.exp_add, ← Real.exp_add]
      -- Assemble and cancel ALL positive terms against `-0.25 θ' ρ^2 - 0.019 ρ θ' x n_gt` + `Δc_i`!
      have hstep2 : ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, E' j (m j))
          ≤ Real.exp (((∑ j ∈ J_le, Real.log (Z' j)) + ∑ j ∈ J_gt, Real.log (Z' j))
              + (-(1 / 2 : ℝ) * Real.log (Si_le / Si) - (1 / 2 : ℝ) * Real.log (Si_til_le / Si_le)
                + errB + 6 * Real.sqrt Si * M_tailB)) := by
        rw [hid, mul_div_assoc]
        change (∏ j : Fin k, Z' j) * ((∑ m ∈ slice, ∏ j : Fin k, p' j (m j)) / binomPMF n_i x a_i) ≤ _
        rw [hprod_Z', Real.exp_add ((∑ j ∈ J_le, Real.log (Z' j)) + ∑ j ∈ J_gt, Real.log (Z' j))]
        exact mul_le_mul_of_nonneg_left hratio_exp (Real.exp_pos _).le
      refine le_trans (le_trans hstep1 hstep2) (Real.exp_le_exp.mpr ?_)
      -- Bound `-(1/2) log (Si_le / Si) ≤ n_gt / n_i ≤ 0.019 ρ θ' x n_gt`!
      have hlog_nle : -(1 / 2 : ℝ) * Real.log (Si_le / Si) ≤ (n_gt : ℝ) / (n_i : ℝ) := by
        have hrat : Si_le / Si = 1 - (n_gt : ℝ) / (n_i : ℝ) := by
          rw [hSi_le_eq]; dsimp only [Si]
          have hcast : (n_le : ℝ) + (n_gt : ℝ) = (n_i : ℝ) := by exact_mod_cast hn_split
          field_simp [hn_pos.ne', hx0.ne', h1x_pos.ne']; linarith only [hcast]
        rw [hrat]
        have hu12 : (n_gt : ℝ) / (n_i : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hn_pos]; have hR : 2 * (n_gt : ℝ) ≤ (n_i : ℝ) := by exact_mod_cast hcaseB.le
          linarith only [hR]
        exact neg_half_log_one_sub_le (by positivity) hu12
      have hngt_cancel : (n_gt : ℝ) / (n_i : ℝ) - 0.019 * (ρ : ℝ) * θ' * x * (n_gt : ℝ) ≤ 0 := by
        have hrew : 0.019 * (ρ : ℝ) * θ' * x * (n_gt : ℝ) = (0.019 * (ρ : ℝ) * θ' * (a_i : ℝ)) * ((n_gt : ℝ) / (n_i : ℝ)) := by
          dsimp only [x]; ring
        rw [hrew]
        have hnn : 0 ≤ (n_gt : ℝ) / (n_i : ℝ) := by positivity
        nlinarith only [hρθa, hnn]
      -- Bound `8 t μ_i + errB ≤ 0.25 θ' ρ^2`!
      have herrB_le : errB ≤ 1000001 * (ρ : ℝ) / Si := by
        dsimp only [errB]
        have h1 : 1 / (12 * (a_i : ℝ)) ≤ 1 / (12 * Si) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; rw [hSi_eq_a]; nlinarith only [ha_pos, hx0]
        have h2 : 1 / (12 * ((n_i - a_i : ℕ) : ℝ)) ≤ 1 / (12 * Si) := by
          have hna : ((n_i - a_i : ℕ) : ℝ) = (n1 : ℝ) := by exact_mod_cast (show n_i - a_i = n1 by omega)
          rw [hna, div_le_div_iff₀ (by positivity) (by positivity)]
          have hSi_n1 : Si = (n1 : ℝ) * x := by rw [hSi_eq_a, h1x_eq]; dsimp only [x]; field_simp [hn_pos.ne']
          rw [hSi_n1]; nlinarith only [hn1_pos, hx1]
        have h3 : 500000 * (ρ : ℝ) / Si_le ≤ 1000000 * (ρ : ℝ) / Si := by
          rw [div_le_div_iff₀ hSi_le_pos hSi_pos]; nlinarith only [hSi_le_half, hρ_pos]
        have h4 : 1 / (12 * Si) + 1 / (12 * Si) ≤ (ρ : ℝ) / Si := by
          rw [show 1 / (12 * Si) + 1 / (12 * Si) = (1 / 6 : ℝ) / Si by field_simp [hSi_pos.ne']; ring]
          exact div_le_div_of_nonneg_right (by linarith only [hρ_ge]) hSi_pos.le
        linarith only [h1, h2, h3, h4, show 1000000 * (ρ : ℝ) / Si + (ρ : ℝ) / Si = 1000001 * (ρ : ℝ) / Si by ring]
      have h8tμ : 8 * t * μ_i ≤ 0.15 * θ' * (ρ : ℝ) ^ 2 := by
        have h1 : 8 * t * μ_i ≤ 104 * θ' * (ρ : ℝ) := by nlinarith only [hμ_hi, ht0, hθ'_ge, hμ_nn]
        have hρ_sq : 104 * (ρ : ℝ) ≤ 0.15 * (ρ : ℝ) ^ 2 := by nlinarith only [hρ_ge]
        have h2 := mul_le_mul_of_nonneg_left hρ_sq hθ'_pos.le
        linarith only [h1, h2, show θ' * (104 * (ρ : ℝ)) = 104 * θ' * (ρ : ℝ) by ring,
          show θ' * (0.15 * (ρ : ℝ) ^ 2) = 0.15 * θ' * (ρ : ℝ) ^ 2 by ring]
      have hB_crush : 8 * t * μ_i + errB - 0.25 * θ' * (ρ : ℝ) ^ 2 ≤ 0 := by
        rw [← hSi_eq_a] at hcaseB_dom
        linarith only [h8tμ, herrB_le, hcaseB_dom]
      -- Absorb `6 √Si * M_tailB + (2000 / Si) * T4 + 4 * T2 ≤ Δc_i`!
      have hMt_le_Δc : 6 * Real.sqrt Si * M_tailB + (2000 / Si) * T4 + 4 * T2 ≤ Δc_i := by
        have hM_le : M_tailB ≤ Real.exp (-(1 / 800000) * Si * δ_i ^ 2)
            + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si) := by
          dsimp only [M_tailB]
          have h1 : Real.exp (-(1 / 400000) * Si * δ_i ^ 2) ≤ Real.exp (-(1 / 800000) * Si * δ_i ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith only [hSi_pos, sq_nonneg δ_i])
          linarith only [h1]
        have hT_le : (2000 / Si) * T4 + 4 * T2 ≤ 2 * 10 ^ 8 * Real.sqrt Si * T5 := by
          have h1 : 2000 / Si ≤ 2000 * Real.sqrt Si := by rw [div_le_iff₀ hSi_pos]; nlinarith only [hSi_ge1, hSi_sr_ge1]
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ T4)
          have h3 : 4 * T2 ≤ 8 * Real.sqrt Si * T5 := by nlinarith only [hT2_le_T5, hT5_nn, hSi_sr_ge1]
          nlinarith only [h2, h3, hT4_le_T5, hT5_nn, hSi_sr_ge1]
        have hm1 := mul_le_mul_of_nonneg_left hM_le (show 0 ≤ 6 * Real.sqrt Si by positivity)
        have hpos1 : 0 ≤ 3000 * t ^ 2 * μ_i ^ 2 + 10 ^ 8 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si + t * μ_i ^ 2 / Si) := by positivity
        have hpos2 : 0 ≤ Real.sqrt Si * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2) + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)) := by positivity
        linarith only [hm1, hT_le, hpos1, hpos2, hΔc_ge]
      have hC2_Jle_nonpos :
          (-ΔΛ_i + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
              - (2 * h * x * (1 - x) / (n_i : ℝ))
              + 400000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ))
              + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
              + 2 * δ_lin ^ 2 * x * (1 - x) * (B_eff : ℝ)
              + 350000 * t ^ 3 * (1 + μ_i) * x ^ 2) * (∑ j ∈ J_le, ((b j).choose 2 : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcancel_C2 (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)
      linarith only [hsum_Jle_mgf, hJgt_sum, hvsB.2.2, hlog_nle, hngt_cancel, hB_crush, hMt_le_Δc, hC2_Jle_nonpos]
    · -- ================= CASE A (`n_> ≥ n_i / 2`, naive `P(∑ Ỹ_j = a_i) ≤ 1`) =================
      push Not at hcaseB
      have hn_gt_half : (n_i : ℝ) / 2 ≤ (n_gt : ℝ) := by
        have hR : (n_i : ℝ) ≤ 2 * (n_gt : ℝ) := by exact_mod_cast hcaseB
        linarith only [hR]
      -- Bound `P(∑ Ỹ_j = a_i) ≤ 1` and `1 / binomPMF n_i x a_i ≤ 3 * √Si`:
      have hP_le1 : ∑ m ∈ slice, ∏ j : Fin k, p' j (m j) ≤ 1 := by
        calc ∑ m ∈ slice, ∏ j : Fin k, p' j (m j)
            ≤ ∑ m ∈ box, ∏ j : Fin k, p' j (m j) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ =>
                Finset.prod_nonneg fun j _ => hp'_nn j (m j) (Fintype.mem_piFinset.mp hm j)
          _ = ∏ j : Fin k, ∑ r ∈ range (b j + 1), p' j r := sum_piFinset_prod_eq_prod_sum _ _
          _ = 1 := by simp_rw [hp'_sum, Finset.prod_const_one]
      have hden_sim := (binomPMF_peak_lower_simple ha1 han).2
      rw [← hSi_eq_a] at hden_sim
      have hratioA : (∑ m ∈ slice, ∏ j : Fin k, p' j (m j)) / binomPMF n_i x a_i ≤ Real.exp (Real.log (3 * Real.sqrt Si)) := by
        rw [Real.exp_log (by positivity)]
        have h1 := div_le_div_of_nonneg_right hP_le1 hden_pos.le
        have h2 := div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < 1 / (3 * Real.sqrt Si)) hden_sim
        have h3 : (1 : ℝ) / (1 / (3 * Real.sqrt Si)) = 3 * Real.sqrt Si := by field_simp [(Real.sqrt_pos.mpr hSi_pos).ne']
        linarith only [h1, h2, h3]
      have hstep2 : ∑ m ∈ slice, multivarHypergeomPMF b a_i m * Real.exp (∑ j : Fin k, E' j (m j))
          ≤ Real.exp (((∑ j ∈ J_le, Real.log (Z' j)) + ∑ j ∈ J_gt, Real.log (Z' j)) + Real.log (3 * Real.sqrt Si)) := by
        rw [hid, mul_div_assoc]
        change (∏ j : Fin k, Z' j) * ((∑ m ∈ slice, ∏ j : Fin k, p' j (m j)) / binomPMF n_i x a_i) ≤ _
        rw [hprod_Z', Real.exp_add ((∑ j ∈ J_le, Real.log (Z' j)) + ∑ j ∈ J_gt, Real.log (Z' j))]
        exact mul_le_mul_of_nonneg_left hratioA (Real.exp_pos _).le
      refine le_trans (le_trans hstep1 hstep2) (Real.exp_le_exp.mpr ?_)
      -- Bound `∑_{J_gt} log Z' j ≤ -0.019 ρ θ' a_i`!
      have hJgt_A : ∑ j ∈ J_gt, Real.log (Z' j) ≤ -0.019 * (ρ : ℝ) * θ' * (a_i : ℝ) := by
        have h1 : ∑ j ∈ J_gt, Real.log (Z' j) ≤ ∑ j ∈ J_gt, (-0.038 * (ρ : ℝ) * θ' * x * (b j : ℝ)) :=
          Finset.sum_le_sum fun j hj => (hZ'_Jgt j hj).2
        rw [← Finset.mul_sum, show ∑ j ∈ J_gt, (b j : ℝ) = (n_gt : ℝ) by exact_mod_cast rfl] at h1
        have h2 : (a_i : ℝ) / 2 ≤ x * (n_gt : ℝ) := by
          have := mul_le_mul_of_nonneg_left hn_gt_half hx0.le
          have hrew : x * ((n_i : ℝ) / 2) = (a_i : ℝ) / 2 := by dsimp only [x]; field_simp [hn_pos.ne']
          linarith only [this, hrew]
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 0.038 * (ρ : ℝ) * θ' by positivity)
        linarith only [h1, h3,
          show 0.038 * (ρ : ℝ) * θ' * ((a_i : ℝ) / 2) = 0.019 * (ρ : ℝ) * θ' * (a_i : ℝ) by ring,
          show -0.038 * (ρ : ℝ) * θ' * x * (n_gt : ℝ) = -(0.038 * (ρ : ℝ) * θ' * (x * (n_gt : ℝ))) by ring]
      -- Bound uncancelled `2 h (x(1-x)/n_i) * ∑_{J_le} C(b_j, 2) ≤ 0.004 ρ θ' a_i`!
      have hJle_uncanc : (2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J_le, ((b j).choose 2 : ℝ))
          ≤ 0.004 * (ρ : ℝ) * θ' * (a_i : ℝ) := by
        have hC2_le : ∑ j ∈ J_le, ((b j).choose 2 : ℝ) ≤ (B' : ℝ) * (n_i : ℝ) / 2 := by
          have h1 : ∑ j ∈ J_le, ((b j).choose 2 : ℝ) ≤ ∑ j ∈ J_le, (B' : ℝ) * (b j : ℝ) / 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [choose_two_cast]
            have hbj : (b j : ℝ) ≤ (B' : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hj).2
            nlinarith only [hbj, (Nat.cast_nonneg (b j) : (0 : ℝ) ≤ b j)]
          have h2 : ∑ j ∈ J_le, (B' : ℝ) * (b j : ℝ) / 2 = (B' : ℝ) * (n_le : ℝ) / 2 := by
            rw [← Finset.sum_div, ← Finset.mul_sum, show ∑ j ∈ J_le, (b j : ℝ) = (n_le : ℝ) by exact_mod_cast rfl]
          have hnle_le : (n_le : ℝ) ≤ (n_i : ℝ) := by exact_mod_cast (show n_le ≤ n_i by omega)
          have h3 : (B' : ℝ) * (n_le : ℝ) / 2 ≤ (B' : ℝ) * (n_i : ℝ) / 2 := by nlinarith only [hnle_le, (Nat.cast_nonneg B' : (0 : ℝ) ≤ B')]
          linarith only [h1, h2, h3]
        have hm := mul_le_mul_of_nonneg_left hC2_le (show 0 ≤ 2 * h * x * (1 - x) / (n_i : ℝ) by positivity)
        have hrew : (2 * h * x * (1 - x) / (n_i : ℝ)) * ((B' : ℝ) * (n_i : ℝ) / 2) = h * (1 - x) * (x * (B' : ℝ)) := by
          field_simp [hn_pos.ne']
        have h1 : h * (1 - x) ≤ 2 * θ' := by
          have : h ≤ 2 * θ' := by linarith only [hh_le, hθ'_ge, ht0]
          nlinarith only [this, hx0, hx1, hh0]
        have h2 : x * (B' : ℝ) ≤ 13 * (ρ : ℝ) := by
          have hB'_lt : (B' : ℝ) ≤ 12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ) + 1 := by
            rw [hB'_eq]; exact (Nat.ceil_lt_add_one (by positivity)).le
          have hs_pos : (0 : ℝ) < (s_max : ℝ) := by linarith only [hs_ge]
          have ha_s : (a_i : ℝ) / (s_max : ℝ) ≤ 1 := by rw [div_le_one hs_pos]; exact_mod_cast ha_hi
          have hn1_n : (n1 : ℝ) / (n_i : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith only [hn_cast, ha_pos]
          have h1 : x * (12 * (ρ : ℝ) * (n1 : ℝ) / (s_max : ℝ)) = 12 * (ρ : ℝ) * ((a_i : ℝ) / (s_max : ℝ)) * ((n1 : ℝ) / (n_i : ℝ)) := by
            dsimp only [x]; field_simp [hn_pos.ne', hs_pos.ne']
          have h2a : 12 * (ρ : ℝ) * ((a_i : ℝ) / (s_max : ℝ)) * ((n1 : ℝ) / (n_i : ℝ)) ≤ 12 * (ρ : ℝ) := by
            have ha := mul_le_mul_of_nonneg_left ha_s (show 0 ≤ 12 * (ρ : ℝ) by positivity)
            have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ (n1 : ℝ) / (n_i : ℝ) by positivity)
            have hc := mul_le_mul_of_nonneg_left hn1_n (show 0 ≤ 12 * (ρ : ℝ) by positivity)
            linarith only [hb, hc]
          have h3a := mul_le_mul_of_nonneg_left hB'_lt hx0.le
          nlinarith only [h3a, h1, h2a, hx1, hρ_ge]
        have h3 : h * (1 - x) * (x * (B' : ℝ)) ≤ 26 * (ρ : ℝ) * θ' := by
          have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith only [this]
        have h4 : 26 * (ρ : ℝ) * θ' ≤ 0.004 * (ρ : ℝ) * θ' * (a_i : ℝ) := by
          have hnn : 0 ≤ (ρ : ℝ) * θ' := by positivity
          nlinarith only [ha_ge, hnn]
        linarith only [hm, hrew, h3, h4]
      have hJle_split : ∑ j ∈ J_le, Real.log (Z' j)
          ≤ (2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J_le, ((b j).choose 2 : ℝ)) + 4 * T2 := by
        have h1 : (-ΔΛ_i + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
              + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
              + 2 * δ_lin ^ 2 * x * (1 - x) * (B_eff : ℝ)
              + 350000 * t ^ 3 * (1 + μ_i) * x ^ 2)
            ≤ 2 * h * x * (1 - x) / (n_i : ℝ) := by
          have hnn : 0 ≤ 400000 * t ^ 2 * (1 + μ_i) * (x * (1 - x) / (n_i : ℝ)) := by positivity
          linarith only [hcancel_C2, hnn]
        have h2 : (-ΔΛ_i + (θ' + γ') * (x * (1 - x) / ((n_i : ℝ) - 1))
              + max 0 (-t * δ_lin + δ_lin ^ 2 / 2) * x ^ 2
              + 2 * δ_lin ^ 2 * x * (1 - x) * (B_eff : ℝ)
              + 350000 * t ^ 3 * (1 + μ_i) * x ^ 2) * (∑ j ∈ J_le, ((b j).choose 2 : ℝ))
            ≤ (2 * h * x * (1 - x) / (n_i : ℝ)) * (∑ j ∈ J_le, ((b j).choose 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun j _ => Nat.cast_nonneg ((b j).choose 2))
        linarith only [hsum_Jle_mgf, h2]
      have hT2_Δc : 4 * T2 ≤ Δc_i := by
        have h1 : 4 * T2 ≤ 8 * (Real.sqrt Si * T5) := by nlinarith only [hT2_le_T5, hT5_nn, hSi_sr_ge1]
        have hpos1 : 0 ≤ 3000 * t ^ 2 * μ_i ^ 2 + 10 ^ 8 * (t * μ_i * (1 + Real.sqrt μ_i) / Real.sqrt Si + t * μ_i ^ 2 / Si) := by positivity
        have hpos2 : 0 ≤ Real.sqrt Si * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2) + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si)) := by positivity
        have hpos3 : 0 ≤ Real.sqrt Si * T5 := by positivity
        linarith only [h1, hpos1, hpos2, hpos3, hΔc_ge,
          show 2 * 10 ^ 8 * Real.sqrt Si * (T5 + Real.exp (-(1 / 800000) * Si * δ_i ^ 2) + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))
              = 2 * 10 ^ 8 * (Real.sqrt Si * T5)
                + 2 * 10 ^ 8 * (Real.sqrt Si * (Real.exp (-(1 / 800000) * Si * δ_i ^ 2) + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * Si))) by ring]
      rw [← hSi_eq_a] at hcaseA_dom
      linarith only [hJle_split, hJle_uncanc, hJgt_A, hcaseA_dom, hT2_Δc]

end ChiGnpE2E
