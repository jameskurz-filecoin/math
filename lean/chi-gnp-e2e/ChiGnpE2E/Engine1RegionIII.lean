module

public import ChiGnpE2E.Engine1RegionII
public import ChiGnpE2E.RegionIIIAndMainEngine2
import Mathlib.Tactic

/-!
# End-to-End Paper 13 — Engine 1 Region III & Sparse Second-Moment Closure

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves the sparse-regime Region III heavy-skeleton / giant-cell second-moment bound
(`R_III ≤ n^{-1/20}`) across `p(n) ∈ [n^{-2/3} (log n)^2, n^{-0.14}]` with cutoff
`ρ_D := engine1Cutoff n ⌊s + t_cap⌋₊`, and combines it with `engine1_regionI_asymptotic`
(`R_I ≤ 1 + 1 / log n`) and `regionII_asymptotic_engine1` (`R_II ≤ n^{-1/20}`) to establish
the unconditional uniform sparse-regime second-moment closure
`E[Y_tame(K + 1)²] / E[Y_tame(K + 1)]² ≤ 1 + 3 / Real.log n` (`engine1_second_moment_asymptotic`).
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Local Combinatorial & Entropy Helpers -/

private lemma exists_coloring_of_profile_e1 {m k : ℕ} (d : Fin k → ℕ) (hd : ∑ c : Fin k, d c = m) :
    ∃ ρ : Fin m → Fin k, ∀ c : Fin k, (colorClassFinset ρ c).card = d c := by
  have hmul := card_maps_with_profile_mul_prod_factorial d hd
  have hpos : 0 < ((Finset.univ : Finset (Fin m → Fin k)).filter
      (fun ρ => ∀ c : Fin k, (colorClassFinset ρ c).card = d c)).card := by
    by_contra h0
    have heq : ((Finset.univ : Finset (Fin m → Fin k)).filter
        (fun ρ => ∀ c : Fin k, (colorClassFinset ρ c).card = d c)).card = 0 := by omega
    rw [heq, zero_mul] at hmul
    exact (Nat.factorial_pos m).ne hmul
  rcases Finset.card_pos.mp hpos with ⟨ρ, hρ⟩
  exact ⟨ρ, (Finset.mem_filter.mp hρ).2⟩

private lemma card_option_profile_mul_factorial_e1 {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (S : Finset α) (H_row : Fin k → ℕ) (hr : ∑ j : Fin k, H_row j ≤ S.card) :
    let F := (Finset.univ : Finset ({v // v ∈ S} → Option (Fin k))).filter (fun f =>
      ∀ j : Fin k, (Finset.univ.filter (fun v : {v // v ∈ S} => f v = some j)).card = H_row j)
    F.card * ((S.card - ∑ j : Fin k, H_row j).factorial * ∏ j : Fin k, (H_row j).factorial)
      = S.card.factorial := by
  intro F
  let eS : Fin S.card ≃ {v // v ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eOpt : Option (Fin k) ≃ Fin (k + 1) :=
    { toFun := fun o => match o with | some j => j.castSucc | none => Fin.last k
      invFun := fun c => if h : c.val < k then some ⟨c.val, h⟩ else none
      left_inv := fun o => by cases o with | none => simp | some j => simp [Fin.castSucc]
      right_inv := fun c => by
        by_cases h : c.val < k
        · simp [h]
        · have hc : c = Fin.last k := by ext; simp only [Fin.val_last]; omega
          simp [hc] }
  let α_prof : Fin (k + 1) → ℕ :=
    fun c => if h : c.val < k then H_row ⟨c.val, h⟩ else S.card - ∑ j : Fin k, H_row j
  have hsum_α : ∑ c : Fin (k + 1), α_prof c = S.card := by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ j : Fin k, α_prof j.castSucc = ∑ j : Fin k, H_row j :=
      Finset.sum_congr rfl fun j _ => by simp [α_prof, j.isLt]
    have hlast : α_prof (Fin.last k) = S.card - ∑ j : Fin k, H_row j := by simp [α_prof]
    rw [hcast, hlast, Nat.add_sub_of_le hr]
  have hprod_α : ∏ c : Fin (k + 1), (α_prof c).factorial
      = (S.card - ∑ j : Fin k, H_row j).factorial * ∏ j : Fin k, (H_row j).factorial := by
    rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · simp [α_prof]
    · exact Finset.prod_congr rfl fun j _ => by simp [α_prof, j.isLt]
  let Φ : ({v // v ∈ S} → Option (Fin k)) ≃ (Fin S.card → Fin (k + 1)) :=
    Equiv.arrowCongr eS.symm eOpt
  have hcard_eq : F.card = ((Finset.univ : Finset (Fin S.card → Fin (k + 1))).filter
      (fun g => ∀ c : Fin (k + 1), (colorClassFinset g c).card = α_prof c)).card := by
    refine Finset.card_bij (fun f _ => Φ f) ?_ (fun _ _ _ _ h => Φ.injective h) ?_
    · intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
      have hcard_c : (colorClassFinset (Φ f) c).card
          = (Finset.univ.filter (fun v : {v // v ∈ S} => f v = eOpt.symm c)).card := by
        unfold colorClassFinset
        refine Finset.card_bij (fun i _ => eS i) ?_ (fun _ _ _ _ h => eS.injective h) ?_
        · intro i hi
          have hfi : eOpt (f (eS i)) = c := by simpa [Φ, Equiv.arrowCongr] using (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eOpt.eq_symm_apply.mpr hfi⟩
        · intro v hv
          refine ⟨eS.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eS.apply_symm_apply v⟩
          have hfv : f v = eOpt.symm c := (Finset.mem_filter.mp hv).2
          simp [Φ, Equiv.arrowCongr, hfv]
      rw [hcard_c]
      by_cases hc : c.val < k
      · have hsym : eOpt.symm c = some ⟨c.val, hc⟩ := by simp [eOpt, hc]
        rw [hsym, hf' ⟨c.val, hc⟩]; simp [α_prof, hc]
      · have hsym : eOpt.symm c = none := by simp [eOpt, hc]
        rw [hsym]; simp only [α_prof, hc, ↓reduceDIte]
        have htot : ∑ o : Option (Fin k), (Finset.univ.filter (fun v : {v // v ∈ S} => f v = o)).card = S.card := by
          have h1 : (Finset.univ : Finset {v // v ∈ S}).card = S.card := Fintype.card_coe S
          rw [← h1]
          exact (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)).symm
        rw [Fintype.sum_option] at htot
        have hsum_some : ∑ j : Fin k, (Finset.univ.filter (fun v : {v // v ∈ S} => f v = some j)).card
            = ∑ j : Fin k, H_row j := Finset.sum_congr rfl fun j _ => hf' j
        omega
    · intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      refine ⟨Φ.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, Φ.apply_symm_apply g⟩
      have hcard_j : (Finset.univ.filter (fun v : {v // v ∈ S} => Φ.symm g v = some j)).card
          = (colorClassFinset g j.castSucc).card := by
        unfold colorClassFinset
        refine Finset.card_bij (fun v _ => eS.symm v) ?_ (fun _ _ _ _ h => eS.symm.injective h) ?_
        · intro v hv
          have hgv : eOpt.symm (g (eS.symm v)) = some j := by
            simpa [Φ, Equiv.arrowCongr] using (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eOpt.symm_apply_eq.mp hgv⟩
        · intro i hi
          refine ⟨eS i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eS.symm_apply_apply i⟩
          have hgi : g i = j.castSucc := (Finset.mem_filter.mp hi).2
          simp [Φ, Equiv.arrowCongr, hgi, eOpt, j.isLt]
      rw [hcard_j, hg' j.castSucc]; simp [α_prof, j.isLt]
  rw [hcard_eq, ← hprod_α]
  exact card_maps_with_profile_mul_prod_factorial α_prof hsum_α

private lemma giant_entropy_le_e1 {a h M : ℝ} (ha : 0 < a) (hh0 : 0 < h) (hha : h ≤ a)
    (hM0 : 0 < M) (hMa : M ≤ a) (hdiff : a - h ≤ M) :
    h * Real.log (a / h) - (a - h) * Real.log ((a - h) / a)
      ≤ M * (Real.log (a / M) + 2) := by
  set ξ : ℝ := a - h
  have hξ_nn : 0 ≤ ξ := by dsimp only [ξ]; linarith only [hha]
  have hA : h * Real.log (a / h) ≤ ξ := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hh0)
    have hmul := mul_le_mul_of_nonneg_left h1 hh0.le
    have hrew : h * (a / h - 1) = ξ := by dsimp only [ξ]; field_simp [ne_of_gt hh0]
    linarith only [hmul, hrew]
  have hB : -(ξ * Real.log (ξ / a)) ≤ M * (Real.log (a / M) + 1) := by
    rcases eq_or_lt_of_le hξ_nn with hξ0 | hξ_pos
    · rw [← hξ0]; simp only [zero_mul, neg_zero]
      have hlog_nn : 0 ≤ Real.log (a / M) := Real.log_nonneg ((one_le_div hM0).mpr hMa)
      nlinarith only [hM0, hlog_nn]
    · have hrew : -(ξ * Real.log (ξ / a)) = ξ * Real.log (a / M) + ξ * Real.log (M / ξ) := by
        rw [Real.log_div (ne_of_gt hξ_pos) (ne_of_gt ha),
            Real.log_div (ne_of_gt ha) (ne_of_gt hM0),
            Real.log_div (ne_of_gt hM0) (ne_of_gt hξ_pos)]
        ring
      rw [hrew]
      have hlog_nn : 0 ≤ Real.log (a / M) := Real.log_nonneg ((one_le_div hM0).mpr hMa)
      have h1 : ξ * Real.log (a / M) ≤ M * Real.log (a / M) :=
        mul_le_mul_of_nonneg_right hdiff hlog_nn
      have h2 : ξ * Real.log (M / ξ) ≤ M := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hM0 hξ_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog hξ_pos.le
        have hcancel : ξ * (M / ξ - 1) = M - ξ := by field_simp [ne_of_gt hξ_pos]
        linarith only [hmul, hcancel, hξ_pos]
      linarith only [h1, h2]
  dsimp only [ξ] at hA hB
  linarith only [hA, hB, hdiff]

private lemma choose_two_add_le (x y : ℕ) : x.choose 2 + y.choose 2 ≤ (x + y).choose 2 := by
  have h1 : 2 * x.choose 2 = x * (x - 1) := by
    rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self x).two_dvd
  have h2 : 2 * y.choose 2 = y * (y - 1) := by
    rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self y).two_dvd
  have h3 : 2 * (x + y).choose 2 = (x + y) * (x + y - 1) := by
    rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (x + y)).two_dvd
  have h4 : x * (x - 1) + y * (y - 1) ≤ (x + y) * (x + y - 1) := by
    rcases x with _ | x
    · simp
    · rcases y with _ | y
      · simp
      · have hxy : (x + 1 + (y + 1) - 1) = x + y + 1 := by omega
        rw [hxy, Nat.add_sub_cancel, Nat.add_sub_cancel]; nlinarith
  omega

private lemma sum_choose_two_le {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℕ) :
    ∑ j ∈ S, (g j).choose 2 ≤ (∑ j ∈ S, g j).choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left ih _) (choose_two_add_le _ _)

/-! ### Part 1: Generalized Heavy-Skeleton Permutation Fiber Decomposition (`r₀ ≥ 1`) -/

/-- Heavy skeleton at arbitrary cutoff `r₀`: retains all overlap cells `≥ r₀` and zeroes out `< r₀`. -/
noncomputable def heavySkeletonAt {n k : ℕ} (r₀ : ℕ) (σ τ : Fin n → Fin k) : Fin k → Fin k → ℕ :=
  fun i j => if r₀ ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0

set_option maxHeartbeats 600000 in
/-- **Generalized Exact Heavy-Skeleton Permutation Fiber Decomposition (`r₀ ≥ 1`):**
Exact analogue of `perm_heavy_skeleton_decomp` at arbitrary cutoff `r₀`, with residual light-table
filter `isRegionI r₀ σ' (fun w => τ' (π' w))` (every residual overlap cell `< r₀`). -/
theorem perm_heavy_skeleton_decomp_r0 {n k r₀ : ℕ} (hr0 : 1 ≤ r₀) (σ τ₀ : Fin n → Fin k)
    (H : Fin k → Fin k → ℕ)
    (hH_row : ∀ i : Fin k, ∑ j : Fin k, H i j ≤ (colorClassFinset σ i).card)
    (hH_col : ∀ j : Fin k, ∑ i : Fin k, H i j ≤ (colorClassFinset τ₀ j).card)
    (σ' τ' : Fin (n - ∑ i : Fin k, ∑ j : Fin k, H i j) → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card = (colorClassFinset σ i).card - ∑ j : Fin k, H i j)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j)
    (f : ℕ → ℝ) (hf_nn : ∀ x : ℕ, 0 ≤ f x) :
    let a : Fin k → ℕ := fun i => (colorClassFinset σ i).card
    let b : Fin k → ℕ := fun j => (colorClassFinset τ₀ j).card
    let r : Fin k → ℕ := fun i => ∑ j : Fin k, H i j
    let c : Fin k → ℕ := fun j => ∑ i : Fin k, H i j
    let h : ℕ := ∑ i : Fin k, ∑ j : Fin k, H i j
    (∑ π : Equiv.Perm (Fin n),
        if heavySkeletonAt r₀ σ (fun v => τ₀ (π v)) = H then
          f (overlapBadEdges σ (fun v => τ₀ (π v)))
        else 0) / (n.factorial : ℝ)
      ≤ (((n - h).factorial : ℝ) / (n.factorial : ℝ))
          * (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - r i).factorial : ℝ)))
          * (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - c j).factorial : ℝ)))
          * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ))
          * ((∑ π' : Equiv.Perm (Fin (n - h)),
                if isRegionI r₀ σ' (fun w => τ' (π' w)) then
                  f (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
                else 0) / ((n - h).factorial : ℝ)) := by
  intro a b r c h
  let ValidFσ : Finset (Fin n → Option (Fin k)) :=
    Finset.univ.filter fun f₁ =>
      ∀ i j : Fin k, (Finset.univ.filter (fun v : Fin n => σ v = i ∧ f₁ v = some j)).card = H i j
  let ValidFτ : Finset (Fin n → Option (Fin k)) :=
    Finset.univ.filter fun f₂ =>
      ∀ i j : Fin k, (Finset.univ.filter (fun w : Fin n => τ₀ w = j ∧ f₂ w = some i)).card = H i j
  have hcard_Fσ : (ValidFσ.card : ℝ)
      = (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - r i).factorial : ℝ)))
          * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ)) := by
    let Fi : ∀ i : Fin k, Finset ({v // v ∈ colorClassFinset σ i} → Option (Fin k)) :=
      fun i => Finset.univ.filter fun g =>
        ∀ j : Fin k, (Finset.univ.filter (fun v : {v // v ∈ colorClassFinset σ i} => g v = some j)).card = H i j
    have hbij : ValidFσ.card = (Fintype.piFinset Fi).card := by
      refine Finset.card_bij (fun f₁ _ i v => f₁ v.1) ?_ ?_ ?_
      · intro f₁ hf₁
        have hf₁' := (Finset.mem_filter.mp hf₁).2
        refine Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        rw [← hf₁' i j]
        refine Finset.card_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro v hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp v.2).2, (Finset.mem_filter.mp hv).2⟩
        · intro v hv
          obtain ⟨_, hv1, hv2⟩ := Finset.mem_filter.mp hv
          exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩, rfl⟩
      · intro f₁ _ f₂ _ heq
        funext v
        exact congrFun (congrFun heq (σ v)) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · intro g hg
        have hg' := Fintype.mem_piFinset.mp hg
        let f₁ : Fin n → Option (Fin k) := fun v =>
          g (σ v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        refine ⟨f₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩, ?_⟩
        · rw [← (Finset.mem_filter.mp (hg' i)).2 j]
          refine Finset.card_bij (fun v hv => ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩⟩)
            ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
          · intro v hv
            obtain ⟨_, hv1, hv2⟩ := Finset.mem_filter.mp hv
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [f₁] at hv2; subst hv1; exact hv2
          · intro v hv
            rcases v with ⟨v, hv'⟩
            have hv1 : σ v = i := (Finset.mem_filter.mp hv').2
            have hv2 : g i ⟨v, hv'⟩ = some j := (Finset.mem_filter.mp hv).2
            refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, ?_⟩, Subtype.ext rfl⟩
            dsimp only [f₁]; subst hv1; exact hv2
        · funext i ⟨v, hv⟩
          have hv1 : σ v = i := (Finset.mem_filter.mp hv).2
          dsimp only [f₁]; subst hv1; rfl
    have hnat_prod : ValidFσ.card * ∏ i : Fin k, ((a i - r i).factorial * ∏ j : Fin k, (H i j).factorial)
        = ∏ i : Fin k, (a i).factorial := by
      rw [hbij, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ =>
        card_option_profile_mul_factorial_e1 (colorClassFinset σ i) (fun j => H i j) (hH_row i)
    have hR : (ValidFσ.card : ℝ) * ∏ i : Fin k, ((((a i - r i).factorial : ℝ)) * ∏ j : Fin k, ((H i j).factorial : ℝ))
        = ∏ i : Fin k, ((a i).factorial : ℝ) := by exact_mod_cast hnat_prod
    have hden_pos : (0 : ℝ) < ∏ i : Fin k, ((((a i - r i).factorial : ℝ)) * ∏ j : Fin k, ((H i j).factorial : ℝ)) :=
      Finset.prod_pos fun i _ => mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
    rw [eq_div_of_mul_eq (ne_of_gt hden_pos) hR, Finset.prod_mul_distrib, Finset.prod_div_distrib]
    have hinv : (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))
        = 1 / (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) := by
      simp [one_div, Finset.prod_inv_distrib]
    rw [hinv]; ring
  have hcard_Fτ : (ValidFτ.card : ℝ)
      = (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - c j).factorial : ℝ)))
          * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ)) := by
    let Fj : ∀ j : Fin k, Finset ({w // w ∈ colorClassFinset τ₀ j} → Option (Fin k)) :=
      fun j => Finset.univ.filter fun g =>
        ∀ i : Fin k, (Finset.univ.filter (fun w : {w // w ∈ colorClassFinset τ₀ j} => g w = some i)).card = H i j
    have hbij : ValidFτ.card = (Fintype.piFinset Fj).card := by
      refine Finset.card_bij (fun f₂ _ j w => f₂ w.1) ?_ ?_ ?_
      · intro f₂ hf₂
        have hf₂' := (Finset.mem_filter.mp hf₂).2
        refine Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        rw [← hf₂' i j]
        refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro w hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp w.2).2, (Finset.mem_filter.mp hw).2⟩
        · intro w hw
          obtain ⟨_, hw1, hw2⟩ := Finset.mem_filter.mp hw
          exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩, rfl⟩
      · intro f₁ _ f₂ _ heq
        funext w
        exact congrFun (congrFun heq (τ₀ w)) ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · intro g hg
        have hg' := Fintype.mem_piFinset.mp hg
        let f₂ : Fin n → Option (Fin k) := fun w =>
          g (τ₀ w) ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        refine ⟨f₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩, ?_⟩
        · rw [← (Finset.mem_filter.mp (hg' j)).2 i]
          refine Finset.card_bij (fun w hw => ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩⟩)
            ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
          · intro w hw
            obtain ⟨_, hw1, hw2⟩ := Finset.mem_filter.mp hw
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [f₂] at hw2; subst hw1; exact hw2
          · intro w hw
            rcases w with ⟨w, hw'⟩
            have hw1 : τ₀ w = j := (Finset.mem_filter.mp hw').2
            have hw2 : g j ⟨w, hw'⟩ = some i := (Finset.mem_filter.mp hw).2
            refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, ?_⟩, Subtype.ext rfl⟩
            dsimp only [f₂]; subst hw1; exact hw2
        · funext j ⟨w, hw⟩
          have hw1 : τ₀ w = j := (Finset.mem_filter.mp hw).2
          dsimp only [f₂]; subst hw1; rfl
    have hnat_prod : ValidFτ.card * ∏ j : Fin k, ((b j - c j).factorial * ∏ i : Fin k, (H i j).factorial)
        = ∏ j : Fin k, (b j).factorial := by
      rw [hbij, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ =>
        card_option_profile_mul_factorial_e1 (colorClassFinset τ₀ j) (fun i => H i j) (hH_col j)
    have hR : (ValidFτ.card : ℝ) * ∏ j : Fin k, ((((b j - c j).factorial : ℝ)) * ∏ i : Fin k, ((H i j).factorial : ℝ))
        = ∏ j : Fin k, ((b j).factorial : ℝ) := by exact_mod_cast hnat_prod
    have hden_pos : (0 : ℝ) < ∏ j : Fin k, ((((b j - c j).factorial : ℝ)) * ∏ i : Fin k, ((H i j).factorial : ℝ)) :=
      Finset.prod_pos fun j _ => mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
    rw [eq_div_of_mul_eq (ne_of_gt hden_pos) hR, Finset.prod_mul_distrib,
        show (∏ j : Fin k, ∏ i : Fin k, ((H i j).factorial : ℝ))
          = (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) from Finset.prod_comm,
        Finset.prod_div_distrib]
    have hinv : (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))
        = 1 / (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) := by
      simp [one_div, Finset.prod_inv_distrib]
    rw [hinv]; ring
  let S_H : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π => heavySkeletonAt r₀ σ (fun v => τ₀ (π v)) = H
  let fσ : Equiv.Perm (Fin n) → (Fin n → Option (Fin k)) := fun π v =>
    if r₀ ≤ overlapMatrix σ (fun u => τ₀ (π u)) (σ v) (τ₀ (π v)) then some (τ₀ (π v)) else none
  let fτ : Equiv.Perm (Fin n) → (Fin n → Option (Fin k)) := fun π w =>
    if r₀ ≤ overlapMatrix σ (fun u => τ₀ (π u)) (σ (π.symm w)) (τ₀ w) then some (σ (π.symm w)) else none
  have hmaps : ∀ π ∈ S_H, (fσ π, fτ π) ∈ ValidFσ ×ˢ ValidFτ := by
    intro π hπ
    have hH_eq : heavySkeletonAt r₀ σ (fun v => τ₀ (π v)) = H := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩⟩
    · have hcell : heavySkeletonAt r₀ σ (fun v => τ₀ (π v)) i j = H i j := congrFun (congrFun hH_eq i) j
      unfold heavySkeletonAt at hcell
      by_cases hge0 : r₀ ≤ overlapMatrix σ (fun u => τ₀ (π u)) i j
      · simp only [hge0, ↓reduceIte] at hcell; rw [← hcell]; unfold overlapMatrix
        congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fσ]
        constructor
        · rintro ⟨rfl, hfv⟩; split_ifs at hfv with hge; exact ⟨rfl, Option.some.inj hfv⟩
        · rintro ⟨rfl, rfl⟩; simp [hge0]
      · simp only [hge0, ↓reduceIte] at hcell; rw [← hcell]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_)
        obtain ⟨_, rfl, hfv⟩ := Finset.mem_filter.mp hv
        dsimp only [fσ] at hfv
        split_ifs at hfv with hge
        have hj := Option.some.inj hfv; subst hj; exact hge0 hge
    · have hcell : heavySkeletonAt r₀ σ (fun v => τ₀ (π v)) i j = H i j := congrFun (congrFun hH_eq i) j
      unfold heavySkeletonAt at hcell
      by_cases hge0 : r₀ ≤ overlapMatrix σ (fun u => τ₀ (π u)) i j
      · simp only [hge0, ↓reduceIte] at hcell; rw [← hcell]; unfold overlapMatrix
        refine Finset.card_bij (fun w _ => π.symm w) ?_ (fun _ _ _ _ h => π.symm.injective h) ?_
        · intro w hw
          obtain ⟨_, hw1, hw2⟩ := Finset.mem_filter.mp hw
          dsimp only [fτ] at hw2
          split_ifs at hw2 with hge
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.some.inj hw2, by simp [hw1]⟩
        · intro v hv
          obtain ⟨_, hv1, hv2⟩ := Finset.mem_filter.mp hv
          refine ⟨π v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, ?_⟩, π.symm_apply_apply v⟩
          dsimp only [fτ]; simp [hv1, hv2, hge0]
      · simp only [hge0, ↓reduceIte] at hcell; rw [← hcell]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
        obtain ⟨_, hw1, hw2⟩ := Finset.mem_filter.mp hw
        dsimp only [fτ] at hw2
        split_ifs at hw2 with hge
        have hi := Option.some.inj hw2; rw [hi, hw1] at hge; exact hge0 hge
  set R_res : ℝ := ∑ π' : Equiv.Perm (Fin (n - h)),
    if isRegionI r₀ σ' (fun w => τ' (π' w)) then
      f (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
    else 0
  have hfiber_le : ∀ p ∈ ValidFσ ×ˢ ValidFτ,
      ∑ π ∈ S_H.filter (fun π => (fσ π, fτ π) = p), f (overlapBadEdges σ (fun v => τ₀ (π v)))
        ≤ (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res := by
    intro ⟨f₁, f₂⟩ hp
    obtain ⟨hf₁, hf₂⟩ := Finset.mem_product.mp hp
    have hf₁' := (Finset.mem_filter.mp hf₁).2
    have hf₂' := (Finset.mem_filter.mp hf₂).2
    let Uij : Fin k × Fin k → Finset (Fin n) := fun q =>
      Finset.univ.filter (fun v => σ v = q.1 ∧ f₁ v = some q.2)
    let Vij : Fin k × Fin k → Finset (Fin n) := fun q =>
      Finset.univ.filter (fun w => τ₀ w = q.2 ∧ f₂ w = some q.1)
    let Ures : Finset (Fin n) := Finset.univ.filter (fun v => f₁ v = none)
    let Vres : Finset (Fin n) := Finset.univ.filter (fun w => f₂ w = none)
    have hUres_i : ∀ i : Fin k, (Ures.filter (fun v => σ v = i)).card = a i - r i := by
      intro i
      have htot : ∑ o : Option (Fin k),
          (Finset.univ.filter (fun v : Fin n => σ v = i ∧ f₁ v = o)).card = a i := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := f₁) (s := colorClassFinset σ i)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        dsimp only [a]; rw [hfib]
        exact Finset.sum_congr rfl fun o _ => by congr 1; ext v; simp [colorClassFinset]
      rw [Fintype.sum_option] at htot
      have hsome : ∑ j : Fin k, (Finset.univ.filter (fun v : Fin n => σ v = i ∧ f₁ v = some j)).card = r i :=
        Finset.sum_congr rfl fun j _ => hf₁' i j
      have hnone : (Ures.filter (fun v => σ v = i)).card
          = (Finset.univ.filter (fun v : Fin n => σ v = i ∧ f₁ v = none)).card := by
        congr 1; ext v; simp [Ures, and_comm]
      rw [hnone]; omega
    have hVres_j : ∀ j : Fin k, (Vres.filter (fun w => τ₀ w = j)).card = b j - c j := by
      intro j
      have htot : ∑ o : Option (Fin k),
          (Finset.univ.filter (fun w : Fin n => τ₀ w = j ∧ f₂ w = o)).card = b j := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := f₂) (s := colorClassFinset τ₀ j)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        dsimp only [b]; rw [hfib]
        exact Finset.sum_congr rfl fun o _ => by congr 1; ext w; simp [colorClassFinset]
      rw [Fintype.sum_option] at htot
      have hsome : ∑ i : Fin k, (Finset.univ.filter (fun w : Fin n => τ₀ w = j ∧ f₂ w = some i)).card = c j :=
        Finset.sum_congr rfl fun i _ => hf₂' i j
      have hnone : (Vres.filter (fun w => τ₀ w = j)).card
          = (Finset.univ.filter (fun w : Fin n => τ₀ w = j ∧ f₂ w = none)).card := by
        congr 1; ext w; simp [Vres, and_comm]
      rw [hnone]; omega
    have heU_ex : ∃ eU : Fin (n - h) ≃ {v // v ∈ Ures}, ∀ x, σ (eU x).1 = σ' x := by
      have hclass : ∀ i : Fin k, Nonempty ({x : Fin (n - h) // σ' x = i} ≃ {v : {v // v ∈ Ures} // σ v.1 = i}) := fun i => by
        refine ⟨Fintype.equivOfCardEq ?_⟩
        have h1 : Fintype.card {x : Fin (n - h) // σ' x = i} = (colorClassFinset σ' i).card := by
          rw [Fintype.card_subtype]; rfl
        have h2 : Fintype.card {v : {v // v ∈ Ures} // σ v.1 = i} = (Ures.filter (fun v => σ v = i)).card := by
          rw [Fintype.card_subtype]
          refine Finset.card_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro v hv; exact Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩
          · intro v hv; obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
            exact ⟨⟨v, hv1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩, rfl⟩
        rw [h1, h2, hσ' i, hUres_i i]
      let gi := fun i => Classical.choice (hclass i)
      refine ⟨((Equiv.sigmaFiberEquiv σ').symm.trans (Equiv.sigmaCongrRight gi)).trans
        (Equiv.sigmaFiberEquiv (fun v : {v // v ∈ Ures} => σ v.1)), fun x => ?_⟩
      exact (gi (σ' x) ⟨x, rfl⟩).2
    have heV_ex : ∃ eV : Fin (n - h) ≃ {w // w ∈ Vres}, ∀ y, τ₀ (eV y).1 = τ' y := by
      have hclass : ∀ j : Fin k, Nonempty ({y : Fin (n - h) // τ' y = j} ≃ {w : {w // w ∈ Vres} // τ₀ w.1 = j}) := fun j => by
        refine ⟨Fintype.equivOfCardEq ?_⟩
        have h1 : Fintype.card {y : Fin (n - h) // τ' y = j} = (colorClassFinset τ' j).card := by
          rw [Fintype.card_subtype]; rfl
        have h2 : Fintype.card {w : {w // w ∈ Vres} // τ₀ w.1 = j} = (Vres.filter (fun w => τ₀ w = j)).card := by
          rw [Fintype.card_subtype]
          refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro w hw; exact Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩
          · intro w hw; obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
            exact ⟨⟨w, hw1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩, rfl⟩
        rw [h1, h2, hτ' j, hVres_j j]
      let gj := fun j => Classical.choice (hclass j)
      refine ⟨((Equiv.sigmaFiberEquiv τ').symm.trans (Equiv.sigmaCongrRight gj)).trans
        (Equiv.sigmaFiberEquiv (fun w : {w // w ∈ Vres} => τ₀ w.1)), fun y => ?_⟩
      exact (gj (τ' y) ⟨y, rfl⟩).2
    rcases heU_ex with ⟨eU, heU⟩
    rcases heV_ex with ⟨eV, heV⟩
    let HeavyBij := ∀ q : Fin k × Fin k, {v // v ∈ Uij q} ≃ {w // w ∈ Vij q}
    have hcard_HeavyBij : (Fintype.card HeavyBij : ℝ) = ∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ) := by
      have hnat : Fintype.card HeavyBij = ∏ i : Fin k, ∏ j : Fin k, (H i j).factorial := by
        rw [Fintype.card_pi, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        have hU : Fintype.card {v // v ∈ Uij (i, j)} = H i j := by rw [Fintype.card_coe]; exact hf₁' i j
        have hV : Fintype.card {w // w ∈ Vij (i, j)} = H i j := by rw [Fintype.card_coe]; exact hf₂' i j
        have heq : {v // v ∈ Uij (i, j)} ≃ {w // w ∈ Vij (i, j)} := Fintype.equivOfCardEq (hU.trans hV.symm)
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) heq.symm), Fintype.card_perm, hU]
      exact_mod_cast hnat
    let Fib := S_H.filter (fun π => (fσ π, fτ π) = (f₁, f₂))
    have hmap_fib : ∀ π ∈ Fib,
        ∃ z : HeavyBij × Equiv.Perm (Fin (n - h)),
          (∀ q : Fin k × Fin k, ∀ v : {v // v ∈ Uij q}, (z.1 q v).1 = π v.1) ∧
          (∀ x : Fin (n - h), (eV (z.2 x)).1 = π (eU x).1) ∧
          isRegionI r₀ σ' (fun w => τ' (z.2 w)) ∧
          overlapBadEdges σ (fun v => τ₀ (π v)) = skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (z.2 w)) := by
      intro π hπ
      obtain ⟨hπS, hfeq⟩ := Finset.mem_filter.mp hπ
      have hH_eq : heavySkeletonAt r₀ σ (fun v => τ₀ (π v)) = H := (Finset.mem_filter.mp hπS).2
      have hf1_eq : fσ π = f₁ := congrArg Prod.fst hfeq
      have hf2_eq : fτ π = f₂ := congrArg Prod.snd hfeq
      have hπ_Ures : ∀ v : Fin n, v ∈ Ures ↔ π v ∈ Vres := fun v => by
        simp only [Ures, Vres, Finset.mem_filter, Finset.mem_univ, true_and, ← hf1_eq, ← hf2_eq, fσ, fτ,
          Equiv.symm_apply_apply]
        split_ifs <;> simp
      have hπ_Uij : ∀ (q : Fin k × Fin k) (v : Fin n), v ∈ Uij q ↔ π v ∈ Vij q := fun q v => by
        simp only [Uij, Vij, Finset.mem_filter, Finset.mem_univ, true_and, ← hf1_eq, ← hf2_eq, fσ, fτ,
          Equiv.symm_apply_apply]
        split_ifs with hge0
        · constructor
          · rintro ⟨h1, h2⟩; exact ⟨Option.some.inj h2, congrArg some h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨Option.some.inj h2, congrArg some h1⟩
        · simp
      let φ : HeavyBij := fun q =>
        { toFun := fun v => ⟨π v.1, (hπ_Uij q v.1).mp v.2⟩
          invFun := fun w => ⟨π.symm w.1, (hπ_Uij q (π.symm w.1)).mpr (by simp [w.2])⟩
          left_inv := fun v => Subtype.ext (π.symm_apply_apply v.1)
          right_inv := fun w => Subtype.ext (π.apply_symm_apply w.1) }
      let π_res : {v // v ∈ Ures} ≃ {w // w ∈ Vres} :=
        { toFun := fun v => ⟨π v.1, (hπ_Ures v.1).mp v.2⟩
          invFun := fun w => ⟨π.symm w.1, (hπ_Ures (π.symm w.1)).mpr (by simp [w.2])⟩
          left_inv := fun v => Subtype.ext (π.symm_apply_apply v.1)
          right_inv := fun w => Subtype.ext (π.apply_symm_apply w.1) }
      let π' : Equiv.Perm (Fin (n - h)) := (eU.trans π_res).trans eV.symm
      have hπ'_act : ∀ x : Fin (n - h), (eV (π' x)).1 = π (eU x).1 := fun x => by
        dsimp only [π', Equiv.trans_apply, π_res]; simp
      have hM_cell : ∀ i j : Fin k,
          overlapMatrix σ' (fun w => τ' (π' w)) i j =
            if r₀ ≤ overlapMatrix σ (fun u => τ₀ (π u)) i j then 0
            else overlapMatrix σ (fun u => τ₀ (π u)) i j := fun i j => by
        unfold overlapMatrix
        have hbij_res : (Finset.univ.filter (fun x : Fin (n - h) => σ' x = i ∧ τ' (π' x) = j)).card
            = (Ures.filter (fun v : Fin n => σ v = i ∧ τ₀ (π v) = j)).card := by
          refine Finset.card_bij (fun x _ => (eU x).1) ?_
            (fun _ _ _ _ h => eU.injective (Subtype.ext h)) ?_
          · intro x hx
            obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨(eU x).2, by rw [heU x, hx1], by rw [← hπ'_act x, heV (π' x), hx2]⟩
          · intro v hv
            obtain ⟨hvU, hv1, hv2⟩ := Finset.mem_filter.mp hv
            refine ⟨eU.symm ⟨v, hvU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
            · rw [← heU]; simpa using hv1
            · rw [← heV, hπ'_act]; simpa using hv2
        rw [hbij_res]
        split_ifs with hge0
        · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_)
          obtain ⟨hvU, hv1, hv2⟩ := Finset.mem_filter.mp hv
          have hnone : fσ π v = none := by rw [hf1_eq]; exact (Finset.mem_filter.mp hvU).2
          dsimp only [fσ] at hnone; rw [hv1, hv2] at hnone
          split_ifs at hnone with hge
          exact hge hge0
        · congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ures, ← hf1_eq, fσ]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; refine ⟨?_, h1, h2⟩; rw [h1, h2]
            split_ifs with hge
            · exact absurd hge hge0
            · rfl
      have hreg : isRegionI r₀ σ' (fun w => τ' (π' w)) := by
        intro i j; rw [hM_cell i j]; split_ifs with hge0 <;> omega
      have hbad : overlapBadEdges σ (fun v => τ₀ (π v))
          = skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)) := by
        unfold overlapBadEdges skeletonBadEdges
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcell : heavySkeletonAt r₀ σ (fun v => τ₀ (π v)) i j = H i j := congrFun (congrFun hH_eq i) j
        unfold heavySkeletonAt at hcell
        rw [hM_cell i j, ← hcell]
        split_ifs <;> simp
      exact ⟨(φ, π'), fun _ _ => rfl, hπ'_act, hreg, hbad⟩
    choose zOf hzOf using hmap_fib
    have hz_inj : ∀ π₁ (h₁ : π₁ ∈ Fib), ∀ π₂ (h₂ : π₂ ∈ Fib), zOf π₁ h₁ = zOf π₂ h₂ → π₁ = π₂ := by
      intro π₁ h₁ π₂ h₂ heq
      ext v
      rcases hfv : f₁ v with _ | j
      · have hvU : v ∈ Ures := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩
        set x := eU.symm ⟨v, hvU⟩
        have h1 := (hzOf π₁ h₁).2.1 x
        have h2 := (hzOf π₂ h₂).2.1 x
        have heU_x : (eU x).1 = v := by simp [x]
        rw [heU_x] at h1 h2
        rw [← h1, ← h2, congrArg Prod.snd heq]
      · have hvU : v ∈ Uij (σ v, j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hfv⟩
        have h1 := (hzOf π₁ h₁).1 (σ v, j) ⟨v, hvU⟩
        have h2 := (hzOf π₂ h₂).1 (σ v, j) ⟨v, hvU⟩
        rw [← h1, ← h2, congrArg Prod.fst heq]
    let target : HeavyBij × Equiv.Perm (Fin (n - h)) → ℝ := fun z =>
      if isRegionI r₀ σ' (fun w => τ' (z.2 w)) then
        f (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (z.2 w)))
      else 0
    have hsum_target : ∑ z : HeavyBij × Equiv.Perm (Fin (n - h)), target z
        = (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res := by
      rw [Fintype.sum_prod_type]
      simp only [target, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard_HeavyBij]
      rfl
    rw [← hsum_target]
    have hrew_fib : ∑ π ∈ Fib, f (overlapBadEdges σ (fun v => τ₀ (π v)))
        = ∑ π ∈ Fib.attach, target (zOf π.1 π.2) := by
      rw [← Finset.sum_attach Fib (fun π => f (overlapBadEdges σ (fun v => τ₀ (π v))))]
      refine Finset.sum_congr rfl fun π _ => ?_
      dsimp only [target]
      rw [ite_eq_left_iff.mpr (fun h => absurd (hzOf π.1 π.2).2.2.1 h), (hzOf π.1 π.2).2.2.2]
    rw [hrew_fib]
    have hinj_att : Function.Injective (fun π : {π // π ∈ Fib} => zOf π.1 π.2) :=
      fun ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ h => Subtype.ext (hz_inj π₁ h₁ π₂ h₂ h)
    calc
      ∑ π ∈ Fib.attach, target (zOf π.1 π.2)
          = ∑ z ∈ Fib.attach.image (fun π => zOf π.1 π.2), target z :=
            (Finset.sum_image (fun a _ b _ h => hinj_att h)).symm
      _ ≤ ∑ z ∈ (Finset.univ : Finset (HeavyBij × Equiv.Perm (Fin (n - h)))), target z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => by
              dsimp only [target]; split_ifs; exact hf_nn _; exact le_rfl
  have hsum_SH : ∑ π : Equiv.Perm (Fin n),
      (if heavySkeletonAt r₀ σ (fun v => τ₀ (π v)) = H then
        f (overlapBadEdges σ (fun v => τ₀ (π v)))
      else 0)
      = ∑ p ∈ ValidFσ ×ˢ ValidFτ, ∑ π ∈ S_H.filter (fun π => (fσ π, fτ π) = p),
          f (overlapBadEdges σ (fun v => τ₀ (π v))) := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hsum_SH]
  have htot_le : (∑ p ∈ ValidFσ ×ˢ ValidFτ, ∑ π ∈ S_H.filter (fun π => (fσ π, fτ π) = p),
        f (overlapBadEdges σ (fun v => τ₀ (π v))))
      ≤ ((ValidFσ.card : ℝ) * (ValidFτ.card : ℝ))
          * ((∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res) := by
    calc
      _ ≤ ∑ _p ∈ ValidFσ ×ˢ ValidFτ, (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res :=
            Finset.sum_le_sum hfiber_le
      _ = ((ValidFσ ×ˢ ValidFτ).card : ℝ)
            * ((∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((ValidFσ.card : ℝ) * (ValidFτ.card : ℝ))
            * ((∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res) := by
            rw [Finset.card_product, Nat.cast_mul]
  have hnfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnhfac_pos : (0 : ℝ) < ((n - h).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hHfac_pos : (0 : ℝ) < ∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcancel_H : (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))
      * (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) = 1 := by
    have hinv : (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))
        = 1 / (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) := by
      simp [one_div, Finset.prod_inv_distrib]
    rw [hinv, one_div_mul_cancel (ne_of_gt hHfac_pos)]
  refine le_trans (div_le_div_of_nonneg_right htot_le hnfac_pos.le) ?_
  rw [hcard_Fσ, hcard_Fτ]
  have hrhs_eq :
      ((∏ i : Fin k, ((a i).factorial : ℝ) / ((a i - r i).factorial : ℝ))
          * (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))
        * ((∏ j : Fin k, ((b j).factorial : ℝ) / ((b j - c j).factorial : ℝ))
          * (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))))
        * ((∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res) / (n.factorial : ℝ)
      = (((n - h).factorial : ℝ) / (n.factorial : ℝ))
          * (∏ i : Fin k, ((a i).factorial : ℝ) / ((a i - r i).factorial : ℝ))
          * (∏ j : Fin k, ((b j).factorial : ℝ) / ((b j - c j).factorial : ℝ))
          * (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))
          * (R_res / ((n - h).factorial : ℝ)) := by
    rw [show ((∏ i : Fin k, ((a i).factorial : ℝ) / ((a i - r i).factorial : ℝ))
          * (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))
        * ((∏ j : Fin k, ((b j).factorial : ℝ) / ((b j - c j).factorial : ℝ))
          * (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))))
        * ((∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)) * R_res)
      = (∏ i : Fin k, ((a i).factorial : ℝ) / ((a i - r i).factorial : ℝ))
        * (∏ j : Fin k, ((b j).factorial : ℝ) / ((b j - c j).factorial : ℝ))
        * (∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))
        * ((∏ i : Fin k, ∏ j : Fin k, (1 : ℝ) / ((H i j).factorial : ℝ))
            * (∏ i : Fin k, ∏ j : Fin k, ((H i j).factorial : ℝ)))
        * R_res by ring, hcancel_H, mul_one]
    field_simp [ne_of_gt hnfac_pos, ne_of_gt hnhfac_pos]
  exact le_of_eq hrhs_eq

/-! ### Part 2: Engine 1 Residual Bounds (`2 * h ≤ n` via Doob-DP, and `2 * h > n` via Direct Pointwise Bound) -/

set_option maxHeartbeats 1200000 in
/-- **Engine 1 Residual Light-Table Bound for `2 * h ≤ n`:**
Applies the global tangent envelope at `c₀ := skeletonBadEdges H`, calls `engine1_dp_single`
on the residual `n' = n - h ≥ n / 2` colorings `(σ', τ')`, and bounds the cancellation error
via a 2-case split (`c₀ ≤ λ` sharp vs `λ < c₀` direct) plus the `λ' - λ` and `θ - q_M` shifts,
yielding `≤ 3 * exp (q_M * c₀ + (1 / 50) * h)`. -/
theorem regionIII_residual_half_bound_engine1 {n M k s_max h : ℕ} {t_cap : ℝ}
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2) (hs_max : 1 ≤ s_max)
    (hh_half : 2 * h ≤ n)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hqs_close : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (htcap_nn : 0 ≤ t_cap) (htcap_sq : t_cap ^ 2 ≤ 2 * ((n : ℝ) / (k : ℝ)))
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / (Real.log (n : ℝ)) ^ 3)
    (hs_max_lo : (n : ℝ) / (k : ℝ) ≤ (s_max : ℝ))
    (hs_max_add : (s_max : ℝ) ≤ (n : ℝ) / (k : ℝ) + t_cap)
    (σ τ₀ : Fin n → Fin k)
    (hσ_tame : ∀ i : Fin k, |((colorClassFinset σ i).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hτ_tame : ∀ j : Fin k, |((colorClassFinset τ₀ j).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (H : Fin k → Fin k → ℕ)
    (hh_eq : h = ∑ i : Fin k, ∑ j : Fin k, H i j)
    (hH_row : ∀ i : Fin k, ∑ j : Fin k, H i j ≤ (colorClassFinset σ i).card)
    (hH_col : ∀ j : Fin k, ∑ i : Fin k, H i j ≤ (colorClassFinset τ₀ j).card)
    (σ' τ' : Fin (n - h) → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card = (colorClassFinset σ i).card - ∑ j : Fin k, H i j)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j) :
    let N := n.choose 2
    let F₁ := (monoEdges σ).card
    let F₂ := (monoEdges τ₀).card
    let p_M : ℝ := (M : ℝ) / (N : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    let ρ := engine1Cutoff n s_max
    (∑ π' : Equiv.Perm (Fin (n - h)),
        if isRegionI ρ σ' (fun w => τ' (π' w)) then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0) / ((n - h).factorial : ℝ)
      ≤ 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ)) := by
  intro N F₁ F₂ p_M q_M ρ
  let n' : ℕ := n - h
  set c₀ : ℕ := skeletonBadEdges H
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hsmax_pos : (0 : ℝ) < (s_max : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hn'_ge_nat : n / 2 ≤ n' := by dsimp only [n']; omega
  have hn'_le_nat : n' ≤ n := Nat.sub_le n h
  have hn'_ge : (n : ℝ) / 2 ≤ (n' : ℝ) := by
    have hnat : n ≤ 2 * n' := by dsimp only [n']; omega
    have hR : (n : ℝ) ≤ 2 * (n' : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by linarith only [hn'_ge, hn_pos]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hN_ge1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by nlinarith only [hN_ge, hnR])
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hn14_sm : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
  have hpM_sm : p_M ≤ 1 / 50000 := by linarith only [hpM_hi, hn14_sm]
  have hqM_ge_p : p_M ≤ q_M := by
    dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_101 : q_M ≤ (101 / 100 : ℝ) * p_M := by
    dsimp only [q_M]
    have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])
    nlinarith only [h1, hpM_pos, hpM_sm]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have ht_s10 : t_cap ≤ (1 / 10 : ℝ) * s := by
    have hlog2 : (100 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
    have hlog3 : (10 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn, hlog2]
    have h1 := (le_div_iff₀ (pow_pos hlogn_pos 3)).mp htcap_s
    nlinarith only [h1, hlog3, htcap_nn]
  have hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [hs_max_add, ht_s10]
  have hs_max_le_n23 : (s_max : ℝ) ≤ 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
    have h1 : s ≤ 3 * Real.log (n : ℝ) / q_M := (le_div_iff₀ hqM_pos).mpr (by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn])
    have h2 : 3 * Real.log (n : ℝ) / q_M ≤ 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans hpM_lo hqM_ge_p)
    have h3 : 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
        = 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      field_simp [hlogn_pos.ne', (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).ne']; ring
    have hpos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by positivity
    linarith only [hs_max_hi, h1, h2, h3, hpos,
      show 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 6 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring,
      show 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 10 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring]
  have hps_le : p_M * (s_max : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have h1 := mul_le_mul hqM_ge_p hs_max_hi hsmax_pos.le hqM_pos.le
    linarith only [h1, (abs_le.mp hqs_close).2, hlogk_le, hlogn]
  have hs_div_n : (s_max : ℝ) / (n : ℝ) ≤ 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hsp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [show 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) * (n : ℝ)
        = 10 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) / Real.log (n : ℝ) by ring, hsp]
    exact hs_max_le_n23
  have hn13_inv : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h2 := pow_le_pow_left₀ (by positivity) hn001 2
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 1 / 3 by norm_num),
      show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
  have hps_sn : p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ)) ≤ 40 / (10 : ℝ) ^ 12 := by
    have h1 := mul_le_mul hps_le hs_div_n (by positivity) (by positivity)
    have h2 : 4 * Real.log (n : ℝ) * (10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
        = 40 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by field_simp [hlogn_pos.ne']; ring
    linarith only [h1, h2, hn13_inv]
  -- Bounds on `F₁`, `F₂`, `c₀`:
  have hF_bound : ∀ ρ₀ : Fin n → Fin k, (∀ c, (colorClassFinset ρ₀ c).card ≤ s_max) →
      ((monoEdges ρ₀).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := fun ρ₀ hρ₀ => by
    rw [card_monoEdges ρ₀]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset ρ₀ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ₀ c
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ₀ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ₀
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
  have hF1_le : (F₁ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound σ hσ_max
  have hF2_le : (F₂ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound τ₀ hτ_max
  have hsmax_n32 : (s_max : ℝ) ≤ (n : ℝ) / 32 := by
    have h1 : (s_max : ℝ) / (n : ℝ) ≤ 1 / 32 := by
      have h10 : 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) ≤ 10 * (1 / (10 : ℝ) ^ 12) / 1 := by
        exact div_le_div₀ (by positivity) (by linarith only [hn13_inv]) zero_lt_one (by linarith only [hlogn])
      linarith only [hs_div_n, h10]
    exact (div_le_iff₀ hn_pos).mp h1 |> fun h => by linarith only [h]
  have hF1_N16 : (F₁ : ℝ) ≤ (N : ℝ) / 16 := by nlinarith only [hF1_le, hsmax_n32, hN_ge, hn_pos]
  have hF2_N16 : (F₂ : ℝ) ≤ (N : ℝ) / 16 := by nlinarith only [hF2_le, hsmax_n32, hN_ge, hn_pos]
  have hM_N16 : (M : ℝ) ≤ (N : ℝ) / 16 := by
    have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hF4_N : 4 * (F₁ + F₂) ≤ N := by
    exact_mod_cast (show ((4 * (F₁ + F₂) : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF1_N16, hF2_N16, hN_pos])
  have hM2_N : 2 * M ≤ N := by
    exact_mod_cast (show ((2 * M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hM_N16, hN_pos])
  have hsumF_le : F₁ + F₂ + M ≤ N := by omega
  have hc₀_le_F1 : c₀ ≤ F₁ := by
    dsimp only [c₀, skeletonBadEdges, F₁]; rw [card_monoEdges σ]
    exact Finset.sum_le_sum fun i _ => le_trans (sum_choose_two_le Finset.univ (fun j => H i j)) (Nat.choose_le_choose 2 (hH_row i))
  have hc₀_le_F2 : c₀ ≤ F₂ := by
    dsimp only [c₀, skeletonBadEdges, F₂]; rw [card_monoEdges τ₀, Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => le_trans (sum_choose_two_le Finset.univ (fun i => H i j)) (Nat.choose_le_choose 2 (hH_col j))
  have hc₀_le_sh : (c₀ : ℝ) ≤ (s_max : ℝ) * (h : ℝ) / 2 := by
    dsimp only [c₀, skeletonBadEdges]; push_cast
    have h1 : ∑ i : Fin k, ∑ j : Fin k, ((H i j).choose 2 : ℝ)
        ≤ ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [choose_two_cast]
      have hHij : (H i j : ℝ) ≤ (s_max : ℝ) := by
        exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_trans (hH_row i) (hσ_max i))
      nlinarith only [hHij, (Nat.cast_nonneg (H i j) : (0 : ℝ) ≤ _)]
    have hsum_h : ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) = (h : ℝ) := by rw [hh_eq]; push_cast; rfl
    calc
      ∑ i : Fin k, ∑ j : Fin k, ((H i j).choose 2 : ℝ)
          ≤ ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) * (s_max : ℝ) / 2 := h1
      _ = (∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ)) * (s_max : ℝ) / 2 := by simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      _ = (s_max : ℝ) * (h : ℝ) / 2 := by rw [hsum_h]; ring
  -- Tangent envelope at `c₀`:
  set M0 : ℕ := N - F₁ - F₂ + c₀ + 1
  set θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ))
  have hM0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M0 : ℝ) := by
    have hcast : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
      dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    linarith only [hcast, hF1_N16, hF2_N16, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
  have hM0_le : (M0 : ℝ) ≤ (N : ℝ) + 1 := by
    have hnat : M0 ≤ N + 1 := by dsimp only [M0]; omega
    exact_mod_cast hnat
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by linarith only [hM0_ge, hN_pos]
  have hM0m_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((M0 - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; linarith only [hM0_ge, hM_N16]
  have hM0m_pos : (0 : ℝ) < ((M0 - M : ℕ) : ℝ) := by linarith only [hM0m_ge, hN_pos]
  have hθ_eq : θ = -Real.log (1 - (M : ℝ) / (M0 : ℝ)) := by
    dsimp only [θ]
    have hrew : 1 - (M : ℝ) / (M0 : ℝ) = ((M0 - M : ℕ) : ℝ) / (M0 : ℝ) := by
      rw [Nat.cast_sub (by omega)]; field_simp [hM0_pos.ne']
    rw [hrew, Real.log_div hM0m_pos.ne' hM0_pos.ne', Real.log_div hM0_pos.ne' hM0m_pos.ne']; ring
  have hθ_lo : (9 / 10 : ℝ) * p_M ≤ θ := by
    have h1 : (M : ℝ) / (M0 : ℝ) ≤ θ := by
      rw [hθ_eq]; linarith only [log_one_sub_le (show (M : ℝ) / (M0 : ℝ) < 1 by rw [div_lt_one hM0_pos]; exact_mod_cast (show M < M0 by omega))]
    have h2 : (9 / 10 : ℝ) * p_M ≤ (M : ℝ) / (M0 : ℝ) := by
      dsimp only [p_M]; rw [show (9 / 10 : ℝ) * ((M : ℝ) / (N : ℝ)) = (9 / 10 : ℝ) * (M : ℝ) / (N : ℝ) by ring,
        div_le_div_iff₀ hN_pos hM0_pos]
      have hN10 : (10 : ℝ) ≤ (N : ℝ) := by nlinarith only [hN_ge, hnR]
      nlinarith only [hM0_le, hN10, (Nat.cast_nonneg M : (0 : ℝ) ≤ _)]
    linarith only [h1, h2]
  have hθ_hi : θ ≤ 2 * p_M := by
    dsimp only [θ]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hM0_pos hM0m_pos)
    have hrew : (M0 : ℝ) / ((M0 - M : ℕ) : ℝ) - 1 = (M : ℝ) / ((M0 - M : ℕ) : ℝ) := by
      have hc : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
      rw [hc]; field_simp [show (M0 : ℝ) - (M : ℝ) ≠ 0 by linarith only [hM0m_pos, hc]]; ring
    have h2 : (M : ℝ) / ((M0 - M : ℕ) : ℝ) ≤ (M : ℝ) / ((1 / 2 : ℝ) * (N : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) hM0m_ge
    linarith only [h1, hrew, h2, show (M : ℝ) / ((1 / 2 : ℝ) * (N : ℝ)) = 2 * p_M by dsimp only [p_M]; ring]
  have hθ_nn : 0 ≤ θ := by linarith only [hθ_lo, hpM_pos]
  -- Step 1: Pointwise tangent envelope + `engine1_dp_single`!
  have hR_pos : 0 < hypergeomOverlapRatio N M F₁ F₂ c₀ := by
    unfold hypergeomOverlapRatio
    have h1 : (0 : ℝ) < (((N - F₁ - F₂ + c₀).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : (0 : ℝ) < ((N.choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : (0 : ℝ) < (((N - F₁).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4 : (0 : ℝ) < (((N - F₂).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  have hstep1 :
      (∑ π' : Equiv.Perm (Fin n'),
          if isRegionI ρ σ' (fun w => τ' (π' w)) then
            hypergeomOverlapRatio N M F₁ F₂ (c₀ + overlapBadEdges σ' (fun w => τ' (π' w)))
          else 0) / (n'.factorial : ℝ)
        ≤ hypergeomOverlapRatio N M F₁ F₂ c₀
            * ((∑ π' : Equiv.Perm (Fin n'),
                  if isRegionI ρ σ' (fun w => τ' (π' w)) then
                    Real.exp (θ * (overlapBadEdges σ' (fun w => τ' (π' w)) : ℝ))
                  else 0) / (n'.factorial : ℝ)) := by
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun π' _ => ?_) (Nat.cast_nonneg _)
    split_ifs
    · have henv := (hypergeom_overlap_global_tangent_envelope (N := N) (m := M) (F₁ := F₁) (F₂ := F₂)
        (by omega) (by omega) c₀ (c₀ + overlapBadEdges σ' (fun w => τ' (π' w)))).2
      refine le_trans henv (le_of_eq ?_)
      dsimp only [θ, M0]; congr 2; push_cast; ring
    · simp only [mul_zero, le_rfl]
  -- Verify `hdef_sum` and `hktop_le` for `engine1_dp_single`!
  have hdef_sum : ∑ i : Fin k, max (0 : ℝ) ((s_max : ℝ) - 2 * t_cap - ((colorClassFinset σ' i).card : ℝ))
      ≤ ((n - n' : ℕ) : ℝ) := by
    have hnn' : n - n' = h := by dsimp only [n']; omega
    rw [hnn']
    calc
      ∑ i : Fin k, max (0 : ℝ) ((s_max : ℝ) - 2 * t_cap - ((colorClassFinset σ' i).card : ℝ))
          ≤ ∑ i : Fin k, ((∑ j : Fin k, H i j : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hσ' i, Nat.cast_sub (hH_row i)]
            refine max_le (Nat.cast_nonneg _) ?_
            linarith only [hs_max_add, (abs_le.mp (hσ_tame i)).1]
      _ = (h : ℝ) := by rw [hh_eq]; push_cast; rfl
  have hktop_le : (((Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ' i).card < s_max)).card : ℝ)
      * ((s_max : ℝ) / 2) ≤ ((n - n' : ℕ) : ℝ) := by
    have hnn' : n - n' = h := by dsimp only [n']; omega
    rw [hnn']
    set Top := (Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ' i).card < s_max)
    calc
      (Top.card : ℝ) * ((s_max : ℝ) / 2)
          = ∑ _i ∈ Top, ((s_max : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Top, ((∑ j : Fin k, H i j : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hlt : 4 * ((colorClassFinset σ' i).card : ℝ) < (s_max : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hi).2
            rw [hσ' i, Nat.cast_sub (hH_row i)] at hlt
            have ha_lo : (9 / 10 : ℝ) * s ≤ ((colorClassFinset σ i).card : ℝ) := by
              linarith only [(abs_le.mp (hσ_tame i)).1, ht_s10]
            have ha_ge : (3 / 4 : ℝ) * (s_max : ℝ) ≤ ((colorClassFinset σ i).card : ℝ) := by
              nlinarith only [ha_lo, hs_max_hi, hs_pos]
            linarith only [hlt, ha_ge]
      _ ≤ ∑ i : Fin k, ((∑ j : Fin k, H i j : ℕ) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ = (h : ℝ) := by rw [hh_eq]; push_cast; rfl
  have hdp := engine1_dp_single (n := n) (n' := n') (k := k) (s_max := s_max) (t := θ) (t_cap := t_cap)
    hn hn'_ge_nat hn'_le_nat hk94 hkn hlogn hn001 hlog2_rpow hk_lo hk_hi
    (by
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by positivity
      linarith only [hθ_lo, hpM_lo, hpos])
    (by linarith only [hθ_hi, hpM_hi, Real.rpow_pos_of_pos hn_pos (-(14 / 100 : ℝ))])
    (by
      have h1 : (89 / 100 : ℝ) * q_M ≤ θ := by nlinarith only [hθ_lo, hqM_101, hpM_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
      have hqs_ge : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by
        linarith only [(abs_le.mp hqs_close).1, hlogk_ge, hlogn]
      linarith only [h2, hqs_ge, hlogn_pos])
    (by
      have h1 := mul_le_mul_of_nonneg_right (le_trans hθ_hi (show 2 * p_M ≤ 2 * q_M by linarith only [hqM_ge_p])) hs_pos.le
      linarith only [h1, (abs_le.mp hqs_close).2, hlogk_le, hlogn])
    hs_max_lo hs_max_hi htcap_nn htcap_sq σ' τ'
    (fun i => by rw [hσ' i]; exact le_trans (Nat.sub_le _ _) (hσ_max i))
    (fun j => by rw [hτ' j]; exact le_trans (Nat.sub_le _ _) (hτ_max j))
    hdef_sum hktop_le
  dsimp only at hdp
  have hnn' : n - n' = h := by dsimp only [n']; omega
  rw [hnn'] at hdp
  -- Step 2: Combine `log R(c₀)` + `(exp θ - 1) * lam'` into `q_M * c₀ + (1 / 50) * h + 1`!
  set lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
  set lam' : ℝ := ((monoEdges σ').card : ℝ) * ((monoEdges τ').card : ℝ) / (n'.choose 2 : ℝ)
  have hlam_le : lam ≤ (s_max : ℝ) ^ 2 := by
    dsimp only [lam]; rw [div_le_iff₀ hN_pos]
    have hmul := mul_le_mul hF1_le hF2_le (Nat.cast_nonneg _) (by positivity)
    nlinarith only [hmul, hN_ge, sq_nonneg (s_max : ℝ)]
  have hM_div_Nm : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 2 * p_M := by
    have hNM : (N : ℝ) / 2 ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N16, hN_pos]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (N : ℝ) / 2) hNM
    linarith only [h1, show (M : ℝ) / ((N : ℝ) / 2) = 2 * p_M by dsimp only [p_M]; ring]
  -- Error 1: `log R(c₀) - θ * c₀ + lam * (exp θ - 1) ≤ 1 / 10 + (1 / 500) * h` (2-case split on `c₀ ≤ lam` vs `lam < c₀`)!
  have hcancel_le : Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀) - θ * (c₀ : ℝ) + lam * (Real.exp θ - 1)
      ≤ 1 / 10 + (1 / 500 : ℝ) * (h : ℝ) := by
    by_cases hclam : (c₀ : ℝ) ≤ lam
    · have hsh := hypergeom_poisson_mgf_cancellation_sharp (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := c₀)
        hN_ge1 hF4_N hM2_N hc₀_le_F1 hc₀_le_F2 hclam
      dsimp only at hsh
      have hF12_div : ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hF1_le, hF2_le, hN_ge, hsmax_pos, hn_pos]
      have hsum_div : ((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) + p_M := by
        have : ((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ) = ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) + p_M := by dsimp only [p_M]; ring
        linarith only [this, hF12_div]
      have hs3 : (s_max : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 1000 / (Real.log (n : ℝ)) ^ 3 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_max_le_n23 3
        have h2 : (10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) ^ 3 = 1000 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by
          rw [div_pow, mul_pow, show (10 : ℝ) ^ 3 = 1000 by norm_num,
            show ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
        rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
        linarith only [h1, h2, show 1000 / (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ 2 = 1000 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 by ring]
      have hterm1 : 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
            * (((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ)) ≤ 1 / 20 := by
        have hcomb : 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
              * (((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ))
            ≤ 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ) + p_M) := by
          have ha := mul_le_mul (show 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) ≤ 80 * p_M by linarith only [hM_div_Nm])
            hlam_le (by dsimp only [lam]; positivity) (by positivity)
          exact mul_le_mul (mul_le_mul ha hF12_div (by positivity) (by positivity)) hsum_div (by positivity) (by positivity)
        have hA : 1280 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) ^ 3 / (n : ℝ) ^ 2) ≤ 1 / 40 := by
          have hm := mul_le_mul (show 1280 * (p_M * (s_max : ℝ)) ≤ 5120 * Real.log (n : ℝ) by linarith only [hps_le])
            hs3 (by positivity) (by positivity)
          have hcan : 5120 * Real.log (n : ℝ) * (1000 / (Real.log (n : ℝ)) ^ 3) = 5120000 / (Real.log (n : ℝ)) ^ 2 := by
            field_simp [hlogn_pos.ne']; ring
          have hdiv : 5120000 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 40 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by norm_num)]; nlinarith only [hlogn]
          linarith only [hm, hcan, hdiv]
        have hB : 320 * (p_M * (s_max : ℝ)) * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) ≤ 1 / 40 := by
          have h1 : 320 * (p_M * (s_max : ℝ)) * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ)))
              ≤ 320 * (4 * Real.log (n : ℝ)) * (40 * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
            have ha := mul_le_mul hps_le hs_div_n (by positivity) (by positivity)
            have h2 : 4 * Real.log (n : ℝ) * (10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
                = 40 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by field_simp [hlogn_pos.ne']; ring
            have hb : p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ)) ≤ 40 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by linarith only [ha, h2]
            exact mul_le_mul (by linarith only [hps_le]) hb (by positivity) (by positivity)
          have hlog_r : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
          have hprod : Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
            have ha := mul_le_mul_of_nonneg_right hlog_r (Real.rpow_pos_of_pos hn_pos (-(1 / 3 : ℝ))).le
            have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
            have hinv : (n : ℝ) ^ (-(1 / 3 - 1 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
              rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
              refine one_div_le_one_div_of_le (by positivity) ?_
              have h2 := pow_le_pow_left₀ (by positivity) hn001 2
              have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
              linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 1 / 3 - 1 / 1000 by norm_num),
                show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
            linarith only [ha, hsp, hinv]
          linarith only [h1, hprod,
            show 320 * (4 * Real.log (n : ℝ)) * (40 * (n : ℝ) ^ (-(1 / 3 : ℝ)))
              = 51200 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) by ring]
        linarith only [hcomb, hA, hB,
          show 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ) + p_M)
            = 1280 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) ^ 3 / (n : ℝ) ^ 2)
              + 320 * (p_M * (s_max : ℝ)) * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) by ring]
      have hterm2 : 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * ((c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ))
          ≤ 1 / 20 + (1 / 500 : ℝ) * (h : ℝ) := by
        have ha : 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam ≤ 8 * p_M * (s_max : ℝ) ^ 2 := by
          have := mul_le_mul (show 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) ≤ 8 * p_M by linarith only [hM_div_Nm])
            hlam_le (by dsimp only [lam]; positivity) (by positivity)
          linarith only [this]
        have hb : (c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ) ≤ 2 * (s_max : ℝ) * (h : ℝ) / (n : ℝ) ^ 2 + 4 / (n : ℝ) ^ 2 := by
          have h1 : (c₀ : ℝ) / (N : ℝ) ≤ (s_max : ℝ) * (h : ℝ) / 2 / ((n : ℝ) ^ 2 / 4) :=
            div_le_div₀ (by positivity) hc₀_le_sh (by positivity) hN_ge
          have h2 : 1 / (N : ℝ) ≤ 1 / ((n : ℝ) ^ 2 / 4) := one_div_le_one_div_of_le (by positivity) hN_ge
          linarith only [h1, h2, show (s_max : ℝ) * (h : ℝ) / 2 / ((n : ℝ) ^ 2 / 4) = 2 * (s_max : ℝ) * (h : ℝ) / (n : ℝ) ^ 2 by ring,
            show (1 : ℝ) / ((n : ℝ) ^ 2 / 4) = 4 / (n : ℝ) ^ 2 by ring]
        have hmul := mul_le_mul ha hb (by positivity) (by positivity)
        have hC1 : 16 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * ((s_max : ℝ) / (n : ℝ)) * (h : ℝ) ≤ (1 / 500 : ℝ) * (h : ℝ) := by
          have hsn1 : (s_max : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith only [hsmax_n32, hn_pos]
          have h1 : 16 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * ((s_max : ℝ) / (n : ℝ)) ≤ 1 / 500 := by
            have ha : 16 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) ≤ 1 / 500 := by linarith only [hps_sn]
            nlinarith only [ha, hsn1, show 0 ≤ p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ)) by positivity]
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg h)
        have hC2 : 32 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) / (n : ℝ)) / (n : ℝ) ≤ 1 / 20 := by
          have h1 : 32 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) / (n : ℝ)) ≤ 32 * (40 / (10 : ℝ) ^ 12) := by
            linarith only [hps_sn, show 32 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) / (n : ℝ))
              = 32 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) by ring]
          have h2 : 32 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) / (n : ℝ)) / (n : ℝ) ≤ 32 * (40 / (10 : ℝ) ^ 12) / 1 :=
            div_le_div₀ (by positivity) h1 zero_lt_one hn_ge1
          linarith only [h2]
        linarith only [hmul, hC1, hC2,
          show 8 * p_M * (s_max : ℝ) ^ 2 * (2 * (s_max : ℝ) * (h : ℝ) / (n : ℝ) ^ 2 + 4 / (n : ℝ) ^ 2)
            = 16 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * ((s_max : ℝ) / (n : ℝ)) * (h : ℝ)
              + 32 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) / (n : ℝ)) / (n : ℝ) by ring]
      linarith only [hsh, hterm1, hterm2]
    · push Not at hclam
      have hcb := hypergeom_poisson_mgf_cancellation_bound (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := c₀)
        hsumF_le hc₀_le_F1 hc₀_le_F2 hM_lt
      dsimp only at hcb
      have hlam_sh : lam ≤ (s_max : ℝ) * (h : ℝ) / 2 := le_trans hclam.le hc₀_le_sh
      have hM_F12 : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))
          ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
        have hNM : (1 / 2 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N16]
        have hden : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ) := by
          have := mul_le_mul hM0m_ge hNM (by positivity) (by positivity); linarith only [this]
        have h1 : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))
            ≤ (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [hF1_le, hF2_le]) (Nat.cast_nonneg M))
            (by positivity) hden
        have h2 : (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2)
            = 4 * p_M * ((n : ℝ) * (s_max : ℝ) / (N : ℝ)) := by dsimp only [p_M]; field_simp [hN_pos.ne']
        have h3 : (n : ℝ) * (s_max : ℝ) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hN_ge, hsmax_pos, hn_pos]
        have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * p_M by positivity)
        linarith only [h1, h2, h4, show 4 * p_M * (4 * (s_max : ℝ) / (n : ℝ)) = 16 * p_M * (s_max : ℝ) / (n : ℝ) by ring]
      have hT1 : lam * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)))
          ≤ (1 / 1000 : ℝ) * (h : ℝ) := by
        have h1 := mul_le_mul hlam_sh hM_F12 (by positivity) (by positivity)
        have h2 : (s_max : ℝ) * (h : ℝ) / 2 * (16 * p_M * (s_max : ℝ) / (n : ℝ))
            = 8 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * (h : ℝ) := by ring
        nlinarith only [h1, h2, hps_sn, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
      have hT2 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
          ≤ (1 / 1000 : ℝ) * (h : ℝ) := by
        have hF1_N : (F₁ : ℝ) / (N : ℝ) ≤ 2 * (s_max : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hF1_le, hN_ge, hsmax_pos, hn_pos]
        have h1 : (F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ) ≤ (2 * (s_max : ℝ) / (n : ℝ)) * ((s_max : ℝ) * (h : ℝ) / 2) := by
          rw [mul_div_right_comm]; exact mul_le_mul hF1_N hc₀_le_sh (Nat.cast_nonneg c₀) (by positivity)
        have h2 := mul_le_mul hM_div_Nm h1 (by positivity) (by positivity)
        have h3 : 2 * p_M * (2 * (s_max : ℝ) / (n : ℝ) * ((s_max : ℝ) * (h : ℝ) / 2))
            = 2 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * (h : ℝ) := by ring
        nlinarith only [h2, h3, hps_sn, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
      linarith only [hcb, hT1, hT2]
  -- Error 2: `(θ - q_M) * c₀ ≤ (1 / 500) * h`!
  have hθ_sub_q : θ - q_M ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
    by_cases hM0_N : M0 ≤ N
    · have h1m_pos : 0 < 1 - p_M := by linarith only [hpM_sm]
      have hrew : θ - q_M = Real.log (((M0 : ℝ) / ((M0 - M : ℕ) : ℝ)) * (1 - p_M)) := by
        dsimp only [θ, q_M]
        rw [Real.log_mul (ne_of_gt (div_pos hM0_pos hM0m_pos)) h1m_pos.ne']; ring
      rw [hrew]
      have hlog := Real.log_le_sub_one_of_pos (mul_pos (div_pos hM0_pos hM0m_pos) h1m_pos)
      have hdiff_id : ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ)) * (1 - p_M) - 1
          = (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ)) := by
        have hc : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
        dsimp only [p_M]; rw [hc]; field_simp [show (M0 : ℝ) - (M : ℝ) ≠ 0 by linarith only [hM0m_pos, hc], hN_pos.ne']; ring
      have hNM0 : (N : ℝ) - (M0 : ℝ) ≤ (F₁ : ℝ) + (F₂ : ℝ) := by
        have hc : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
          dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        linarith only [hc, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
      have h1 : (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ))
          ≤ (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [hNM0, hF1_le, hF2_le]) (Nat.cast_nonneg M))
          (by positivity) (mul_le_mul_of_nonneg_right hM0m_ge hN_pos.le)
      have h2 : (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ))
          = 2 * p_M * ((n : ℝ) * (s_max : ℝ) / (N : ℝ)) := by dsimp only [p_M]; field_simp [hN_pos.ne']
      have h3 : (n : ℝ) * (s_max : ℝ) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hN_ge, hsmax_pos, hn_pos]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * p_M by positivity)
      have h5 : 0 ≤ p_M * (s_max : ℝ) / (n : ℝ) := by positivity
      linarith only [hlog, hdiff_id, h1, h2, h4, h5,
        show 2 * p_M * (4 * (s_max : ℝ) / (n : ℝ)) = 8 * (p_M * (s_max : ℝ) / (n : ℝ)) by ring,
        show 16 * p_M * (s_max : ℝ) / (n : ℝ) = 16 * (p_M * (s_max : ℝ) / (n : ℝ)) by ring]
    · push Not at hM0_N
      have hle : θ ≤ q_M := by
        rw [hθ_eq]; dsimp only [q_M]
        have h1 : (M : ℝ) / (M0 : ℝ) ≤ p_M := by
          dsimp only [p_M]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg M) hN_pos (by exact_mod_cast hM0_N.le)
        have h2 := Real.log_le_log (show 0 < 1 - p_M by linarith only [hpM_sm]) (show 1 - p_M ≤ 1 - (M : ℝ) / (M0 : ℝ) by linarith only [h1])
        linarith only [h2]
      have : 0 ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by positivity
      linarith only [hle, this]
  have hθq_c₀ : (θ - q_M) * (c₀ : ℝ) ≤ (1 / 500 : ℝ) * (h : ℝ) := by
    by_cases hpos : 0 ≤ θ - q_M
    · have h1 := mul_le_mul hθ_sub_q hc₀_le_sh (Nat.cast_nonneg c₀) (by positivity)
      have h2 : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((s_max : ℝ) * (h : ℝ) / 2)
          = 8 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * (h : ℝ) := by ring
      nlinarith only [h1, h2, hps_sn, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
    · push Not at hpos
      have h1 : (θ - q_M) * (c₀ : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpos.le (Nat.cast_nonneg c₀)
      have : (0 : ℝ) ≤ (1 / 500 : ℝ) * (h : ℝ) := by positivity
      linarith only [h1, this]
  -- Error 3: `(lam' - lam) * (exp θ - 1) ≤ 1 / 10 + (1 / 500) * h`!
  have hlam_diff_le : (lam' - lam) * (Real.exp θ - 1) ≤ 1 / 10 + (1 / 500 : ℝ) * (h : ℝ) := by
    have hF_drop : ∀ (ρ₀ : Fin n → Fin k) (ρ' : Fin n' → Fin k) (d : Fin k → ℕ),
        (∀ c, |((colorClassFinset ρ₀ c).card : ℝ) - s| ≤ t_cap) →
        (∀ c, d c ≤ (colorClassFinset ρ₀ c).card) →
        (∑ c : Fin k, d c = h) →
        (∀ c, (colorClassFinset ρ' c).card = (colorClassFinset ρ₀ c).card - d c) →
        ((monoEdges ρ').card : ℝ) / (n' : ℝ) ≤ ((monoEdges ρ₀).card : ℝ) / (n : ℝ) + 2 * (h : ℝ) * (t_cap + 1) / (n : ℝ) := by
      intro ρ₀ ρ' d hρ_tame hd_le hd_sum hρ'_eq
      have hdiff_F : ((monoEdges ρ').card : ℝ) ≤ ((monoEdges ρ₀).card : ℝ) - ((s - t_cap - 1) / 2) * (h : ℝ) := by
        rw [card_monoEdges ρ', card_monoEdges ρ₀]; push_cast
        have hsum_step : ∑ c : Fin k, (((colorClassFinset ρ₀ c).card.choose 2 : ℝ) - ((colorClassFinset ρ' c).card.choose 2 : ℝ))
            ≥ ∑ c : Fin k, ((s - t_cap - 1) / 2) * (d c : ℝ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [hρ'_eq c, choose_two_cast, choose_two_cast, Nat.cast_sub (hd_le c)]
          set a_c : ℝ := ((colorClassFinset ρ₀ c).card : ℝ)
          set d_c : ℝ := (d c : ℝ)
          have hda : d_c ≤ a_c := by dsimp only [d_c, a_c]; exact_mod_cast hd_le c
          have hd_nn : 0 ≤ d_c := Nat.cast_nonneg _
          have ha_lo : s - t_cap ≤ a_c := by linarith only [(abs_le.mp (hρ_tame c)).1]
          have hid : a_c * (a_c - 1) / 2 - (a_c - d_c) * (a_c - d_c - 1) / 2 = d_c * (2 * a_c - d_c - 1) / 2 := by ring
          rw [hid]; nlinarith only [hda, hd_nn, ha_lo]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_step
        have hd_sumR : ∑ c : Fin k, (d c : ℝ) = (h : ℝ) := by exact_mod_cast hd_sum
        rw [hd_sumR] at hsum_step; linarith only [hsum_step]
      have hF_ub : ((monoEdges ρ₀).card : ℝ) ≤ (n : ℝ) * (s + t_cap) / 2 := by
        rw [card_monoEdges ρ₀]; push_cast
        have h1 : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card.choose 2 : ℝ)
            ≤ ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) * (s + t_cap) / 2 := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [choose_two_cast]
          have hc : ((colorClassFinset ρ₀ c).card : ℝ) ≤ s + t_cap := by linarith only [(abs_le.mp (hρ_tame c)).2]
          nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ₀ c).card : (0 : ℝ) ≤ _)]
        have htot : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ₀
        rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
      have hnum : (n : ℝ) * ((monoEdges ρ').card : ℝ) - (n' : ℝ) * ((monoEdges ρ₀).card : ℝ)
          ≤ (n : ℝ) * (h : ℝ) * (t_cap + 1) := by
        have hcast : (n' : ℝ) = (n : ℝ) - (h : ℝ) := Nat.cast_sub (by omega)
        rw [hcast]
        have h1 := mul_le_mul_of_nonneg_left hdiff_F hn_pos.le
        have h2 := mul_le_mul_of_nonneg_left hF_ub (Nat.cast_nonneg h)
        nlinarith only [h1, h2, hn_pos, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
      have hdiv_step : ((monoEdges ρ').card : ℝ) / (n' : ℝ) - ((monoEdges ρ₀).card : ℝ) / (n : ℝ)
          = ((n : ℝ) * ((monoEdges ρ').card : ℝ) - (n' : ℝ) * ((monoEdges ρ₀).card : ℝ)) / ((n : ℝ) * (n' : ℝ)) := by
        field_simp [hn_pos.ne', hn'_pos.ne']
      rw [← sub_le_iff_le_add', hdiv_step]
      refine le_trans (div_le_div_of_nonneg_right hnum (mul_pos hn_pos hn'_pos).le) ?_
      have h2 := div_le_div_of_nonneg_left (show 0 ≤ (n : ℝ) * (h : ℝ) * (t_cap + 1) by positivity)
        (show 0 < (n : ℝ) * ((n : ℝ) / 2) by positivity) (mul_le_mul_of_nonneg_left hn'_ge hn_pos.le)
      have hrw : (n : ℝ) * (h : ℝ) * (t_cap + 1) / ((n : ℝ) * ((n : ℝ) / 2)) = 2 * (h : ℝ) * (t_cap + 1) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith only [h2, hrw]
    have hd1 := hF_drop σ σ' (fun i => ∑ j : Fin k, H i j) hσ_tame hH_row hh_eq.symm hσ'
    have hd2 := hF_drop τ₀ τ' (fun j => ∑ i : Fin k, H i j) hτ_tame hH_col (by rw [Finset.sum_comm]; exact hh_eq.symm) hτ'
    set δ : ℝ := 2 * (h : ℝ) * (t_cap + 1) / (n : ℝ)
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
    have htcap_le_smax : t_cap ≤ (s_max : ℝ) := by linarith only [ht_s10, hs_max_lo, hs_pos]
    have hδ_le : δ ≤ 2 * (s_max : ℝ) := by
      dsimp only [δ]; rw [div_le_iff₀ hn_pos]
      have hh_n : (h : ℝ) ≤ (n : ℝ) / 2 := by
        have hR : 2 * (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh_half
        linarith only [hR]
      have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
      nlinarith only [hh_n, htcap_le_smax, hs1, hn_pos]
    have hFn1 : (F₁ : ℝ) / (n : ℝ) ≤ (s_max : ℝ) / 2 := by rw [div_le_iff₀ hn_pos]; linarith only [hF1_le]
    have hFn2 : (F₂ : ℝ) / (n : ℝ) ≤ (s_max : ℝ) / 2 := by rw [div_le_iff₀ hn_pos]; linarith only [hF2_le]
    have hprod_n : (((monoEdges σ').card : ℝ) / (n' : ℝ)) * (((monoEdges τ').card : ℝ) / (n' : ℝ))
        ≤ ((F₁ : ℝ) / (n : ℝ)) * ((F₂ : ℝ) / (n : ℝ)) + 3 * (s_max : ℝ) * δ := by
      have hmul := mul_le_mul hd1 hd2 (div_nonneg (Nat.cast_nonneg _) hn'_pos.le) (by positivity)
      nlinarith only [hmul, hFn1, hFn2, hδ_nn, hδ_le]
    have hlam'_bound : lam' ≤ lam + 8 * (s_max : ℝ) * δ + 4 * (s_max : ℝ) ^ 2 / (n : ℝ) := by
      have hn'm1_pos : (0 : ℝ) < (n' : ℝ) - 1 := by linarith only [hn'_ge, hnR]
      have hlam'_eq : lam' = (2 * (n' : ℝ) / ((n' : ℝ) - 1)) * ((((monoEdges σ').card : ℝ) / (n' : ℝ)) * (((monoEdges τ').card : ℝ) / (n' : ℝ))) := by
        dsimp only [lam']; rw [choose_two_cast]; field_simp [hn'_pos.ne', hn'm1_pos.ne']
      have hlam_ge : 2 * (((F₁ : ℝ) / (n : ℝ)) * ((F₂ : ℝ) / (n : ℝ))) ≤ lam := by
        dsimp only [lam]; rw [choose_two_cast]
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hnR]
        rw [le_div_iff₀ (by positivity)]
        have hrew : 2 * ((F₁ : ℝ) / (n : ℝ) * ((F₂ : ℝ) / (n : ℝ))) * ((n : ℝ) * ((n : ℝ) - 1) / 2)
            = (F₁ : ℝ) * (F₂ : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) := by field_simp [hn_pos.ne']
        rw [hrew]
        have hle1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
        nlinarith only [hle1, mul_nonneg (Nat.cast_nonneg F₁ : (0 : ℝ) ≤ _) (Nat.cast_nonneg F₂ : (0 : ℝ) ≤ _)]
      have hfac_n' : 2 * (n' : ℝ) / ((n' : ℝ) - 1) ≤ 2 + 6 / (n : ℝ) := by
        rw [div_le_iff₀ hn'm1_pos]
        have h1 : (n : ℝ) / 3 ≤ (n' : ℝ) - 1 := by linarith only [hn'_ge, hnR]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 / (n : ℝ) by positivity)
        have h3 : 6 / (n : ℝ) * ((n : ℝ) / 3) = 2 := by field_simp [hn_pos.ne']; ring
        linarith only [h2, h3]
      have hfac_le3 : 2 * (n' : ℝ) / ((n' : ℝ) - 1) ≤ 25 / 10 := by
        have : 6 / (n : ℝ) ≤ 5 / 10 := by rw [div_le_iff₀ hn_pos]; linarith only [hnR]
        linarith only [hfac_n', this]
      have hprod_le_s2 : ((F₁ : ℝ) / (n : ℝ)) * ((F₂ : ℝ) / (n : ℝ)) ≤ (s_max : ℝ) ^ 2 / 4 := by
        have := mul_le_mul hFn1 hFn2 (div_nonneg (Nat.cast_nonneg _) hn_pos.le) (by positivity)
        linarith only [this]
      rw [hlam'_eq]
      have h1 := mul_le_mul_of_nonneg_left hprod_n (show 0 ≤ 2 * (n' : ℝ) / ((n' : ℝ) - 1) by positivity)
      rw [mul_add] at h1
      have h2 := mul_le_mul_of_nonneg_right hfac_n' (mul_nonneg (div_nonneg (Nat.cast_nonneg F₁) hn_pos.le) (div_nonneg (Nat.cast_nonneg F₂) hn_pos.le))
      rw [add_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right hfac_le3 (show 0 ≤ 3 * (s_max : ℝ) * δ by positivity)
      have h4 := mul_le_mul_of_nonneg_left hprod_le_s2 (show 0 ≤ 6 / (n : ℝ) by positivity)
      linarith only [h1, h2, h3, h4, hlam_ge, show (6 / (n : ℝ)) * ((s_max : ℝ) ^ 2 / 4) = (3 / 2) * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring,
        show 4 * (s_max : ℝ) ^ 2 / (n : ℝ) = 4 * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring,
        show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity, show (0 : ℝ) ≤ (s_max : ℝ) * δ by positivity]
    have hθ_sm : θ ≤ 1 / 10000 := by linarith only [hθ_hi, hpM_sm]
    have hexp_sub : Real.exp θ - 1 ≤ 4 * p_M := by
      have hq := exp_quad_upper_on_interval (u := θ) (by linarith only [hθ_sm])
      nlinarith only [hq, hθ_nn, hθ_sm, hθ_hi]
    have hexp_nn : 0 ≤ Real.exp θ - 1 := by linarith only [Real.add_one_le_exp θ, hθ_nn]
    have hmul := mul_le_mul_of_nonneg_right (show lam' - lam ≤ 8 * (s_max : ℝ) * δ + 4 * (s_max : ℝ) ^ 2 / (n : ℝ) by linarith only [hlam'_bound]) hexp_nn
    have hmul2 := mul_le_mul_of_nonneg_left hexp_sub (show 0 ≤ 8 * (s_max : ℝ) * δ + 4 * (s_max : ℝ) ^ 2 / (n : ℝ) by positivity)
    have htermA : 4 * p_M * (4 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / 10 := by
      linarith only [hps_sn, show 4 * p_M * (4 * (s_max : ℝ) ^ 2 / (n : ℝ))
        = 16 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) by ring]
    have htermB : 4 * p_M * (8 * (s_max : ℝ) * δ) ≤ (1 / 500 : ℝ) * (h : ℝ) := by
      have ht1 : t_cap + 1 ≤ 2 * (s_max : ℝ) := by
        have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
        linarith only [htcap_le_smax, hs1]
      have h1 : 4 * p_M * (8 * (s_max : ℝ) * δ) = 64 * (p_M * (s_max : ℝ)) * ((t_cap + 1) / (n : ℝ)) * (h : ℝ) := by
        dsimp only [δ]; ring
      have h2 : 64 * (p_M * (s_max : ℝ)) * ((t_cap + 1) / (n : ℝ))
          ≤ 128 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) := by
        have hdiv := div_le_div_of_nonneg_right ht1 hn_pos.le
        have hm := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 64 * (p_M * (s_max : ℝ)) by positivity)
        linarith only [hm, show 64 * (p_M * (s_max : ℝ)) * (2 * (s_max : ℝ) / (n : ℝ))
          = 128 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) by ring]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith only [h2, hps_sn]) (Nat.cast_nonneg h)
    nlinarith only [hmul, hmul2, htermA, htermB]
  -- Final assembly: `R(c₀) * exp ((exp θ - 1) * lam' + (1/100)*h + (1/8)*n^{-1/20}) ≤ 3 * exp (q_M * c₀ + (1/50)*h)`!
  have hn20_le : (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 8 := by
    have hle1 : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
      exact Real.one_le_rpow hn_ge1 (by norm_num)
    linarith only [hle1]
  have hprod_le : hypergeomOverlapRatio N M F₁ F₂ c₀
      * Real.exp ((Real.exp θ - 1) * lam' + (1 / 100 : ℝ) * (h : ℝ) + (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)))
      ≤ 3 * Real.exp (q_M * (c₀ : ℝ) + (1 / 50 : ℝ) * (h : ℝ)) := by
    rw [← Real.exp_log hR_pos, ← Real.exp_add]
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hexp_le : Real.exp (Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀)
          + ((Real.exp θ - 1) * lam' + (1 / 100 : ℝ) * (h : ℝ) + (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))))
        ≤ Real.exp (1 + (q_M * (c₀ : ℝ) + (1 / 50 : ℝ) * (h : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hdecomp : Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀) + (Real.exp θ - 1) * lam'
          = q_M * (c₀ : ℝ)
            + (Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀) - θ * (c₀ : ℝ) + lam * (Real.exp θ - 1))
            + (θ - q_M) * (c₀ : ℝ) + (lam' - lam) * (Real.exp θ - 1) := by ring
      linarith only [hdecomp, hcancel_le, hθq_c₀, hlam_diff_le, hn20_le]
    refine le_trans hexp_le ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  exact le_trans hstep1 (le_trans (mul_le_mul_of_nonneg_left hdp hR_pos.le) hprod_le)

set_option maxHeartbeats 800000 in
/-- **Engine 1 Residual Light-Table Bound for `2 * h > n`:**
Pointwise bound on every residual light table `< ρ_D` via `hypergeom_poisson_mgf_cancellation_bound`
at `c := skeletonBadEdges H + cL`, yielding `≤ 3 * exp (q_M * c₀ + (1 / 50) * h + (1 / 10000) * n)`. -/
theorem regionIII_residual_large_bound_engine1 {n M k s_max h : ℕ}
    (hn : 10000 ≤ n) (hkn : k ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2) (hs_max : 1 ≤ s_max)
    (_hh_le_n : h ≤ n)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hqs_close : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (σ τ₀ : Fin n → Fin k)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (H : Fin k → Fin k → ℕ)
    (hH_row : ∀ i : Fin k, ∑ j : Fin k, H i j ≤ (colorClassFinset σ i).card)
    (hH_col : ∀ j : Fin k, ∑ i : Fin k, H i j ≤ (colorClassFinset τ₀ j).card)
    (σ' τ' : Fin (n - h) → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card = (colorClassFinset σ i).card - ∑ j : Fin k, H i j)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j) :
    let N := n.choose 2
    let F₁ := (monoEdges σ).card
    let F₂ := (monoEdges τ₀).card
    let p_M : ℝ := (M : ℝ) / (N : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    let ρ := engine1Cutoff n s_max
    (∑ π' : Equiv.Perm (Fin (n - h)),
        if isRegionI ρ σ' (fun w => τ' (π' w)) then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0) / ((n - h).factorial : ℝ)
      ≤ 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ)
          + (1 / 10000 : ℝ) * (n : ℝ)) := by
  intro N F₁ F₂ p_M q_M ρ
  let n' : ℕ := n - h
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    by_contra hk0
    have hkeq : k = 0 := by
      have : (k : ℝ) ≤ 0 := le_of_not_gt hk0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg k)
    subst hkeq; have : (0 : ℝ) < (s_max : ℝ) := by positivity
    dsimp only [s] at hs_max_hi
    simp only [Nat.cast_zero, div_zero, mul_zero] at hs_max_hi; linarith only [this, hs_max_hi]
  have hsmax_pos : (0 : ℝ) < (s_max : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hn14_sm : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h2 := pow_le_pow_left₀ (by positivity) hn001 2
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 14 / 100 by norm_num),
      show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
  have hpM_sm : p_M ≤ 1 / 50000 := by linarith only [hpM_hi, hn14_sm]
  have hqM_ge_p : p_M ≤ q_M := by
    dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_le_2p : q_M ≤ 2 * p_M := by
    dsimp only [q_M]
    have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])
    nlinarith only [h1, hpM_pos, hpM_sm]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hs_max_le_n23 : (s_max : ℝ) ≤ 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
    have h1 : s ≤ 3 * Real.log (n : ℝ) / q_M := (le_div_iff₀ hqM_pos).mpr (by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn])
    have h2 : 3 * Real.log (n : ℝ) / q_M ≤ 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans hpM_lo hqM_ge_p)
    have h3 : 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
        = 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      field_simp [hlogn_pos.ne', (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).ne']; ring
    have hpos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by positivity
    linarith only [hs_max_hi, h1, h2, h3, hpos,
      show 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 6 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring,
      show 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 10 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring]
  have hps_le : p_M * (s_max : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have h1 := mul_le_mul hqM_ge_p hs_max_hi hsmax_pos.le hqM_pos.le
    linarith only [h1, (abs_le.mp hqs_close).2, hlogk_le, hlogn]
  have hs_div_n : (s_max : ℝ) / (n : ℝ) ≤ 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hsp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [show 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) * (n : ℝ)
        = 10 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) / Real.log (n : ℝ) by ring, hsp]
    exact hs_max_le_n23
  have hn13_inv : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h2 := pow_le_pow_left₀ (by positivity) hn001 2
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 1 / 3 by norm_num),
      show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
  have hps_sn : p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ)) ≤ 40 / (10 : ℝ) ^ 12 := by
    have h1 := mul_le_mul hps_le hs_div_n (by positivity) (by positivity)
    have h2 : 4 * Real.log (n : ℝ) * (10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
        = 40 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by field_simp [hlogn_pos.ne']; ring
    linarith only [h1, h2, hn13_inv]
  have hp_s2 : p_M * (s_max : ℝ) ^ 2 ≤ (1 / (10 : ℝ) ^ 10) * (n : ℝ) := by
    have h1 : p_M * (s_max : ℝ) ^ 2 = (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [h1]; exact mul_le_mul_of_nonneg_right (by linarith only [hps_sn]) hn_pos.le
  -- Bound `F₁`, `F₂`, `M`, `q_M * ρ`:
  have hF_bound : ∀ ρ₀ : Fin n → Fin k, (∀ c, (colorClassFinset ρ₀ c).card ≤ s_max) →
      ((monoEdges ρ₀).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := fun ρ₀ hρ₀ => by
    rw [card_monoEdges ρ₀]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset ρ₀ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ₀ c
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ₀ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ₀
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
  have hF1_le : (F₁ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound σ hσ_max
  have hF2_le : (F₂ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound τ₀ hτ_max
  have hsmax_n32 : (s_max : ℝ) ≤ (n : ℝ) / 32 := by
    have h1 : (s_max : ℝ) / (n : ℝ) ≤ 1 / 32 := by
      have h10 : 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) ≤ 10 * (1 / (10 : ℝ) ^ 12) / 1 :=
        div_le_div₀ (by positivity) (by linarith only [hn13_inv]) zero_lt_one (by linarith only [hlogn])
      linarith only [hs_div_n, h10]
    exact (div_le_iff₀ hn_pos).mp h1 |> fun h => by linarith only [h]
  have hF1_N16 : (F₁ : ℝ) ≤ (N : ℝ) / 16 := by nlinarith only [hF1_le, hsmax_n32, hN_ge, hn_pos]
  have hF2_N16 : (F₂ : ℝ) ≤ (N : ℝ) / 16 := by nlinarith only [hF2_le, hsmax_n32, hN_ge, hn_pos]
  have hM_N16 : (M : ℝ) ≤ (N : ℝ) / 16 := by
    have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hsumF_le : F₁ + F₂ + M ≤ N := by
    exact_mod_cast (show ((F₁ + F₂ + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF1_N16, hF2_N16, hM_N16, hN_pos])
  have hlam_le : (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ) ≤ (s_max : ℝ) ^ 2 := by
    rw [div_le_iff₀ hN_pos]
    have hmul := mul_le_mul hF1_le hF2_le (Nat.cast_nonneg _) (by positivity)
    nlinarith only [hmul, hN_ge, sq_nonneg (s_max : ℝ)]
  have hρ_le_sum : (ρ : ℝ) ≤ 301 * (s_max : ℝ) ^ 2 / (n : ℝ) + 5 * Real.log (n : ℝ) := by
    dsimp only [ρ, engine1Cutoff]
    have h1 : (Nat.ceil (300 * (s_max : ℝ) ^ 2 / (n : ℝ)) : ℝ) ≤ 300 * (s_max : ℝ) ^ 2 / (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (Nat.ceil (4 * Real.log (n : ℝ)) : ℝ) ≤ 4 * Real.log (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h3 : ((max (Nat.ceil (300 * (s_max : ℝ) ^ 2 / (n : ℝ))) (Nat.ceil (4 * Real.log (n : ℝ))) : ℕ) : ℝ)
        = max (Nat.ceil (300 * (s_max : ℝ) ^ 2 / (n : ℝ)) : ℝ) (Nat.ceil (4 * Real.log (n : ℝ)) : ℝ) := Nat.cast_max _ _
    rw [h3]; refine max_le ?_ ?_ <;> linarith only [h1, h2, hlogn,
      show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity,
      show 300 * (s_max : ℝ) ^ 2 / (n : ℝ) = 300 * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring,
      show 301 * (s_max : ℝ) ^ 2 / (n : ℝ) = 301 * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring]
  have hqρ_sm : q_M * (ρ : ℝ) ≤ 1 / 20000 := by
    have h1 := mul_le_mul_of_nonneg_left hρ_le_sum hqM_pos.le
    have hA : q_M * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / 40000 := by
      have ha : q_M * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 602 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) := by
        have := mul_le_mul_of_nonneg_right hqM_le_2p (show 0 ≤ 301 * (s_max : ℝ) ^ 2 / (n : ℝ) by positivity)
        linarith only [this, show 2 * p_M * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) = 602 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) by ring]
      linarith only [ha, hps_sn]
    have hB : q_M * (5 * Real.log (n : ℝ)) ≤ 1 / 40000 := by
      have ha : q_M * (5 * Real.log (n : ℝ)) ≤ 20 * ((n : ℝ) ^ (-(14 / 100 : ℝ)) * Real.log (n : ℝ)) := by
        have hq4 : q_M ≤ 4 * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by linarith only [hqM_le_2p, hpM_hi]
        have := mul_le_mul_of_nonneg_right hq4 (show 0 ≤ 5 * Real.log (n : ℝ) by positivity)
        linarith only [this, show 4 * (n : ℝ) ^ (-(14 / 100 : ℝ)) * (5 * Real.log (n : ℝ))
          = 20 * ((n : ℝ) ^ (-(14 / 100 : ℝ)) * Real.log (n : ℝ)) by ring]
      have hb : (n : ℝ) ^ (-(14 / 100 : ℝ)) * Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 6 := by
        have hm := mul_le_mul_of_nonneg_left hlog_rpow (Real.rpow_pos_of_pos hn_pos (-(14 / 100 : ℝ))).le
        have hsp : (n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hinv : (n : ℝ) ^ (-(139 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by positivity) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        linarith only [hm, hsp, hinv]
      linarith only [ha, hb]
    linarith only [h1, hA, hB, mul_add q_M (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) (5 * Real.log (n : ℝ))]
  -- Pointwise bound on every `π'` with `isRegionI ρ σ' (τ' ∘ π')`!
  have hpt : ∀ π' : Equiv.Perm (Fin n'),
      (if isRegionI ρ σ' (fun w => τ' (π' w)) then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0)
        ≤ 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)) := by
    intro π'
    split_ifs with hreg
    · set cL : ℕ := overlapBadEdges σ' (fun w => τ' (π' w))
      set c₀ : ℕ := skeletonBadEdges H + cL
      have hc₀_le_F1 : c₀ ≤ F₁ := by
        dsimp only [c₀, skeletonBadEdges, cL, overlapBadEdges, F₁]; rw [card_monoEdges σ, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := sum_choose_two_le Finset.univ (fun j => H i j)
        have h2 := sum_choose_two_le Finset.univ (fun j => overlapMatrix σ' (fun w => τ' (π' w)) i j)
        rw [sum_overlapMatrix_col, hσ' i] at h2
        have h3 := choose_two_add_le (∑ j : Fin k, H i j) ((colorClassFinset σ i).card - ∑ j : Fin k, H i j)
        rw [Nat.add_sub_of_le (hH_row i)] at h3
        exact le_trans (Nat.add_le_add h1 h2) h3
      have hc₀_le_F2 : c₀ ≤ F₂ := by
        dsimp only [c₀, skeletonBadEdges, cL, overlapBadEdges, F₂]; rw [card_monoEdges τ₀, Finset.sum_comm]
        have hsw : ∑ i : Fin k, ∑ j : Fin k, (overlapMatrix σ' (fun w => τ' (π' w)) i j).choose 2
            = ∑ j : Fin k, ∑ i : Fin k, (overlapMatrix σ' (fun w => τ' (π' w)) i j).choose 2 := Finset.sum_comm
        rw [hsw, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := sum_choose_two_le Finset.univ (fun i => H i j)
        have h2 := sum_choose_two_le Finset.univ (fun i => overlapMatrix σ' (fun w => τ' (π' w)) i j)
        have hcol_π' : ∑ i : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j = (colorClassFinset τ' j).card := by
          rw [sum_overlapMatrix_row]; unfold colorClassFinset
          refine Finset.card_bij (fun w _ => π' w) ?_ (fun _ _ _ _ h => π'.injective h) ?_
          · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
          · intro u hu; exact ⟨π'.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hu).2⟩, π'.apply_symm_apply u⟩
        rw [hcol_π', hτ' j] at h2
        have h3 := choose_two_add_le (∑ i : Fin k, H i j) ((colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j)
        rw [Nat.add_sub_of_le (hH_col j)] at h3
        exact le_trans (Nat.add_le_add h1 h2) h3
      have hcL_le : (cL : ℝ) ≤ ((ρ : ℝ) / 2) * (n : ℝ) := by
        dsimp only [cL, overlapBadEdges]; push_cast
        calc
          ∑ i : Fin k, ∑ j : Fin k, ((overlapMatrix σ' (fun w => τ' (π' w)) i j).choose 2 : ℝ)
              ≤ ∑ i : Fin k, ∑ j : Fin k, (overlapMatrix σ' (fun w => τ' (π' w)) i j : ℝ) * ((ρ : ℝ) / 2) := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                rw [choose_two_cast]
                have hlt : (overlapMatrix σ' (fun w => τ' (π' w)) i j : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast (hreg i j).le
                nlinarith only [hlt, (Nat.cast_nonneg (overlapMatrix σ' (fun w => τ' (π' w)) i j) : (0 : ℝ) ≤ _)]
          _ = ((∑ i : Fin k, ∑ j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j : ℕ) : ℝ) * ((ρ : ℝ) / 2) := by
                simp_rw [← Finset.sum_mul]; push_cast; rfl
          _ = (n' : ℝ) * ((ρ : ℝ) / 2) := by
                congr 1; exact_mod_cast (by
                  calc ∑ i : Fin k, ∑ j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j
                      = ∑ i : Fin k, (colorClassFinset σ' i).card := Finset.sum_congr rfl fun i _ => sum_overlapMatrix_col _ _ i
                    _ = n' := sum_card_colorClassFinset σ')
          _ ≤ ((ρ : ℝ) / 2) * (n : ℝ) := by
                have hn'le : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n h
                nlinarith only [hn'le, (Nat.cast_nonneg ρ : (0 : ℝ) ≤ _)]
      have hcb := hypergeom_poisson_mgf_cancellation_bound (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := c₀)
        hsumF_le hc₀_le_F1 hc₀_le_F2 hM_lt
      dsimp only at hcb
      set M0 : ℕ := N - F₁ - F₂ + c₀ + 1
      set θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ))
      have hM0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M0 : ℝ) := by
        have hc : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
          dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        linarith only [hc, hF1_N16, hF2_N16, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
      have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by linarith only [hM0_ge, hN_pos]
      have hM0m_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((M0 - M : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; linarith only [hM0_ge, hM_N16]
      have hM0m_pos : (0 : ℝ) < ((M0 - M : ℕ) : ℝ) := by linarith only [hM0m_ge, hN_pos]
      have hθ_nn : 0 ≤ θ := Real.log_nonneg ((one_le_div hM0m_pos).mpr (by exact_mod_cast Nat.sub_le M0 M))
      have hlam_exp_nn : 0 ≤ ((F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)) * (Real.exp θ - 1) :=
        mul_nonneg (by positivity) (by linarith only [Real.add_one_le_exp θ, hθ_nn])
      -- Bound `(θ - q_M) ≤ 16 * p_M * s_max / n`!
      have hθ_sub_q : θ - q_M ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
        by_cases hM0_N : M0 ≤ N
        · have h1m_pos : 0 < 1 - p_M := by linarith only [hpM_sm]
          have hrew : θ - q_M = Real.log (((M0 : ℝ) / ((M0 - M : ℕ) : ℝ)) * (1 - p_M)) := by
            dsimp only [θ, q_M]; rw [Real.log_mul (ne_of_gt (div_pos hM0_pos hM0m_pos)) h1m_pos.ne']; ring
          rw [hrew]
          have hlog := Real.log_le_sub_one_of_pos (mul_pos (div_pos hM0_pos hM0m_pos) h1m_pos)
          have hdiff_id : ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ)) * (1 - p_M) - 1
              = (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ)) := by
            have hc : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
            dsimp only [p_M]; rw [hc]; field_simp [show (M0 : ℝ) - (M : ℝ) ≠ 0 by linarith only [hM0m_pos, hc], hN_pos.ne']; ring
          have hNM0 : (N : ℝ) - (M0 : ℝ) ≤ (F₁ : ℝ) + (F₂ : ℝ) := by
            have hc : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
              dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
            linarith only [hc, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
          have h1 : (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ))
              ≤ (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [hNM0, hF1_le, hF2_le]) (Nat.cast_nonneg M))
              (by positivity) (mul_le_mul_of_nonneg_right hM0m_ge hN_pos.le)
          have h2 : (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ))
              = 2 * p_M * ((n : ℝ) * (s_max : ℝ) / (N : ℝ)) := by dsimp only [p_M]; field_simp [hN_pos.ne']
          have h3 : (n : ℝ) * (s_max : ℝ) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hN_ge, hsmax_pos, hn_pos]
          have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * p_M by positivity)
          have h5 : 0 ≤ p_M * (s_max : ℝ) / (n : ℝ) := by positivity
          linarith only [hlog, hdiff_id, h1, h2, h4, h5,
            show 2 * p_M * (4 * (s_max : ℝ) / (n : ℝ)) = 8 * (p_M * (s_max : ℝ) / (n : ℝ)) by ring,
            show 16 * p_M * (s_max : ℝ) / (n : ℝ) = 16 * (p_M * (s_max : ℝ) / (n : ℝ)) by ring]
        · push Not at hM0_N
          have hle : θ ≤ q_M := by
            have hθ_eq : θ = -Real.log (1 - (M : ℝ) / (M0 : ℝ)) := by
              dsimp only [θ]
              have hrw : 1 - (M : ℝ) / (M0 : ℝ) = ((M0 - M : ℕ) : ℝ) / (M0 : ℝ) := by
                rw [Nat.cast_sub (by omega)]; field_simp [hM0_pos.ne']
              rw [hrw, Real.log_div hM0m_pos.ne' hM0_pos.ne', Real.log_div hM0_pos.ne' hM0m_pos.ne']; ring
            rw [hθ_eq]; dsimp only [q_M]
            have h1 : (M : ℝ) / (M0 : ℝ) ≤ p_M := by
              dsimp only [p_M]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg M) hN_pos (by exact_mod_cast hM0_N.le)
            have h2 := Real.log_le_log (show 0 < 1 - p_M by linarith only [hpM_sm]) (show 1 - p_M ≤ 1 - (M : ℝ) / (M0 : ℝ) by linarith only [h1])
            linarith only [h2]
          have : 0 ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by positivity
          linarith only [hle, this]
      have hT1 : ((F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)) * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)))
          ≤ (1 / 40000 : ℝ) * (n : ℝ) := by
        have hNM : (1 / 2 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N16]
        have hden : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ) := by
          have := mul_le_mul hM0m_ge hNM (by positivity) (by positivity); linarith only [this]
        have h1 : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))
            ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
          have ha : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))
              ≤ (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [hF1_le, hF2_le]) (Nat.cast_nonneg M))
              (by positivity) hden
          have hb : (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2)
              = 4 * p_M * ((n : ℝ) * (s_max : ℝ) / (N : ℝ)) := by dsimp only [p_M]; field_simp [hN_pos.ne']
          have hc : (n : ℝ) * (s_max : ℝ) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hN_ge, hsmax_pos, hn_pos]
          have hd := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 * p_M by positivity)
          linarith only [ha, hb, hd, show 4 * p_M * (4 * (s_max : ℝ) / (n : ℝ)) = 16 * p_M * (s_max : ℝ) / (n : ℝ) by ring]
        have h2 := mul_le_mul hlam_le h1 (by positivity) (by positivity)
        have h3 : (s_max : ℝ) ^ 2 * (16 * p_M * (s_max : ℝ) / (n : ℝ))
            = 16 * (p_M * (s_max : ℝ) ^ 2) * ((s_max : ℝ) / (n : ℝ)) := by ring
        have h4 : (s_max : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith only [hsmax_n32, hn_pos]
        have h5 : 16 * (p_M * (s_max : ℝ) ^ 2) * ((s_max : ℝ) / (n : ℝ)) ≤ 16 * (p_M * (s_max : ℝ) ^ 2) := by
          nlinarith only [h4, show 0 ≤ p_M * (s_max : ℝ) ^ 2 by positivity]
        linarith only [h2, h3, h5, hp_s2, hn_pos]
      have hT2 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ)) ≤ (1 / 40000 : ℝ) * (n : ℝ) := by
        have hM_Nm : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 2 * p_M := by
          have hNM : (N : ℝ) / 2 ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N16, hN_pos]
          have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (N : ℝ) / 2) hNM
          linarith only [h1, show (M : ℝ) / ((N : ℝ) / 2) = 2 * p_M by dsimp only [p_M]; ring]
        have hc₀_F1 : (c₀ : ℝ) ≤ (F₁ : ℝ) := by exact_mod_cast hc₀_le_F1
        have hF1c : (F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ) ≤ (s_max : ℝ) ^ 2 := by
          rw [div_le_iff₀ hN_pos]
          have hmul := mul_le_mul hF1_le (le_trans hc₀_F1 hF1_le) (Nat.cast_nonneg c₀) (by positivity)
          nlinarith only [hmul, hN_ge, sq_nonneg (s_max : ℝ)]
        have h2 := mul_le_mul hM_Nm hF1c (by positivity) (by positivity)
        linarith only [h2, hp_s2, hn_pos]
      have hT3 : (θ - q_M) * (c₀ : ℝ) ≤ (1 / 40000 : ℝ) * (n : ℝ) := by
        by_cases hp : 0 ≤ θ - q_M
        · have hc₀_le : (c₀ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := le_trans (by exact_mod_cast hc₀_le_F1) hF1_le
          have h1 := mul_le_mul hθ_sub_q hc₀_le (Nat.cast_nonneg c₀) (by positivity)
          have h2 : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((n : ℝ) * (s_max : ℝ) / 2) = 8 * (p_M * (s_max : ℝ) ^ 2) := by
            field_simp [hn_pos.ne']; ring
          linarith only [h1, h2, hp_s2, hn_pos]
        · push Not at hp
          have h1 : (θ - q_M) * (c₀ : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp.le (Nat.cast_nonneg c₀)
          linarith only [h1, hn_pos]
      have hT4 : q_M * (cL : ℝ) ≤ (1 / 40000 : ℝ) * (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hcL_le hqM_pos.le
        have h2 : q_M * ((ρ : ℝ) / 2 * (n : ℝ)) = (1 / 2 : ℝ) * (q_M * (ρ : ℝ)) * (n : ℝ) := by ring
        nlinarith only [h1, h2, hqρ_sm, hn_pos]
      have hR_pos : 0 < hypergeomOverlapRatio N M F₁ F₂ c₀ := by
        unfold hypergeomOverlapRatio
        have h1 : (0 : ℝ) < (((N - F₁ - F₂ + c₀).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h2 : (0 : ℝ) < ((N.choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h3 : (0 : ℝ) < (((N - F₁).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h4 : (0 : ℝ) < (((N - F₂).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        positivity
      have hlog_bound : Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀)
          ≤ q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ) := by
        have hc₀_cast : (c₀ : ℝ) = (skeletonBadEdges H : ℝ) + (cL : ℝ) := by dsimp only [c₀]; push_cast; rfl
        have hsplit : θ * (c₀ : ℝ) = q_M * (skeletonBadEdges H : ℝ) + q_M * (cL : ℝ) + (θ - q_M) * (c₀ : ℝ) := by
          rw [hc₀_cast]; ring
        have hh_nn : (0 : ℝ) ≤ (1 / 50 : ℝ) * (h : ℝ) := by positivity
        linarith only [hcb, hlam_exp_nn, hT1, hT2, hT3, hT4, hsplit, hh_nn]
      rw [← Real.exp_log hR_pos]
      have hexp := Real.exp_le_exp.mpr hlog_bound
      linarith only [hexp, Real.exp_pos (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ))]
    · positivity
  have hsum_le : (∑ π' : Equiv.Perm (Fin n'),
        if isRegionI ρ σ' (fun w => τ' (π' w)) then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0)
      ≤ ((n'.factorial : ℕ) : ℝ) * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ))) := by
    calc
      _ ≤ ∑ _π' : Equiv.Perm (Fin n'),
            3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)) :=
            Finset.sum_le_sum fun π' _ => hpt π'
      _ = ((Fintype.card (Equiv.Perm (Fin n')) : ℕ) : ℝ)
            * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((n'.factorial : ℕ) : ℝ)
            * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ))) := by
            rw [Fintype.card_perm, Fintype.card_fin]
  have hfac_pos : (0 : ℝ) < (n'.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n')
  rw [div_le_iff₀ hfac_pos]
  linarith only [hsum_le, mul_comm ((n'.factorial : ℕ) : ℝ)
    (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)))]

/-! ### Part 3: Engine 1 Medium-Cell Generating Sum & Giant-Cell Bracket/Weight Bounds -/

set_option maxHeartbeats 600000 in
/-- **Engine 1 Medium-Cell Generating Sum (`m ∈ Icc ρ_D ⌊0.85 s⌋`):**
With multiplier `exp ((25 / 10) * m)` and `ε_tot ≤ 1 / 40`, every medium cell weight is `≤ n^{-6}`,
so summing over all `k^2 * (m₂ + 1) ≤ n^3` triples `(i, j, m)` yields `≤ n^{-1/4}`. -/
theorem regionIII_medium_sum_le_engine1 {n k s_max : ℕ} {q_M ε_tot : ℝ}
    (hn : 10000 ≤ n) (hk : 10 ^ 94 ≤ k) (hkn : k ≤ n) (hs_max : 1 ≤ s_max)
    (hqM_pos : 0 < q_M) (hε_le : ε_tot ≤ 1 / 40)
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (hqs_ub : q_M * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + 1 / 100)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (a b : Fin k → ℕ)
    (ha_max : ∀ i : Fin k, a i ≤ s_max)
    (hb_max : ∀ j : Fin k, b j ≤ s_max) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let ρ : ℕ := engine1Cutoff n s_max
    let m₂ : ℕ := Nat.floor ((85 / 100 : ℝ) * s)
    ∑ i : Fin k, ∑ j : Fin k, ∑ m ∈ Finset.Icc ρ m₂,
        Real.exp ((25 / 10 : ℝ) * (m : ℝ))
          * ((((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ)
              * Real.exp (q_M * (m.choose 2 : ℝ)))
      ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  intro s ρ m₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hsmax_pos : (0 : ℝ) < (s_max : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
  have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hρ_ge_4log : 4 * Real.log (n : ℝ) ≤ (ρ : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  have hρ_ge_300 : 300 * (s_max : ℝ) ^ 2 / (n : ℝ) ≤ (ρ : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_left _ _))
  set μ_max : ℝ := (s_max : ℝ) ^ 2 / (n : ℝ)
  have hμ_pos : 0 < μ_max := by dsimp only [μ_max]; positivity
  -- Pointwise bound: every term with `m ∈ Icc ρ m₂` is `≤ n^{-6}`!
  have hterm_le : ∀ (i j : Fin k) (m : ℕ), m ∈ Finset.Icc ρ m₂ →
      Real.exp ((25 / 10 : ℝ) * (m : ℝ))
        * ((((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ)
            * Real.exp (q_M * (m.choose 2 : ℝ)))
      ≤ (n : ℝ) ^ (-(6 : ℝ)) := by
    intro i j m hm
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
    have hm_ge_4log : 4 * Real.log (n : ℝ) ≤ (m : ℝ) := le_trans hρ_ge_4log (by exact_mod_cast hm_lo)
    have hm_ge_300 : 300 * μ_max ≤ (m : ℝ) := by
      have h1 : 300 * μ_max ≤ (ρ : ℝ) := by
        dsimp only [μ_max]
        linarith only [hρ_ge_300, show 300 * ((s_max : ℝ) ^ 2 / (n : ℝ)) = 300 * (s_max : ℝ) ^ 2 / (n : ℝ) by ring]
      exact le_trans h1 (by exact_mod_cast hm_lo)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_ge_4log, hlogn]
    have hm_le_85s : (m : ℝ) ≤ (85 / 100 : ℝ) * s := le_trans (by exact_mod_cast hm_hi) (Nat.floor_le (by positivity))
    -- Replace `a_i b_j / n ≤ μ_max` and `m! ≥ (m / e)^m`!
    have hab_le : (a i : ℝ) * (b j : ℝ) / (n : ℝ) ≤ μ_max := by
      dsimp only [μ_max]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have ha' : (a i : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha_max i
      have hb' : (b j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hb_max j
      nlinarith only [ha', hb', (Nat.cast_nonneg (a i) : (0 : ℝ) ≤ _), (Nat.cast_nonneg (b j) : (0 : ℝ) ≤ _)]
    have hfac_ge : (m : ℝ) ^ m / Real.exp (m : ℝ) ≤ (m.factorial : ℝ) := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
      have hterm := le_trans (Finset.single_le_sum
        (f := fun r => (m : ℝ) ^ r / (r.factorial : ℝ))
        (fun r _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) r) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))) hsum
      have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hterm
      linarith only [h1, mul_comm (Real.exp (m : ℝ)) (m.factorial : ℝ)]
    have hstep1 : Real.exp ((25 / 10 : ℝ) * (m : ℝ))
          * ((((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ)
              * Real.exp (q_M * (m.choose 2 : ℝ)))
        ≤ Real.exp ((m : ℝ) * (25 / 10 + 1 + ε_tot + Real.log (μ_max / (m : ℝ)) + q_M * ((m : ℝ) - 1) / 2)) := by
      have h1 : (((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ)
          ≤ (μ_max * Real.exp ε_tot) ^ m / ((m : ℝ) ^ m / Real.exp (m : ℝ)) :=
        div_le_div₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hab_le (Real.exp_pos _).le) m)
          (by positivity) hfac_ge
      have h2 : (μ_max * Real.exp ε_tot) ^ m / ((m : ℝ) ^ m / Real.exp (m : ℝ))
          = Real.exp ((m : ℝ) * (1 + ε_tot + Real.log (μ_max / (m : ℝ)))) := by
        have hpow_ne : (m : ℝ) ^ m ≠ 0 := (pow_pos hm_pos m).ne'
        have hexp_eq : Real.exp ((m : ℝ) * (1 + ε_tot + Real.log (μ_max / (m : ℝ))))
            = Real.exp (m : ℝ) * (Real.exp ε_tot) ^ m * (Real.exp (Real.log (μ_max / (m : ℝ)))) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hexp_eq, Real.exp_log (div_pos hμ_pos hm_pos), div_pow, div_div_eq_mul_div, mul_pow]
        field_simp [hpow_ne]
      have h3 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_trans h1 (le_of_eq h2)) (Real.exp_pos (q_M * (m.choose 2 : ℝ))).le)
        (Real.exp_pos ((25 / 10 : ℝ) * (m : ℝ))).le
      refine le_trans h3 (le_of_eq ?_)
      rw [← Real.exp_add, ← Real.exp_add, choose_two_cast]; congr 1; ring
    refine le_trans hstep1 ?_
    rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
    -- Split at `m ≤ s / (10 * log n)` vs `m > s / (10 * log n)`!
    by_cases hms : (m : ℝ) ≤ s / (10 * Real.log (n : ℝ))
    · have hlog_μ : Real.log (μ_max / (m : ℝ)) ≤ -(554 / 100 : ℝ) := by
        have h1 : μ_max / (m : ℝ) ≤ 1 / 256 := by
          rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith only [hm_ge_300, hμ_pos]
        have h2 := Real.log_le_log (div_pos hμ_pos hm_pos) h1
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub,
            show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow] at h2
        have hln2 := Real.log_two_gt_d9
        push_cast at h2; linarith only [h2, hln2]
      have hqm : q_M * ((m : ℝ) - 1) / 2 ≤ 3 / 20 := by
        have h1 : q_M * ((m : ℝ) - 1) / 2 ≤ q_M * (s / (10 * Real.log (n : ℝ))) / 2 := by
          have : (m : ℝ) - 1 ≤ s / (10 * Real.log (n : ℝ)) := by linarith only [hms]
          nlinarith only [this, hqM_pos]
        have h2 : q_M * (s / (10 * Real.log (n : ℝ))) / 2 = (q_M * s) / (20 * Real.log (n : ℝ)) := by ring
        have h3 : (q_M * s) / (20 * Real.log (n : ℝ)) ≤ (3 * Real.log (n : ℝ)) / (20 * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith only [hqs_ub, hlogk_le, hlogn]) (by positivity)
        have h4 : (3 * Real.log (n : ℝ)) / (20 * Real.log (n : ℝ)) = 3 / 20 := by field_simp [hlogn_pos.ne']
        linarith only [h1, h2, h3, h4]
      have hbr : 25 / 10 + 1 + ε_tot + Real.log (μ_max / (m : ℝ)) + q_M * ((m : ℝ) - 1) / 2 ≤ -(3 / 2 : ℝ) := by
        linarith only [hε_le, hlog_μ, hqm]
      nlinarith only [hbr, hm_ge_4log, hm_pos]
    · push Not at hms
      have hμ_div_m : μ_max / (m : ℝ) ≤ 13 * Real.log (n : ℝ) / (k : ℝ) := by
        have hμ_ub : μ_max ≤ (121 / 100 : ℝ) * s / (k : ℝ) := by
          dsimp only [μ_max]
          have hsq : (s_max : ℝ) ^ 2 ≤ (121 / 100 : ℝ) * s ^ 2 := by
            have := pow_le_pow_left₀ hsmax_pos.le hs_max_hi 2; linarith only [this]
          have hdiv := div_le_div_of_nonneg_right hsq hn_pos.le
          have hks : s ^ 2 / (n : ℝ) = s / (k : ℝ) := by dsimp only [s]; field_simp [hn_pos.ne', hk_pos.ne']
          linarith only [hdiv, hks,
            show (121 / 100 : ℝ) * s ^ 2 / (n : ℝ) = (121 / 100 : ℝ) * (s ^ 2 / (n : ℝ)) by ring,
            show (121 / 100 : ℝ) * s / (k : ℝ) = (121 / 100 : ℝ) * (s / (k : ℝ)) by ring]
        have h1 : μ_max / (m : ℝ) ≤ ((121 / 100 : ℝ) * s / (k : ℝ)) / (s / (10 * Real.log (n : ℝ))) :=
          div_le_div₀ (by positivity) hμ_ub (by positivity) hms.le
        have h2 : ((121 / 100 : ℝ) * s / (k : ℝ)) / (s / (10 * Real.log (n : ℝ)))
            = (121 / 10 : ℝ) * Real.log (n : ℝ) / (k : ℝ) := by
          field_simp [hs_pos.ne', hk_pos.ne', hlogn_pos.ne']; ring
        have h3 : (121 / 10 : ℝ) * Real.log (n : ℝ) / (k : ℝ) ≤ 13 * Real.log (n : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hlogn_pos]) hk_pos.le
        linarith only [h1, h2, h3]
      have hlog_μ : Real.log (μ_max / (m : ℝ)) ≤ -(99 / 100 : ℝ) * Real.log (k : ℝ) := by
        have h1 := Real.log_le_log (div_pos hμ_pos hm_pos) hμ_div_m
        rw [Real.log_div (by positivity) hk_pos.ne'] at h1
        have h13_le : 13 * Real.log (n : ℝ) ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by
          have ha : 13 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (2 / 1000 : ℝ) := by
            have h13 : (13 : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := le_trans (by norm_num) hn001
            have hm := mul_le_mul h13 hlog_rpow hlogn_pos.le (by positivity)
            have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (2 / 1000 : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            linarith only [hm, hsp]
          have hb : (n : ℝ) ^ (2 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 / 300 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          have hc : (n : ℝ) ^ (1 / 300 : ℝ) ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by
            have hr := Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le hk_lo (by norm_num : (0 : ℝ) ≤ 1 / 100)
            rw [← Real.rpow_mul hn_pos.le] at hr; norm_num at hr; exact hr
          exact le_trans ha (le_trans hb hc)
        have hlog13 := Real.log_le_log (by positivity) h13_le
        rw [Real.log_rpow hk_pos] at hlog13
        linarith only [h1, hlog13]
      have hqm : q_M * ((m : ℝ) - 1) / 2 ≤ (86 / 100 : ℝ) * Real.log (k : ℝ) := by
        have h1 : q_M * ((m : ℝ) - 1) / 2 ≤ (85 / 100 : ℝ) * (q_M * s / 2) := by
          have : (m : ℝ) - 1 ≤ (85 / 100 : ℝ) * s := by linarith only [hm_le_85s]
          nlinarith only [this, hqM_pos]
        linarith only [h1, hqs_ub, hlogk_ge, hlogn]
      have hbr : 25 / 10 + 1 + ε_tot + Real.log (μ_max / (m : ℝ)) + q_M * ((m : ℝ) - 1) / 2
          ≤ -(1 / 10 : ℝ) * Real.log (k : ℝ) := by
        linarith only [hε_le, hlog_μ, hqm, hlogk_ge, hlogn]
      have h1 : (m : ℝ) * (25 / 10 + 1 + ε_tot + Real.log (μ_max / (m : ℝ)) + q_M * ((m : ℝ) - 1) / 2)
          ≤ -(1 / 10 : ℝ) * (m : ℝ) * Real.log (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hbr hm_pos.le
        linarith only [this, show (m : ℝ) * (-(1 / 10 : ℝ) * Real.log (k : ℝ)) = -(1 / 10 : ℝ) * (m : ℝ) * Real.log (k : ℝ) by ring]
      have hm100 : (1000 : ℝ) ≤ (m : ℝ) := by linarith only [hm_ge_4log, hlogn]
      nlinarith only [h1, hm100, hlogk_ge, hlogn_pos]
  -- Sum over `k^2 * (m₂ + 1) ≤ n^3` terms!
  have hsum_le :
      ∑ i : Fin k, ∑ j : Fin k, ∑ m ∈ Finset.Icc ρ m₂,
        Real.exp ((25 / 10 : ℝ) * (m : ℝ))
          * ((((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ)
              * Real.exp (q_M * (m.choose 2 : ℝ)))
      ≤ (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-(6 : ℝ)) := by
    have h1 :
        ∑ i : Fin k, ∑ j : Fin k, ∑ m ∈ Finset.Icc ρ m₂,
          Real.exp ((25 / 10 : ℝ) * (m : ℝ))
            * ((((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ)
                * Real.exp (q_M * (m.choose 2 : ℝ)))
        ≤ ((k : ℝ) * (k : ℝ) * ((Finset.Icc ρ m₂).card : ℝ)) * (n : ℝ) ^ (-(6 : ℝ)) := by
      calc
        _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ∑ _m ∈ Finset.Icc ρ m₂, (n : ℝ) ^ (-(6 : ℝ)) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m hm => hterm_le i j m hm
        _ = ((k : ℝ) * (k : ℝ) * ((Finset.Icc ρ m₂).card : ℝ)) * (n : ℝ) ^ (-(6 : ℝ)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hcard_Icc : ((Finset.Icc ρ m₂).card : ℝ) ≤ (n : ℝ) := by
      have hcard_nat : (Finset.Icc ρ m₂).card ≤ m₂ + 1 := by rw [Nat.card_Icc]; omega
      have hm2_le : (m₂ : ℝ) ≤ (85 / 100 : ℝ) * (n : ℝ) := by
        have hfl : (m₂ : ℝ) ≤ (85 / 100 : ℝ) * s := Nat.floor_le (by positivity)
        have hs_le_n : s ≤ (n : ℝ) := div_le_self hn_pos.le (by exact_mod_cast (show 1 ≤ k by omega))
        linarith only [hfl, hs_le_n]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hR : ((Finset.Icc ρ m₂).card : ℝ) ≤ (m₂ : ℝ) + 1 := by exact_mod_cast hcard_nat
      linarith only [hR, hm2_le, hnR]
    have hkk : (k : ℝ) * (k : ℝ) * ((Finset.Icc ρ m₂).card : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
      have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have h3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) * (n : ℝ) * (n : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h3]
      exact mul_le_mul (mul_le_mul hknR hknR hk_pos.le hn_pos.le) hcard_Icc (Nat.cast_nonneg _) (by positivity)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hkk (Real.rpow_pos_of_pos hn_pos _).le)
  refine le_trans hsum_le ?_
  rw [← Real.rpow_add hn_pos]
  exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)

set_option maxHeartbeats 600000 in
/-- **Engine 1 Single-Giant Bracket Bound:**
Under the Engine 1 parameter bounds (`q_M * t_cap / 2 ≤ 1 / 100`, `t_cap ≤ s / (log n)^3`,
`q_M * s / 2 - log k ≤ 1 / 200`, `ε_tot ≤ 1 / 40`), EVERY giant cell `h ∈ [0.85 s, min(a, b)]`
satisfies `h log(ab/n) - log(h!) + q_M C(h, 2) + ε_tot h - a g(h/a) - b g(h/b) ≤ -(9 / 10) * h`! -/
theorem regionIII_giant_bracket_le_engine1 {n k a b h : ℕ} {q_M t_cap ε_tot : ℝ}
    (hn : 10000 ≤ n) (_hk : 10 ^ 94 ≤ k) (_hkn : k ≤ n)
    (hqM_pos : 0 < q_M) (htcap_nn : 0 ≤ t_cap) (hεtot_le : ε_tot ≤ 1 / 40)
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hqs_lo : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : q_M * ((n : ℝ) / (k : ℝ)) / 2 - Real.log (k : ℝ) ≤ 1 / 200)
    (hqtcap_le : q_M * t_cap / 2 ≤ 1 / 100)
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / (Real.log (n : ℝ)) ^ 3)
    (htcap_ge1 : 1 ≤ t_cap)
    (ha_tame : |(a : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hb_tame : |(b : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hh_lo : (85 / 100 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (h : ℝ))
    (hha : h ≤ a) (hhb : h ≤ b) :
    (h : ℝ) * Real.log ((a : ℝ) * (b : ℝ) / (n : ℝ)) - Real.log (h.factorial : ℝ)
      + q_M * (h.choose 2 : ℝ) + ε_tot * (h : ℝ)
      - (a : ℝ) * gFun ((h : ℝ) / (a : ℝ)) - (b : ℝ) * gFun ((h : ℝ) / (b : ℝ))
      ≤ -(9 / 10 : ℝ) * (h : ℝ) := by
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at h
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith only [hh_lo, hs_pos]
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le hh_pos (by exact_mod_cast hha)
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le hh_pos (by exact_mod_cast hhb)
  have hhaR : (h : ℝ) ≤ (a : ℝ) := by exact_mod_cast hha
  have hhbR : (h : ℝ) ≤ (b : ℝ) := by exact_mod_cast hhb
  have ht_s100 : t_cap ≤ (1 / 100 : ℝ) * s := by
    have hlog2 : (100 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
    have hlog3 : (100 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn, hlog2]
    have h1 := (le_div_iff₀ (pow_pos hlogn_pos 3)).mp htcap_s
    nlinarith only [h1, hlog3, htcap_nn]
  have ha_hi : (a : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp ha_tame).2, ht_s100, hs_pos]
  have hb_hi : (b : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp hb_tame).2, ht_s100, hs_pos]
  have ha_lo : (9 / 10 : ℝ) * s ≤ (a : ℝ) := by linarith only [(abs_le.mp ha_tame).1, ht_s100, hs_pos]
  have hb_lo : (9 / 10 : ℝ) * s ≤ (b : ℝ) := by linarith only [(abs_le.mp hb_tame).1, ht_s100, hs_pos]
  -- Step 1: `-log(h!) ≤ h - h * log h`, algebraic expansion, and `q_M C(h,2) - h log k`!
  have hneg_log_fac : -Real.log (h.factorial : ℝ) ≤ (h : ℝ) - (h : ℝ) * Real.log (h : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg h) (h + 1)
    have hterm := le_trans (Finset.single_le_sum
      (f := fun j => (h : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self h))) hsum
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos h))).mp hterm
    have hlog := Real.log_le_log (pow_pos hh_pos h) h1
    rw [Real.log_pow, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos h))),
        Real.log_exp] at hlog
    linarith only [hlog]
  have hexpand :
      (h : ℝ) * Real.log ((a : ℝ) * (b : ℝ) / (n : ℝ)) + ((h : ℝ) - (h : ℝ) * Real.log (h : ℝ))
        - (a : ℝ) * gFun ((h : ℝ) / (a : ℝ)) - (b : ℝ) * gFun ((h : ℝ) / (b : ℝ))
      = -(h : ℝ) - (h : ℝ) * Real.log (k : ℝ) + (h : ℝ) * Real.log ((h : ℝ) / s)
        + ((h : ℝ) * Real.log ((a : ℝ) / (h : ℝ)) - ((a : ℝ) - (h : ℝ)) * Real.log (((a : ℝ) - (h : ℝ)) / (a : ℝ)))
        + ((h : ℝ) * Real.log ((b : ℝ) / (h : ℝ)) - ((b : ℝ) - (h : ℝ)) * Real.log (((b : ℝ) - (h : ℝ)) / (b : ℝ))) := by
    unfold gFun
    have h1a : 1 - (h : ℝ) / (a : ℝ) = ((a : ℝ) - (h : ℝ)) / (a : ℝ) := by field_simp [ha_pos.ne']
    have h1b : 1 - (h : ℝ) / (b : ℝ) = ((b : ℝ) - (h : ℝ)) / (b : ℝ) := by field_simp [hb_pos.ne']
    rw [h1a, h1b,
        Real.log_div (mul_pos ha_pos hb_pos).ne' hn_pos.ne',
        Real.log_mul ha_pos.ne' hb_pos.ne',
        Real.log_div hh_pos.ne' hs_pos.ne',
        Real.log_div ha_pos.ne' hh_pos.ne',
        Real.log_div hb_pos.ne' hh_pos.ne',
        show Real.log s = Real.log (n : ℝ) - Real.log (k : ℝ) from Real.log_div hn_pos.ne' hk_pos.ne']
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  set t : ℝ := (h : ℝ) - s
  have hqt_step : q_M * (h.choose 2 : ℝ) - (h : ℝ) * Real.log (k : ℝ)
      ≤ (q_M * t / 2) * (h : ℝ) + (1 / 200 : ℝ) * (h : ℝ) := by
    rw [choose_two_cast]
    have h1 : q_M * ((h : ℝ) * ((h : ℝ) - 1) / 2) ≤ q_M * ((h : ℝ) * (h : ℝ) / 2) := by
      nlinarith only [hqM_pos, hh_pos]
    have h2 : q_M * ((h : ℝ) * (h : ℝ) / 2) - (h : ℝ) * Real.log (k : ℝ)
        = (q_M * t / 2) * (h : ℝ) + (q_M * s / 2 - Real.log (k : ℝ)) * (h : ℝ) := by
      dsimp only [t]; ring
    have h3 := mul_le_mul_of_nonneg_right hqs_hi hh_pos.le
    linarith only [h1, h2, h3]
  set Ea : ℝ := (h : ℝ) * Real.log ((a : ℝ) / (h : ℝ)) - ((a : ℝ) - (h : ℝ)) * Real.log (((a : ℝ) - (h : ℝ)) / (a : ℝ))
  set Eb : ℝ := (h : ℝ) * Real.log ((b : ℝ) / (h : ℝ)) - ((b : ℝ) - (h : ℝ)) * Real.log (((b : ℝ) - (h : ℝ)) / (b : ℝ))
  have hmaster : (h : ℝ) * Real.log ((a : ℝ) * (b : ℝ) / (n : ℝ)) - Real.log (h.factorial : ℝ)
        + q_M * (h.choose 2 : ℝ) + ε_tot * (h : ℝ)
        - (a : ℝ) * gFun ((h : ℝ) / (a : ℝ)) - (b : ℝ) * gFun ((h : ℝ) / (b : ℝ))
      ≤ -(h : ℝ) + (1 / 200 + ε_tot) * (h : ℝ) + (q_M * t / 2) * (h : ℝ) + (h : ℝ) * Real.log ((h : ℝ) / s) + Ea + Eb := by
    linarith only [hneg_log_fac, hexpand, hqt_step]
  have hlog_logn : Real.log (Real.log (n : ℝ)) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlogn_pos
    have h1 : Real.log (Real.log (n : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (n : ℝ))) := by
      conv_lhs => rw [← Real.sq_sqrt hlogn_pos.le]
      rw [Real.log_pow]; norm_num
    have h2 : Real.log (Real.sqrt (Real.log (n : ℝ))) ≤ Real.sqrt (Real.log (n : ℝ)) := by
      linarith only [Real.log_le_sub_one_of_pos hsq_pos]
    have h3 : 2 * Real.sqrt (Real.log (n : ℝ)) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) := by
      have hsq : (2 * Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ ((1 / 10000 : ℝ) * Real.log (n : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hlogn_pos.le]; nlinarith only [hlogn]
      nlinarith only [hsq, hsq_pos, hlogn_pos]
    linarith only [h1, h2, h3]
  -- Case split on oversized (`s ≤ h`) vs undersized (`0.85 * s ≤ h < s`)!
  by_cases hge_s : s ≤ (h : ℝ)
  · have ht_le : t ≤ t_cap := by dsimp only [t]; linarith only [hhaR, (abs_le.mp ha_tame).2]
    have hqt_h : (q_M * t / 2) * (h : ℝ) ≤ (1 / 100 : ℝ) * (h : ℝ) := by
      have h1 : q_M * t / 2 ≤ 1 / 100 := by nlinarith only [ht_le, hqM_pos, hqtcap_le]
      exact mul_le_mul_of_nonneg_right h1 hh_pos.le
    have hlog_hs : (h : ℝ) * Real.log ((h : ℝ) / s) ≤ (1 / 100 : ℝ) * (h : ℝ) := by
      have h1 : Real.log ((h : ℝ) / s) ≤ (h : ℝ) / s - 1 := Real.log_le_sub_one_of_pos (div_pos hh_pos hs_pos)
      have h2 : (h : ℝ) / s - 1 = t / s := by dsimp only [t]; field_simp [hs_pos.ne']
      have h3 : t / s ≤ 1 / 100 := by rw [div_le_iff₀ hs_pos]; linarith only [ht_le, ht_s100]
      have h4 := mul_le_mul_of_nonneg_left (show Real.log ((h : ℝ) / s) ≤ 1 / 100 by linarith only [h1, h2, h3]) hh_pos.le
      linarith only [h4]
    -- Bound `Ea` and `Eb` via `giant_entropy_le_e1` with `M := 2 * t_cap`!
    have hE_side : ∀ x : ℕ, (h : ℝ) ≤ (x : ℝ) → (9 / 10 : ℝ) * s ≤ (x : ℝ) → (x : ℝ) ≤ s + t_cap →
        (h : ℝ) * Real.log ((x : ℝ) / (h : ℝ)) - ((x : ℝ) - (h : ℝ)) * Real.log (((x : ℝ) - (h : ℝ)) / (x : ℝ))
          ≤ (1 / 100 : ℝ) * (h : ℝ) := fun x hxh hxlo hxhi => by
      have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hh_pos hxh
      have hM_le_x : 2 * t_cap ≤ (x : ℝ) := by linarith only [hxlo, ht_s100, hs_pos]
      have hge := giant_entropy_le_e1 hx_pos hh_pos hxh (by linarith only [htcap_ge1]) hM_le_x (by linarith only [hxhi, hge_s, htcap_nn])
      have harg_le : (x : ℝ) / (2 * t_cap) ≤ (n : ℝ) := by
        rw [div_le_iff₀ (by linarith only [htcap_ge1])]
        have hx_le_n : (x : ℝ) ≤ 2 * (n : ℝ) := by
          have hs_le_n : s ≤ (n : ℝ) := div_le_self hn_pos.le (by exact_mod_cast (show 1 ≤ k by omega))
          linarith only [hxhi, ht_s100, hs_le_n, hs_pos]
        nlinarith only [hx_le_n, htcap_ge1, hn_pos]
      have hlog_arg : Real.log ((x : ℝ) / (2 * t_cap)) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) harg_le
      have h1 : 2 * t_cap * (Real.log (n : ℝ) + 2) ≤ (1 / 1000 : ℝ) * s := by
        have hm := mul_le_mul_of_nonneg_right htcap_s (show 0 ≤ 2 * (Real.log (n : ℝ) + 2) by positivity)
        have hrew : s / (Real.log (n : ℝ)) ^ 3 * (2 * (Real.log (n : ℝ) + 2))
            = (2 * (Real.log (n : ℝ) + 2) / (Real.log (n : ℝ)) ^ 3) * s := by ring
        have hfrac : 2 * (Real.log (n : ℝ) + 2) / (Real.log (n : ℝ)) ^ 3 ≤ 1 / 1000 := by
          rw [div_le_iff₀ (pow_pos hlogn_pos 3)]
          have hl2 : (10 : ℝ) ^ 24 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
          nlinarith only [hl2, hlogn]
        nlinarith only [hm, hrew, hfrac, hs_pos]
      have h2 := mul_le_mul_of_nonneg_left (show Real.log ((x : ℝ) / (2 * t_cap)) + 2 ≤ Real.log (n : ℝ) + 2 by linarith only [hlog_arg])
        (show 0 ≤ 2 * t_cap by positivity)
      linarith only [hge, h2, h1, hh_lo, hs_pos]
    have hEa := hE_side a hhaR ha_lo (by linarith only [(abs_le.mp ha_tame).2])
    have hEb := hE_side b hhbR hb_lo (by linarith only [(abs_le.mp hb_tame).2])
    nlinarith only [hmaster, hεtot_le, hqt_h, hlog_hs, hEa, hEb, hh_pos]
  · -- Undersized: `0.85 * s ≤ h < s`, write `δ := (s - h) / s ∈ (0, 0.15]`!
    push Not at hge_s
    have hlog_hs : (h : ℝ) * Real.log ((h : ℝ) / s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh_pos.le (Real.log_nonpos (div_pos hh_pos hs_pos).le ((div_le_one hs_pos).mpr hge_s.le))
    set δ : ℝ := (s - (h : ℝ)) / s
    have hδ_pos : 0 < δ := div_pos (by linarith only [hge_s]) hs_pos
    have hδ_le : δ ≤ 15 / 100 := by dsimp only [δ]; rw [div_le_iff₀ hs_pos]; linarith only [hh_lo]
    have hδs : δ * s = s - (h : ℝ) := div_mul_cancel₀ _ hs_pos.ne'
    by_cases hδ_sm : δ ≤ 1 / (Real.log (n : ℝ)) ^ 2
    · have hqt_le0 : (q_M * t / 2) * (h : ℝ) ≤ 0 := by
        have ht_neg : t ≤ 0 := by dsimp only [t]; linarith only [hge_s]
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [ht_neg, hqM_pos]) hh_pos.le
      set M_u : ℝ := 2 * s / (Real.log (n : ℝ)) ^ 2
      have hMu_pos : 0 < M_u := by dsimp only [M_u]; positivity
      have hE_side : ∀ x : ℕ, (h : ℝ) ≤ (x : ℝ) → (9 / 10 : ℝ) * s ≤ (x : ℝ) → (x : ℝ) ≤ s + t_cap →
          (h : ℝ) * Real.log ((x : ℝ) / (h : ℝ)) - ((x : ℝ) - (h : ℝ)) * Real.log (((x : ℝ) - (h : ℝ)) / (x : ℝ))
            ≤ (1 / 100 : ℝ) * (h : ℝ) := fun x hxh hxlo hxhi => by
        have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hh_pos hxh
        have hM_le_x : M_u ≤ (x : ℝ) := by
          have h1 : M_u ≤ (1 / 10 : ℝ) * s := by
            dsimp only [M_u]; rw [div_le_iff₀ (sq_pos_of_pos hlogn_pos)]
            have hl2 : (20 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
            nlinarith only [hl2, hs_pos]
          linarith only [h1, hxlo, hs_pos]
        have hdiff_le : (x : ℝ) - (h : ℝ) ≤ M_u := by
          have hsh : s - (h : ℝ) ≤ s / (Real.log (n : ℝ)) ^ 2 := by
            rw [← hδs]; have := mul_le_mul_of_nonneg_right hδ_sm hs_pos.le; linarith only [this, show 1 / (Real.log (n : ℝ)) ^ 2 * s = s / (Real.log (n : ℝ)) ^ 2 by ring]
          have ht2 : t_cap ≤ s / (Real.log (n : ℝ)) ^ 2 := by
            refine le_trans htcap_s (div_le_div_of_nonneg_left hs_pos.le (sq_pos_of_pos hlogn_pos) ?_)
            nlinarith only [hlogn]
          dsimp only [M_u]; linarith only [hxhi, hsh, ht2, show 2 * s / (Real.log (n : ℝ)) ^ 2 = s / (Real.log (n : ℝ)) ^ 2 + s / (Real.log (n : ℝ)) ^ 2 by ring]
        have hge := giant_entropy_le_e1 hx_pos hh_pos hxh hMu_pos hM_le_x hdiff_le
        have harg_le : (x : ℝ) / M_u ≤ (Real.log (n : ℝ)) ^ 2 := by
          rw [div_le_iff₀ hMu_pos]
          have hrew : (Real.log (n : ℝ)) ^ 2 * M_u = 2 * s := by dsimp only [M_u]; field_simp [hlogn_pos.ne']
          linarith only [hrew, hxhi, ht_s100, hs_pos]
        have hlog_arg : Real.log ((x : ℝ) / M_u) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
          have h1 := Real.log_le_log (div_pos hx_pos hMu_pos) harg_le
          rwa [Real.log_pow] at h1
        have h2 : M_u * (Real.log ((x : ℝ) / M_u) + 2) ≤ (1 / 1000 : ℝ) * s := by
          have ha : Real.log ((x : ℝ) / M_u) + 2 ≤ Real.log (n : ℝ) := by linarith only [hlog_arg, hlog_logn, hlogn]
          have hm := mul_le_mul_of_nonneg_left ha hMu_pos.le
          have hrew : M_u * Real.log (n : ℝ) = (2 / Real.log (n : ℝ)) * s := by
            dsimp only [M_u]; field_simp [hlogn_pos.ne']
          have hfrac : 2 / Real.log (n : ℝ) ≤ 1 / 1000 := by rw [div_le_iff₀ hlogn_pos]; linarith only [hlogn]
          nlinarith only [hm, hrew, hfrac, hs_pos]
        linarith only [hge, h2, hh_lo, hs_pos]
      have hEa := hE_side a hhaR ha_lo (by linarith only [(abs_le.mp ha_tame).2])
      have hEb := hE_side b hhbR hb_lo (by linarith only [(abs_le.mp hb_tame).2])
      nlinarith only [hmaster, hεtot_le, hqt_le0, hlog_hs, hEa, hEb, hh_pos]
    · push Not at hδ_sm
      -- Large undersized `δ > 1 / (log n)^2`: `(q_M * t / 2) * h ≤ -(85/400) * (log n) * δ * s` crushes `Ea + Eb`!
      have hqt_neg : (q_M * t / 2) * (h : ℝ) ≤ -(2 / 10 : ℝ) * Real.log (n : ℝ) * δ * s := by
        have ht_eq : t = -(δ * s) := by dsimp only [t]; linarith only [hδs]
        have hqs_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by linarith only [hqs_lo, hlogk_ge, hlogn]
        have h1 : (q_M * t / 2) * (h : ℝ) = -(q_M * s / 2) * δ * (h : ℝ) := by rw [ht_eq]; ring
        rw [h1]
        have h2 : (1 / 4 : ℝ) * Real.log (n : ℝ) * δ * ((85 / 100 : ℝ) * s) ≤ (q_M * s / 2) * δ * (h : ℝ) := by
          have ha : (1 / 4 : ℝ) * Real.log (n : ℝ) * δ ≤ (q_M * s / 2) * δ := by nlinarith only [hqs_ge, hδ_pos]
          exact mul_le_mul ha hh_lo (by positivity) (by positivity)
        have hpos : 0 ≤ Real.log (n : ℝ) * δ * s := by positivity
        linarith only [h2, hpos,
          show (1 / 4 : ℝ) * Real.log (n : ℝ) * δ * ((85 / 100 : ℝ) * s) = (85 / 400 : ℝ) * (Real.log (n : ℝ) * δ * s) by ring,
          show (2 / 10 : ℝ) * Real.log (n : ℝ) * δ * s = (80 / 400 : ℝ) * (Real.log (n : ℝ) * δ * s) by ring]
      set M_u : ℝ := 2 * δ * s
      have hMu_pos : 0 < M_u := by dsimp only [M_u]; positivity
      have hE_side : ∀ x : ℕ, (h : ℝ) ≤ (x : ℝ) → (9 / 10 : ℝ) * s ≤ (x : ℝ) → (x : ℝ) ≤ s + t_cap →
          (h : ℝ) * Real.log ((x : ℝ) / (h : ℝ)) - ((x : ℝ) - (h : ℝ)) * Real.log (((x : ℝ) - (h : ℝ)) / (x : ℝ))
            ≤ (1 / 100 : ℝ) * Real.log (n : ℝ) * δ * s := fun x hxh hxlo hxhi => by
        have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hh_pos hxh
        have hM_le_x : M_u ≤ (x : ℝ) := by dsimp only [M_u]; nlinarith only [hδ_le, hxlo, hs_pos]
        have hdiff_le : (x : ℝ) - (h : ℝ) ≤ M_u := by
          have ht_δs : t_cap ≤ δ * s := by
            have h1 : s / (Real.log (n : ℝ)) ^ 3 ≤ s / (Real.log (n : ℝ)) ^ 2 :=
              div_le_div_of_nonneg_left hs_pos.le (sq_pos_of_pos hlogn_pos) (by nlinarith only [hlogn])
            have h2 : s / (Real.log (n : ℝ)) ^ 2 ≤ δ * s := by
              have := mul_le_mul_of_nonneg_right hδ_sm.le hs_pos.le
              linarith only [this, show 1 / (Real.log (n : ℝ)) ^ 2 * s = s / (Real.log (n : ℝ)) ^ 2 by ring]
            exact le_trans htcap_s (le_trans h1 h2)
          dsimp only [M_u]; linarith only [hxhi, hδs, ht_δs]
        have hge := giant_entropy_le_e1 hx_pos hh_pos hxh hMu_pos hM_le_x hdiff_le
        have harg_le : (x : ℝ) / M_u ≤ (Real.log (n : ℝ)) ^ 2 := by
          rw [div_le_iff₀ hMu_pos]
          have h1 : 2 * s ≤ (Real.log (n : ℝ)) ^ 2 * M_u := by
            have h2 := mul_le_mul_of_nonneg_left hδ_sm.le (sq_pos_of_pos hlogn_pos).le
            have hcan : (Real.log (n : ℝ)) ^ 2 * (1 / (Real.log (n : ℝ)) ^ 2) = 1 := by field_simp [hlogn_pos.ne']
            dsimp only [M_u]; nlinarith only [h2, hcan, hs_pos]
          linarith only [h1, hxhi, ht_s100, hs_pos]
        have hlog_arg : Real.log ((x : ℝ) / M_u) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
          have h1 := Real.log_le_log (div_pos hx_pos hMu_pos) harg_le
          rwa [Real.log_pow] at h1
        have hbr : Real.log ((x : ℝ) / M_u) + 2 ≤ (1 / 200 : ℝ) * Real.log (n : ℝ) := by
          linarith only [hlog_arg, hlog_logn, hlogn]
        have hm := mul_le_mul_of_nonneg_left hbr hMu_pos.le
        dsimp only [M_u] at hm
        linarith only [hge, hm, show 2 * δ * s * ((1 / 200 : ℝ) * Real.log (n : ℝ)) = (1 / 100 : ℝ) * Real.log (n : ℝ) * δ * s by ring]
      have hEa := hE_side a hhaR ha_lo (by linarith only [(abs_le.mp ha_tame).2])
      have hEb := hE_side b hhbR hb_lo (by linarith only [(abs_le.mp hb_tame).2])
      have hcrush : (q_M * t / 2) * (h : ℝ) + Ea + Eb ≤ 0 := by
        have hpos : 0 ≤ Real.log (n : ℝ) * δ * s := by positivity
        linarith only [hqt_neg, hEa, hEb, hpos]
      nlinarith only [hmaster, hεtot_le, hlog_hs, hcrush, hh_pos]

set_option maxHeartbeats 600000 in
/-- **Engine 1 Multi-Giant Total Weight Bound:**
Summing `regionIII_giant_bracket_le_engine1` over all `r` giant cells and using convexity of `gFun`
on `[0, 3 / 4]` (`gFun(3/4) < 0.404 < (55/100) * (3/4)` ⇒ `n * gFun(h_G / n) ≤ (55/100) * h_G`),
gives `logWG ≤ -(35 / 100) * h_G`, yielding BOTH:
1. `logWG ≤ -(1 / 4) * r * s`, and
2. `0.49 * n ≤ h_G → logWG ≤ -(1 / 6) * n`. -/
theorem regionIII_giant_weight_le_engine1 {n k : ℕ} {q_M t_cap ε_tot : ℝ}
    (hn : 10000 ≤ n) (hk : 10 ^ 94 ≤ k) (hkn : k ≤ n)
    (hqM_pos : 0 < q_M) (htcap_nn : 0 ≤ t_cap) (hεtot_le : ε_tot ≤ 1 / 40)
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hqs_lo : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : q_M * ((n : ℝ) / (k : ℝ)) / 2 - Real.log (k : ℝ) ≤ 1 / 200)
    (hqtcap_le : q_M * t_cap / 2 ≤ 1 / 100)
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / (Real.log (n : ℝ)) ^ 3)
    (htcap_ge1 : 1 ≤ t_cap)
    (a b : Fin k → ℕ)
    (ha_tame : ∀ i : Fin k, |(a i : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hb_tame : ∀ j : Fin k, |(b j : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (G : Fin k → Fin k → ℕ)
    (hG_giant : ∀ i j : Fin k, 0 < G i j →
      (85 / 100 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (G i j : ℝ) ∧ G i j ≤ a i ∧ G i j ≤ b j)
    (hαG_le : ((∑ i : Fin k, ∑ j : Fin k, G i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let h_G : ℕ := ∑ i : Fin k, ∑ j : Fin k, G i j
    let r : ℕ := ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card
    let logWG : ℝ := (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ))
      + ∑ i : Fin k, ∑ j : Fin k,
          if 0 < G i j then
            (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ))
              - Real.log ((G i j).factorial : ℝ)
              + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ))
              - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
          else 0
    logWG ≤ -(1 / 4 : ℝ) * (r : ℝ) * s ∧
      ((49 / 100 : ℝ) * (n : ℝ) ≤ (h_G : ℝ) → logWG ≤ -(1 / 6 : ℝ) * (n : ℝ)) := by
  intro s h_G r logWG
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  set E : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < G p.1 p.2)
  have hhG_E : (h_G : ℝ) = ∑ p ∈ E, (G p.1 p.2 : ℝ) := by
    dsimp only [h_G]; push_cast; rw [← Fintype.sum_prod_type']
    symm; refine Finset.sum_subset (Finset.subset_univ E) fun p _ hp => ?_
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hp
    simp [hp]
  -- Step 1: Sum `regionIII_giant_bracket_le_engine1` over all giant cells `≤ -(9/10) * h_G`!
  have hsum_giants :
      (∑ i : Fin k, ∑ j : Fin k,
          if 0 < G i j then
            (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ))
              - Real.log ((G i j).factorial : ℝ)
              + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ))
              - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
          else 0)
      ≤ -(9 / 10 : ℝ) * (h_G : ℝ) := by
    calc
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, if 0 < G i j then -(9 / 10 : ℝ) * (G i j : ℝ) else 0 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs with hpos
            · obtain ⟨hlo, hha, hhb⟩ := hG_giant i j hpos
              exact regionIII_giant_bracket_le_engine1 hn hk hkn hqM_pos htcap_nn hεtot_le hk_lo
                hlogn hqs_lo hqs_hi hqtcap_le htcap_s htcap_ge1 (ha_tame i) (hb_tame j) hlo hha hhb
            · exact le_rfl
      _ = -(9 / 10 : ℝ) * (h_G : ℝ) := by
            rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
            change ∑ p ∈ E, -(9 / 10 : ℝ) * (G p.1 p.2 : ℝ) = _
            rw [← Finset.mul_sum, hhG_E]
  -- Step 2: Convexity of `gFun` on `[0, 3 / 4]`: `n * gFun (h_G / n) ≤ (55 / 100) * h_G`!
  have hg_secant : (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ)) ≤ (55 / 100 : ℝ) * (h_G : ℝ) := by
    set α : ℝ := (h_G : ℝ) / (n : ℝ)
    have hα0 : 0 ≤ α := by dsimp only [α]; positivity
    set u : ℝ := (4 / 3 : ℝ) * α
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith only [hα0]
    have hu1 : u ≤ 1 := by dsimp only [u]; linarith only [hαG_le]
    have hconv := gFun_convexOn.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
      (show (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
      (show 0 ≤ 1 - u by linarith only [hu1]) hu0 (by ring)
    have hpt : (1 - u) • (0 : ℝ) + u • (3 / 4 : ℝ) = α := by dsimp only [u]; simp only [smul_eq_mul]; ring
    rw [hpt, gFun_zero] at hconv
    simp only [smul_eq_mul, mul_zero, zero_add] at hconv
    have hg34 : gFun (3 / 4 : ℝ) ≤ (55 / 100 : ℝ) * (3 / 4 : ℝ) := by
      unfold gFun
      have h14 : 1 - (3 / 4 : ℝ) = 1 / 4 := by norm_num
      rw [h14, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      have hln2 := Real.log_two_gt_d9
      push_cast; linarith only [hln2]
    have hg_le : gFun α ≤ (55 / 100 : ℝ) * α := by
      have h1 := mul_le_mul_of_nonneg_left hg34 hu0
      have h2 : u * ((55 / 100 : ℝ) * (3 / 4 : ℝ)) = (55 / 100 : ℝ) * α := by dsimp only [u]; ring
      linarith only [hconv, h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hg_le hn_pos.le
    have hrew : (n : ℝ) * ((55 / 100 : ℝ) * α) = (55 / 100 : ℝ) * (h_G : ℝ) := by
      dsimp only [α]; field_simp [hn_pos.ne']
    linarith only [hmul, hrew]
  have hlogWG_hG : logWG ≤ -(35 / 100 : ℝ) * (h_G : ℝ) := by
    dsimp only [logWG]; linarith only [hsum_giants, hg_secant]
  -- Deduce both consequences from `logWG ≤ -(35 / 100) * h_G`!
  have hhG_ge_rs : (85 / 100 : ℝ) * (r : ℝ) * s ≤ (h_G : ℝ) := by
    rw [hhG_E]
    calc
      (85 / 100 : ℝ) * (r : ℝ) * s = ∑ _p ∈ E, ((85 / 100 : ℝ) * s) := by
            rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [r, E]; ring
      _ ≤ ∑ p ∈ E, (G p.1 p.2 : ℝ) := Finset.sum_le_sum fun p hp => (hG_giant p.1 p.2 (Finset.mem_filter.mp hp).2).1
  refine ⟨?_, ?_⟩
  · nlinarith only [hlogWG_hG, hhG_ge_rs, show 0 ≤ (r : ℝ) * s by positivity]
  · intro hhG49; nlinarith only [hlogWG_hG, hhG49, hn_pos]

/-! ### Part 4: Engine 1 Region III Profile-Average & Asymptotic Closure (`R_III ≤ n^{-1/20}`) -/

set_option maxHeartbeats 1200000 in
/-- **Engine 1 Deterministic Region-III Profile-Average Bound (`≤ n^{-1/20}`):**
For any two tame colorings `σ, τ₀`, the uniform profile average of
`1_{isRegionIII ρ_D (1/4) σ τ} * P(σ ∧ τ) / (P(σ) * P(τ))` is `≤ n^{-1/20}`. -/
theorem regionIII_profile_avg_single_engine1 {n M k s_max : ℕ} {t_cap : ℝ}
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2) (hs_max : 1 ≤ s_max)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hqs_close : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (hqtcap_le : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * t_cap / 2 ≤ 1 / 100)
    (htcap_nn : 0 ≤ t_cap) (htcap_ge1 : 1 ≤ t_cap) (htcap_sq : t_cap ^ 2 ≤ 2 * ((n : ℝ) / (k : ℝ)))
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / (Real.log (n : ℝ)) ^ 3)
    (hs_max_lo : (n : ℝ) / (k : ℝ) ≤ (s_max : ℝ))
    (hs_max_add : (s_max : ℝ) ≤ (n : ℝ) / (k : ℝ) + t_cap)
    (σ τ₀ : Fin n → Fin k)
    (hσ_tame : ∀ i : Fin k, |((colorClassFinset σ i).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hτ_tame : ∀ j : Fin k, |((colorClassFinset τ₀ j).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max) :
    let b : Fin k → ℕ := fun j => (colorClassFinset τ₀ j).card
    let ρ : ℕ := engine1Cutoff n s_max
    (∑ τ ∈ mapsWithProfile (n := n) b,
        if isRegionIII ρ (1 / 4 : ℝ) σ τ then
          gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
            / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G τ))
        else 0) / ((mapsWithProfile (n := n) b).card : ℝ)
      ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  intro b ρ
  set N : ℕ := n.choose 2
  set F₁ : ℕ := (monoEdges σ).card
  set F₂ : ℕ := (monoEdges τ₀).card
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set a : Fin k → ℕ := fun i => (colorClassFinset σ i).card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hn14_sm : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
  have hpM_sm : p_M ≤ 1 / 50000 := by linarith only [hpM_hi, hn14_sm]
  have hqM_pos : 0 < q_M := by
    dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm]), hpM_pos]
  have ht_s10 : t_cap ≤ (1 / 10 : ℝ) * s := by
    have hlog2 : (100 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
    have hlog3 : (10 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn, hlog2]
    have h1 := (le_div_iff₀ (pow_pos hlogn_pos 3)).mp htcap_s
    nlinarith only [h1, hlog3, htcap_nn]
  have hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [hs_max_add, ht_s10]
  have hs_ge_rpow : (n : ℝ) ^ (12 / 100 : ℝ) ≤ s := by
    dsimp only [s]; rw [le_div_iff₀ hk_pos]
    have hmul : (n : ℝ) ^ (12 / 100 : ℝ) * (n : ℝ) ^ (88 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hk_hi, hmul, Real.rpow_pos_of_pos hn_pos (12 / 100 : ℝ)]
  have hs_ge_log2 : (Real.log (n : ℝ)) ^ 2 ≤ s :=
    le_trans hlog2_rpow (le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) hs_ge_rpow)
  have hs_ge1000 : 1000 ≤ s := by nlinarith only [hs_ge_log2, hlogn]
  have ha_pos : ∀ i : Fin k, 1 ≤ a i := fun i => by
    have h1 : (9 / 10 : ℝ) * s ≤ (a i : ℝ) := by linarith only [(abs_le.mp (hσ_tame i)).1, ht_s10]
    exact_mod_cast (show (1 : ℝ) ≤ (a i : ℝ) by linarith only [h1, hs_ge1000])
  have hb_pos : ∀ j : Fin k, 1 ≤ b j := fun j => by
    have h1 : (9 / 10 : ℝ) * s ≤ (b j : ℝ) := by linarith only [(abs_le.mp (hτ_tame j)).1, ht_s10]
    exact_mod_cast (show (1 : ℝ) ≤ (b j : ℝ) by linarith only [h1, hs_ge1000])
  have hρ_ge_4log : 4 * Real.log (n : ℝ) ≤ (ρ : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  have hρ_pos : 1 ≤ ρ := by exact_mod_cast (show (1 : ℝ) ≤ (ρ : ℝ) by linarith only [hρ_ge_4log, hlogn])
  have hF_le_N8 : ∀ ρ₀ : Fin n → Fin k, (∀ c, (colorClassFinset ρ₀ c).card ≤ s_max) →
      ((monoEdges ρ₀).card : ℝ) ≤ (N : ℝ) / 8 := fun ρ₀ hρ₀ => by
    rw [card_monoEdges ρ₀]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card.choose 2 : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := by
      have ha : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) * (s_max : ℝ) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset ρ₀ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ₀ c
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ₀ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ₀
      rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha; exact ha
    have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by
      have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1000 ≤ k by omega)
      have hs_le : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
      linarith only [hs_max_hi, hs_le, hn_pos]
    nlinarith only [h1, hsmax_n, hN_ge, hn_pos]
  -- Step 1: Convert `mapsWithProfile b` average to `Equiv.Perm (Fin n)` average & rewrite via `hypergeomOverlapRatio`!
  have hτ₀_mem : τ₀ ∈ mapsWithProfile (n := n) b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  rw [avg_mapsWithProfile_eq_avg_perm b τ₀ hτ₀_mem]
  have hrew_perm :
      (∑ π : Equiv.Perm (Fin n),
          if isRegionIII ρ (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) then
            gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G (fun v => τ₀ (π v)))
              / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G (fun v => τ₀ (π v))))
          else 0)
        = ∑ π : Equiv.Perm (Fin n),
            if isRegionIII ρ (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) then
              hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
            else 0 := by
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs
    · have hprof_π : ∀ j : Fin k, (colorClassFinset (fun v => τ₀ (π v)) j).card = b j := fun j => by
        dsimp only [b]; unfold colorClassFinset
        refine Finset.card_bij (fun v _ => π v) ?_ (fun _ _ _ _ h => π.injective h) ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        · intro w hw; exact ⟨π.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, π.apply_symm_apply w⟩
      have hFτ_eq : (monoEdges (fun v => τ₀ (π v))).card = F₂ := by
        dsimp only [F₂]; rw [card_monoEdges, card_monoEdges]
        exact Finset.sum_congr rfl fun j _ => by rw [hprof_π j]
      have hF1_N8 := hF_le_N8 σ hσ_max
      have hF2_N8 := hF_le_N8 τ₀ hτ_max
      have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
      have hF_sum : F₁ + F₂ ≤ N := by
        exact_mod_cast (show ((F₁ + F₂ : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF1_N8, hF2_N8, hN_pos])
      have hm1 : M ≤ N - F₁ := by
        have hnat : F₁ + M ≤ N := by exact_mod_cast (show ((F₁ + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF1_N8, hM_N8, hN_pos])
        omega
      have hm2 : M ≤ N - F₂ := by
        have hnat : F₂ + M ≤ N := by exact_mod_cast (show ((F₂ + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF2_N8, hM_N8, hN_pos])
        omega
      rw [gnmProb_isProperMap_and_div_eq_hypergeomOverlapRatio σ (fun v => τ₀ (π v))
        (by dsimp only [F₁, F₂] at hF_sum; rw [hFτ_eq]; exact hF_sum)
        (by dsimp only [F₁] at hm1; exact hm1)
        (by dsimp only [F₂] at hm2; rw [hFτ_eq]; exact hm2), hFτ_eq]
    · rfl
  rw [hrew_perm]
  -- Step 2: Stratify Region III permutations by `heavySkeletonAt ρ σ (τ₀ ∘ π)`!
  let R3Perms : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π => isRegionIII ρ (1 / 4 : ℝ) σ (fun v => τ₀ (π v))
  let ValidSkel : Finset (Fin k → Fin k → ℕ) :=
    R3Perms.image fun π => heavySkeletonAt ρ σ (fun v => τ₀ (π v))
  have hstrat :
      (∑ π : Equiv.Perm (Fin n),
          if isRegionIII ρ (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) then
            hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
          else 0) / (n.factorial : ℝ)
        ≤ ∑ H ∈ ValidSkel,
            (∑ π : Equiv.Perm (Fin n),
                if heavySkeletonAt ρ σ (fun v => τ₀ (π v)) = H then
                  hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
                else 0) / (n.factorial : ℝ) := by
    rw [← Finset.sum_div, ← Finset.sum_filter]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π => heavySkeletonAt ρ σ (fun v => τ₀ (π v)))
      (t := ValidSkel) (fun π hπ => Finset.mem_image.mpr ⟨π, hπ, rfl⟩)]
    refine Finset.sum_le_sum fun H _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun π _ _ => by unfold hypergeomOverlapRatio; positivity
    intro π hπ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
  refine le_trans hstrat ?_
  -- Step 3: Split `H = giantOf H + medOf H`, with `ε_tot := 1 / 40` and medium multiplier `exp ((25/10) * m)`!
  let giantOf : (Fin k → Fin k → ℕ) → (Fin k → Fin k → ℕ) :=
    fun H i j => if (85 / 100 : ℝ) * s ≤ (H i j : ℝ) then H i j else 0
  let medOf : (Fin k → Fin k → ℕ) → (Fin k → Fin k → ℕ) :=
    fun H i j => if (H i j : ℝ) < (85 / 100 : ℝ) * s then H i j else 0
  set m₂ : ℕ := Nat.floor ((85 / 100 : ℝ) * s)
  set ε_tot : ℝ := 1 / 40
  let w_cell : Fin k → Fin k → ℕ → ℝ := fun i j m =>
    (((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ) * Real.exp (q_M * (m.choose 2 : ℝ))
  let M_wt : (Fin k → Fin k → ℕ) → ℝ := fun Hm =>
    ∏ i : Fin k, ∏ j : Fin k, if Hm i j = 0 then (1 : ℝ) else Real.exp ((25 / 10 : ℝ) * (Hm i j : ℝ)) * w_cell i j (Hm i j)
  have hH_props : ∀ H ∈ ValidSkel,
      (∀ i j : Fin k, H i j = 0 ∨ ρ ≤ H i j) ∧
      (∃ i j : Fin k, ρ ≤ H i j) ∧
      (∀ i : Fin k, ∑ j : Fin k, H i j ≤ a i) ∧
      (∀ j : Fin k, ∑ i : Fin k, H i j ≤ b j) ∧
      (∀ i j : Fin k, H i j = giantOf H i j + medOf H i j) ∧
      (∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => 0 < giantOf H i j)).card ≤ 1) ∧
      (∀ j : Fin k, (Finset.univ.filter (fun i : Fin k => 0 < giantOf H i j)).card ≤ 1) ∧
      (((∑ i : Fin k, ∑ j : Fin k, giantOf H i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4) ∧
      (∀ i j : Fin k, medOf H i j = 0 ∨ medOf H i j ∈ Finset.Icc ρ m₂) := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨π, hπ, rfl⟩
    have hR3 : isRegionIII ρ (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) := (Finset.mem_filter.mp hπ).2
    have htrich : ∀ i j, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j = 0 ∨ ρ ≤ heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j := by
      intro i j; unfold heavySkeletonAt; split_ifs with hge; right; exact hge; left; rfl
    have hne : ∃ i j, ρ ≤ heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j := by
      have hnotI := hR3.1; unfold isRegionI at hnotI; push Not at hnotI
      rcases hnotI with ⟨i, j, hij⟩
      exact ⟨i, j, by unfold heavySkeletonAt; simp only [hij, ↓reduceIte]⟩
    have hrow : ∀ i, ∑ j : Fin k, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j ≤ a i := fun i => by
      calc ∑ j : Fin k, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j
          ≤ ∑ j : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i j :=
            Finset.sum_le_sum fun j _ => by unfold heavySkeletonAt; split_ifs <;> omega
        _ = a i := sum_overlapMatrix_col σ (fun v => τ₀ (π v)) i
    have hcol : ∀ j, ∑ i : Fin k, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j ≤ b j := fun j => by
      calc ∑ i : Fin k, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j
          ≤ ∑ i : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i j :=
            Finset.sum_le_sum fun i _ => by unfold heavySkeletonAt; split_ifs <;> omega
        _ = b j := by
            rw [sum_overlapMatrix_row]; dsimp only [b]; unfold colorClassFinset
            refine Finset.card_bij (fun v _ => π v) ?_ (fun _ _ _ _ h => π.injective h) ?_
            · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
            · intro w hw; exact ⟨π.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, π.apply_symm_apply w⟩
    have hadd : ∀ i j, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j
        = giantOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j + medOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j := by
      intro i j; dsimp only [giantOf, medOf]
      by_cases hge : (85 / 100 : ℝ) * s ≤ (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j : ℝ)
      · simp only [hge, not_lt.mpr hge, ↓reduceIte, add_zero]
      · simp only [hge, not_le.mp hge, ↓reduceIte, zero_add]
    have hmrow : ∀ i, (Finset.univ.filter (fun j : Fin k => 0 < giantOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j)).card ≤ 1 := by
      intro i; refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_; by_contra hne_j
      have h1 : (85 / 100 : ℝ) * s ≤ (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j₁ : ℝ) := by
        have hp := (Finset.mem_filter.mp hj₁).2; dsimp only [giantOf] at hp; split_ifs at hp with hge; exact hge; omega
      have h2 : (85 / 100 : ℝ) * s ≤ (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j₂ : ℝ) := by
        have hp := (Finset.mem_filter.mp hj₂).2; dsimp only [giantOf] at hp; split_ifs at hp with hge; exact hge; omega
      have hsum2 : heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j₁ + heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j₂ ≤ a i :=
        le_trans (by rw [← Finset.sum_pair hne_j]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) (hrow i)
      have ha_ub : (a i : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp (hσ_tame i)).2, ht_s10]
      have hsum2R : (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j₁ : ℝ) + (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j₂ : ℝ) ≤ (a i : ℝ) := by
        exact_mod_cast hsum2
      linarith only [h1, h2, hsum2R, ha_ub, hs_pos]
    have hmcol : ∀ j, (Finset.univ.filter (fun i : Fin k => 0 < giantOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j)).card ≤ 1 := by
      intro j; refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_; by_contra hne_i
      have h1 : (85 / 100 : ℝ) * s ≤ (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i₁ j : ℝ) := by
        have hp := (Finset.mem_filter.mp hi₁).2; dsimp only [giantOf] at hp; split_ifs at hp with hge; exact hge; omega
      have h2 : (85 / 100 : ℝ) * s ≤ (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i₂ j : ℝ) := by
        have hp := (Finset.mem_filter.mp hi₂).2; dsimp only [giantOf] at hp; split_ifs at hp with hge; exact hge; omega
      have hsum2 : heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i₁ j + heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i₂ j ≤ b j := by
        calc _ = ∑ i ∈ ({i₁, i₂} : Finset (Fin k)), heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j := (Finset.sum_pair hne_i).symm
          _ ≤ ∑ i : Fin k, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ b j := hcol j
      have hb_ub : (b j : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp (hτ_tame j)).2, ht_s10]
      have hsum2R : (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i₁ j : ℝ) + (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i₂ j : ℝ) ≤ (b j : ℝ) := by
        exact_mod_cast hsum2
      linarith only [h1, h2, hsum2R, hb_ub, hs_pos]
    have hαG : ((∑ i : Fin k, ∑ j : Fin k, giantOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4 := by
      let G0 := giantOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v)))
      let U_m : Finset (Fin k) := Finset.univ.filter fun i => ∃ j, 0 < G0 i j
      let V_m : Finset (Fin k) := Finset.univ.filter fun j => ∃ i, 0 < G0 i j
      have hmatch_ex : ∀ i ∈ U_m, ∃ j, 0 < G0 i j := fun i hi => (Finset.mem_filter.mp hi).2
      choose f_m hf_m using hmatch_ex
      have hf_mem : ∀ i (hi : i ∈ U_m), f_m i hi ∈ V_m := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hf_m i hi⟩⟩
      have hf_inj : ∀ i₁ (h₁ : i₁ ∈ U_m) i₂ (h₂ : i₂ ∈ U_m), f_m i₁ h₁ = f_m i₂ h₂ → i₁ = i₂ := by
        intro i₁ h₁ i₂ h₂ heq
        exact Finset.card_le_one.mp (hmcol (f_m i₁ h₁))
          i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_m i₁ h₁⟩)
          i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hf_m i₂ h₂⟩)
      have hbij_UV : U_m.card = V_m.card := by
        refine Finset.card_bij (fun i hi => f_m i hi) hf_mem hf_inj ?_
        intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨i, hij⟩
        have hi : i ∈ U_m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hij⟩⟩
        exact ⟨i, hi, Finset.card_le_one.mp (hmrow i) (f_m i hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_m i hi⟩)
          j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩
      let e_rest : {i : Fin k // i ∈ U_mᶜ} ≃ {j : Fin k // j ∈ V_mᶜ} :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl, hbij_UV])
      let ρ_fun : Fin k → Fin k := fun i =>
        if hi : i ∈ U_m then f_m i hi else (e_rest ⟨i, Finset.mem_compl.mpr hi⟩).1
      have hρ_inj : Function.Injective ρ_fun := by
        intro i₁ i₂ heq; dsimp only [ρ_fun] at heq
        by_cases h1 : i₁ ∈ U_m <;> by_cases h2 : i₂ ∈ U_m
        · simp only [h1, h2, ↓reduceDIte] at heq; exact hf_inj i₁ h1 i₂ h2 heq
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact (Finset.mem_compl.mp (e_rest ⟨i₂, Finset.mem_compl.mpr h2⟩).2 (heq ▸ hf_mem i₁ h1)).elim
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact (Finset.mem_compl.mp (e_rest ⟨i₁, Finset.mem_compl.mpr h1⟩).2 (heq.symm ▸ hf_mem i₂ h2)).elim
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact congrArg Subtype.val (e_rest.injective (Subtype.ext heq))
      let ρp : Equiv.Perm (Fin k) := Equiv.ofBijective ρ_fun ((Finite.injective_iff_bijective).mp hρ_inj)
      have hdiag_ge : ∑ i : Fin k, ∑ j : Fin k, G0 i j ≤ ∑ i : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i (ρp i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ U_m
        · have hsing : ∑ j : Fin k, G0 i j = G0 i (f_m i hi) := by
            rw [Finset.sum_eq_single (f_m i hi)]
            · intro j _ hne; by_contra hpos
              exact hne (Finset.card_le_one.mp (hmrow i) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hpos⟩)
                (f_m i hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_m i hi⟩))
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsing, show ρp i = f_m i hi from by change ρ_fun i = _; simp [ρ_fun, hi]]
          dsimp only [G0, giantOf, heavySkeletonAt]; split_ifs <;> omega
        · have hzero : ∑ j : Fin k, G0 i j = 0 := Finset.sum_eq_zero fun j _ => by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, Nat.pos_of_ne_zero hne⟩⟩)
          rw [hzero]; exact Nat.zero_le _
      have hnotII := hR3.2; unfold isRegionII at hnotII; push Not at hnotII
      have hmov_gt := hnotII ρp; unfold movedVertices at hmov_gt
      rw [Nat.cast_sub (sum_overlapMatrix_perm_le_n σ (fun v => τ₀ (π v)) ρp)] at hmov_gt
      have hdiagR : ((∑ i : Fin k, ∑ j : Fin k, G0 i j : ℕ) : ℝ)
          ≤ ((∑ i : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i (ρp i) : ℕ) : ℝ) := by exact_mod_cast hdiag_ge
      rw [div_le_iff₀ hn_pos]; linarith only [hmov_gt, hdiagR]
    have hmed_Icc : ∀ i j, medOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j = 0 ∨
        medOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j ∈ Finset.Icc ρ m₂ := by
      intro i j; dsimp only [medOf]
      by_cases hlt : (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j : ℝ) < (85 / 100 : ℝ) * s
      · simp only [hlt, ↓reduceIte]
        rcases htrich i j with h0 | hge
        · left; exact h0
        · right; exact Finset.mem_Icc.mpr ⟨hge, Nat.le_floor hlt.le⟩
      · simp only [hlt, ↓reduceIte, true_or]
    exact ⟨htrich, hne, hrow, hcol, hadd, hmrow, hmcol, hαG, hmed_Icc⟩
  -- Step 4: Per-skeleton weight bound!
  have hskel_bound : ∀ H ∈ ValidSkel,
      let G := giantOf H
      let Hm := medOf H
      let h_G : ℕ := ∑ i : Fin k, ∑ j : Fin k, G i j
      let h_med : ℕ := ∑ i : Fin k, ∑ j : Fin k, Hm i j
      let r : ℕ := ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card
      (∑ π : Equiv.Perm (Fin n),
          if heavySkeletonAt ρ σ (fun v => τ₀ (π v)) = H then
            hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
          else 0) / (n.factorial : ℝ)
        ≤ (if r = 0 then
              if 2 * (h_G + h_med) ≤ n then 3 * M_wt Hm
              else 3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) * M_wt Hm
            else
              3 * Real.exp (-(1 / 20 : ℝ) * (r : ℝ) * s) * M_wt Hm) := by
    intro H hH G Hm h_G h_med r
    obtain ⟨_, _, hrow, hcol, hadd, hmrow, hmcol, hαG, _⟩ := hH_props H hH
    set h : ℕ := ∑ i : Fin k, ∑ j : Fin k, H i j
    have hh_eq : h = h_G + h_med := by
      dsimp only [h, h_G, h_med]
      calc ∑ i : Fin k, ∑ j : Fin k, H i j
          = ∑ i : Fin k, ∑ j : Fin k, (G i j + Hm i j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hadd i j
        _ = _ := by simp_rw [Finset.sum_add_distrib]
    have hh_le_n : h ≤ n := by
      calc h = ∑ i : Fin k, ∑ j : Fin k, H i j := rfl
        _ ≤ ∑ i : Fin k, a i := Finset.sum_le_sum fun i _ => hrow i
        _ = n := sum_card_colorClassFinset σ
    have hsum_a' : ∑ i : Fin k, (a i - ∑ j : Fin k, H i j) = n - h := by
      have h1 : ∑ i : Fin k, (a i - ∑ j : Fin k, H i j) + ∑ i : Fin k, ∑ j : Fin k, H i j = ∑ i : Fin k, a i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hrow i)
      have h2 : ∑ i : Fin k, a i = n := sum_card_colorClassFinset σ
      omega
    have hsum_b' : ∑ j : Fin k, (b j - ∑ i : Fin k, H i j) = n - h := by
      have h1 : ∑ j : Fin k, (b j - ∑ i : Fin k, H i j) + ∑ j : Fin k, ∑ i : Fin k, H i j = ∑ j : Fin k, b j := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hcol j)
      have h2 : ∑ j : Fin k, b j = n := sum_card_colorClassFinset τ₀
      have h3 : ∑ j : Fin k, ∑ i : Fin k, H i j = h := by rw [Finset.sum_comm]
      omega
    obtain ⟨σ', hσ'⟩ := exists_coloring_of_profile_e1 (fun i => a i - ∑ j : Fin k, H i j) hsum_a'
    obtain ⟨τ', hτ'⟩ := exists_coloring_of_profile_e1 (fun j => b j - ∑ i : Fin k, H i j) hsum_b'
    have hdec := perm_heavy_skeleton_decomp_r0 (r₀ := ρ) hρ_pos σ τ₀ H hrow hcol σ' τ' hσ' hτ'
      (fun c => hypergeomOverlapRatio N M F₁ F₂ c) (fun _ => by unfold hypergeomOverlapRatio; positivity)
    dsimp only at hdec
    set P_ex : ℝ := (((n - h).factorial : ℝ) / (n.factorial : ℝ))
      * (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ)))
      * (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ)))
      * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ))
    have hPex_pos : 0 < P_ex := by
      dsimp only [P_ex]
      exact mul_pos (mul_pos (mul_pos
        (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
        (Finset.prod_pos fun i _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
        (Finset.prod_pos fun j _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
        (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    have hlog_Pex : Real.log P_ex
        ≤ (∑ i : Fin k, ∑ j : Fin k,
              ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)))
          + (n : ℝ) * gFun ((h : ℝ) / (n : ℝ))
          - ∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, H i j : ℕ) : ℝ) / (a i : ℝ))
          - ∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, H i j : ℕ) : ℝ) / (b j : ℝ))
          + (1 / 200 : ℝ) * (h : ℝ) := by
      have hPex_rew : P_ex
          = (1 / ((n.factorial : ℝ) / (((n - h).factorial : ℝ) * (n : ℝ) ^ h)))
            * (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)))
            * (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)))
            * (∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ)) := by
        have hpow_a : ∏ i : Fin k, ∏ j : Fin k, (a i : ℝ) ^ (H i j) = ∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j) :=
          Finset.prod_congr rfl fun i _ => Finset.prod_pow_eq_pow_sum Finset.univ (fun j => H i j) (a i : ℝ)
        have hpow_b : ∏ i : Fin k, ∏ j : Fin k, (b j : ℝ) ^ (H i j) = ∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j) := by
          rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum Finset.univ (fun i => H i j) (b j : ℝ)
        have hpow_n : ∏ i : Fin k, ∏ j : Fin k, (n : ℝ) ^ (H i j) = (n : ℝ) ^ h := by
          dsimp only [h]
          calc ∏ i : Fin k, ∏ j : Fin k, (n : ℝ) ^ (H i j)
              = ∏ i : Fin k, (n : ℝ) ^ (∑ j : Fin k, H i j) := Finset.prod_congr rfl fun i _ => Finset.prod_pow_eq_pow_sum Finset.univ (fun j => H i j) (n : ℝ)
            _ = (n : ℝ) ^ (∑ i : Fin k, ∑ j : Fin k, H i j) := Finset.prod_pow_eq_pow_sum Finset.univ (fun i => ∑ j : Fin k, H i j) (n : ℝ)
        have hprod4 : ∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ)
            = ((∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j)) * (∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j)) / (n : ℝ) ^ h)
                * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ)) := by
          simp_rw [div_pow, mul_pow, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
          rw [hpow_a, hpow_b, hpow_n]; simp only [Finset.prod_const_one]; ring
        have hprod2 : ∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j))
            = (∏ i : Fin k, ((a i).factorial : ℝ) / ((a i - ∑ j : Fin k, H i j).factorial : ℝ)) / (∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j)) := by
          simp_rw [← div_div, Finset.prod_div_distrib]
        have hprod3 : ∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j))
            = (∏ j : Fin k, ((b j).factorial : ℝ) / ((b j - ∑ i : Fin k, H i j).factorial : ℝ)) / (∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j)) := by
          simp_rw [← div_div, Finset.prod_div_distrib]
        rw [hprod2, hprod3, hprod4]
        have hpa : (∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j)) ≠ 0 := ne_of_gt (Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (ha_pos i)) _)
        have hpb : (∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j)) ≠ 0 := ne_of_gt (Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.mpr (hb_pos j)) _)
        have hpn : (n : ℝ) ^ h ≠ 0 := ne_of_gt (pow_pos hn_pos h)
        have hnf : (n.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))
        have hnhf : ((n - h).factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))
        dsimp only [P_ex]; field_simp [hpa, hpb, hpn, hnf, hnhf]
      have hp1_pos : (0 : ℝ) < 1 / ((n.factorial : ℝ) / (((n - h).factorial : ℝ) * (n : ℝ) ^ h)) :=
        one_div_pos.mpr (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hn_pos h)))
      have hp2_pos : (0 : ℝ) < ∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)) :=
        Finset.prod_pos fun i _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (ha_pos i)) _))
      have hp3_pos : (0 : ℝ) < ∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)) :=
        Finset.prod_pos fun j _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (hb_pos j)) _))
      have hp4_pos : (0 : ℝ) < ∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ) :=
        Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
          div_pos (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
      rw [hPex_rew,
          Real.log_mul (ne_of_gt (mul_pos (mul_pos hp1_pos hp2_pos) hp3_pos)) (ne_of_gt hp4_pos),
          Real.log_mul (ne_of_gt (mul_pos hp1_pos hp2_pos)) (ne_of_gt hp3_pos),
          Real.log_mul (ne_of_gt hp1_pos) (ne_of_gt hp2_pos), one_div, Real.log_inv]
      have hlog_p2 : Real.log (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)))
          = ∑ i : Fin k, Real.log (((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j))) :=
        Real.log_prod fun i _ => ne_of_gt (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (ha_pos i)) _)))
      have hlog_p3 : Real.log (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)))
          = ∑ j : Fin k, Real.log (((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j))) :=
        Real.log_prod fun j _ => ne_of_gt (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (hb_pos j)) _)))
      have hlog_p4 : Real.log (∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ))
          = ∑ i : Fin k, ∑ j : Fin k, ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)) := by
        rw [Real.log_prod fun i _ => ne_of_gt (Finset.prod_pos fun j _ => div_pos (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_prod fun j _ => ne_of_gt (div_pos (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.log_div (ne_of_gt (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _)) (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))), Real.log_pow]
      rw [hlog_p2, hlog_p3, hlog_p4]
      have hden_ge := log_falling_div_pow_ge_neg_g (by omega : 1 ≤ n) hh_le_n
      have herr_coef : ∀ x : ℕ, (9 / 10 : ℝ) * s ≤ (x : ℝ) → (x : ℝ) ≤ (n : ℝ) →
          4 * Real.log (Real.exp 1 * (x : ℝ)) / (x : ℝ) ≤ 1 / 400 := fun x hx_lo hx_hi => by
        have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith only [hx_lo, hs_pos]
        have hlogx : Real.log (Real.exp 1 * (x : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
          rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) hx_pos.ne', Real.log_exp]
          have := Real.log_le_log hx_pos hx_hi; linarith only [this, hlogn]
        rw [div_le_div_iff₀ hx_pos (by norm_num)]
        have hx_ge : (9 / 10 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (x : ℝ) := by nlinarith only [hx_lo, hs_ge_log2]
        nlinarith only [hlogx, hx_ge, hlogn]
      have hsum_row : ∑ i : Fin k, Real.log (((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)))
          ≤ -(∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, H i j : ℕ) : ℝ) / (a i : ℝ))) + (1 / 400 : ℝ) * (h : ℝ) := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => log_falling_div_pow_le_neg_g_err (ha_pos i) (hrow i)
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1
        have h2 : ∑ i : Fin k, 4 * Real.log (Real.exp 1 * (a i : ℝ)) / (a i : ℝ) * ((∑ j : Fin k, H i j : ℕ) : ℝ)
            ≤ (1 / 400 : ℝ) * (h : ℝ) := by
          have ha_err : ∀ i : Fin k, 4 * Real.log (Real.exp 1 * (a i : ℝ)) / (a i : ℝ) ≤ 1 / 400 := fun i =>
            herr_coef (a i) (by linarith only [(abs_le.mp (hσ_tame i)).1, ht_s10])
              (by exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (le_of_eq (sum_card_colorClassFinset σ)))
          calc
            _ ≤ ∑ i : Fin k, (1 / 400 : ℝ) * ((∑ j : Fin k, H i j : ℕ) : ℝ) :=
                  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha_err i) (Nat.cast_nonneg _)
            _ = (1 / 400 : ℝ) * (h : ℝ) := by rw [← Finset.mul_sum]; congr 1; dsimp only [h]; push_cast; rfl
        linarith only [h1, h2]
      have hsum_col : ∑ j : Fin k, Real.log (((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)))
          ≤ -(∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, H i j : ℕ) : ℝ) / (b j : ℝ))) + (1 / 400 : ℝ) * (h : ℝ) := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ => log_falling_div_pow_le_neg_g_err (hb_pos j) (hcol j)
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1
        have h2 : ∑ j : Fin k, 4 * Real.log (Real.exp 1 * (b j : ℝ)) / (b j : ℝ) * ((∑ i : Fin k, H i j : ℕ) : ℝ)
            ≤ (1 / 400 : ℝ) * (h : ℝ) := by
          have hb_err : ∀ j : Fin k, 4 * Real.log (Real.exp 1 * (b j : ℝ)) / (b j : ℝ) ≤ 1 / 400 := fun j =>
            herr_coef (b j) (by linarith only [(abs_le.mp (hτ_tame j)).1, ht_s10])
              (by exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_of_eq (sum_card_colorClassFinset τ₀)))
          calc
            _ ≤ ∑ j : Fin k, (1 / 400 : ℝ) * ((∑ i : Fin k, H i j : ℕ) : ℝ) :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb_err j) (Nat.cast_nonneg _)
            _ = (1 / 400 : ℝ) * (h : ℝ) := by rw [← Finset.mul_sum]; congr 1; dsimp only [h]; rw [Finset.sum_comm]; push_cast; rfl
        linarith only [h1, h2]
      linarith only [hden_ge, hsum_row, hsum_col]
    -- Apply `regionIII_secant_decoupling`!
    have hsec := regionIII_secant_decoupling (by omega : 1 ≤ n) a b G Hm ha_pos hb_pos
      (fun i => by have := hrow i; exact le_of_eq_of_le (Finset.sum_congr rfl fun j _ => (hadd i j).symm) this)
      (fun j => by have := hcol j; exact le_of_eq_of_le (Finset.sum_congr rfl fun i _ => (hadd i j).symm) this)
      hmrow hmcol (by rw [show ∑ i, ∑ j, (G i j + Hm i j) = h from by dsimp only [h]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hadd i j).symm]; exact hh_le_n)
      hαG
    dsimp only at hsec
    have hMwt_pos : 0 < M_wt Hm := by
      dsimp only [M_wt]; refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
      split_ifs; exact one_pos
      dsimp only [w_cell]
      exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (pow_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) (Real.exp_pos _)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _))
    have hlog_Mwt : Real.log (M_wt Hm)
        = (25 / 10 : ℝ) * (h_med : ℝ)
          + ∑ i : Fin k, ∑ j : Fin k,
              if 0 < Hm i j then
                (Hm i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ))
                  - Real.log ((Hm i j).factorial : ℝ)
                  + q_M * ((Hm i j).choose 2 : ℝ) + ε_tot * (Hm i j : ℝ)
              else 0 := by
      dsimp only [M_wt]
      rw [Real.log_prod fun i _ => ne_of_gt (Finset.prod_pos fun j _ => by
            split_ifs; exact one_pos
            dsimp only [w_cell]; exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (pow_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) (Real.exp_pos _)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _)))]
      have hterm : ∀ i : Fin k, Real.log (∏ j : Fin k, if Hm i j = 0 then (1 : ℝ) else Real.exp ((25 / 10 : ℝ) * (Hm i j : ℝ)) * w_cell i j (Hm i j))
          = ∑ j : Fin k, ((25 / 10 : ℝ) * (Hm i j : ℝ) + if 0 < Hm i j then
              (Hm i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((Hm i j).factorial : ℝ)
                + q_M * ((Hm i j).choose 2 : ℝ) + ε_tot * (Hm i j : ℝ) else 0) := fun i => by
        rw [Real.log_prod fun j _ => ne_of_gt (by
              split_ifs; exact one_pos
              dsimp only [w_cell]; exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (pow_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) (Real.exp_pos _)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _)))]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h0 : Hm i j = 0
        · simp only [h0, ↓reduceIte]; simp
        · have hpos : 0 < Hm i j := Nat.pos_of_ne_zero h0
          simp only [h0, hpos, ↓reduceIte]; dsimp only [w_cell]
          have hμ_ij : (0 : ℝ) < (a i : ℝ) * (b j : ℝ) / (n : ℝ) := div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos
          have hpow_pos : (0 : ℝ) < ((a i : ℝ) * (b j : ℝ) / (n : ℝ) * Real.exp ε_tot) ^ (Hm i j) := pow_pos (mul_pos hμ_ij (Real.exp_pos _)) _
          have hfac_p : (0 : ℝ) < ((Hm i j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (mul_pos (div_pos hpow_pos hfac_p) (Real.exp_pos _))),
              Real.log_exp, Real.log_mul (ne_of_gt (div_pos hpow_pos hfac_p)) (ne_of_gt (Real.exp_pos _)),
              Real.log_div (ne_of_gt hpow_pos) (ne_of_gt hfac_p), Real.log_pow,
              Real.log_mul (ne_of_gt hμ_ij) (ne_of_gt (Real.exp_pos _)), Real.log_exp, Real.log_exp]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; dsimp only [h_med]; push_cast; rfl
    have hsplit_cell :
        (∑ i : Fin k, ∑ j : Fin k,
            ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)
              + q_M * ((H i j).choose 2 : ℝ) + ε_tot * (H i j : ℝ)))
        = (∑ i : Fin k, ∑ j : Fin k,
            if 0 < G i j then
              (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
                + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
            else 0)
          + (∑ i : Fin k, ∑ j : Fin k,
            if 0 < Hm i j then
              (Hm i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((Hm i j).factorial : ℝ)
                + q_M * ((Hm i j).choose 2 : ℝ) + ε_tot * (Hm i j : ℝ)
            else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [G, Hm, giantOf, medOf]
      by_cases h0 : H i j = 0
      · have h0lt : ¬((85 / 100 : ℝ) * s ≤ (0 : ℝ)) := by linarith only [hs_pos]
        have h0lt' : (0 : ℝ) < (85 / 100 : ℝ) * s := by linarith only [hs_pos]
        have hch0 : (0 : ℕ).choose 2 = 0 := by decide
        simp only [h0, hch0, Nat.cast_zero, h0lt, h0lt', lt_irrefl, ↓reduceIte, zero_mul, Nat.factorial_zero,
          Nat.cast_one, Real.log_one, sub_zero, mul_zero, add_zero]
      · have hpos : 0 < H i j := Nat.pos_of_ne_zero h0
        by_cases hge : (85 / 100 : ℝ) * s ≤ (H i j : ℝ)
        · simp only [hge, not_lt.mpr hge, hpos, lt_irrefl 0, ↓reduceIte, add_zero]
        · simp only [hge, not_le.mp hge, hpos, lt_irrefl 0, ↓reduceIte, zero_add]
    have hG_giants : ∀ i j : Fin k, 0 < G i j → (85 / 100 : ℝ) * s ≤ (G i j : ℝ) ∧ G i j ≤ a i ∧ G i j ≤ b j := by
      intro i j hpos; dsimp only [G, giantOf] at hpos ⊢
      split_ifs at hpos with hge
      · simp only [hge, ↓reduceIte]
        exact ⟨trivial, le_trans (Finset.single_le_sum (f := fun j => H i j) (fun j _ => Nat.zero_le (H i j)) (Finset.mem_univ j)) (hrow i),
          le_trans (Finset.single_le_sum (f := fun i => H i j) (fun i _ => Nat.zero_le (H i j)) (Finset.mem_univ i)) (hcol j)⟩
      · omega
    have hWG := regionIII_giant_weight_le_engine1 hn (by omega) hkn hqM_pos htcap_nn le_rfl hk_lo hlogn
      (by linarith only [(abs_le.mp hqs_close).1]) (by linarith only [(abs_le.mp hqs_close).2])
      hqtcap_le htcap_s htcap_ge1 a b hσ_tame hτ_tame G hG_giants hαG
    dsimp only at hWG
    set logWG : ℝ := (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ))
      + ∑ i : Fin k, ∑ j : Fin k,
          if 0 < G i j then
            (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
              + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
          else 0
    have hmaster_log :
        Real.log P_ex + q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ)
          ≤ logWG + Real.log (M_wt Hm) - (113 / 1000 : ℝ) * (h_med : ℝ) := by
      have htot_sum : (∑ i : Fin k, ∑ j : Fin k,
            ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)))
          + q_M * (skeletonBadEdges H : ℝ) + ε_tot * (h : ℝ)
          = ∑ i : Fin k, ∑ j : Fin k,
              ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)
                + q_M * ((H i j).choose 2 : ℝ) + ε_tot * (H i j : ℝ)) := by
        dsimp only [skeletonBadEdges, h]; push_cast
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hrow_eq : ∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, (G i j + Hm i j) : ℕ) : ℝ) / (a i : ℝ))
          = ∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, H i j : ℕ) : ℝ) / (a i : ℝ)) :=
        Finset.sum_congr rfl fun i _ => by
          rw [show ∑ j : Fin k, (G i j + Hm i j) = ∑ j : Fin k, H i j from Finset.sum_congr rfl fun j _ => (hadd i j).symm]
      have hcol_eq : ∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, (G i j + Hm i j) : ℕ) : ℝ) / (b j : ℝ))
          = ∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, H i j : ℕ) : ℝ) / (b j : ℝ)) :=
        Finset.sum_congr rfl fun j _ => by
          rw [show ∑ i : Fin k, (G i j + Hm i j) = ∑ i : Fin k, H i j from Finset.sum_congr rfl fun i _ => (hadd i j).symm]
      rw [hrow_eq, hcol_eq, ← hh_eq] at hsec
      have hG_comb :
          (∑ i : Fin k, ∑ j : Fin k,
              if 0 < G i j then
                (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
                  + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              else 0)
            - (∑ i : Fin k, ∑ j : Fin k,
              if 0 < G i j then
                (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) + (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
              else 0)
            = logWG - (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ)) := by
        dsimp only [logWG]
        have hsub : ∀ f₁ f₂ : Fin k → Fin k → ℝ,
            (∑ i : Fin k, ∑ j : Fin k, f₁ i j) - (∑ i : Fin k, ∑ j : Fin k, f₂ i j)
              = ∑ i : Fin k, ∑ j : Fin k, (f₁ i j - f₂ i j) := fun f₁ f₂ => by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm
        rw [hsub]; symm; rw [add_sub_cancel_left]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have hε_eq : (1 / 200 : ℝ) * (h : ℝ) + (1 / 50 : ℝ) * (h : ℝ) = ε_tot * (h : ℝ) := by dsimp only [ε_tot]; ring
      linarith only [hlog_Pex, hsec, htot_sum, hsplit_cell, hlog_Mwt, hG_comb, hε_eq]
    -- Dispatch `2 * h ≤ n` vs `2 * h > n`!
    by_cases hhalf : 2 * h ≤ n
    · have hres := regionIII_residual_half_bound_engine1 hn hk94 hkn hM1 hM_lt hs_max hhalf hlogn hn001
        hlog2_rpow hk_lo hk_hi hpM_lo hpM_hi hqs_close htcap_nn htcap_sq htcap_s hs_max_lo hs_max_add
        σ τ₀ hσ_tame hτ_tame hσ_max hτ_max H rfl hrow hcol σ' τ' hσ' hτ'
      dsimp only at hres
      have h1 := le_trans hdec (mul_le_mul_of_nonneg_left hres hPex_pos.le)
      have hprod_le : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ)))
          ≤ 3 * Real.exp (logWG + Real.log (M_wt Hm)) := by
        have heq1 : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ)))
            = 3 * Real.exp (Real.log P_ex + q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ)) := by
          rw [show P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ)))
              = 3 * (Real.exp (Real.log P_ex) * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ))) by
                rw [Real.exp_log hPex_pos]; ring, ← Real.exp_add]; congr 2; ring
        rw [heq1]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hmaster_log, (Nat.cast_nonneg h_med : (0 : ℝ) ≤ _)])) (by norm_num)
      refine le_trans (le_trans h1 hprod_le) ?_
      rw [Real.exp_add, Real.exp_log hMwt_pos]
      split_ifs with hr0 h2h
      · have hlogWG_0 : logWG ≤ 0 := by have h := hWG.1; dsimp only [r] at hr0; rw [hr0] at h; simp at h; exact h
        have hexp1 : Real.exp logWG ≤ 1 := by simpa using Real.exp_le_exp.mpr hlogWG_0
        nlinarith only [hexp1, hMwt_pos]
      · omega
      · have hexp : Real.exp logWG ≤ Real.exp (-(1 / 20 : ℝ) * (r : ℝ) * s) :=
          Real.exp_le_exp.mpr (by nlinarith only [hWG.1, show 0 ≤ (r : ℝ) * s by positivity])
        have hmul := mul_le_mul_of_nonneg_right hexp hMwt_pos.le
        nlinarith only [hmul]
    · push Not at hhalf
      have hres := regionIII_residual_large_bound_engine1 hn hkn hM1 hM_lt hs_max hh_le_n hlogn hn001
        hlog2_rpow hpM_lo hpM_hi hqs_close hs_max_hi σ τ₀ hσ_max hτ_max H hrow hcol σ' τ' hσ' hτ'
      dsimp only at hres
      have h1 := le_trans hdec (mul_le_mul_of_nonneg_left hres hPex_pos.le)
      have hprod_le : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)))
          ≤ 3 * Real.exp (logWG + (1 / 10000 : ℝ) * (n : ℝ) - (113 / 1000 : ℝ) * (h_med : ℝ)) * M_wt Hm := by
        have heq1 : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)))
            = 3 * Real.exp (Real.log P_ex + q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)) := by
          rw [show P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)))
              = 3 * (Real.exp (Real.log P_ex) * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ))) by
                rw [Real.exp_log hPex_pos]; ring, ← Real.exp_add]; congr 2; ring
        have heq2 : 3 * Real.exp (logWG + (1 / 10000 : ℝ) * (n : ℝ) - (113 / 1000 : ℝ) * (h_med : ℝ)) * M_wt Hm
            = 3 * Real.exp (logWG + Real.log (M_wt Hm) - (113 / 1000 : ℝ) * (h_med : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)) := by
          conv_lhs => rhs; rw [← Real.exp_log hMwt_pos]
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hmaster_log])) (by norm_num)
      refine le_trans (le_trans h1 hprod_le) ?_
      split_ifs with hr0 h2h
      · omega
      · have hhG0 : h_G = 0 := by
          have hE0 := Finset.card_eq_zero.mp hr0
          dsimp only [h_G]
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          by_contra hne
          have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
          rw [hE0] at hmem; exact Finset.notMem_empty _ hmem
        have hhmed_half : (n : ℝ) / 2 ≤ (h_med : ℝ) := by
          have hR : (n : ℝ) ≤ 2 * (h_med : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * h_med)
          linarith only [hR]
        have hlogWG0 : logWG ≤ 0 := by have h := hWG.1; dsimp only [r] at hr0; rw [hr0] at h; simp at h; exact h
        have hexp_le : Real.exp (logWG + (1 / 10000 : ℝ) * (n : ℝ) - (113 / 1000 : ℝ) * (h_med : ℝ))
            ≤ Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hlogWG0, hhmed_half, hn_pos])
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 3)) hMwt_pos.le
      · have hexp_le : Real.exp (logWG + (1 / 10000 : ℝ) * (n : ℝ) - (113 / 1000 : ℝ) * (h_med : ℝ))
            ≤ Real.exp (-(1 / 20 : ℝ) * (r : ℝ) * s) := by
          refine Real.exp_le_exp.mpr ?_
          by_cases hmed_big : (1 / 100 : ℝ) * (n : ℝ) ≤ (h_med : ℝ)
          · have hcrush : (1 / 10000 : ℝ) * (n : ℝ) - (113 / 1000 : ℝ) * (h_med : ℝ) ≤ 0 := by nlinarith only [hmed_big, hn_pos]
            nlinarith only [hWG.1, hcrush, show 0 ≤ (r : ℝ) * s by positivity]
          · push Not at hmed_big
            have hhG_49 : (49 / 100 : ℝ) * (n : ℝ) ≤ (h_G : ℝ) := by
              have hR : (n : ℝ) < 2 * ((h_G : ℝ) + (h_med : ℝ)) := by exact_mod_cast (by omega : n < 2 * (h_G + h_med))
              linarith only [hR, hmed_big]
            have hWG_n := hWG.2 hhG_49
            have hrs_le_n : (r : ℝ) * s ≤ (n : ℝ) := by
              have hr_le_k : r ≤ k := by
                set E_G : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < G p.1 p.2)
                have hinj : Set.InjOn Prod.fst (E_G : Set (Fin k × Fin k)) := by
                  intro p₁ hp₁ p₂ hp₂ heq
                  have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
                  have h2 : 0 < G p₁.1 p₂.2 := heq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
                  exact Prod.ext heq (Finset.card_le_one.mp (hmrow p₁.1) p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
                    p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
                calc r = (E_G.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
                  _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
                  _ = k := Fintype.card_fin k
              have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
              have h1 : (r : ℝ) * s ≤ (k : ℝ) * s := mul_le_mul_of_nonneg_right (by exact_mod_cast hr_le_k) hs_pos.le
              linarith only [h1, hks]
            nlinarith only [hWG_n, hrs_le_n, hn_pos, (Nat.cast_nonneg h_med : (0 : ℝ) ≤ _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 3)) hMwt_pos.le
  -- Step 5: Medium-cell generating sum!
  let MedVal : Finset ℕ := insert 0 (Finset.Icc ρ m₂)
  let AllMed : Finset (Fin k → Fin k → ℕ) := Fintype.piFinset fun _i => Fintype.piFinset fun _j => MedVal
  have hMed_prod : ∑ Hm ∈ AllMed, M_wt Hm
      = ∏ i : Fin k, ∏ j : Fin k, (1 + ∑ m ∈ Finset.Icc ρ m₂, Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m) := by
    dsimp only [AllMed, M_wt]; symm
    calc
      ∏ i : Fin k, ∏ j : Fin k, (1 + ∑ m ∈ Finset.Icc ρ m₂, Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m)
          = ∏ i : Fin k, ∏ j : Fin k, ∑ m ∈ MedVal,
              (if m = 0 then (1 : ℝ) else Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m) := by
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
            dsimp only [MedVal]
            rw [Finset.sum_insert (by simp only [Finset.mem_Icc, not_and_or, not_le]; left; omega)]
            simp only [↓reduceIte]; congr 1
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm1 := (Finset.mem_Icc.mp hm).1
            simp only [show m ≠ 0 by omega, ↓reduceIte]
      _ = ∏ i : Fin k, ∑ row ∈ Fintype.piFinset (fun _j : Fin k => MedVal),
            ∏ j : Fin k, (if row j = 0 then (1 : ℝ) else Real.exp ((25 / 10 : ℝ) * (row j : ℝ)) * w_cell i j (row j)) :=
            Finset.prod_congr rfl fun i _ => prod_sum_eq_sum_piFinset _ _
      _ = ∑ Hm ∈ Fintype.piFinset (fun _i : Fin k => Fintype.piFinset (fun _j : Fin k => MedVal)),
            ∏ i : Fin k, ∏ j : Fin k, (if Hm i j = 0 then (1 : ℝ) else Real.exp ((25 / 10 : ℝ) * (Hm i j : ℝ)) * w_cell i j (Hm i j)) :=
            prod_sum_eq_sum_piFinset _ _
  have hmed_sum_le := regionIII_medium_sum_le_engine1 hn (by omega) hkn hs_max hqM_pos le_rfl hk_lo hs_max_hi
    (by linarith only [(abs_le.mp hqs_close).2]) hlogn hn001 hlog2_rpow a b hσ_max hτ_max
  dsimp only at hmed_sum_le
  have hAllMed_le : ∑ Hm ∈ AllMed, M_wt Hm ≤ Real.exp ((n : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [hMed_prod]
    calc
      ∏ i : Fin k, ∏ j : Fin k, (1 + ∑ m ∈ Finset.Icc ρ m₂, Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m)
          ≤ ∏ i : Fin k, ∏ j : Fin k, Real.exp (∑ m ∈ Finset.Icc ρ m₂, Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m) := by
            refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => by dsimp only [w_cell]; positivity))
              fun i _ => Finset.prod_le_prod₀ (fun j _ => add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => by dsimp only [w_cell]; positivity))
                fun j _ => by linarith [Real.add_one_le_exp (∑ m ∈ Finset.Icc ρ m₂, Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m)]
      _ = Real.exp (∑ i : Fin k, ∑ j : Fin k, ∑ m ∈ Finset.Icc ρ m₂, Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m) := by
            simp_rw [← Real.exp_sum]
      _ ≤ Real.exp ((n : ℝ) ^ (-(1 / 4 : ℝ))) := Real.exp_le_exp.mpr hmed_sum_le
  have hn14_sm : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 10 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    have hge : (10 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    exact one_div_le_one_div_of_le (by norm_num) hge
  have hAllMed_le2 : ∑ Hm ∈ AllMed, M_wt Hm ≤ 2 := by
    refine le_trans hAllMed_le ?_
    have hq := exp_quad_upper_on_interval (u := (n : ℝ) ^ (-(1 / 4 : ℝ))) (by linarith only [hn14_sm])
    have hu_nn : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    nlinarith only [hq, hn14_sm, hu_nn]
  have hAllMed_ne0 : ∑ Hm ∈ AllMed.erase 0, M_wt Hm ≤ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h0_mem : (0 : Fin k → Fin k → ℕ) ∈ AllMed :=
      Fintype.mem_piFinset.mpr fun _ => Fintype.mem_piFinset.mpr fun _ => Finset.mem_insert_self 0 _
    have hM0 : M_wt 0 = 1 := by dsimp only [M_wt]; simp
    have hsum_eq : ∑ Hm ∈ AllMed, M_wt Hm = M_wt 0 + ∑ Hm ∈ AllMed.erase 0, M_wt Hm := (Finset.add_sum_erase AllMed M_wt h0_mem).symm
    have hq := exp_quad_upper_on_interval (u := (n : ℝ) ^ (-(1 / 4 : ℝ))) (by linarith only [hn14_sm])
    have hu_nn : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    nlinarith only [hAllMed_le, hsum_eq, hM0, hq, hn14_sm, hu_nn]
  -- Step 6: Split `ValidSkel` into `S1A`, `S1B`, and `S2`!
  refine le_trans (Finset.sum_le_sum hskel_bound) ?_
  let isR0 : (Fin k → Fin k → ℕ) → Prop :=
    fun H => ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card = 0
  let isHalf : (Fin k → Fin k → ℕ) → Prop :=
    fun H => 2 * ((∑ i, ∑ j, giantOf H i j) + (∑ i, ∑ j, medOf H i j)) ≤ n
  rw [← Finset.sum_filter_add_sum_filter_not ValidSkel isR0]
  have hS1_split :
      ∑ H ∈ ValidSkel.filter isR0,
        (if isR0 H then if isHalf H then 3 * M_wt (medOf H) else 3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) * M_wt (medOf H)
          else 3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H))
      = (∑ H ∈ (ValidSkel.filter isR0).filter isHalf, 3 * M_wt (medOf H))
        + (∑ H ∈ (ValidSkel.filter isR0).filter (fun H => ¬ isHalf H),
            3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) * M_wt (medOf H)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (ValidSkel.filter isR0) isHalf]
    congr 1
    · refine Finset.sum_congr rfl fun H hH => ?_
      obtain ⟨hH1, hH2⟩ := Finset.mem_filter.mp hH; simp only [(Finset.mem_filter.mp hH1).2, hH2, ↓reduceIte]
    · refine Finset.sum_congr rfl fun H hH => ?_
      obtain ⟨hH1, hH2⟩ := Finset.mem_filter.mp hH; simp only [(Finset.mem_filter.mp hH1).2, hH2, ↓reduceIte]
  have hmed_inj_r0 : Set.InjOn medOf ((ValidSkel.filter isR0 : Finset _) : Set _) := by
    intro H₁ h₁ H₂ h₂ heq
    have h1V := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
    have h2V := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1
    have hr1 : isR0 H₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have hr2 : isR0 H₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
    have hG0 : ∀ H, isR0 H → ∀ i j, giantOf H i j = 0 := fun H hr i j => by
      by_contra hne
      have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      rw [Finset.card_eq_zero.mp hr] at hmem; exact Finset.notMem_empty _ hmem
    funext i j
    rw [(hH_props H₁ h1V).2.2.2.2.1 i j, (hH_props H₂ h2V).2.2.2.2.1 i j,
        hG0 H₁ hr1 i j, hG0 H₂ hr2 i j, zero_add, zero_add]
    exact congrFun (congrFun heq i) j
  have hmed_in_AllMed : ∀ H ∈ ValidSkel, medOf H ∈ AllMed := fun H hH =>
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => by
      rcases (hH_props H hH).2.2.2.2.2.2.2.2 i j with h0 | hI
      · exact h0 ▸ Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem hI
  have hCase1A : ∑ H ∈ (ValidSkel.filter isR0).filter isHalf, 3 * M_wt (medOf H) ≤ 6 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Finset.mul_sum]
    have hsub : ((ValidSkel.filter isR0).filter isHalf).image medOf ⊆ AllMed.erase 0 := by
      intro Hm hHm; rcases Finset.mem_image.mp hHm with ⟨H, hH, rfl⟩
      have hHV := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1
      have hr0 : isR0 H := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2
      refine Finset.mem_erase.mpr ⟨?_, hmed_in_AllMed H hHV⟩
      intro hzero; rcases (hH_props H hHV).2.1 with ⟨i, j, hij⟩
      have hG0 : giantOf H i j = 0 := by
        by_contra hne
        have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
        rw [Finset.card_eq_zero.mp hr0] at hmem; exact Finset.notMem_empty _ hmem
      have hadd := (hH_props H hHV).2.2.2.2.1 i j
      have hm0 : medOf H i j = 0 := congrFun (congrFun hzero i) j
      omega
    have hsum_le : ∑ H ∈ (ValidSkel.filter isR0).filter isHalf, M_wt (medOf H) ≤ ∑ Hm ∈ AllMed.erase 0, M_wt Hm := by
      rw [← Finset.sum_image (fun H₁ h₁ H₂ h₂ heq => hmed_inj_r0 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun Hm _ _ => by
        dsimp only [M_wt]; exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity
    linarith only [hsum_le, hAllMed_ne0]
  have hCase1B : ∑ H ∈ (ValidSkel.filter isR0).filter (fun H => ¬ isHalf H),
        3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) * M_wt (medOf H)
      ≤ 6 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) := by
    rw [← Finset.mul_sum]
    have hsub : ((ValidSkel.filter isR0).filter (fun H => ¬ isHalf H)).image medOf ⊆ AllMed := by
      intro Hm hHm; rcases Finset.mem_image.mp hHm with ⟨H, hH, rfl⟩
      exact hmed_in_AllMed H (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1
    have hsum_le : ∑ H ∈ (ValidSkel.filter isR0).filter (fun H => ¬ isHalf H), M_wt (medOf H) ≤ ∑ Hm ∈ AllMed, M_wt Hm := by
      rw [← Finset.sum_image (fun H₁ h₁ H₂ h₂ heq => hmed_inj_r0 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun Hm _ _ => by
        dsimp only [M_wt]; exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsum_le hAllMed_le2) (show 0 ≤ 3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) by positivity)
    linarith only [hmul]
  have hCase2 :
      ∑ H ∈ ValidSkel.filter (fun H => ¬ isR0 H),
        (if isR0 H then if isHalf H then 3 * M_wt (medOf H) else 3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) * M_wt (medOf H)
          else 3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H))
      ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    let S2 := ValidSkel.filter (fun H => ¬ isR0 H)
    have hrew : ∑ H ∈ S2,
          (if isR0 H then if isHalf H then 3 * M_wt (medOf H) else 3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) * M_wt (medOf H)
            else 3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H))
        = ∑ H ∈ S2,
            3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H) :=
      Finset.sum_congr rfl fun H hH => by simp only [(Finset.mem_filter.mp hH).2, ↓reduceIte]
    rw [hrew]
    let ValidGiants := S2.image giantOf
    have hpair_inj : Set.InjOn (fun H => (giantOf H, medOf H)) (S2 : Set _) := by
      intro H₁ h₁ H₂ h₂ heq; funext i j
      rw [(hH_props H₁ (Finset.mem_filter.mp h₁).1).2.2.2.2.1 i j, (hH_props H₂ (Finset.mem_filter.mp h₂).1).2.2.2.2.1 i j]
      have hG := congrFun (congrFun (congrArg Prod.fst heq) i) j
      have hM := congrFun (congrFun (congrArg Prod.snd heq) i) j
      dsimp only at hG hM; rw [hG, hM]
    have hsum_prod :
        ∑ H ∈ S2, 3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H)
        ≤ (∑ G ∈ ValidGiants, 3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card : ℝ) * s))
            * (∑ Hm ∈ AllMed, M_wt Hm) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hsub : S2.image (fun H => (giantOf H, medOf H)) ⊆ ValidGiants ×ˢ AllMed := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨H, hH, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨H, hH, rfl⟩, hmed_in_AllMed H (Finset.mem_filter.mp hH).1⟩
      have himg : ∑ q ∈ S2.image (fun H => (giantOf H, medOf H)),
          3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < q.1 p.1 p.2)).card : ℝ) * s) * M_wt q.2
          = ∑ H ∈ S2, 3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H) :=
        Finset.sum_image (fun H₁ h₁ H₂ h₂ heq => hpair_inj h₁ h₂ heq)
      rw [← himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => mul_nonneg (by positivity) ?_
      dsimp only [M_wt]; exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity
    refine le_trans hsum_prod ?_
    let rOf : (Fin k → Fin k → ℕ) → ℕ := fun G => ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card
    have hr_in : ∀ G ∈ ValidGiants, rOf G ∈ Finset.Icc 1 k := by
      intro G hG; rcases Finset.mem_image.mp hG with ⟨H, hH, rfl⟩
      have hr_ne0 : rOf (giantOf H) ≠ 0 := (Finset.mem_filter.mp hH).2
      have hmrow := (hH_props H (Finset.mem_filter.mp hH).1).2.2.2.2.2.1
      have hr_le_k : rOf (giantOf H) ≤ k := by
        set E_G : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < giantOf H p.1 p.2)
        have hinj : Set.InjOn Prod.fst (E_G : Set (Fin k × Fin k)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
          have h2 : 0 < giantOf H p₁.1 p₂.2 := heq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
          exact Prod.ext heq (Finset.card_le_one.mp (hmrow p₁.1) p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        calc rOf (giantOf H) = (E_G.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
          _ = k := Fintype.card_fin k
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr_ne0, hr_le_k⟩
    have hcard_Gr : ∀ r ∈ Finset.Icc 1 k,
        ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ) ≤ ((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) ^ r := by
      intro r _
      let Supp : (Fin k → Fin k → ℕ) → Finset (Fin k × Fin k) := fun G => Finset.univ.filter (fun p => 0 < G p.1 p.2)
      have hS_maps : ∀ G ∈ ValidGiants.filter (fun G => rOf G = r),
          Supp G ∈ (Finset.univ : Finset (Fin k × Fin k)).powersetCard r := fun G hG =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hG).2⟩
      have hfib_S : ∀ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powersetCard r,
          ((ValidGiants.filter (fun G => rOf G = r)).filter (fun G => Supp G = S)).card ≤ (s_max + 1) ^ r := by
        intro S hS; have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
        let toFun : (Fin k → Fin k → ℕ) → ({p // p ∈ S} → Fin (s_max + 1)) := fun G p =>
          ⟨min (G p.1.1 p.1.2) s_max, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        have hinj : Set.InjOn toFun (((ValidGiants.filter (fun G => rOf G = r)).filter (fun G => Supp G = S)) : Set _) := by
          intro G₁ h₁ G₂ h₂ heq
          have hS1 : Supp G₁ = S := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
          have hS2 : Supp G₂ = S := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
          have hle_smax : ∀ G ∈ ValidGiants, ∀ i j, G i j ≤ s_max := fun G hG i j => by
            rcases Finset.mem_image.mp hG with ⟨H, hH, rfl⟩
            have hrow := (hH_props H (Finset.mem_filter.mp hH).1).2.2.1 i
            have h1 : giantOf H i j ≤ H i j := by dsimp only [giantOf]; split_ifs <;> omega
            exact le_trans h1 (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_trans hrow (hσ_max i)))
          have hG1V := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1).1
          have hG2V := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1).1
          funext i j
          by_cases hp : (i, j) ∈ S
          · have hval := congrArg Fin.val (congrFun heq ⟨(i, j), hp⟩); dsimp only [toFun] at hval
            rwa [Nat.min_eq_left (hle_smax G₁ hG1V i j), Nat.min_eq_left (hle_smax G₂ hG2V i j)] at hval
          · have h01 : G₁ i j = 0 := by by_contra hne; apply hp; rw [← hS1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
            have h02 : G₂ i j = 0 := by by_contra hne; apply hp; rw [← hS2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
            rw [h01, h02]
        have hcard_le := Finset.card_le_card_of_injOn toFun (fun _ _ => Finset.mem_univ _) hinj
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hScard] at hcard_le; exact hcard_le
      have htot_nat : (ValidGiants.filter (fun G => rOf G = r)).card ≤ (k * k).choose r * (s_max + 1) ^ r := by
        rw [Finset.card_eq_sum_card_fiberwise hS_maps]
        calc
          _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin k × Fin k)).powersetCard r, (s_max + 1) ^ r := Finset.sum_le_sum hfib_S
          _ = (k * k).choose r * (s_max + 1) ^ r := by simp [Finset.card_powersetCard, Fintype.card_prod]
      have hchoose_le : ((k * k).choose r : ℝ) ≤ ((k : ℝ) ^ 2) ^ r := by
        have h1 : ((k * k).choose r : ℝ) ≤ ((k * k : ℕ) : ℝ) ^ r / (r.factorial : ℝ) := choose_le_pow_div_factorial (k * k) r
        have h3 := le_trans h1 (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r))
        rwa [show ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 by push_cast; ring] at h3
      have htotR : ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ)
          ≤ ((k * k).choose r : ℝ) * ((s_max : ℝ) + 1) ^ r := by exact_mod_cast htot_nat
      refine le_trans htotR ?_
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hchoose_le (by positivity)
    have hbase_tiny : ((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) * Real.exp (-(1 / 20 : ℝ) * s) ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
      have hks_le : (k : ℝ) ^ 2 * ((s_max : ℝ) + 1) ≤ (n : ℝ) ^ (4 : ℝ) := by
        have hk_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        have hs_n : (s_max : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
          have hs_le_n : s ≤ (n : ℝ) := div_le_self hn_pos.le (by exact_mod_cast (show 1 ≤ k by omega))
          nlinarith only [hs_max_hi, hs_le_n, hnR]
        have h4 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        rw [h4]; exact mul_le_mul (pow_le_pow_left₀ hk_pos.le hk_n 2) hs_n (by positivity) (by positivity)
      have h1 : ((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) * Real.exp (-(1 / 20 : ℝ) * s) ≤ Real.exp (4 * Real.log (n : ℝ) - (1 / 20 : ℝ) * s) := by
        have hrew : (n : ℝ) ^ (4 : ℝ) * Real.exp (-(1 / 20 : ℝ) * s) = Real.exp (4 * Real.log (n : ℝ) - (1 / 20 : ℝ) * s) := by
          rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; congr 1; ring
        rw [← hrew]; exact mul_le_mul_of_nonneg_right hks_le (Real.exp_pos _).le
      refine le_trans h1 ?_
      rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      nlinarith only [hs_ge_log2, hlogn]
    have hGsum : ∑ G ∈ ValidGiants, 3 * Real.exp (-(1 / 20 : ℝ) * (rOf G : ℝ) * s) ≤ 3 * (n : ℝ) ^ (-(9 : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hr_in]
      calc
        ∑ r ∈ Finset.Icc 1 k, ∑ G ∈ ValidGiants.filter (fun G => rOf G = r),
            3 * Real.exp (-(1 / 20 : ℝ) * (rOf G : ℝ) * s)
            ≤ ∑ _r ∈ Finset.Icc 1 k, 3 * (n : ℝ) ^ (-(10 : ℝ)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
              have hconst : ∑ G ∈ ValidGiants.filter (fun G => rOf G = r), 3 * Real.exp (-(1 / 20 : ℝ) * (rOf G : ℝ) * s)
                  = ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ) * (3 * Real.exp (-(1 / 20 : ℝ) * (r : ℝ) * s)) := by
                rw [Finset.sum_congr rfl fun G hG => by rw [(Finset.mem_filter.mp hG).2], Finset.sum_const, nsmul_eq_mul]
              rw [hconst]
              have hpow : (((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) ^ r) * Real.exp (-(1 / 20 : ℝ) * (r : ℝ) * s)
                  = (((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) * Real.exp (-(1 / 20 : ℝ) * s)) ^ r := by
                conv_rhs => rw [mul_pow, ← Real.exp_natCast_mul]
                congr 2; ring
              have hle1 : ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ) * Real.exp (-(1 / 20 : ℝ) * (r : ℝ) * s)
                  ≤ ((n : ℝ) ^ (-(10 : ℝ))) ^ r := by
                refine le_trans (mul_le_mul_of_nonneg_right (hcard_Gr r hr) (Real.exp_pos _).le) ?_
                rw [hpow]; exact pow_le_pow_left₀ (by positivity) hbase_tiny r
              have hpow_le : ((n : ℝ) ^ (-(10 : ℝ))) ^ r ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
                have hle_one : (n : ℝ) ^ (-(10 : ℝ)) ≤ 1 := by
                  rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
                  exact (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mpr (Real.one_le_rpow hn_ge1 (by norm_num))
                exact pow_le_of_le_one (by positivity) hle_one (by omega)
              nlinarith only [hle1, hpow_le]
        _ = ((Finset.Icc 1 k).card : ℝ) * (3 * (n : ℝ) ^ (-(10 : ℝ))) := by simp
        _ ≤ (n : ℝ) * (3 * (n : ℝ) ^ (-(10 : ℝ))) := by
              have hcard : ((Finset.Icc 1 k).card : ℝ) ≤ (n : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (show k + 1 - 1 ≤ n by omega)
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 3 * (n : ℝ) ^ (-(9 : ℝ)) := by
              have hmul : (n : ℝ) * (n : ℝ) ^ (-(10 : ℝ)) = (n : ℝ) ^ (-(9 : ℝ)) := by
                conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
                rw [← Real.rpow_add hn_pos]; norm_num
              linarith only [hmul, show (n : ℝ) * (3 * (n : ℝ) ^ (-(10 : ℝ))) = 3 * ((n : ℝ) * (n : ℝ) ^ (-(10 : ℝ))) by ring]
    have hmul := mul_le_mul hGsum hAllMed_le2 (Finset.sum_nonneg fun _ _ => by dsimp only [M_wt]; exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity) (by positivity)
    have h6 : 6 * (n : ℝ) ^ (-(9 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hsp : (n : ℝ) ^ (-(9 : ℝ)) = (n : ℝ) ^ (-(35 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(35 / 4 : ℝ)) ≤ 1 / 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))))
      nlinarith only [hsp, hinv, Real.rpow_pos_of_pos hn_pos (-(1 / 4 : ℝ))]
    linarith only [hmul, h6]
  -- Combine Case 1A + Case 1B + Case 2 ≤ n^{-1/20}!
  rw [hS1_split]
  have h1B_tiny : 6 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hexp_le : Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      have hlog_n : Real.log (n : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
        have h1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
        have hsp : (n : ℝ) = (n : ℝ) ^ (999 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have h999 : (20 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [h1, hsp, h999, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
      linarith only [hlog_n]
    have h6 : 6 * (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hsp : (n : ℝ) ^ (-(1 : ℝ)) = (n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))))
      nlinarith only [hsp, hinv, Real.rpow_pos_of_pos hn_pos (-(1 / 4 : ℝ))]
    linarith only [hexp_le, h6]
  have h8_le : 8 * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hsp : (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hinv : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 8 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))))
    nlinarith only [hsp, hinv, Real.rpow_pos_of_pos hn_pos (-(1 / 20 : ℝ))]
  linarith only [hCase1A, hCase1B, hCase2, h1B_tiny, h8_le]

set_option maxHeartbeats 600000 in
/-- **Unconditional Engine 1 Region-III Asymptotic Closure (`R_III ≤ n^{-1/20}`):**
Uniformly across the typical edge window `|M - p(n) C(n, 2)| ≤ ω(n) √(p(n)(1 - p(n)) C(n, 2))`
for EVERY `ε ∈ (0, 2)` and EVERY `p(n) ∈ [n^{-2/3} (log n)^2, n^{-0.14}]`, setting
`ρ_D := engine1Cutoff n ⌊s + t_cap⌋₊`, the Region III second-moment contribution satisfies
`R_III ≤ n^{-1/20}`! -/
theorem regionIII_asymptotic_engine1 {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let M_lo := M_minus n (p n) (ω n)
      let K := K_gnm n M_lo (1 / ω n)
      let k := K + 1
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
        let q_M : ℝ := -Real.log (1 - p_M)
        let s : ℝ := (n : ℝ) / (k : ℝ)
        let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
        let L2_cap : ℝ := 2 * (k : ℝ) / q_M
        let ρ_D : ℕ := engine1Cutoff n (Nat.floor (s + t_cap))
        gnmSecondMomentRegion (n := n) (m := M) (tameColorings n k t_cap L2_cap) (isRegionIII ρ_D (1 / 4 : ℝ))
          ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  have hmain := engine1_threshold_and_tame_asymptotics hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hmain, hlog_big, hn001_big, hlog2_rpow] with n hth hlogn hn001 hlog2r
  intro M_lo K k M hM_le hM_win p_M q_M s t_cap L2_cap ρ_D
  have hspec := hth M hM_le hM_win
  dsimp only at hspec
  obtain ⟨hn, hk94, hk_le_n, hM1, hM_lt, hpM_lo, hpM_hi, hk_lo, hk_hi, hqs_close, hqtcap_le, htcap_s, hEpos, _, _⟩ := hspec
  set s_max : ℕ := Nat.floor (s + t_cap)
  set A := tameColorings n k t_cap L2_cap
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ))).mp hlog2r
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hn14_sm : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
  have hpM_sm : p_M ≤ 1 / 50000 := by linarith only [hpM_hi, hn14_sm]
  have hqM_ge_p : p_M ≤ q_M := by
    dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_le_2p : q_M ≤ 2 * p_M := by
    dsimp only [q_M]
    have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])
    nlinarith only [h1, hpM_pos, hpM_sm]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at h
  have htcap_sq : t_cap ^ 2 ≤ 2 * s := by
    have ht2 : t_cap ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_M :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) (by linarith only [hlogk_ge, hlogn])) hqM_pos.le)
    rw [ht2, div_le_iff₀ hqM_pos]; nlinarith only [(abs_le.mp hqs_close).1, hlogk_ge, hlogn, hε2]
  have htcap_ge1 : 1 ≤ t_cap := by
    have ht2 : t_cap ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_M :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) (by linarith only [hlogk_ge, hlogn])) hqM_pos.le)
    have hq_sm : q_M ≤ 1 := by linarith only [hqM_le_2p, hpM_sm]
    have hsq1 : 1 ≤ t_cap ^ 2 := by rw [ht2, one_le_div hqM_pos]; nlinarith only [hlogk_ge, hlogn, hε0, hq_sm]
    nlinarith only [hsq1, Real.sqrt_nonneg ((2 + ε / 4) * Real.log (k : ℝ) / q_M)]
  have hs_max_lo : s ≤ (s_max : ℝ) := by
    have hfl : s + t_cap - 1 ≤ (s_max : ℝ) := by linarith [Nat.lt_floor_add_one (s + t_cap)]
    linarith only [hfl, htcap_ge1]
  have hs_max_add : (s_max : ℝ) ≤ s + t_cap := Nat.floor_le (by positivity)
  have hs_max_1 : 1 ≤ s_max := by
    have hs1 : (1 : ℝ) ≤ s := by
      have h1 : (n : ℝ) ^ (12 / 100 : ℝ) ≤ s := by
        dsimp only [s]; rw [le_div_iff₀ hk_pos]
        have hmul : (n : ℝ) ^ (12 / 100 : ℝ) * (n : ℝ) ^ (88 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hk_hi, hmul, Real.rpow_pos_of_pos hn_pos (12 / 100 : ℝ)]
      exact le_trans (Real.one_le_rpow hn_ge1 (by norm_num)) h1
    exact_mod_cast le_trans hs1 hs_max_lo
  have hprof_inv : ∀ σ τ : Fin n → Fin k,
      (∀ c : Fin k, (colorClassFinset σ c).card = (colorClassFinset τ c).card) → (σ ∈ A ↔ τ ∈ A) := by
    intro σ τ hcard
    simp only [A, tameColorings, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> (intro ⟨h1, h2⟩; refine ⟨fun c => ?_, ?_⟩)
    · rw [← hcard c]; exact h1 c
    · simpa only [← hcard] using h2
    · rw [hcard c]; exact h1 c
    · simpa only [hcard] using h2
  have hF_le_N8 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (n.choose 2 : ℝ) / 8 := by
    intro σ hσ; rw [card_monoEdges σ]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := by
      have ha : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s_max : ℝ) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset σ c).card : ℝ) ≤ (s_max : ℝ) := by
          exact_mod_cast Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).2])
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
      rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha; exact ha
    have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by
      have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1000 ≤ k by dsimp only [k, K, M_lo] at hk94 ⊢; omega)
      have hs_le : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
      have ht_s10 : t_cap ≤ (1 / 10 : ℝ) * s := by
        have hlog2 : (100 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
        have hlog3 : (10 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn, hlog2]
        have htcap_s' : t_cap ≤ s / (Real.log (n : ℝ)) ^ 3 := htcap_s
        have h1' := (le_div_iff₀ (pow_pos hlogn_pos 3)).mp htcap_s'
        nlinarith only [h1', hlog3, Real.sqrt_nonneg ((2 + ε / 4) * Real.log (k : ℝ) / q_M)]
      linarith only [hs_max_add, ht_s10, hs_le, hn_pos]
    nlinarith only [h1, hsmax_n, hN_ge, hn_pos]
  have hM_N8 : (M : ℝ) ≤ (n.choose 2 : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hF_sum : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2 := fun σ hσ τ hτ => by
    exact_mod_cast (show (((monoEdges σ).card + (monoEdges τ).card : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) by
      push_cast; linarith only [hF_le_N8 σ hσ, hF_le_N8 τ hτ, hN_pos])
  have hmA : ∀ σ ∈ A, M ≤ n.choose 2 - (monoEdges σ).card := fun σ hσ => by
    have hnat : (monoEdges σ).card + M ≤ n.choose 2 := by
      exact_mod_cast (show (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) by
        push_cast; linarith only [hF_le_N8 σ hσ, hM_N8, hN_pos])
    omega
  refine gnm_secondMomentRegion_le_of_profile_avg A (isRegionIII ρ_D (1 / 4 : ℝ)) hM_lt.le hprof_inv hF_sum hmA hEpos ?_
  intro σ hσ τ₀ hτ₀
  obtain ⟨_, hσ_tame, _⟩ := Finset.mem_filter.mp hσ
  obtain ⟨_, hτ_tame, _⟩ := Finset.mem_filter.mp hτ₀
  have hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max := fun i =>
    Nat.le_floor (by linarith only [(abs_le.mp (hσ_tame i)).2])
  have hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max := fun j =>
    Nat.le_floor (by linarith only [(abs_le.mp (hτ_tame j)).2])
  exact regionIII_profile_avg_single_engine1 hn hk94 hk_le_n hM1 hM_lt hs_max_1 hlogn hn001 hlog2_le
    hk_lo hk_hi hpM_lo hpM_hi hqs_close hqtcap_le (Real.sqrt_nonneg _) htcap_ge1 htcap_sq htcap_s
    hs_max_lo hs_max_add σ τ₀ hσ_tame hτ_tame hσ_max hτ_max

/-! ### Part 5: Unconditional Uniform Engine 1 Second-Moment Closure (`1 + 3 / log n`) -/

set_option maxHeartbeats 600000 in
/-- **UNCONDITIONAL SPARSE-REGIME UNIFORM SECOND-MOMENT RATIO CLOSURE (`Engine 1` Range):**
Combines `engine1_regionI_asymptotic` (`R_I ≤ 1 + 1 / log n`), `regionII_asymptotic_engine1`
(`R_II ≤ n^{-1/20}`), and `regionIII_asymptotic_engine1` (`R_III ≤ n^{-1/20}`) via
`gnm_second_moment_three_region_decomp (r₀ := ρ_D) (θ_near := 1 / 4)` to prove uniformly across
all `M ∈ [M_-, M_+]` for every `ε ∈ (0, 2)` and `p(n) ∈ [n^{-2/3} (log n)^2, n^{-0.14}]` that
`0 < E[Y_tame(K + 1)]` and `E[Y_tame(K + 1)²] / E[Y_tame(K + 1)]² ≤ 1 + 3 / Real.log n`! -/
theorem engine1_second_moment_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let M_lo := M_minus n (p n) (ω n)
      let K := K_gnm n M_lo (1 / ω n)
      let k := K + 1
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
        let q_M : ℝ := -Real.log (1 - p_M)
        let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
        let L2_cap : ℝ := 2 * (k : ℝ) / q_M
        0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) ∧
        gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ) ^ 2)
          / (gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))) ^ 2
          ≤ 1 + 3 / Real.log (n : ℝ) := by
  have hmain := engine1_threshold_and_tame_asymptotics hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hR1 := engine1_regionI_asymptotic hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hR2 := regionII_asymptotic_engine1 hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hR3 := regionIII_asymptotic_engine1 hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hmain, hR1, hR2, hR3, hlog_big, hn001_big, hlog2_rpow] with n hth hr1 hr2 hr3 hlogn hn001 hlog2r
  intro M_lo K k M hM_le hM_win p_M q_M t_cap L2_cap
  have hspec := hth M hM_le hM_win
  dsimp only at hspec
  obtain ⟨hn, hk94, _, _, hM_lt, _, hpM_hi, _, hk_hi, _, _, htcap_s, hEpos, _, _⟩ := hspec
  have h1 := hr1 M hM_le hM_win
  have h2 := hr2 M hM_le hM_win
  have h3 := hr3 M hM_le hM_win
  dsimp only at h1 h2 h3
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set s_max : ℕ := Nat.floor (s + t_cap)
  set ρ_D : ℕ := engine1Cutoff n s_max
  set A := tameColorings n k t_cap L2_cap
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ))).mp hlog2r
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_le, hlogn]
  have ht_s10 : t_cap ≤ (1 / 10 : ℝ) * s := by
    have hlog2 : (100 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
    have hlog3 : (10 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn, hlog2]
    have htcap_s' : t_cap ≤ s / (Real.log (n : ℝ)) ^ 3 := htcap_s
    have h1' := (le_div_iff₀ (pow_pos hlogn_pos 3)).mp htcap_s'
    nlinarith only [h1', hlog3, Real.sqrt_nonneg ((2 + ε / 4) * Real.log (k : ℝ) / q_M)]
  have hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * s := le_trans (Nat.floor_le (by positivity)) (by linarith only [ht_s10])
  -- Verify Region I / II separation `k * (ρ_D - 1) < (3 / 4) * n`!
  have hsep : ((k * (ρ_D - 1) : ℕ) : ℝ) < (1 - (1 / 4 : ℝ)) * (n : ℝ) := by
    have hρ_le : (ρ_D : ℝ) ≤ 301 * (s_max : ℝ) ^ 2 / (n : ℝ) + 5 * Real.log (n : ℝ) := by
      dsimp only [ρ_D, engine1Cutoff]
      have ha : (Nat.ceil (300 * (s_max : ℝ) ^ 2 / (n : ℝ)) : ℝ) ≤ 300 * (s_max : ℝ) ^ 2 / (n : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hb : (Nat.ceil (4 * Real.log (n : ℝ)) : ℝ) ≤ 4 * Real.log (n : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      rw [Nat.cast_max]; refine max_le ?_ ?_ <;> linarith only [ha, hb, hlogn,
        show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity,
        show 300 * (s_max : ℝ) ^ 2 / (n : ℝ) = 300 * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring,
        show 301 * (s_max : ℝ) ^ 2 / (n : ℝ) = 301 * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring]
    have hnat_le : k * (ρ_D - 1) ≤ k * ρ_D := Nat.mul_le_mul_left k (Nat.sub_le ρ_D 1)
    have hR_le : ((k * (ρ_D - 1) : ℕ) : ℝ) ≤ (k : ℝ) * (ρ_D : ℝ) := by exact_mod_cast hnat_le
    have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
    have hterm1 : (k : ℝ) * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      have hsq : (s_max : ℝ) ^ 2 ≤ (121 / 100 : ℝ) * s ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_max_hi 2; linarith only [this]
      have ha : (k : ℝ) * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 365 * s := by
        have hm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 301)) hn_pos.le) hk_pos.le
        have hrew : (k : ℝ) * (301 * ((121 / 100 : ℝ) * s ^ 2) / (n : ℝ)) = (301 * 121 / 100 : ℝ) * s := by
          dsimp only [s]; field_simp [hk_pos.ne', hn_pos.ne']
        linarith only [hm, hrew, hs_pos]
      have hk10k : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 10000 ≤ k by dsimp only [k, K, M_lo] at hk94 ⊢; omega)
      have hs_n : s ≤ (n : ℝ) / 10000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk10k
      linarith only [ha, hs_n, hn_pos]
    have hterm2 : (k : ℝ) * (5 * Real.log (n : ℝ)) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      have hm := mul_le_mul hk_hi hlog_rpow hlogn_pos.le (by positivity)
      have hsp : (n : ℝ) ^ (88 / 100 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (881 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hsp2 : (n : ℝ) = (n : ℝ) ^ (119 / 1000 : ℝ) * (n : ℝ) ^ (881 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h119 : (20 : ℝ) ≤ (n : ℝ) ^ (119 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      nlinarith only [hm, hsp, hsp2, h119, Real.rpow_pos_of_pos hn_pos (881 / 1000 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_left hρ_le hk_pos.le
    rw [mul_add] at hmul
    linarith only [hR_le, hmul, hterm1, hterm2, hn_pos]
  -- Verify `hF_sum` and `hmA`:
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hF_le_N8 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (n.choose 2 : ℝ) / 8 := by
    intro σ hσ; rw [card_monoEdges σ]; push_cast
    have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ (n : ℝ) * (s + t_cap) / 2 := by
      have ha : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s + t_cap) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset σ c).card : ℝ) ≤ s + t_cap := by linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).2]
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
      rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha; exact ha
    have hst_n : s + t_cap ≤ (n : ℝ) / 16 := by
      have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1000 ≤ k by dsimp only [k, K, M_lo] at hk94 ⊢; omega)
      have hs_le : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
      linarith only [ht_s10, hs_le, hn_pos]
    nlinarith only [hsum, hst_n, hN_ge, hn_pos]
  have hM_N8 : (M : ℝ) ≤ (n.choose 2 : ℝ) / 8 := by
    have hn14_sm : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    have hpM_sm : p_M ≤ 1 / 50000 := by linarith only [hpM_hi, hn14_sm]
    have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hF_sum : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2 := fun σ hσ τ hτ => by
    exact_mod_cast (show (((monoEdges σ).card + (monoEdges τ).card : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) by
      push_cast; linarith only [hF_le_N8 σ hσ, hF_le_N8 τ hτ, hN_pos])
  have hmA : ∀ σ ∈ A, M ≤ n.choose 2 - (monoEdges σ).card := fun σ hσ => by
    have hnat : (monoEdges σ).card + M ≤ n.choose 2 := by
      exact_mod_cast (show (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) by
        push_cast; linarith only [hF_le_N8 σ hσ, hM_N8, hN_pos])
    omega
  refine ⟨hEpos, ?_⟩
  have hdecomp := gnm_second_moment_three_region_decomp (n := n) (m := M) (r₀ := ρ_D) (θ_near := 1 / 4)
    A hsep hF_sum hmA hEpos
  have hn20_log : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn_pos]
    have ha := mul_le_mul_of_nonneg_left hlog_rpow (Real.rpow_pos_of_pos hn_pos (-(1 / 20 : ℝ))).le
    have hsp : (n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(49 / 1000 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hle1 : (n : ℝ) ^ (-(49 / 1000 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
      exact Real.one_le_rpow hn_ge1 (by norm_num)
    linarith only [ha, hsp, hle1]
  change gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
      / (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 ≤ _
  linarith only [hdecomp, h1, h2, h3, hn20_log,
    show 1 + 1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 1 + 3 / Real.log (n : ℝ) by ring]

end ChiGnpE2E
