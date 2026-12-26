module

public import ChiGnpE2E.Engine2Asymptotics
public import Mathlib.Tactic

/-!
# Region II (`N_{0.25}` Cluster) Asymptotic Closure on the Engine 2 Range

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Milestone 5C of the end-to-end Lean 4.37.0 formalization of Paper 13
(*Sharp Concentration of the Chromatic Number of Random Graphs up to the Lottery Onset
`p = 2 / ln n`*):

1. **Exact Optimal-Matching Orientation & Combinatorial Fiber Bounds:**
   - `gnm_regionII_le_of_oriented_sum`: reduces `gnmSecondMomentRegion A (isRegionII θ_near)`
     for any color-permutation-invariant `A` to `(k! / E[Y_A]) * B` where `B` uniformly bounds
     the oriented conditional sum over `isOptimalOriented θ_near σ`.
   - `card_coloring_of_Hde_le`: exact `ℕ` combinatorial upper bound on the number of colorings
     `τ` realizing a given medium off-diagonal matrix `H` and light mover vectors `(d, e)`.
   - `factorial_le_e_mul_pow_div_e`: elementary Stirling-free upper bound `M! ≤ e * M * (M / e)^M`.
2. **Column Energy Bound & Medium Off-Diagonal (`H_off`) Generating Sum:**
   - `regionII_col_energy_ge`: Paper 13 Eq. (5.2) uniform column new-edge lower bound
     `E_new^(j) ≥ (b_j - e_tot_j / 2 - r₁ / 2) * e_j + (165 / 1000) * s * c_j`.
   - `regionII_H_off_sum_le`: sums the `0.029`-share over all valid `H_off` matrices (`≤ 2`).
3. **Subregion II-A (`M ≤ s k^{0.14}`) & Subregion II-B (`s k^{0.14} < M ≤ 0.25 n`) Closure:**
   - `regionII_subregion_IIA_bound`: uniform `≤ exp (3002 * s)` bound for `0 ≤ M ≤ ⌊s k^{0.14}⌋₊`.
   - `regionII_subregion_IIB_bound`: uniform `≤ 1` bound for `s k^{0.14} < M ≤ 0.25 n` via
     `discrete_factorial_g_inequality`, `subregion_IIB_profile_cs_sum`, and
     `subregion_IIB_cauchy_schwarz_amgm_exact`.
   - `regionII_asymptotic_engine2`: unconditional `R_II ≤ n^{-1/20}` uniformly across the
     typical edge window `[M_-, M_+]` for all `n^{-0.15} ≤ p(n) ≤ (2 - ε) / log n`!
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical

/-! ### Part 1: Optimal-Matching Orientation, Elementary Factorial Bound, & Fiber Counting -/

/-- A coloring `τ` is optimally oriented near `σ` at threshold `θ_near` if the identity alignment
moves at most `θ_near * n` vertices AND satisfies the 2-swap optimality inequalities
`M_{ij} + M_{ji} ≤ M_{ii} + M_{jj}` for all `i, j`. -/
def isOptimalOriented {n k : ℕ} (θ_near : ℝ) (σ τ : Fin n → Fin k) : Prop :=
  (movedVertices σ τ 1 : ℝ) ≤ θ_near * (n : ℝ) ∧
  ∀ i j : Fin k,
    overlapMatrix σ τ i j + overlapMatrix σ τ j i
      ≤ overlapMatrix σ τ i i + overlapMatrix σ τ j j

/-- **Exact Orientation Reduction for Region II (`gnmSecondMomentRegion A (isRegionII θ_near)`):**
For any color-permutation-invariant coloring subset `A`, summing over all `τ ∈ A` in Region II
reduces (with exact factor `k! / E[Y_A]`) to the uniform supremum over `σ ∈ A` of the conditional
properness sum over `τ' ∈ A` satisfying `isOptimalOriented θ_near σ τ'`. -/
theorem gnm_regionII_le_of_oriented_sum {n m k : ℕ} {θ_near B : ℝ}
    (A : Finset (Fin n → Fin k)) (hm : m ≤ n.choose 2) (_hB : 0 ≤ B)
    (hperm : ∀ σ ∈ A, ∀ π : Equiv.Perm (Fin k), (fun v => π (σ v)) ∈ A)
    (hF : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2)
    (hmA : ∀ σ ∈ A, m ≤ n.choose 2 - (monoEdges σ).card)
    (hEpos : 0 < gnmExp n m (fun G => (coloringSubsetCount A G : ℝ)))
    (horient : ∀ σ ∈ A,
      ∑ τ' ∈ A.filter (isOptimalOriented θ_near σ),
        gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ')
          / gnmProb n m (fun G => isProperMap G σ) ≤ B) :
    gnmSecondMomentRegion (n := n) (m := m) A (isRegionII θ_near)
      ≤ ((k.factorial : ℝ) / gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) * B := by
  set E := gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))
  have hPσ_pos : ∀ σ ∈ A, 0 < gnmProb n m (fun G => isProperMap G σ) := fun σ hσ => by
    rw [gnmProb_isProperMap, ← card_monoEdges σ]
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (hmA σ hσ))) (Nat.cast_pos.mpr (Nat.choose_pos hm))
  have hrew : gnmSecondMomentRegion (n := n) (m := m) A (isRegionII θ_near)
      = (1 / E) * ∑ σ ∈ A, (gnmProb n m (fun G => isProperMap G σ) / E)
          * ∑ τ ∈ A.filter (isRegionII θ_near σ),
              gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
                / gnmProb n m (fun G => isProperMap G σ) := by
    unfold gnmSecondMomentRegion
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    split_ifs with hII
    · rw [← gnmProb_isProperMap_and_div_eq_hypergeomOverlapRatio σ τ (hF σ hσ τ hτ) (hmA σ hσ) (hmA τ hτ)]
      have hP1 : gnmProb n m (fun G => isProperMap G σ) ≠ 0 := ne_of_gt (hPσ_pos σ hσ)
      have hP2 : gnmProb n m (fun G => isProperMap G τ) ≠ 0 := ne_of_gt (hPσ_pos τ hτ)
      have hEne : gnmExp n m (fun G => (coloringSubsetCount A G : ℝ)) ≠ 0 := ne_of_gt hEpos
      dsimp only [E]
      field_simp [hP1, hP2, hEne]
    · ring
  rw [hrew]
  -- Bound the inner sum for each `σ ∈ A` by `k! * B` via optimal-matching re-indexing!
  have hinner_le : ∀ σ ∈ A,
      ∑ τ ∈ A.filter (isRegionII θ_near σ),
        gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
          / gnmProb n m (fun G => isProperMap G σ)
      ≤ (k.factorial : ℝ) * B := by
    intro σ hσ
    set S := A.filter (isRegionII θ_near σ)
    set T := A.filter (isOptimalOriented θ_near σ)
    let optPerm : (Fin n → Fin k) → Equiv.Perm (Fin k) :=
      fun τ => Classical.choose (exists_optimal_perm_overlapMatrix σ τ)
    let φ : (Fin n → Fin k) → (Fin n → Fin k) := fun τ v => (optPerm τ).symm (τ v)
    have hmaps : ∀ τ ∈ S, φ τ ∈ T := by
      intro τ hτ
      obtain ⟨hτA, ⟨π₀, hπ₀⟩⟩ := Finset.mem_filter.mp hτ
      have hspec := Classical.choose_spec (exists_optimal_perm_overlapMatrix σ τ)
      refine Finset.mem_filter.mpr ⟨hperm τ hτA (optPerm τ).symm, ?_, hspec.2⟩
      have htrace_eq : ∑ i : Fin k, overlapMatrix σ (φ τ) i ((1 : Equiv.Perm (Fin k)) i)
          = ∑ i : Fin k, overlapMatrix σ τ i (optPerm τ i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold overlapMatrix; congr 1; ext v; simp [φ, Equiv.symm_apply_eq]
      have hmov_le : movedVertices σ (φ τ) 1 ≤ movedVertices σ τ π₀ := by
        unfold movedVertices; rw [htrace_eq]
        exact Nat.sub_le_sub_left (hspec.1 π₀) n
      exact le_trans (Nat.cast_le.mpr hmov_le) hπ₀
    have hprob_eq : ∀ τ : Fin n → Fin k,
        gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
          = gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G (φ τ)) := by
      intro τ
      unfold gnmProb; congr 1
      refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
      ext G; simp only [Finset.mem_filter]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · intro h u v hadj heq; exact h u v hadj ((optPerm τ).symm.injective heq)
      · intro h u v hadj heq; exact h u v hadj (congrArg (optPerm τ).symm heq)
    have hfib_card : ∀ τ' ∈ T, (S.filter (fun τ => φ τ = τ')).card ≤ k.factorial := by
      intro τ' _
      have hinj : Set.InjOn optPerm ((S.filter (fun τ => φ τ = τ') : Finset _) : Set _) := by
        intro τ₁ h1 τ₂ h2 heq
        have hφ1 : φ τ₁ = τ' := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hφ2 : φ τ₂ = τ' := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        funext v
        have hv : (optPerm τ₁).symm (τ₁ v) = (optPerm τ₂).symm (τ₂ v) :=
          (congrFun hφ1 v).trans (congrFun hφ2 v).symm
        rw [heq] at hv
        exact (optPerm τ₂).symm.injective hv
      have hc := Finset.card_le_card_of_injOn optPerm
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
      rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hc
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc
      ∑ τ' ∈ T, ∑ τ ∈ S.filter (fun τ => φ τ = τ'),
            gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
              / gnmProb n m (fun G => isProperMap G σ)
          = ∑ τ' ∈ T, ((S.filter (fun τ => φ τ = τ')).card : ℝ)
              * (gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ')
                  / gnmProb n m (fun G => isProperMap G σ)) := by
            refine Finset.sum_congr rfl fun τ' _ => ?_
            have hcongr : ∀ τ ∈ S.filter (fun τ => φ τ = τ'),
                gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
                  / gnmProb n m (fun G => isProperMap G σ)
                = gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ')
                    / gnmProb n m (fun G => isProperMap G σ) := fun τ hτ => by
              rw [hprob_eq τ, (Finset.mem_filter.mp hτ).2]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ' ∈ T, (k.factorial : ℝ)
              * (gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ')
                  / gnmProb n m (fun G => isProperMap G σ)) := by
            refine Finset.sum_le_sum fun τ' hτ' => ?_
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfib_card τ' hτ'))
              (div_nonneg (gnmProb_nonneg n m _) (hPσ_pos σ hσ).le)
      _ = (k.factorial : ℝ) * ∑ τ' ∈ T,
            gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ')
              / gnmProb n m (fun G => isProperMap G σ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (k.factorial : ℝ) * B := mul_le_mul_of_nonneg_left (horient σ hσ) (Nat.cast_nonneg _)
  have hsum_w : ∑ σ ∈ A, gnmProb n m (fun G => isProperMap G σ) / E = 1 := by
    rw [← Finset.sum_div]
    have hE_eq : ∑ σ ∈ A, gnmProb n m (fun G => isProperMap G σ) = E := by
      dsimp only [E]; rw [gnmExp_coloringSubsetCount]
      exact Finset.sum_congr rfl fun σ _ => gnmProb_isProperMap σ
    rw [hE_eq, div_self (ne_of_gt hEpos)]
  calc
    (1 / E) * ∑ σ ∈ A, (gnmProb n m (fun G => isProperMap G σ) / E)
          * ∑ τ ∈ A.filter (isRegionII θ_near σ),
              gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
                / gnmProb n m (fun G => isProperMap G σ)
        ≤ (1 / E) * ∑ σ ∈ A, (gnmProb n m (fun G => isProperMap G σ) / E) * ((k.factorial : ℝ) * B) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ hσ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hinner_le σ hσ) (div_nonneg (hPσ_pos σ hσ).le hEpos.le)
    _ = (1 / E) * ((∑ σ ∈ A, gnmProb n m (fun G => isProperMap G σ) / E) * ((k.factorial : ℝ) * B)) := by
          rw [← Finset.sum_mul]
    _ = ((k.factorial : ℝ) / E) * B := by rw [hsum_w, one_mul]; ring

/-- Elementary Stirling-free upper bound on factorials: for every `m ≥ 1`,
`m! ≤ Real.exp 1 * m * (m / Real.exp 1) ^ m`. -/
theorem factorial_le_e_mul_pow_div_e {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
    rw [mul_one_div_cancel (ne_of_gt (Real.exp_pos 1))]
  | succ m hm1 ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have he_le : Real.exp 1 ≤ (1 + 1 / (m : ℝ)) ^ (m + 1) := by
      have h1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log (1 + 1 / (m : ℝ)) := by
        have hrew : 1 + 1 / (m : ℝ) = (1 - 1 / ((m + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp [ne_of_gt hm_pos, ne_of_gt (show (0 : ℝ) < (m : ℝ) + 1 by positivity)]; ring
        rw [hrew, Real.log_inv]
        have hlt1 : 1 / ((m + 1 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one hm1_pos]; exact_mod_cast (show 1 < m + 1 by omega)
        linarith [log_one_sub_le hlt1]
      have hmul := mul_le_mul_of_nonneg_left h1 hm1_pos.le
      have hcan : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 :=
        mul_one_div_cancel (ne_of_gt hm1_pos)
      rw [hcan] at hmul
      have hexp := Real.exp_le_exp.mpr hmul
      rwa [← Real.log_pow, Real.exp_log (pow_pos (by positivity) _)] at hexp
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    rw [hfac]
    have hstep : ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m)
        ≤ Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
      have hratio : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
        push_cast; field_simp [ne_of_gt hm_pos]
      have hpow : (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m * (1 + 1 / (m : ℝ)) ^ (m + 1)
          = Real.exp 1 * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
        rw [← hratio, div_pow, div_pow, div_pow, pow_succ (Real.exp 1) m]
        have he_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
        have hmp_ne : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hm_pos)
        field_simp [ne_of_gt hm_pos, he_ne, hmp_ne]
        rw [pow_succ']
      have h1 := mul_le_mul_of_nonneg_left he_le (show 0 ≤ ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) by positivity)
      have h2 : ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) * Real.exp 1
          = ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) := by ring
      have h3 : ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) * (1 + 1 / (m : ℝ)) ^ (m + 1)
          = ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m * (1 + 1 / (m : ℝ)) ^ (m + 1)) := by ring
      rw [h3, hpow] at h1
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left ih hm1_pos.le) hstep

/-- Medium off-diagonal overlap matrix (`i ≠ j` and `m_{ij} ≥ r₁`). -/
noncomputable def medMat {n k : ℕ} (r₁ : ℕ) (σ τ : Fin n → Fin k) : Fin k → Fin k → ℕ :=
  fun i j => if i ≠ j ∧ r₁ ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0

/-- Light off-diagonal outgoing mover counts per row `i` (`i ≠ j` and `m_{ij} < r₁`). -/
noncomputable def lightOut {n k : ℕ} (r₁ : ℕ) (σ τ : Fin n → Fin k) : Fin k → ℕ :=
  fun i => ∑ j ∈ Finset.univ.erase i, if overlapMatrix σ τ i j < r₁ then overlapMatrix σ τ i j else 0

/-- Light off-diagonal incoming mover counts per column `j` (`i ≠ j` and `m_{ij} < r₁`). -/
noncomputable def lightIn {n k : ℕ} (r₁ : ℕ) (σ τ : Fin n → Fin k) : Fin k → ℕ :=
  fun j => ∑ i ∈ Finset.univ.erase j, if overlapMatrix σ τ i j < r₁ then overlapMatrix σ τ i j else 0

/-- Row sums of a matrix `H : Fin k → Fin k → ℕ`. -/
def matRowSum {k : ℕ} (H : Fin k → Fin k → ℕ) (i : Fin k) : ℕ := ∑ j : Fin k, H i j

/-- Column sums of a matrix `H : Fin k → Fin k → ℕ`. -/
def matColSum {k : ℕ} (H : Fin k → Fin k → ℕ) (j : Fin k) : ℕ := ∑ i : Fin k, H i j

lemma sum_lightOut_eq_sum_lightIn {n k : ℕ} (r₁ : ℕ) (σ τ : Fin n → Fin k) :
    ∑ i : Fin k, lightOut r₁ σ τ i = ∑ j : Fin k, lightIn r₁ σ τ j := by
  unfold lightOut lightIn
  have h1 : ∀ i : Fin k,
      ∑ j ∈ Finset.univ.erase i, (if overlapMatrix σ τ i j < r₁ then overlapMatrix σ τ i j else 0)
      = ∑ j : Fin k, if i ≠ j ∧ overlapMatrix σ τ i j < r₁ then overlapMatrix σ τ i j else 0 := fun i => by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp [ne_comm]
  have h2 : ∀ j : Fin k,
      ∑ i ∈ Finset.univ.erase j, (if overlapMatrix σ τ i j < r₁ then overlapMatrix σ τ i j else 0)
      = ∑ i : Fin k, if i ≠ j ∧ overlapMatrix σ τ i j < r₁ then overlapMatrix σ τ i j else 0 := fun j => by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i; simp
  simp_rw [h1, h2]
  exact Finset.sum_comm

lemma row_decomp_med_light {n k : ℕ} (r₁ : ℕ) (σ τ : Fin n → Fin k) (i : Fin k) :
    (colorClassFinset σ i).card
      = overlapMatrix σ τ i i + matRowSum (medMat r₁ σ τ) i + lightOut r₁ σ τ i := by
  rw [← sum_overlapMatrix_col σ τ i, ← Finset.add_sum_erase Finset.univ (fun j => overlapMatrix σ τ i j) (Finset.mem_univ i)]
  unfold matRowSum medMat lightOut
  have hdiag : (if i ≠ i ∧ r₁ ≤ overlapMatrix σ τ i i then overlapMatrix σ τ i i else 0) = 0 := by simp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag, zero_add, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  by_cases hlt : overlapMatrix σ τ i j < r₁
  · have hnot : ¬ (i ≠ j ∧ r₁ ≤ overlapMatrix σ τ i j) := by omega
    simp [hlt, hnot]
  · have hge : i ≠ j ∧ r₁ ≤ overlapMatrix σ τ i j := ⟨hne, by omega⟩
    simp [hlt, hge]

lemma col_decomp_med_light {n k : ℕ} (r₁ : ℕ) (σ τ : Fin n → Fin k) (j : Fin k) :
    (colorClassFinset τ j).card
      = overlapMatrix σ τ j j + matColSum (medMat r₁ σ τ) j + lightIn r₁ σ τ j := by
  rw [← sum_overlapMatrix_row σ τ j, ← Finset.add_sum_erase Finset.univ (fun i => overlapMatrix σ τ i j) (Finset.mem_univ j)]
  unfold matColSum medMat lightIn
  have hdiag : (if j ≠ j ∧ r₁ ≤ overlapMatrix σ τ j j then overlapMatrix σ τ j j else 0) = 0 := by simp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag, zero_add, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hi).1
  by_cases hlt : overlapMatrix σ τ i j < r₁
  · have hnot : ¬ (i ≠ j ∧ r₁ ≤ overlapMatrix σ τ i j) := by omega
    simp [hlt, hnot]
  · have hge : i ≠ j ∧ r₁ ≤ overlapMatrix σ τ i j := ⟨hne, by omega⟩
    simp [hlt, hge]

lemma sum_lightOut_le_movedVertices {n k : ℕ} (r₁ : ℕ) (σ τ : Fin n → Fin k) :
    ∑ i : Fin k, lightOut r₁ σ τ i ≤ movedVertices σ τ 1 := by
  unfold movedVertices
  have htot : ∑ i : Fin k, (colorClassFinset σ i).card = n := sum_card_colorClassFinset σ
  have h1 : ∑ i : Fin k, overlapMatrix σ τ i i + ∑ i : Fin k, lightOut r₁ σ τ i ≤ n := by
    refine le_trans ?_ htot.le
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := row_decomp_med_light r₁ σ τ i; omega
  simp only [Equiv.Perm.coe_one, id_eq]; omega

/-- **Exact Combinatorial Fiber Upper Bound for `(H, d, e)`:**
For fixed `σ : Fin n → Fin k`, cutoff `r₁ ≥ 1`, medium matrix `H`, and light mover vectors `(d, e)`
with `∑ i, d i = M` and `∑ j, e j = M`, the number of colorings `τ : Fin n → Fin k` realizing
`(medMat r₁ σ τ, lightOut r₁ σ τ, lightIn r₁ σ τ) = (H, d, e)` satisfies:
`#(fiber) * (∏ j, (e j)!) ≤ (∏ i, ∏ j, a_i.choose (H i j)) * (∏ i, (a_i - H_out_i).choose (d i)) * M!`. -/
theorem card_coloring_of_Hde_le {n k r₁ M : ℕ} (_hr₁ : 1 ≤ r₁) (σ : Fin n → Fin k)
    (H : Fin k → Fin k → ℕ) (d e : Fin k → ℕ)
    (hd : ∑ i : Fin k, d i = M) (he : ∑ j : Fin k, e j = M) :
    ((Finset.univ : Finset (Fin n → Fin k)).filter
        (fun τ => medMat r₁ σ τ = H ∧ lightOut r₁ σ τ = d ∧ lightIn r₁ σ τ = e)).card
      * (∏ j : Fin k, (e j).factorial)
      ≤ (∏ i : Fin k, ∏ j : Fin k, (colorClassFinset σ i).card.choose (H i j))
          * (∏ i : Fin k, ((colorClassFinset σ i).card - matRowSum H i).choose (d i))
          * M.factorial := by
  set F := (Finset.univ : Finset (Fin n → Fin k)).filter
    (fun τ => medMat r₁ σ τ = H ∧ lightOut r₁ σ τ = d ∧ lightIn r₁ σ τ = e)
  -- For each `τ`, record the medium-cell vertex sets `S_med τ i j` and the light-mover set `D_set τ i`.
  let S_med : (Fin n → Fin k) → Fin k → Fin k → Finset (Fin n) := fun τ i j =>
    if i ≠ j ∧ r₁ ≤ overlapMatrix σ τ i j then colorClassFinset σ i ∩ colorClassFinset τ j else ∅
  let D_set : (Fin n → Fin k) → Fin k → Finset (Fin n) := fun τ i =>
    (colorClassFinset σ i).filter (fun v => τ v ≠ i ∧ overlapMatrix σ τ i (τ v) < r₁)
  -- Range space of valid `(S, D)` configurations:
  let cfg : (Fin n → Fin k) → (∀ i : Fin k, (Fin k → Finset (Fin n)) × Finset (Fin n)) :=
    fun τ i => (S_med τ i, D_set τ i)
  let validS : Fin k → Finset (Fin k → Finset (Fin n)) := fun i =>
    (Fintype.piFinset (fun j : Fin k => (colorClassFinset σ i).powersetCard (H i j))).filter
      (fun S => Set.PairwiseDisjoint (Set.univ : Set (Fin k)) S)
  let validRow : Fin k → Finset ((Fin k → Finset (Fin n)) × Finset (Fin n)) := fun i =>
    (validS i).biUnion (fun S =>
      (((colorClassFinset σ i) \ (Finset.univ.biUnion S)).powersetCard (d i)).image (fun D => (S, D)))
  let validCfg : Finset (∀ i : Fin k, (Fin k → Finset (Fin n)) × Finset (Fin n)) :=
    Fintype.piFinset validRow
  -- Step 1: `cfg` maps `F` into `validCfg`.
  have hmaps : ∀ τ ∈ F, cfg τ ∈ validCfg := by
    intro τ hτ
    obtain ⟨hH, hdτ, _⟩ := (Finset.mem_filter.mp hτ).2
    refine Fintype.mem_piFinset.mpr fun i => ?_
    refine Finset.mem_biUnion.mpr ⟨S_med τ i, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · dsimp only [S_med]; split_ifs
          · exact Finset.inter_subset_left
          · exact Finset.empty_subset _
        · have hHij : medMat r₁ σ τ i j = H i j := congrFun (congrFun hH i) j
          rw [← hHij]; dsimp only [S_med, medMat]
          split_ifs
          · unfold overlapMatrix colorClassFinset; congr 1; ext v; simp
          · simp
      · intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v h1 h2
        dsimp only [S_med] at h1 h2
        split_ifs at h1 h2 with c1 c2
        · have e1 : τ v = j₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
          have e2 : τ v = j₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
          exact hne (e1.symm.trans e2)
        · exact (Finset.notMem_empty v h2).elim
        · exact (Finset.notMem_empty v h1).elim
        · exact (Finset.notMem_empty v h1).elim
    · refine Finset.mem_image.mpr ⟨D_set τ i, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, rfl⟩
      · intro v hv
        obtain ⟨hvσ, hne, hlt⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_sdiff.mpr ⟨hvσ, ?_⟩
        intro hmem
        rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hvS⟩
        dsimp only [S_med] at hvS
        split_ifs at hvS with hc
        · have hτj : τ v = j := (Finset.mem_filter.mp (Finset.mem_inter.mp hvS).2).2
          rw [← hτj] at hc; omega
        · exact Finset.notMem_empty v hvS
      · have hdi : lightOut r₁ σ τ i = d i := congrFun hdτ i
        rw [← hdi]; unfold lightOut
        have hpart : D_set τ i = (Finset.univ.erase i).biUnion (fun j =>
            if overlapMatrix σ τ i j < r₁ then colorClassFinset σ i ∩ colorClassFinset τ j else ∅) := by
          ext v; simp only [D_set, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase,
            Finset.mem_univ, and_true]
          constructor
          · rintro ⟨hvσ, hne, hlt⟩
            refine ⟨τ v, hne, ?_⟩
            simp only [hlt, ↓reduceIte]; exact Finset.mem_inter.mpr ⟨hvσ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          · rintro ⟨j, hne, hvj⟩
            split_ifs at hvj with hlt
            · obtain ⟨hvσ, hvτ⟩ := Finset.mem_inter.mp hvj
              have hτj : τ v = j := (Finset.mem_filter.mp hvτ).2
              exact ⟨hvσ, by rw [hτj]; exact hne, by rw [hτj]; exact hlt⟩
            · exact (Finset.notMem_empty v hvj).elim
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · unfold overlapMatrix colorClassFinset; congr 1; ext v; simp
          · simp
        · intro j₁ _ j₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
          split_ifs at h1 h2
          · have e1 : τ v = j₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
            have e2 : τ v = j₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
            exact hne (e1.symm.trans e2)
          · exact (Finset.notMem_empty v h2).elim
          · exact (Finset.notMem_empty v h1).elim
          · exact (Finset.notMem_empty v h1).elim
  -- Step 2: Cardinality of `validCfg` is `≤ (∏ i, ∏ j, a_i.choose (H i j)) * (∏ i, (a_i - H_out_i).choose (d i))`.
  have hvalidCfg_card : validCfg.card
      ≤ (∏ i : Fin k, ∏ j : Fin k, (colorClassFinset σ i).card.choose (H i j))
          * (∏ i : Fin k, ((colorClassFinset σ i).card - matRowSum H i).choose (d i)) := by
    dsimp only [validCfg]
    rw [Fintype.card_piFinset, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i _ => ?_
    have hbiU : (validRow i).card ≤ ∑ S ∈ validS i,
        ((((colorClassFinset σ i) \ (Finset.univ.biUnion S)).powersetCard (d i)).image (fun D => (S, D))).card :=
      Finset.card_biUnion_le
    refine le_trans hbiU ?_
    have hterm : ∀ S ∈ validS i,
        ((((colorClassFinset σ i) \ (Finset.univ.biUnion S)).powersetCard (d i)).image (fun D => (S, D))).card
          ≤ ((colorClassFinset σ i).card - matRowSum H i).choose (d i) := by
      intro S hS
      obtain ⟨hSpi, hSdisj⟩ := Finset.mem_filter.mp hS
      have hScard : ∀ j : Fin k, (S j).card = H i j := fun j =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hSpi j)).2
      have hSsub : Finset.univ.biUnion S ⊆ colorClassFinset σ i := by
        intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
        exact (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hSpi j)).1 hvj
      have hUcard : (Finset.univ.biUnion S).card = matRowSum H i := by
        rw [Finset.card_biUnion (by simpa only [Finset.coe_univ] using hSdisj)]
        exact Finset.sum_congr rfl fun j _ => hScard j
      calc
        ((((colorClassFinset σ i) \ (Finset.univ.biUnion S)).powersetCard (d i)).image (fun D => (S, D))).card
            ≤ (((colorClassFinset σ i) \ (Finset.univ.biUnion S)).powersetCard (d i)).card :=
              Finset.card_image_le
        _ = ((colorClassFinset σ i) \ (Finset.univ.biUnion S)).card.choose (d i) :=
              Finset.card_powersetCard _ _
        _ = ((colorClassFinset σ i).card - matRowSum H i).choose (d i) := by
              rw [Finset.card_sdiff_of_subset hSsub, hUcard]
    have hvalidS_card : (validS i).card ≤ ∏ j : Fin k, (colorClassFinset σ i).card.choose (H i j) := by
      calc
        (validS i).card ≤ (Fintype.piFinset (fun j : Fin k => (colorClassFinset σ i).powersetCard (H i j))).card :=
            Finset.card_filter_le _ _
        _ = ∏ j : Fin k, ((colorClassFinset σ i).powersetCard (H i j)).card := Fintype.card_piFinset _
        _ = ∏ j : Fin k, (colorClassFinset σ i).card.choose (H i j) :=
            Finset.prod_congr rfl fun j _ => Finset.card_powersetCard _ _
    calc
      ∑ S ∈ validS i, ((((colorClassFinset σ i) \ (Finset.univ.biUnion S)).powersetCard (d i)).image (fun D => (S, D))).card
          ≤ ∑ _S ∈ validS i, ((colorClassFinset σ i).card - matRowSum H i).choose (d i) := Finset.sum_le_sum hterm
      _ = (validS i).card * ((colorClassFinset σ i).card - matRowSum H i).choose (d i) := by simp
      _ ≤ (∏ j : Fin k, (colorClassFinset σ i).card.choose (H i j))
            * ((colorClassFinset σ i).card - matRowSum H i).choose (d i) :=
          Nat.mul_le_mul_right _ hvalidS_card
  -- Step 3: Every fiber `F.filter (fun τ => cfg τ = c)` satisfies `card * ∏ (e j)! ≤ M!`.
  have hfib_le : ∀ c ∈ validCfg,
      (F.filter (fun τ => cfg τ = c)).card * (∏ j : Fin k, (e j).factorial) ≤ M.factorial := by
    intro c hc
    set U_D : Finset (Fin n) := Finset.univ.biUnion (fun i => (c i).2)
    have hD_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin k)) (fun i => (c i).2) := by
      intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
      have hsub : ∀ i, (c i).2 ⊆ colorClassFinset σ i := fun i => by
        rcases Finset.mem_biUnion.mp (Fintype.mem_piFinset.mp hc i) with ⟨S, _, hSD⟩
        rcases Finset.mem_image.mp hSD with ⟨D, hD, hEq⟩
        have h2' : (c i).2 = D := congrArg Prod.snd hEq.symm
        rw [h2']; exact Finset.Subset.trans (Finset.mem_powersetCard.mp hD).1 Finset.sdiff_subset
      have e1 : σ v = i₁ := (Finset.mem_filter.mp (hsub i₁ h1)).2
      have e2 : σ v = i₂ := (Finset.mem_filter.mp (hsub i₂ h2)).2
      exact hne (e1.symm.trans e2)
    have hD_card : ∀ i : Fin k, ((c i).2).card = d i := fun i => by
      rcases Finset.mem_biUnion.mp (Fintype.mem_piFinset.mp hc i) with ⟨S, _, hSD⟩
      rcases Finset.mem_image.mp hSD with ⟨D, hD, hEq⟩
      have h2' : (c i).2 = D := congrArg Prod.snd hEq.symm
      rw [h2']; exact (Finset.mem_powersetCard.mp hD).2
    have hUD_card : U_D.card = M := by
      dsimp only [U_D]; rw [Finset.card_biUnion (by simpa only [Finset.coe_univ] using hD_disj)]
      rw [Finset.sum_congr rfl fun i _ => hD_card i]; exact hd
    let eU : Fin M ≃ U_D := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hUD_card])
    let toMap : (Fin n → Fin k) → (Fin M → Fin k) := fun τ x => τ (eU x).1
    have htoMap_in : Set.MapsTo toMap ((F.filter (fun τ => cfg τ = c) : Finset _) : Set _)
        ((mapsWithProfile (n := M) e : Finset _) : Set _) := by
      intro τ hτ
      have hτF := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).1
      have hcfg : cfg τ = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2
      have heτ : lightIn r₁ σ τ = e := (Finset.mem_filter.mp hτF).2.2.2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩)
      have hej : lightIn r₁ σ τ j = e j := congrFun heτ j
      rw [← hej]; unfold lightIn
      have hcard_eq : (colorClassFinset (toMap τ) j).card = (U_D.filter (fun v => τ v = j)).card := by
        refine Finset.card_bij (fun x _ => (eU x).1) ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨(eU x).2, (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ heq; exact eU.injective (Subtype.ext heq)
        · intro v hv
          obtain ⟨hvU, hτv⟩ := Finset.mem_filter.mp hv
          refine ⟨eU.symm ⟨v, hvU⟩, ?_, by simp⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [toMap]; simp [hτv]⟩
      rw [hcard_eq]
      have hpart : U_D.filter (fun v => τ v = j) = (Finset.univ.erase j).biUnion (fun i =>
          if overlapMatrix σ τ i j < r₁ then colorClassFinset σ i ∩ colorClassFinset τ j else ∅) := by
        ext v; simp only [U_D, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨⟨i, hvD⟩, hτv⟩
          have hDi : (c i).2 = D_set τ i := by rw [← hcfg]
          rw [hDi] at hvD
          obtain ⟨hvσ, hne, hlt⟩ := Finset.mem_filter.mp hvD
          refine ⟨i, ⟨by rw [← hτv]; exact Ne.symm hne, trivial⟩, ?_⟩
          rw [hτv] at hlt; simp only [hlt, ↓reduceIte]
          exact Finset.mem_inter.mpr ⟨hvσ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτv⟩⟩
        · rintro ⟨i, hne, hv⟩
          split_ifs at hv with hlt
          · obtain ⟨hvσ, hvτ⟩ := Finset.mem_inter.mp hv
            have hτv : τ v = j := (Finset.mem_filter.mp hvτ).2
            refine ⟨⟨i, ?_⟩, hτv⟩
            have hDi : (c i).2 = D_set τ i := by rw [← hcfg]
            rw [hDi]
            exact Finset.mem_filter.mpr ⟨hvσ, by rw [hτv]; exact Ne.symm hne.1, by rw [hτv]; exact hlt⟩
          · exact (Finset.notMem_empty v hv).elim
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · unfold overlapMatrix colorClassFinset; congr 1; ext v; simp
        · simp
      · intro i₁ _ i₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
        split_ifs at h1 h2
        · have e1 : σ v = i₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
          have e2 : σ v = i₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
          exact hne (e1.symm.trans e2)
        · exact (Finset.notMem_empty v h2).elim
        · exact (Finset.notMem_empty v h1).elim
        · exact (Finset.notMem_empty v h1).elim
    have htoMap_inj : Set.InjOn toMap ((F.filter (fun τ => cfg τ = c) : Finset _) : Set _) := by
      intro τ₁ h1 τ₂ h2 heq
      have hcfg1 : cfg τ₁ = c := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
      have hcfg2 : cfg τ₂ = c := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
      funext v
      by_cases hvU : v ∈ U_D
      · have hval := congrFun heq (eU.symm ⟨v, hvU⟩)
        dsimp only [toMap] at hval; simpa using hval
      · set i := σ v
        have hvσ : v ∈ colorClassFinset σ i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hnotD : ∀ τ, cfg τ = c → v ∉ D_set τ i := fun τ hcfg hvD => by
          apply hvU; refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
          have : (c i).2 = D_set τ i := by rw [← hcfg]
          rwa [this]
        by_cases hvM : ∃ j : Fin k, v ∈ (c i).1 j
        · rcases hvM with ⟨j, hvj⟩
          have hval : ∀ τ, cfg τ = c → τ v = j := fun τ hcfg => by
            have hS : (c i).1 j = S_med τ i j := by rw [← hcfg]
            rw [hS] at hvj; dsimp only [S_med] at hvj
            split_ifs at hvj
            · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hvj).2).2
            · exact (Finset.notMem_empty v hvj).elim
          exact (hval τ₁ hcfg1).trans (hval τ₂ hcfg2).symm
        · push Not at hvM
          have hdiag : ∀ τ, cfg τ = c → τ v = i := fun τ hcfg => by
            by_contra hne
            by_cases hlt : overlapMatrix σ τ i (τ v) < r₁
            · exact hnotD τ hcfg (Finset.mem_filter.mpr ⟨hvσ, hne, hlt⟩)
            · apply hvM (τ v)
              have hS : (c i).1 (τ v) = S_med τ i (τ v) := by rw [← hcfg]
              rw [hS]; dsimp only [S_med]
              have hcond : i ≠ τ v ∧ r₁ ≤ overlapMatrix σ τ i (τ v) := ⟨Ne.symm hne, by omega⟩
              rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
              exact Finset.mem_inter.mpr ⟨hvσ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          exact (hdiag τ₁ hcfg1).trans (hdiag τ₂ hcfg2).symm
    have hcard_le := Finset.card_le_card_of_injOn toMap htoMap_in htoMap_inj
    have hmul_eq : (mapsWithProfile (n := M) e).card * (∏ j : Fin k, (e j).factorial) = M.factorial :=
      card_maps_with_profile_mul_prod_factorial e he
    calc
      (F.filter (fun τ => cfg τ = c)).card * (∏ j : Fin k, (e j).factorial)
          ≤ (mapsWithProfile (n := M) e).card * (∏ j : Fin k, (e j).factorial) :=
            Nat.mul_le_mul_right _ hcard_le
      _ = M.factorial := hmul_eq
  -- Step 4: Sum over `c ∈ validCfg`!
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_mul]
  calc
    ∑ c ∈ validCfg, (F.filter (fun τ => cfg τ = c)).card * (∏ j : Fin k, (e j).factorial)
        ≤ ∑ _c ∈ validCfg, M.factorial := Finset.sum_le_sum hfib_le
    _ = validCfg.card * M.factorial := by simp
    _ ≤ (∏ i : Fin k, ∏ j : Fin k, (colorClassFinset σ i).card.choose (H i j))
          * (∏ i : Fin k, ((colorClassFinset σ i).card - matRowSum H i).choose (d i))
          * M.factorial := Nat.mul_le_mul_right _ hvalidCfg_card

/-! ### Part 2: Uniform Column Energy Bound & Medium Off-Diagonal (`H_off`) Sum -/

/-- **Uniform Column Energy Lower Bound (Paper 13 Eq. (5.2)):**
For any two tame colorings `σ, τ` with `isOptimalOriented θ_near σ τ` and `t_cap ≤ s / 1000`,
for EVERY column `j : Fin k`:
`(b_j² - ∑_i m_{ij}²) / 2 ≥ (b_j - e_tot_j / 2 - r₁ / 2) * e_j + (165 / 1000) * s * c_j`. -/
theorem regionII_col_energy_ge {n k r₁ : ℕ} {θ_near t_cap L2_cap : ℝ}
    {σ τ : Fin n → Fin k}
    (hσ : σ ∈ tameColorings n k t_cap L2_cap)
    (hτ : τ ∈ tameColorings n k t_cap L2_cap)
    (hopt : isOptimalOriented θ_near σ τ)
    (htcap : t_cap ≤ ((n : ℝ) / (k : ℝ)) / 1000) (j : Fin k) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let b : ℝ := ((colorClassFinset τ j).card : ℝ)
    let c : ℝ := (matColSum (medMat r₁ σ τ) j : ℝ)
    let e : ℝ := (lightIn r₁ σ τ j : ℝ)
    (b - (e + c) / 2 - (r₁ : ℝ) / 2) * e + (165 / 1000 : ℝ) * s * c
      ≤ (b ^ 2 - ∑ i : Fin k, (overlapMatrix σ τ i j : ℝ) ^ 2) / 2 := by
  intro s b c e
  have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
  set d_diag : ℝ := (overlapMatrix σ τ j j : ℝ)
  have hcol_eq : b = d_diag + c + e := by
    dsimp only [b, d_diag, c, e]; exact_mod_cast col_decomp_med_light r₁ σ τ j
  have hsq_split : ∑ i : Fin k, (overlapMatrix σ τ i j : ℝ) ^ 2
      = d_diag ^ 2
        + (∑ i ∈ Finset.univ.erase j, if overlapMatrix σ τ i j < r₁ then (overlapMatrix σ τ i j : ℝ) ^ 2 else 0)
        + (∑ i ∈ Finset.univ.erase j, if r₁ ≤ overlapMatrix σ τ i j then (overlapMatrix σ τ i j : ℝ) ^ 2 else 0) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => (overlapMatrix σ τ i j : ℝ) ^ 2) (Finset.mem_univ j),
        add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hlt : overlapMatrix σ τ i j < r₁
    · have hnot : ¬ (r₁ ≤ overlapMatrix σ τ i j) := by omega
      simp [hlt, hnot]
    · have hge : r₁ ≤ overlapMatrix σ τ i j := by omega
      simp [hlt, hge]
  have hlight_sq : ∑ i ∈ Finset.univ.erase j, (if overlapMatrix σ τ i j < r₁ then (overlapMatrix σ τ i j : ℝ) ^ 2 else 0)
      ≤ (r₁ : ℝ) * e := by
    dsimp only [e, lightIn]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hlt
    · have hle : (overlapMatrix σ τ i j : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hlt.le
      have hnn : (0 : ℝ) ≤ (overlapMatrix σ τ i j : ℝ) := Nat.cast_nonneg _
      nlinarith only [hle, hnn]
    · simp
  have hmed_sq : ∑ i ∈ Finset.univ.erase j, (if r₁ ≤ overlapMatrix σ τ i j then (overlapMatrix σ τ i j : ℝ) ^ 2 else 0)
      ≤ ((2 / 3 : ℝ) * (s + t_cap)) * c := by
    have hc_eq : c = ∑ i ∈ Finset.univ.erase j, if r₁ ≤ overlapMatrix σ τ i j then (overlapMatrix σ τ i j : ℝ) else 0 := by
      dsimp only [c, matColSum, medMat]
      have hdiag0 : (if j ≠ j ∧ r₁ ≤ overlapMatrix σ τ j j then overlapMatrix σ τ j j else 0) = 0 := by simp
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag0, zero_add]
      push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [hne]
    rw [hc_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    split_ifs with hge
    · have h3m : 3 * overlapMatrix σ τ i j ≤ (colorClassFinset σ i).card + (colorClassFinset τ j).card :=
        overlapMatrix_optimal_three_m_le σ τ hopt.2 hne
      have h3mR : 3 * (overlapMatrix σ τ i j : ℝ) ≤ ((colorClassFinset σ i).card : ℝ) + ((colorClassFinset τ j).card : ℝ) := by
        exact_mod_cast h3m
      have ha_ub : ((colorClassFinset σ i).card : ℝ) ≤ s + t_cap := by
        linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 i)).2]
      have hb_ub : ((colorClassFinset τ j).card : ℝ) ≤ s + t_cap := by
        linarith only [(abs_le.mp ((Finset.mem_filter.mp hτ).2.1 j)).2]
      have hm_le : (overlapMatrix σ τ i j : ℝ) ≤ (2 / 3 : ℝ) * (s + t_cap) := by linarith only [h3mR, ha_ub, hb_ub]
      have hnn : (0 : ℝ) ≤ (overlapMatrix σ τ i j : ℝ) := Nat.cast_nonneg _
      nlinarith only [hm_le, hnn]
    · simp
  have hb_lb : s - t_cap ≤ b := by
    linarith only [(abs_le.mp ((Finset.mem_filter.mp hτ).2.1 j)).1]
  have hd_nn : 0 ≤ d_diag := Nat.cast_nonneg _
  have hc_nn : 0 ≤ c := Nat.cast_nonneg _
  have he_nn : 0 ≤ e := Nat.cast_nonneg _
  have hbm : b ^ 2 - d_diag ^ 2 = (2 * b - (e + c)) * (e + c) := by
    have : d_diag = b - (e + c) := by linarith only [hcol_eq]
    rw [this]; ring
  have hcoef_c : (330 / 1000 : ℝ) * s ≤ 2 * b - (e + c) - (2 / 3 : ℝ) * (s + t_cap) := by
    nlinarith only [hcol_eq, hd_nn, hb_lb, htcap, hs_nn]
  nlinarith only [hsq_split, hlight_sq, hmed_sq, hbm, hcoef_c, hc_nn, he_nn]

/-- Factoring a product of finite sums into a sum over `Fintype.piFinset`. -/
lemma prod_sum_eq_sum_piFinset {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset α) (f : ι → α → ℝ) :
    ∏ i : ι, ∑ a ∈ t i, f i a = ∑ g ∈ Fintype.piFinset t, ∏ i : ι, f i (g i) := by
  have h1 : ∀ i : ι, ∑ a ∈ t i, f i a = ∑ a : t i, f i a.1 := fun i =>
    (Finset.sum_coe_sort (t i) (f i)).symm
  simp_rw [h1]
  rw [Fintype.prod_sum]
  refine Finset.sum_nbij (fun g i => (g i).1) ?_ ?_ ?_ ?_
  · intro g _; exact Fintype.mem_piFinset.mpr fun i => (g i).2
  · intro g₁ _ g₂ _ heq; funext i; exact Subtype.ext (congrFun heq i)
  · intro h hh
    have hh' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hh)
    exact ⟨fun i => ⟨h i, hh' i⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro _ _; rfl

/-- Elementary upper bound `-(1 - x) * log (1 - x) ≤ x` for `x < 1`. -/
lemma neg_one_sub_mul_log_one_sub_le {x : ℝ} (hx : x < 1) :
    -(1 - x) * Real.log (1 - x) ≤ x := by
  have h1m : 0 < 1 - x := by linarith
  have hlog : -Real.log (1 - x) ≤ x / (1 - x) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m)
    rw [Real.log_inv] at h1
    have hrew : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [ne_of_gt h1m]; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog h1m.le
  rw [mul_div_cancel₀ _ (ne_of_gt h1m)] at hmul
  linarith

/-- Elementary bound `x * log (e * s / x) ≤ s` for all `x > 0, s ≥ 0`, hence `(e * s / m)^m ≤ exp s`. -/
lemma pow_e_mul_div_le_exp {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    (s : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp s := by
  have hsum := Real.sum_le_exp_of_nonneg hs (m + 1)
  have hsingle := Finset.single_le_sum
    (f := fun j => s ^ j / (j.factorial : ℝ))
    (fun j _ => div_nonneg (pow_nonneg hs j) (Nat.cast_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_self m))
  exact le_trans hsingle hsum

/-- Elementary binary-entropy upper bound for `0 ≤ x ≤ 401 / 10000`:
`-(x * log x + (1 - x) * log (1 - x)) ≤ 170 / 1000`. -/
lemma hbin_small_le {x : ℝ} (hx0 : 0 < x) (hx_le : x ≤ 401 / 10000) :
    -(x * Real.log x + (1 - x) * Real.log (1 - x)) ≤ 170 / 1000 := by
  have h1m : 0 < 1 - x := by linarith
  have hpart2 : -(1 - x) * Real.log (1 - x) ≤ 401 / 10000 :=
    le_trans (neg_one_sub_mul_log_one_sub_le (by linarith)) hx_le
  -- `x ↦ -x * log x` is increasing on `(0, 1 / e]` since `log x ≤ -1`:
  have hpart1 : -x * Real.log x ≤ 1298 / 10000 := by
    set c : ℝ := 401 / 10000
    have hc_pos : 0 < c := by dsimp only [c]; norm_num
    have hmono : -x * Real.log x ≤ -c * Real.log c := by
      have hderiv : ∀ t ∈ Set.Icc x c, HasDerivAt (fun u : ℝ => -u * Real.log u) (-Real.log t - 1) t := fun t ht => by
        have ht_pos : 0 < t := lt_of_lt_of_le hx0 ht.1
        have h1 : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id t).neg
        have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht_pos)
        convert h1.mul h2 using 1; field_simp [ne_of_gt ht_pos]; ring
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc x c)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hderiv t ht').deriv]
          have htc : t ≤ 1 / Real.exp 1 := by
            have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            have h13 : (1 / 3 : ℝ) ≤ 1 / Real.exp 1 := one_div_le_one_div_of_le (Real.exp_pos 1) he3
            have ht_le : t ≤ 401 / 10000 := ht'.2
            linarith only [ht_le, h13]
          have hlogt : Real.log t ≤ -1 := by
            have h := Real.log_le_log (lt_of_lt_of_le hx0 ht'.1) htc
            rwa [one_div, Real.log_inv, Real.log_exp] at h
          linarith)
      exact hm (Set.left_mem_Icc.mpr hx_le) (Set.right_mem_Icc.mpr hx_le) hx_le
    have hlogc : -Real.log c ≤ (14 / 3 : ℝ) * Real.log 2 := by
      have h3 : (1 / c) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (14 : ℕ) := by dsimp only [c]; norm_num
      have hlog := Real.log_le_log (by positivity) h3
      rw [Real.log_pow, Real.log_pow, one_div, Real.log_inv] at hlog
      push_cast at hlog
      linarith only [hlog]
    have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have h1 : -c * Real.log c = c * (-Real.log c) := by ring
    dsimp only [c] at hmono h1 hlogc ⊢
    nlinarith only [hmono, h1, hlogc, hlog2_hi]
  linarith only [hpart1, hpart2]

/-- **Medium Off-Diagonal Matrix (`H_off`) Generating Sum (`≤ 2`):**
Summing `∏_{i, j} a_i.choose (H i j) * k^{-0.029 * H i j}` over all valid medium off-diagonal
matrices `H` (with every entry either `0` or in `[r₁, s_max]` off the diagonal) yields `≤ 2`. -/
theorem regionII_H_off_sum_le {k r₁ s_max : ℕ} (hk : 2 ≤ k) (hr₁ : 500 ≤ r₁)
    (a : Fin k → ℕ) (ha : ∀ i : Fin k, a i ≤ s_max)
    (hbase : Real.exp 1 * (s_max : ℝ) / (r₁ : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ)) ≤ (k : ℝ) ^ (-(2 / 100 : ℝ)))
    (hk_big : (4 : ℝ) ≤ (k : ℝ) ^ (2 / 100 : ℝ)) :
    let validH : Finset (Fin k → Fin k → ℕ) :=
      Fintype.piFinset (fun i : Fin k => Fintype.piFinset (fun j : Fin k =>
        if i = j then {0} else ({0} ∪ Finset.Icc r₁ s_max)))
    ∑ H ∈ validH, ∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ))
      ≤ 2 := by
  intro validH
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by positivity
  -- Factor the sum over `validH` as `∏ i, ∏ j, ∑ m ∈ S i j, ...`:
  have hprod_eq :
      ∑ H ∈ validH, ∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ))
        = ∏ i : Fin k, ∏ j : Fin k,
            ∑ m ∈ (if i = j then ({0} : Finset ℕ) else ({0} ∪ Finset.Icc r₁ s_max)),
              ((a i).choose m : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (m : ℝ)) := by
    dsimp only [validH]
    symm
    calc
      ∏ i : Fin k, ∏ j : Fin k,
          ∑ m ∈ (if i = j then ({0} : Finset ℕ) else ({0} ∪ Finset.Icc r₁ s_max)),
            ((a i).choose m : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (m : ℝ))
          = ∏ i : Fin k, ∑ row ∈ Fintype.piFinset (fun j : Fin k =>
                if i = j then ({0} : Finset ℕ) else ({0} ∪ Finset.Icc r₁ s_max)),
              ∏ j : Fin k, ((a i).choose (row j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (row j : ℝ)) :=
            Finset.prod_congr rfl fun i _ => prod_sum_eq_sum_piFinset _ _
      _ = ∑ H ∈ Fintype.piFinset (fun i : Fin k => Fintype.piFinset (fun j : Fin k =>
              if i = j then ({0} : Finset ℕ) else ({0} ∪ Finset.Icc r₁ s_max))),
            ∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)) :=
            prod_sum_eq_sum_piFinset _ _
  rw [hprod_eq]
  -- Bound each `(i, j)` factor by `exp (2 * k^{-10})`:
  have hcell_le : ∀ i j : Fin k,
      ∑ m ∈ (if i = j then ({0} : Finset ℕ) else ({0} ∪ Finset.Icc r₁ s_max)),
        ((a i).choose m : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (m : ℝ))
      ≤ Real.exp (2 * (k : ℝ) ^ (-(10 : ℝ))) := by
    intro i j
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
        Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
      exact Real.one_le_exp (by positivity)
    · simp only [hij, ↓reduceIte]
      have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc r₁ s_max) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
      rw [Finset.sum_union hdisj, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
          Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
      have htail : ∑ m ∈ Finset.Icc r₁ s_max,
            ((a i).choose m : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (m : ℝ))
          ≤ 2 * (k : ℝ) ^ (-(10 : ℝ)) := by
        have hterm : ∀ m ∈ Finset.Icc r₁ s_max,
            ((a i).choose m : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (m : ℝ))
            ≤ ((k : ℝ) ^ (-(2 / 100 : ℝ))) ^ m := by
          intro m hm
          have hm_lo : r₁ ≤ m := (Finset.mem_Icc.mp hm).1
          have hm1 : 1 ≤ m := by omega
          have hch : ((a i).choose m : ℝ) ≤ (Real.exp 1 * (s_max : ℝ) / (r₁ : ℝ)) ^ m := by
            have hst := choose_le_stirling (a i) hm1
            have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) := by
              rw [Real.le_sqrt zero_le_one (by positivity)]
              have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
              nlinarith only [Real.pi_gt_three, hmR]
            have h1 := le_trans hst (div_le_self (by positivity) hsq1)
            refine le_trans h1 (pow_le_pow_left₀ (by positivity) ?_ m)
            have haR : (a i : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha i
            have hmR : (r₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
            exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left haR (Real.exp_pos 1).le) (by positivity))
              (div_le_div_of_nonneg_left (by positivity) hr₁_pos hmR)
          have hrpow_eq : (k : ℝ) ^ (-(29 / 1000 : ℝ) * (m : ℝ)) = ((k : ℝ) ^ (-(29 / 1000 : ℝ))) ^ m := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
          rw [hrpow_eq]
          calc
            ((a i).choose m : ℝ) * ((k : ℝ) ^ (-(29 / 1000 : ℝ))) ^ m
                ≤ (Real.exp 1 * (s_max : ℝ) / (r₁ : ℝ)) ^ m * ((k : ℝ) ^ (-(29 / 1000 : ℝ))) ^ m :=
                  mul_le_mul_of_nonneg_right hch (by positivity)
            _ = (Real.exp 1 * (s_max : ℝ) / (r₁ : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ))) ^ m := (mul_pow _ _ m).symm
            _ ≤ ((k : ℝ) ^ (-(2 / 100 : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hbase m
        refine le_trans (Finset.sum_le_sum hterm) ?_
        set r : ℝ := (k : ℝ) ^ (-(2 / 100 : ℝ))
        have hr_le : r ≤ 1 / 4 := by
          dsimp only [r]; rw [Real.rpow_neg hk_pos.le, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) hk_big
        have hr_nn : 0 ≤ r := Real.rpow_nonneg hk_pos.le _
        by_cases hrs : r₁ ≤ s_max
        · have hbij : ∑ m ∈ Finset.Icc r₁ s_max, r ^ m
              = r ^ r₁ * ∑ t ∈ Finset.range (s_max + 1 - r₁), r ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_nbij (fun m => m - r₁) ?_ ?_ ?_ ?_
            · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
            · intro a h1 b h2 heq
              have h1' := Finset.mem_Icc.mp (Finset.mem_coe.mp h1)
              have h2' := Finset.mem_Icc.mp (Finset.mem_coe.mp h2)
              dsimp only at heq; omega
            · intro t ht; have ht' := Finset.mem_range.mp (Finset.mem_coe.mp ht)
              exact ⟨r₁ + t, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
            · intro m hm; have hm' := Finset.mem_Icc.mp hm
              rw [← pow_add]; congr 1; omega
          rw [hbij, geom_sum_eq (by linarith : r ≠ 1)]
          have hgeom_le : (r ^ (s_max + 1 - r₁) - 1) / (r - 1) ≤ 2 := by
            have h1mr : 3 / 4 ≤ 1 - r := by linarith
            have hrew : (r ^ (s_max + 1 - r₁) - 1) / (r - 1) = (1 - r ^ (s_max + 1 - r₁)) / (1 - r) := by
              field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring
            rw [hrew, div_le_iff₀ (by linarith)]
            have hnn : 0 ≤ r ^ (s_max + 1 - r₁) := pow_nonneg hr_nn _
            linarith
          have hr500 : r ^ r₁ ≤ (k : ℝ) ^ (-(10 : ℝ)) := by
            dsimp only [r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
            have hrR : (500 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          exact le_trans (mul_le_mul_of_nonneg_left hgeom_le (pow_nonneg hr_nn _)) (by linarith)
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
      exact le_trans (by linarith : 1 + ∑ m ∈ Finset.Icc r₁ s_max, _ ≤ 1 + 2 * (k : ℝ) ^ (-(10 : ℝ)))
        (by linarith [Real.add_one_le_exp (2 * (k : ℝ) ^ (-(10 : ℝ)))])
  calc
    ∏ i : Fin k, ∏ j : Fin k,
        ∑ m ∈ (if i = j then ({0} : Finset ℕ) else ({0} ∪ Finset.Icc r₁ s_max)),
          ((a i).choose m : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (m : ℝ))
        ≤ ∏ _i : Fin k, ∏ _j : Fin k, Real.exp (2 * (k : ℝ) ^ (-(10 : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (fun i _ => Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (fun j _ => hcell_le i j))
    _ = Real.exp ((k : ℝ) ^ 2 * (2 * (k : ℝ) ^ (-(10 : ℝ)))) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; ring
    _ ≤ Real.exp (1 / 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hrew : (k : ℝ) ^ 2 * (2 * (k : ℝ) ^ (-(10 : ℝ))) = 2 * (k : ℝ) ^ (-(8 : ℝ)) := by
            rw [← Real.rpow_natCast (k : ℝ) 2, mul_comm _ (2 * _), mul_assoc, ← Real.rpow_add hk_pos]; norm_num
          rw [hrew]
          have hk8 : (k : ℝ) ^ (-(8 : ℝ)) ≤ 1 / 4 := by
            rw [Real.rpow_neg hk_pos.le, inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num)
              (le_trans hk_big (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
          linarith
    _ ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]

/-! ### Part 3: Subregion II-A & Subregion II-B Fixed-`H` Bounds and Full Engine 2 Closure -/

/-- Auxiliary Subregion II-A `e_tot > s / 6` linear-programming margin (Paper 13 §5.1):
for `γ ≥ 0, ζ ≥ 0, η ≥ 0`, `1/6 ≤ γ + ζ ≤ 1001/1000`:
`γ * (γ + ζ) - (86 / 100) * γ - (86 / 100) * max (γ + ζ - η) 0 - (15 / 100) * ζ - (15 / 100) * η ≤ -14 / 10000`. -/
lemma subregion_IIA_heavy_col_margin {γ ζ η : ℝ}
    (hγ : 0 ≤ γ) (hζ : 0 ≤ ζ) (hη : 0 ≤ η)
    (hlo : 1 / 6 ≤ γ + ζ) (hhi : γ + ζ ≤ 1001 / 1000) :
    γ * (γ + ζ) - (86 / 100 : ℝ) * γ - (86 / 100 : ℝ) * max (γ + ζ - η) 0
      - (15 / 100 : ℝ) * ζ - (15 / 100 : ℝ) * η ≤ -(14 / 10000 : ℝ) := by
  rcases le_or_gt (γ + ζ) η with hle | hlt
  · rw [max_eq_right (by linarith)]
    nlinarith only [hγ, hζ, hη, hle, hlo, hhi]
  · rw [max_eq_left (by linarith)]
    nlinarith only [hγ, hζ, hη, hlt, hlo, hhi]

/-- Auxiliary Subregion II-B(i) (`α ≤ exp (-2.4)`) `I₃^*` column margin:
for `94 / 100 ≤ γ ≤ 1001 / 1000`,
`-(γ - 202 / 10000) * (24 / 10) + 2 * γ - γ * log γ + 170 / 1000 ≤ -(9 / 100)`. -/
lemma subregion_IIB_i_col_margin {γ : ℝ} (hlo : 94 / 100 ≤ γ) (_hhi : γ ≤ 1001 / 1000) :
    -(γ - 202 / 10000 : ℝ) * (24 / 10 : ℝ) + 2 * γ - γ * Real.log γ + 170 / 1000 ≤ -(9 / 100 : ℝ) := by
  have hlog_ge : -γ * Real.log γ ≤ 1 - γ := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < γ))
    rw [Real.log_inv] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ γ)
    have hrew : γ * (γ⁻¹ - 1) = 1 - γ := by field_simp [show γ ≠ 0 by linarith]
    linarith only [hmul, hrew]
  nlinarith only [hlog_ge, hlo]

/-- Auxiliary Subregion II-B(ii) (`α ≤ 1 / 4`) `I₃^*` column margin:
for `94 / 100 ≤ γ ≤ 1001 / 1000` and `0 < α ≤ 1 / 4`:
`γ * log (α / γ) + γ + 170 / 1000 - (2 / 100) * log α ≤ -(104 / 1000)`. -/
lemma subregion_IIB_ii_col_margin {γ α : ℝ}
    (hlo : 94 / 100 ≤ γ) (_hhi : γ ≤ 1001 / 1000) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    γ * Real.log (α / γ) + γ + 170 / 1000 - (2 / 100 : ℝ) * Real.log α ≤ -(104 / 1000 : ℝ) := by
  have hγ_pos : 0 < γ := by linarith
  rw [Real.log_div (ne_of_gt hα0) (ne_of_gt hγ_pos)]
  have hlogα : Real.log α ≤ -2 * Real.log 2 := by
    have h := Real.log_le_log hα0 hα14
    have h4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      have : (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) := by norm_num
      rw [this, Real.log_zpow]; push_cast; ring
    linarith only [h, h4]
  have h1 : (γ - 2 / 100) * Real.log α ≤ (γ - 2 / 100) * (-2 * Real.log 2) :=
    mul_le_mul_of_nonneg_left hlogα (by linarith)
  have hlogγ : -γ * Real.log γ ≤ 1 - γ := by
    have h' := Real.log_le_sub_one_of_pos (inv_pos.mpr hγ_pos)
    rw [Real.log_inv] at h'
    have hmul := mul_le_mul_of_nonneg_left h' hγ_pos.le
    have hrew : γ * (γ⁻¹ - 1) = 1 - γ := by field_simp [ne_of_gt hγ_pos]
    linarith only [hmul, hrew]
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  nlinarith only [h1, hlogγ, hlog2_lo, hlo]

/-- Elementary lower bound `(m / e)^m ≤ m!` for all `m : ℕ`. -/
lemma pow_div_e_le_factorial (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
  have hsingle := Finset.single_le_sum (f := fun j => (m : ℝ) ^ j / (j.factorial : ℝ))
    (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hexp : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_natCast_mul, mul_one]
  rw [hexp] at hsum
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) m)]
  have hfac_p : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  linarith only [(div_le_iff₀ hfac_p).mp (le_trans hsingle hsum)]

/-- Auxiliary Subregion II-B(ii) Cauchy–Schwarz + AM–GM bound (`A = 45 / 1000`, `8A = 360 / 1000`). -/
lemma subregion_IIB_amgm_045 {r₃ q n : ℝ} (hr : 0 ≤ r₃) (hq : 0 ≤ q) (hn : 0 ≤ n) :
    -(45 / 1000 : ℝ) * r₃ * n + n * Real.sqrt (q / 2 * r₃) ≤ q / (360 / 1000 : ℝ) * n := by
  have h1 : 0 ≤ (Real.sqrt ((45 / 1000 : ℝ) * r₃) - Real.sqrt (q / (360 / 1000 : ℝ))) ^ 2 := sq_nonneg _
  have hsq1 : Real.sqrt ((45 / 1000 : ℝ) * r₃) ^ 2 = (45 / 1000 : ℝ) * r₃ := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (q / (360 / 1000 : ℝ)) ^ 2 = q / (360 / 1000 : ℝ) := Real.sq_sqrt (by positivity)
  have hcross : 2 * Real.sqrt ((45 / 1000 : ℝ) * r₃) * Real.sqrt (q / (360 / 1000 : ℝ))
      = Real.sqrt (q / 2 * r₃) := by
    have hmul : Real.sqrt ((45 / 1000 : ℝ) * r₃) * Real.sqrt (q / (360 / 1000 : ℝ))
        = Real.sqrt (((45 / 1000 : ℝ) * r₃) * (q / (360 / 1000 : ℝ))) :=
      (Real.sqrt_mul (by positivity) _).symm
    have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
    calc
      2 * Real.sqrt ((45 / 1000 : ℝ) * r₃) * Real.sqrt (q / (360 / 1000 : ℝ))
          = Real.sqrt 4 * Real.sqrt (((45 / 1000 : ℝ) * r₃) * (q / (360 / 1000 : ℝ))) := by
            rw [mul_assoc, hmul, ← h4]
      _ = Real.sqrt (4 * (((45 / 1000 : ℝ) * r₃) * (q / (360 / 1000 : ℝ)))) :=
            (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (q / 2 * r₃) := by congr 1; ring
  have hunit : -(45 / 1000 : ℝ) * r₃ + Real.sqrt (q / 2 * r₃) ≤ q / (360 / 1000 : ℝ) := by
    nlinarith only [h1, hsq1, hsq2, hcross]
  linarith [mul_le_mul_of_nonneg_right hunit hn]

set_option maxHeartbeats 800000 in
/-- **Subregion II-A Fixed-`H`, Fixed-`M` Bound (`1 ≤ M ≤ ⌊s * k^{0.14}⌋₊`):**
For any fixed tame row profile `a`, medium sums `(H_out, c)` (each entry `0` or `≥ r₁`), and
`1 ≤ M ≤ s * k^{0.14}`, the light-mover weighted sum satisfies
`M! * ∑_{(d, e) valid} ∏_j W_col j (d j) (e j) ≤ 2 * exp (3000 * s)`. -/
theorem regionII_fixedH_subregion_IIA_le {n k r₁ s_max M : ℕ} {q_M t_cap : ℝ}
    (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hr₁ : 500 ≤ r₁) (hM1 : 1 ≤ M)
    (hq_pos : 0 < q_M) (htcap_nn : 0 ≤ t_cap)
    (hs_ge : (10 : ℝ) ^ 5 ≤ (n : ℝ) / (k : ℝ))
    (hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ))
    (hqs_close : |q_M * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (hqtcap_le : q_M * t_cap ≤ 2)
    (hqr1_le : q_M * (r₁ : ℝ) ≤ 1 / 1000)
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / 10000)
    (hr1_s : (r₁ : ℝ) ≤ ((n : ℝ) / (k : ℝ)) / 10000)
    (hsmax_le : (s_max : ℝ) ≤ ((n : ℝ) / (k : ℝ)) + t_cap)
    (hM_ub : (M : ℝ) ≤ ((n : ℝ) / (k : ℝ)) * (k : ℝ) ^ (14 / 100 : ℝ))
    (hr1_ratio : Real.exp 1 * ((n : ℝ) / (k : ℝ)) / (r₁ : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (k : ℝ) ^ (-(60 / 100 : ℝ)))
    (a H_out c : Fin k → ℕ)
    (ha_sum : ∑ j : Fin k, a j = n)
    (ha_tame : ∀ j : Fin k, |(a j : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (ha_le_smax : ∀ j : Fin k, a j ≤ s_max)
    (hc_dich : ∀ j : Fin k, c j = 0 ∨ r₁ ≤ c j)
    (hH_le : ∀ j : Fin k, H_out j ≤ a j)
    (hr1_c_crush : (n : ℝ) / (k : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (5 / 100 : ℝ) * (r₁ : ℝ) * Real.log (k : ℝ)) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let a'' : Fin k → ℕ := fun j => a j - H_out j
    let validDE : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
      (Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
        Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
          (∑ j : Fin k, de.1 j = M) ∧ (∑ j : Fin k, de.2 j = M) ∧
          (∀ j : Fin k, |(((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap))
    (M.factorial : ℝ) * ∑ de ∈ validDE, ∏ j : Fin k,
        (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
          * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
              - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
      ≤ 2 * Real.exp (3000 * s) := by
  intro s a'' validDE
  have hs_pos : 0 < s := by dsimp only [s]; linarith only [hs_ge]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge10 : (10 : ℝ) ^ 94 ≤ (k : ℝ) := by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
    rw [this]; exact mul_pos hk_pos hs_pos
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_big]
  have hs_ge1000 : 1000 ≤ s := by
    have hr1R : (500 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
    linarith only [hr1R, hr1_s]
  set u : ℝ := (M : ℝ) / (n : ℝ)
  set v : ℝ := (M : ℝ) * (k : ℝ)
  have hu_pos : 0 < u := div_pos hM_pos hn_pos
  have hv_pos : 0 < v := mul_pos hM_pos hk_pos
  have hu_le : u ≤ (k : ℝ) ^ (-(86 / 100 : ℝ)) := by
    dsimp only [u]; rw [div_le_iff₀ hn_pos]
    have hnk : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
    have hmul : (k : ℝ) ^ (-(86 / 100 : ℝ)) * (n : ℝ) = s * (k : ℝ) ^ (14 / 100 : ℝ) := by
      rw [hnk]; conv_lhs => rhs; lhs; rw [← Real.rpow_one (k : ℝ)]
      rw [mul_comm _ ((k : ℝ) ^ (1 : ℝ) * s), mul_assoc, mul_comm s, ← mul_assoc, ← Real.rpow_add hk_pos]
      ring_nf
    linarith only [hM_ub, hmul]
  have hv_le : v ≤ s * (k : ℝ) ^ (114 / 100 : ℝ) := by
    dsimp only [v]
    have hmul := mul_le_mul_of_nonneg_right hM_ub hk_pos.le
    have hrw : s * (k : ℝ) ^ (14 / 100 : ℝ) * (k : ℝ) = s * (k : ℝ) ^ (114 / 100 : ℝ) := by
      rw [mul_assoc]; congr 1; conv_lhs => rhs; rw [← Real.rpow_one (k : ℝ)]
      rw [← Real.rpow_add hk_pos]; norm_num
    linarith only [hmul, hrw]
  -- Define column generating function `G j`:
  let colWeight : Fin k → ℕ → ℕ → ℝ := fun j dj ej =>
    if |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
      ((a'' j).choose dj : ℝ) * u ^ dj
        * (v ^ ej / (ej.factorial : ℝ))
        * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
            - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
        * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
    else 0
  -- Step 1: Factor out `(u * v) ^ M` and drop the sum constraints `∑ d = M, ∑ e = M`:
  have hfactor :
      ∑ de ∈ validDE, ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
        ≤ (u * v) ^ (-(M : ℤ))
            * ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), colWeight j dj ej := by
    have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (pow_pos huv_pos M), Finset.sum_mul]
    have hprod_expand :
        ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), colWeight j dj ej
          = ∑ de ∈ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun j => Finset.range (s_max + 1)),
              ∏ j : Fin k, colWeight j (de.1 j) (de.2 j) := by
      have h1 : ∀ j : Fin k,
          ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), colWeight j dj ej
            = ∑ p ∈ Finset.range (a'' j + 1) ×ˢ Finset.range (s_max + 1), colWeight j p.1 p.2 := fun j =>
        (Finset.sum_product (Finset.range (a'' j + 1)) (Finset.range (s_max + 1)) (fun p => colWeight j p.1 p.2)).symm
      simp_rw [h1]
      rw [prod_sum_eq_sum_piFinset]
      refine Finset.sum_nbij (fun g => (fun j => (g j).1, fun j => (g j).2)) ?_ ?_ ?_ ?_
      · intro g hg
        have hg' := Fintype.mem_piFinset.mp hg
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (hg' j)).1,
          Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (hg' j)).2⟩
      · intro g₁ _ g₂ _ heq
        funext j
        exact Prod.ext (congrFun (congrArg Prod.fst heq) j) (congrFun (congrArg Prod.snd heq) j)
      · intro de hde
        obtain ⟨hd, he⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hde)
        refine ⟨fun j => (de.1 j, de.2 j), Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hd j, Fintype.mem_piFinset.mp he j⟩), rfl⟩
      · intro _ _; rfl
    rw [hprod_expand]
    have hsub : validDE ⊆ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
        Fintype.piFinset (fun j => Finset.range (s_max + 1)) := Finset.filter_subset _ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun de _ _ =>
      Finset.prod_nonneg fun j _ => by dsimp only [colWeight]; split_ifs <;> positivity)
    refine Finset.sum_le_sum fun de hde => ?_
    obtain ⟨_, hdM, heM, htame⟩ := Finset.mem_filter.mp hde
    have hpow_split : (u * v) ^ M = ∏ j : Fin k, (u ^ (de.1 j) * v ^ (de.2 j)) := by
      rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hdM, heM]
    rw [hpow_split, ← Finset.prod_mul_distrib]
    refine le_of_eq (Finset.prod_congr rfl fun j _ => ?_)
    dsimp only [colWeight]; simp only [htame j, ↓reduceIte]; ring
  -- Step 2: Bound each column sum `G j ≤ (1 + 3 * k^{-10}) * exp (a j * u + 8 * M / k)`!
  have hcol_le : ∀ j : Fin k,
      ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), colWeight j dj ej
        ≤ (1 + 3 * (k : ℝ) ^ (-(10 : ℝ))) * Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ)) := by
    intro j
    have hu_sum : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * u ^ dj ≤ Real.exp ((a j : ℝ) * u) := by
      have hbin : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * u ^ dj = (1 + u) ^ (a'' j) := by
        have h := add_pow u 1 (a'' j)
        rw [add_comm] at h; rw [h]
        refine Finset.sum_congr rfl fun dj _ => by rw [one_pow, mul_one, mul_comm]
      rw [hbin]
      have h1 : (1 + u) ^ (a'' j) ≤ Real.exp ((a'' j : ℝ) * u) := by
        calc (1 + u) ^ (a'' j) ≤ (Real.exp u) ^ (a'' j) :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u]) _
          _ = Real.exp ((a'' j : ℝ) * u) := (Real.exp_natCast_mul (a'' j) u).symm
      exact le_trans h1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (a j) (H_out j)) hu_pos.le))
    -- Split each `(dj, ej)` into Case A1 (`ej + c j ≤ s / 6 ∧ ej ≤ r₁`),
    -- Case A2 (`ej + c j ≤ s / 6 ∧ r₁ < ej`), and Case A3 (`s / 6 < ej + c j`):
    let p1 : ℕ → Prop := fun ej => ((ej + c j : ℕ) : ℝ) ≤ s / 6 ∧ ej ≤ r₁
    let p2 : ℕ → Prop := fun ej => ((ej + c j : ℕ) : ℝ) ≤ s / 6 ∧ r₁ < ej
    let p3 : ℕ → Prop := fun ej => s / 6 < ((ej + c j : ℕ) : ℝ)
    have hsplit : ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), colWeight j dj ej
        = (∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), if p1 ej then colWeight j dj ej else 0)
          + (∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), if p2 ej then colWeight j dj ej else 0)
          + (∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), if p3 ej then colWeight j dj ej else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun dj _ => Finset.sum_congr rfl fun ej _ => ?_
      by_cases hle : ((ej + c j : ℕ) : ℝ) ≤ s / 6
      · by_cases her : ej ≤ r₁
        · have h1 : p1 ej := ⟨hle, her⟩
          have h2 : ¬ p2 ej := fun h => by omega
          have h3 : ¬ p3 ej := fun h => by linarith
          simp [h1, h2, h3]
        · have h1 : ¬ p1 ej := fun h => her h.2
          have h2 : p2 ej := ⟨hle, by omega⟩
          have h3 : ¬ p3 ej := fun h => by linarith
          simp [h1, h2, h3]
      · push Not at hle
        have h1 : ¬ p1 ej := fun h => by linarith [h.1]
        have h2 : ¬ p2 ej := fun h => by linarith [h.1]
        have h3 : p3 ej := hle
        simp [h1, h2, h3]
    rw [hsplit]
    -- Shared energy bound whenever `ej + c j ≤ s / 6`: `v * exp(-q_M * (b - (ej+c)/2 - r₁/2)) ≤ s * k^{-0.65}`!
    have hsmall_base : ∀ dj ej : ℕ, |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap →
        ((ej + c j : ℕ) : ℝ) ≤ s / 6 →
        v * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))
          ≤ s * (k : ℝ) ^ (-(65 / 100 : ℝ)) := by
      intro dj ej htame hle6
      have hb_ge : s - t_cap ≤ ((a'' j - dj + c j + ej : ℕ) : ℝ) := by linarith only [(abs_le.mp htame).1]
      have harg : (91 / 100 : ℝ) * s ≤ ((a'' j - dj + c j + ej : ℕ) : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2 := by
        linarith only [hb_ge, hle6, htcap_s, hr1_s]
      have hq_arg : (179 / 100 : ℝ) * Real.log (k : ℝ) ≤ q_M * ((91 / 100 : ℝ) * s) := by
        have hqs_ge : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1]
        nlinarith only [hqs_ge, hlogk_big]
      have hexp_le : Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))
          ≤ (k : ℝ) ^ (-(179 / 100 : ℝ)) := by
        rw [Real.rpow_def_of_pos hk_pos]
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left harg hq_pos.le
        linarith only [hmul, hq_arg]
      have h1 := mul_le_mul hv_le hexp_le (Real.exp_pos _).le (by positivity)
      have hrew : s * (k : ℝ) ^ (114 / 100 : ℝ) * (k : ℝ) ^ (-(179 / 100 : ℝ)) = s * (k : ℝ) ^ (-(65 / 100 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hk_pos]; norm_num
      linarith only [h1, hrew]
    -- Case A1: `≤ (1 + k^{-10}) * exp (a j * u + 8 * M / k)`!
    have hA1 : ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
        (if p1 ej then colWeight j dj ej else 0)
        ≤ Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ)) := by
      by_cases hc0 : c j = 0
      · -- When `c j = 0` and `ej ≤ r₁`, `b - ej/2 - r₁/2 ≥ s - t_cap - r₁`, so `v * exp(...) ≤ 8 * M / k`!
        have hbase_c0 : ∀ dj ej : ℕ, |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap → ej ≤ r₁ →
            v * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))
              ≤ 8 * (M : ℝ) / (k : ℝ) := by
          intro dj ej htame her
          have hb_ge : s - t_cap ≤ ((a'' j - dj + c j + ej : ℕ) : ℝ) := by linarith only [(abs_le.mp htame).1]
          have heR : ((ej + c j : ℕ) : ℝ) ≤ (r₁ : ℝ) := by rw [hc0, add_zero]; exact_mod_cast her
          have harg : s - t_cap - (r₁ : ℝ) ≤ ((a'' j - dj + c j + ej : ℕ) : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2 := by
            linarith only [hb_ge, heR]
          have hmul := mul_le_mul_of_nonneg_left harg hq_pos.le
          have hqs_ge : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1]
          have hexp_le : Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))
              ≤ Real.exp (202 / 100 : ℝ) * (k : ℝ) ^ (-(2 : ℝ)) := by
            rw [Real.rpow_def_of_pos hk_pos, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            linarith only [hmul, hqs_ge, hqtcap_le, hqr1_le]
          have he202 : Real.exp (202 / 100 : ℝ) ≤ 8 := by
            have h1 : Real.exp (202 / 100 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp (2 / 100 : ℝ) := by
              rw [← Real.exp_add, ← Real.exp_add]; norm_num
            have hq := exp_quad_upper_on_interval (u := 2 / 100) (by norm_num)
            have he1 := Real.exp_one_lt_d9
            have he1p := Real.exp_pos 1
            nlinarith only [h1, hq, he1, he1p]
          have h2 : v * (Real.exp (202 / 100 : ℝ) * (k : ℝ) ^ (-(2 : ℝ))) ≤ 8 * (M : ℝ) / (k : ℝ) := by
            have hrw : v * (k : ℝ) ^ (-(2 : ℝ)) = (M : ℝ) / (k : ℝ) := by
              dsimp only [v]; rw [Real.rpow_neg hk_pos.le, show (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast (k : ℝ) 2]
              field_simp [ne_of_gt hk_pos]
            have h3 : v * (Real.exp (202 / 100 : ℝ) * (k : ℝ) ^ (-(2 : ℝ))) = Real.exp (202 / 100 : ℝ) * ((M : ℝ) / (k : ℝ)) := by
              rw [← hrw]; ring
            rw [h3]
            have hmul := mul_le_mul_of_nonneg_right he202 (div_nonneg (Nat.cast_nonneg M) hk_pos.le)
            linarith only [hmul, show 8 * ((M : ℝ) / (k : ℝ)) = 8 * (M : ℝ) / (k : ℝ) by ring]
          exact le_trans (mul_le_mul_of_nonneg_left hexp_le hv_pos.le) h2
        have hkpow_le1 : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk_ge10])
            (by nlinarith only [(Nat.cast_nonneg (c j + H_out j) : (0 : ℝ) ≤ _)])
        calc
          ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
              (if p1 ej then colWeight j dj ej else 0)
              ≤ ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * u ^ dj
                  * ∑ ej ∈ Finset.range (s_max + 1), (8 * (M : ℝ) / (k : ℝ)) ^ ej / (ej.factorial : ℝ) := by
                refine Finset.sum_le_sum fun dj _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun ej _ => ?_
                split_ifs with hp1
                · dsimp only [colWeight]; split_ifs with htame
                  · have hbase_j := hbase_c0 dj ej htame hp1.2
                    have hpow_exp : Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                          - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                        = (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                          - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej := by
                      rw [← Real.exp_natCast_mul, mul_comm (ej : ℝ)]
                    rw [hpow_exp]
                    have h1 : v ^ ej / (ej.factorial : ℝ)
                          * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                              - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej
                        ≤ (8 * (M : ℝ) / (k : ℝ)) ^ ej / (ej.factorial : ℝ) := by
                      rw [div_mul_eq_mul_div, ← mul_pow]
                      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase_j ej) (Nat.cast_nonneg _)
                    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((a'' j).choose dj : ℝ) * u ^ dj by positivity)
                    have h3 := mul_le_mul_of_nonneg_left hkpow_le1 (show 0 ≤ ((a'' j).choose dj : ℝ) * u ^ dj
                        * (v ^ ej / (ej.factorial : ℝ))
                        * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                            - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej by positivity)
                    linarith only [h2, h3, show ((a'' j).choose dj : ℝ) * u ^ dj * (v ^ ej / (ej.factorial : ℝ))
                        * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                            - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej
                        = ((a'' j).choose dj : ℝ) * u ^ dj * (v ^ ej / (ej.factorial : ℝ)
                            * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                                - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej) by ring]
                  · positivity
                · positivity
          _ = (∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * u ^ dj)
                * (∑ ej ∈ Finset.range (s_max + 1), (8 * (M : ℝ) / (k : ℝ)) ^ ej / (ej.factorial : ℝ)) :=
                (Finset.sum_mul _ _ _).symm
          _ ≤ Real.exp ((a j : ℝ) * u) * Real.exp (8 * (M : ℝ) / (k : ℝ)) :=
                mul_le_mul hu_sum (Real.sum_le_exp_of_nonneg (by positivity) _) (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
          _ = Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ)) := (Real.exp_add _ _).symm
      · -- When `c j > 0`, `c j ≥ r₁`, so `k^{-0.15 * c j}` crushes `exp (s * k^{-0.65})`!
        have hcr1 : r₁ ≤ c j := (hc_dich j).resolve_left hc0
        have hcrush : Real.exp (s * (k : ℝ) ^ (-(65 / 100 : ℝ)))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) ≤ 1 := by
          have hkexp : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
              = Real.exp (Real.log (k : ℝ) * (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) :=
            Real.rpow_def_of_pos hk_pos _
          rw [hkexp, ← Real.exp_add]
          refine Real.exp_le_one_iff.mpr ?_
          have hcr1R : (r₁ : ℝ) ≤ ((c j + H_out j : ℕ) : ℝ) := by exact_mod_cast (show r₁ ≤ c j + H_out j by omega)
          have h1 : (5 / 100 : ℝ) * (r₁ : ℝ) * Real.log (k : ℝ) ≤ (15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ) * Real.log (k : ℝ) := by
            nlinarith only [hcr1R, hlogk_pos]
          linarith only [hr1_c_crush, h1]
        calc
          ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
              (if p1 ej then colWeight j dj ej else 0)
              ≤ (∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * u ^ dj)
                  * ((∑ ej ∈ Finset.range (s_max + 1), (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / (ej.factorial : ℝ))
                      * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) := by
                rw [Finset.sum_mul]
                refine Finset.sum_le_sum fun dj _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_le_sum fun ej _ => ?_
                split_ifs with hp1
                · dsimp only [colWeight]; split_ifs with htame
                  · have hbase_j := hsmall_base dj ej htame hp1.1
                    have hpow_exp : Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                          - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                        = (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                          - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej := by
                      rw [← Real.exp_natCast_mul, mul_comm (ej : ℝ)]
                    rw [hpow_exp]
                    have h1 : v ^ ej / (ej.factorial : ℝ)
                          * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                              - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej
                        ≤ (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / (ej.factorial : ℝ) := by
                      rw [div_mul_eq_mul_div, ← mul_pow]
                      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase_j ej) (Nat.cast_nonneg _)
                    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((a'' j).choose dj : ℝ) * u ^ dj by positivity)
                    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hk_pos.le (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
                    linarith only [h3,
                      show ((a'' j).choose dj : ℝ) * u ^ dj * (v ^ ej / (ej.factorial : ℝ))
                          * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                              - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej
                          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                        = ((a'' j).choose dj : ℝ) * u ^ dj * (v ^ ej / (ej.factorial : ℝ)
                            * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                                - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej)
                          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) by ring,
                      show ((a'' j).choose dj : ℝ) * u ^ dj
                          * ((s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / (ej.factorial : ℝ)
                              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
                        = ((a'' j).choose dj : ℝ) * u ^ dj
                          * ((s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / (ej.factorial : ℝ))
                          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) by ring]
                  · positivity
                · positivity
          _ ≤ Real.exp ((a j : ℝ) * u) * 1 :=
                mul_le_mul hu_sum
                  (le_trans (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by positivity) _) (Real.rpow_nonneg hk_pos.le _)) hcrush)
                  (by positivity) (Real.exp_pos _).le
          _ ≤ Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ)) := by
                rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith only [show 0 ≤ 8 * (M : ℝ) / (k : ℝ) by positivity])
    -- Case A2 (`ej + c j ≤ s / 6 ∧ r₁ < ej`): `≤ k^{-10} * exp (a j * u)`!
    have hA2 : ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
        (if p2 ej then colWeight j dj ej else 0)
        ≤ (k : ℝ) ^ (-(10 : ℝ)) * Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ)) := by
      have hkpow_le1 : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk_ge10])
          (by nlinarith only [(Nat.cast_nonneg (c j + H_out j) : (0 : ℝ) ≤ _)])
      have hej_sum : ∑ ej ∈ Finset.range (s_max + 1),
          (if r₁ < ej then (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / (ej.factorial : ℝ) else 0)
          ≤ (k : ℝ) ^ (-(10 : ℝ)) := by
        have hterm : ∀ ej ∈ Finset.range (s_max + 1),
            (if r₁ < ej then (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / (ej.factorial : ℝ) else 0)
              ≤ (if r₁ < ej then ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ ej else 0) := fun ej _ => by
          split_ifs with hgt
          · have hej_pos : (0 : ℝ) < (ej : ℝ) := Nat.cast_pos.mpr (by omega)
            have hr1_le : (r₁ : ℝ) ≤ (ej : ℝ) := by exact_mod_cast hgt.le
            have hfac_ge : ((r₁ : ℝ) / Real.exp 1) ^ ej ≤ (ej.factorial : ℝ) := by
              have h1 : ((ej : ℝ) / Real.exp 1) ^ ej ≤ (ej.factorial : ℝ) := by
                have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg ej) (ej + 1)
                have hsingle := Finset.single_le_sum (f := fun t => (ej : ℝ) ^ t / (t.factorial : ℝ))
                  (fun t _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self ej))
                have hexp : Real.exp (ej : ℝ) = (Real.exp 1) ^ ej := by rw [← Real.exp_natCast_mul, mul_one]
                rw [hexp] at hsum
                rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) ej)]
                have hfac_p : (0 : ℝ) < (ej.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ej)
                linarith only [(div_le_iff₀ hfac_p).mp (le_trans hsingle hsum)]
              exact le_trans (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right hr1_le (Real.exp_pos 1).le) ej) h1
            calc
              (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / (ej.factorial : ℝ)
                  ≤ (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / ((r₁ : ℝ) / Real.exp 1) ^ ej :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
              _ = (Real.exp 1 * s / (r₁ : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej := by
                    rw [← div_pow]; congr 1; field_simp [show (r₁ : ℝ) ≠ 0 by positivity, ne_of_gt (Real.exp_pos 1)]
              _ ≤ ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ ej := pow_le_pow_left₀ (by positivity) hr1_ratio ej
          · exact le_rfl
        refine le_trans (Finset.sum_le_sum hterm) ?_
        set r : ℝ := (k : ℝ) ^ (-(60 / 100 : ℝ))
        have hr_le : r ≤ 1 / 2 := by
          dsimp only [r]; rw [Real.rpow_neg hk_pos.le, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have h1 : (2 : ℝ) ≤ ((10 : ℝ) ^ 94) ^ (60 / 100 : ℝ) := by
            have : (2 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) := by norm_num
            exact le_trans this (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (1 : ℝ) ≤ 94 * (60 / 100) by norm_num))
              (by rw [Real.rpow_mul (by norm_num), show (10 : ℝ) ^ (94 : ℝ) = (10 : ℝ) ^ (94 : ℕ) from Real.rpow_natCast 10 94]))
          exact le_trans h1 (Real.rpow_le_rpow (by positivity) hk_ge10 (by norm_num))
        have hsum_Ico : ∑ ej ∈ Finset.range (s_max + 1), (if r₁ < ej then r ^ ej else 0)
            ≤ ∑ ej ∈ Finset.Ico (r₁ + 1) (s_max + 1), r ^ ej := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by dsimp only [r]; positivity)
          intro ej hej; simp only [Finset.mem_filter, Finset.mem_range] at hej
          exact Finset.mem_Ico.mpr ⟨by omega, hej.1⟩
        refine le_trans hsum_Ico ?_
        by_cases hle : r₁ + 1 ≤ s_max + 1
        · have hbij : ∑ ej ∈ Finset.Ico (r₁ + 1) (s_max + 1), r ^ ej
              = r ^ (r₁ + 1) * ∑ t ∈ Finset.range (s_max + 1 - (r₁ + 1)), r ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_nbij (fun ej => ej - (r₁ + 1)) ?_ ?_ ?_ ?_
            · intro ej hej; simp only [Finset.mem_Ico] at hej; simp only [Finset.mem_range]; omega
            · intro a h1 b h2 heq
              have h1' := Finset.mem_Ico.mp (Finset.mem_coe.mp h1)
              have h2' := Finset.mem_Ico.mp (Finset.mem_coe.mp h2)
              dsimp only at heq; omega
            · intro t ht; have ht' := Finset.mem_range.mp (Finset.mem_coe.mp ht)
              exact ⟨r₁ + 1 + t, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by dsimp only; omega⟩
            · intro ej hej; have hej' := Finset.mem_Ico.mp hej
              rw [← pow_add]; congr 1; omega
          rw [hbij, geom_sum_eq (by linarith : r ≠ 1)]
          have hgeom_le : (r ^ (s_max + 1 - (r₁ + 1)) - 1) / (r - 1) ≤ 2 := by
            have hrew : (r ^ (s_max + 1 - (r₁ + 1)) - 1) / (r - 1)
                = (1 - r ^ (s_max + 1 - (r₁ + 1))) / (1 - r) := by
              field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring
            rw [hrew, div_le_iff₀ (by linarith)]
            have hnn : 0 ≤ r ^ (s_max + 1 - (r₁ + 1)) := by dsimp only [r]; positivity
            linarith
          have hr_pow : 2 * r ^ (r₁ + 1) ≤ (k : ℝ) ^ (-(10 : ℝ)) := by
            dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
            have hexp : -(60 / 100 : ℝ) * ((r₁ + 1 : ℕ) : ℝ) ≤ -(11 : ℝ) := by
              have : (501 : ℝ) ≤ ((r₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 501 ≤ r₁ + 1 by omega)
              linarith only [this]
            have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hk_ge10]) hexp
            have hsp : (k : ℝ) ^ (-(11 : ℝ)) = (k : ℝ) ^ (-(1 : ℝ)) * (k : ℝ) ^ (-(10 : ℝ)) := by
              rw [← Real.rpow_add hk_pos]; norm_num
            have hinv : 2 * (k : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
              rw [Real.rpow_neg hk_pos.le, Real.rpow_one, inv_eq_one_div, mul_one_div, div_le_one hk_pos]
              linarith only [hk_ge10]
            nlinarith only [h1, hsp, hinv, Real.rpow_pos_of_pos hk_pos (-(10 : ℝ))]
          exact le_trans (mul_le_mul_of_nonneg_left hgeom_le (by dsimp only [r]; positivity)) (by linarith only [hr_pow])
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
      calc
        ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
            (if p2 ej then colWeight j dj ej else 0)
            ≤ (∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * u ^ dj)
                * ∑ ej ∈ Finset.range (s_max + 1),
                    (if r₁ < ej then (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / (ej.factorial : ℝ) else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun dj _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun ej _ => ?_
              split_ifs with hp2 hgt
              · dsimp only [colWeight]; split_ifs with htame
                · have hbase_j := hsmall_base dj ej htame hp2.1
                  have hpow_exp : Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                        - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                      = (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                        - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej := by
                    rw [← Real.exp_natCast_mul, mul_comm (ej : ℝ)]
                  rw [hpow_exp]
                  have h1 : v ^ ej / (ej.factorial : ℝ)
                        * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                            - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej
                      ≤ (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / (ej.factorial : ℝ) := by
                    rw [div_mul_eq_mul_div, ← mul_pow]
                    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase_j ej) (Nat.cast_nonneg _)
                  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((a'' j).choose dj : ℝ) * u ^ dj by positivity)
                  have h3 := mul_le_mul_of_nonneg_left hkpow_le1 (show 0 ≤ ((a'' j).choose dj : ℝ) * u ^ dj
                      * (v ^ ej / (ej.factorial : ℝ))
                      * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                          - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej by positivity)
                  linarith only [h2, h3, show ((a'' j).choose dj : ℝ) * u ^ dj * (v ^ ej / (ej.factorial : ℝ))
                      * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                          - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej
                      = ((a'' j).choose dj : ℝ) * u ^ dj * (v ^ ej / (ej.factorial : ℝ)
                          * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                              - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej) by ring]
                · positivity
              · exact False.elim (hgt hp2.2)
              · positivity
              · simp
        _ ≤ Real.exp ((a j : ℝ) * u) * (k : ℝ) ^ (-(10 : ℝ)) :=
              mul_le_mul hu_sum hej_sum (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Real.exp_pos _).le
        _ ≤ (k : ℝ) ^ (-(10 : ℝ)) * Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ)) := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [show 0 ≤ 8 * (M : ℝ) / (k : ℝ) by positivity])) (by positivity)
    -- Case A3 (`s / 6 < ej + c j`): each of at most `(s_max + 1)^2` pairs pays `≤ exp (-(6 / 10000) * s * log k)`!
    have hA3 : ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
        (if p3 ej then colWeight j dj ej else 0)
        ≤ (k : ℝ) ^ (-(10 : ℝ)) * Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ)) := by
      have ha''_le : a'' j ≤ s_max := le_trans (Nat.sub_le (a j) (H_out j)) (ha_le_smax j)
      have hterm_le : ∀ dj ∈ Finset.range (a'' j + 1), ∀ ej ∈ Finset.range (s_max + 1),
          (if p3 ej then colWeight j dj ej else 0) ≤ Real.exp (-(6 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
        intro dj hdj ej hej
        have hdj_le : dj ≤ a'' j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdj)
        split_ifs with hp3
        · dsimp only [colWeight]
          split_ifs with htame
          · set b_nat : ℕ := a'' j - dj + c j + ej
            set γ : ℝ := (ej : ℝ) / s
            set ζ : ℝ := (c j : ℝ) / s
            set η : ℝ := (H_out j : ℝ) / s
            have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
            have hζ_nn : 0 ≤ ζ := by dsimp only [ζ]; positivity
            have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
            have hγζ_lo : 1 / 6 ≤ γ + ζ := by
              dsimp only [γ, ζ]; rw [← add_div, le_div_iff₀ hs_pos]
              have : s / 6 < (ej : ℝ) + (c j : ℝ) := by exact_mod_cast hp3
              linarith only [this]
            have hb_ub : (b_nat : ℝ) ≤ (10001 / 10000 : ℝ) * s := by
              have h1 := (abs_le.mp htame).2; linarith only [h1, htcap_s]
            have hb_lb : (9999 / 10000 : ℝ) * s ≤ (b_nat : ℝ) := by
              have h1 := (abs_le.mp htame).1; linarith only [h1, htcap_s]
            have hγζ_hi : γ + ζ ≤ 1001 / 1000 := by
              dsimp only [γ, ζ]; rw [← add_div, div_le_iff₀ hs_pos]
              have hce_le : ((c j + ej : ℕ) : ℝ) ≤ (b_nat : ℝ) := by
                exact_mod_cast (show c j + ej ≤ b_nat by dsimp only [b_nat]; omega)
              push_cast at hce_le; linarith only [hce_le, hb_ub, hs_pos]
            -- Factor 1: `a''_j.choose dj ≤ exp (2 * s)`.
            have hf1 : ((a'' j).choose dj : ℝ) ≤ Real.exp (2 * s) := by
              have hch2 : (a'' j).choose dj ≤ 2 ^ (a'' j) := by
                rw [← Nat.sum_range_choose (a'' j)]
                exact Finset.single_le_sum (f := fun r => (a'' j).choose r) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le hdj_le))
              have h1 : ((a'' j).choose dj : ℝ) ≤ (Real.exp 1) ^ (a'' j) :=
                le_trans (by exact_mod_cast hch2 : ((a'' j).choose dj : ℝ) ≤ (2 : ℝ) ^ (a'' j))
                  (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _)
              rw [← Real.exp_natCast_mul, mul_one] at h1
              have ha''R : (a'' j : ℝ) ≤ 2 * s := by
                have h2 : (a'' j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast ha''_le
                linarith only [h2, hsmax_le, htcap_s]
              exact le_trans h1 (Real.exp_le_exp.mpr ha''R)
            -- Factor 2: `u ^ dj ≤ exp ((-0.86 * max (γ + ζ - η) 0 + 2 / 10000) * s * log k)`.
            have hf2 : u ^ dj ≤ Real.exp ((-(86 / 100 : ℝ) * max (γ + ζ - η) 0 + 2 / 10000) * s * Real.log (k : ℝ)) := by
              have hdj_ge : max (γ + ζ - η) 0 * s - 2 * t_cap ≤ (dj : ℝ) := by
                have hnat_eq : b_nat + H_out j + dj = a j + c j + ej := by
                  have hH := hH_le j; dsimp only [b_nat, a''] at *; omega
                have hR : (b_nat : ℝ) + (H_out j : ℝ) + (dj : ℝ) = (a j : ℝ) + (c j : ℝ) + (ej : ℝ) := by
                  exact_mod_cast hnat_eq
                have hab : -2 * t_cap ≤ (a j : ℝ) - (b_nat : ℝ) := by
                  linarith only [(abs_le.mp (ha_tame j)).1, (abs_le.mp htame).2]
                have hlin : (γ + ζ - η) * s - 2 * t_cap ≤ (dj : ℝ) := by
                  have hrw : (γ + ζ - η) * s = (ej : ℝ) + (c j : ℝ) - (H_out j : ℝ) := by
                    dsimp only [γ, ζ, η]; field_simp [ne_of_gt hs_pos]
                  linarith only [hR, hab, hrw]
                rcases le_or_gt 0 (γ + ζ - η) with h | h
                · rw [max_eq_left h]; exact hlin
                · rw [max_eq_right h.le]; linarith only [htcap_nn, (Nat.cast_nonneg dj : (0 : ℝ) ≤ _)]
              calc
                u ^ dj ≤ ((k : ℝ) ^ (-(86 / 100 : ℝ))) ^ dj := pow_le_pow_left₀ hu_pos.le hu_le dj
                _ = Real.exp (-(86 / 100 : ℝ) * (dj : ℝ) * Real.log (k : ℝ)) := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, Real.rpow_def_of_pos hk_pos]
                      congr 1; ring
                _ ≤ Real.exp ((-(86 / 100 : ℝ) * max (γ + ζ - η) 0 + 2 / 10000) * s * Real.log (k : ℝ)) := by
                      refine Real.exp_le_exp.mpr ?_
                      have h1 : -(86 / 100 : ℝ) * (dj : ℝ) ≤ (-(86 / 100 : ℝ) * max (γ + ζ - η) 0 + 2 / 10000) * s := by
                        linarith only [hdj_ge, htcap_s, hs_pos]
                      exact mul_le_mul_of_nonneg_right h1 hlogk_pos.le
            -- Factor 3: `v ^ ej / ej! ≤ exp (s + (114 / 100) * γ * s * log k)`.
            have hf3 : v ^ ej / (ej.factorial : ℝ) ≤ Real.exp (s + (114 / 100 : ℝ) * γ * s * Real.log (k : ℝ)) := by
              have h1 : v ^ ej / (ej.factorial : ℝ) ≤ (s ^ ej / (ej.factorial : ℝ)) * ((k : ℝ) ^ (114 / 100 : ℝ)) ^ ej := by
                rw [div_mul_eq_mul_div, ← mul_pow]
                exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hv_pos.le hv_le ej) (Nat.cast_nonneg _)
              have h2 : s ^ ej / (ej.factorial : ℝ) ≤ Real.exp s := pow_e_mul_div_le_exp hs_pos.le ej
              have h3 : ((k : ℝ) ^ (114 / 100 : ℝ)) ^ ej = Real.exp ((114 / 100 : ℝ) * γ * s * Real.log (k : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, Real.rpow_def_of_pos hk_pos]
                congr 1; dsimp only [γ]; field_simp [ne_of_gt hs_pos]
              rw [h3] at h1; rw [Real.exp_add]
              exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
            -- Factor 4: `exp (-q_M * (b - (ej+c)/2 - r₁/2) * ej) ≤ exp ((γ*(γ+ζ) - 2*γ + 5/10000) * s * log k)`.
            have hf4 : Real.exp (-q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                ≤ Real.exp ((γ * (γ + ζ) - 2 * γ + 5 / 10000) * s * Real.log (k : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have harg_ge : (1 - (γ + ζ) / 2 - 2 / 10000) * s ≤ (b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2 := by
                have hce : ((ej + c j : ℕ) : ℝ) = (γ + ζ) * s := by
                  push_cast; dsimp only [γ, ζ]; field_simp [ne_of_gt hs_pos]
                linarith only [hb_lb, hr1_s, hce]
              have harg_nn : 0 ≤ 1 - (γ + ζ) / 2 - 2 / 10000 := by linarith only [hγζ_hi]
              have hqs_ge : (2 - 1 / 100000 : ℝ) * Real.log (k : ℝ) ≤ q_M * s := by
                linarith only [(abs_le.mp hqs_close).1, hlogk_big]
              have hmul1 : q_M * ((1 - (γ + ζ) / 2 - 2 / 10000) * s) * (ej : ℝ)
                  ≤ q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left harg_ge hq_pos.le) (Nat.cast_nonneg _)
              have hrew1 : q_M * ((1 - (γ + ζ) / 2 - 2 / 10000) * s) * (ej : ℝ)
                  = (1 - (γ + ζ) / 2 - 2 / 10000) * (q_M * s) * (γ * s) := by
                dsimp only [γ]; field_simp [ne_of_gt hs_pos]
              have hmul2 : (1 - (γ + ζ) / 2 - 2 / 10000) * ((2 - 1 / 100000 : ℝ) * Real.log (k : ℝ)) * (γ * s)
                  ≤ (1 - (γ + ζ) / 2 - 2 / 10000) * (q_M * s) * (γ * s) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqs_ge harg_nn) (mul_nonneg hγ_nn hs_pos.le)
              have hγ_le : γ ≤ 1001 / 1000 := by linarith only [hγζ_hi, hζ_nn]
              have hcoef : (2 * γ - γ * (γ + ζ) - 5 / 10000) ≤ (1 - (γ + ζ) / 2 - 2 / 10000) * (2 - 1 / 100000) * γ := by
                nlinarith only [hγ_nn, hγ_le, hζ_nn, hγζ_hi]
              have hmul3 := mul_le_mul_of_nonneg_right hcoef (mul_pos hs_pos hlogk_pos).le
              linarith only [hmul1, hrew1, hmul2, hmul3,
                show (1 - (γ + ζ) / 2 - 2 / 10000) * ((2 - 1 / 100000 : ℝ) * Real.log (k : ℝ)) * (γ * s)
                  = (1 - (γ + ζ) / 2 - 2 / 10000) * (2 - 1 / 100000) * γ * (s * Real.log (k : ℝ)) by ring,
                show (2 * γ - γ * (γ + ζ) - 5 / 10000) * (s * Real.log (k : ℝ))
                  = -(γ * (γ + ζ) - 2 * γ + 5 / 10000) * s * Real.log (k : ℝ) by ring]
            -- Factor 5: `k^{-0.15 * (c j + H_out j)} = exp (-0.15 * (ζ + η) * s * log k)`.
            have hf5 : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                = Real.exp (-(15 / 100 : ℝ) * (ζ + η) * s * Real.log (k : ℝ)) := by
              rw [Real.rpow_def_of_pos hk_pos]; congr 1
              push_cast; dsimp only [ζ, η]; field_simp [ne_of_gt hs_pos]
            -- Combine all 5 factors using `subregion_IIA_heavy_col_margin`!
            have hprod5 : ((a'' j).choose dj : ℝ) * u ^ dj * (v ^ ej / (ej.factorial : ℝ))
                  * Real.exp (-q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                ≤ Real.exp (3 * s + (γ * (γ + ζ) - (86 / 100 : ℝ) * γ - (86 / 100 : ℝ) * max (γ + ζ - η) 0
                    - (15 / 100 : ℝ) * ζ - (15 / 100 : ℝ) * η + 7 / 10000) * s * Real.log (k : ℝ)) := by
              rw [hf5]
              have h12 := mul_le_mul hf1 hf2 (by positivity) (Real.exp_pos _).le
              have h123 := mul_le_mul h12 hf3 (by positivity) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
              have h1234 := mul_le_mul h123 hf4 (Real.exp_pos _).le (by positivity)
              have h12345 := mul_le_mul_of_nonneg_right h1234 (Real.exp_pos (-(15 / 100 : ℝ) * (ζ + η) * s * Real.log (k : ℝ))).le
              refine le_trans h12345 (le_of_eq ?_)
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            refine le_trans hprod5 (Real.exp_le_exp.mpr ?_)
            have hmarg := subregion_IIA_heavy_col_margin hγ_nn hζ_nn hη_nn hγζ_lo hγζ_hi
            have h3s : 3 * s ≤ (1 / 10000 : ℝ) * s * Real.log (k : ℝ) := by
              nlinarith only [hlogk_big, hs_pos]
            have hmulm := mul_le_mul_of_nonneg_right hmarg (mul_pos hs_pos hlogk_pos).le
            nlinarith only [hmulm, h3s, hs_pos, hlogk_pos]
          · positivity
        · positivity
      have hsum_le : ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
            (if p3 ej then colWeight j dj ej else 0)
          ≤ ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) * Real.exp (-(6 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
        calc
          ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
              (if p3 ej then colWeight j dj ej else 0)
              ≤ ∑ _dj ∈ Finset.range (a'' j + 1), ∑ _ej ∈ Finset.range (s_max + 1),
                  Real.exp (-(6 / 10000 : ℝ) * s * Real.log (k : ℝ)) :=
                Finset.sum_le_sum fun dj hdj => Finset.sum_le_sum fun ej hej => hterm_le dj hdj ej hej
          _ = ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) * Real.exp (-(6 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
                simp [mul_assoc]
      have hcnt_le : ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) ≤ Real.exp (2 * s) := by
        have h1 : ((s_max + 1 : ℕ) : ℝ) ≤ 2 * s := by push_cast; linarith only [hsmax_le, htcap_s, hs_ge]
        have h2 : ((a'' j + 1 : ℕ) : ℝ) ≤ ((s_max + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ ha''_le
        have h3 : ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) ≤ (2 * s) ^ 2 := by
          have hnn : (0 : ℝ) ≤ ((a'' j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith only [h1, h2, hnn, hs_pos]
        have h4 : (2 * s) ^ 2 ≤ Real.exp (2 * s) := by
          have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * s by positivity) 4
          have ht3 := Finset.single_le_sum (f := fun i => (2 * s) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (show 3 ∈ Finset.range 4 by simp)
          have h3ge : (2 * s) ^ 2 ≤ (2 * s) ^ 3 / ((3 : ℕ).factorial : ℝ) := by
            have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
            rw [hfac, le_div_iff₀ (by norm_num)]
            nlinarith only [hs_ge]
          linarith only [hsum, ht3, h3ge]
        linarith only [h3, h4]
      have hexp_k10 : Real.exp (2 * s) * Real.exp (-(6 / 10000 : ℝ) * s * Real.log (k : ℝ)) ≤ (k : ℝ) ^ (-(10 : ℝ)) := by
        rw [← Real.exp_add, Real.rpow_def_of_pos hk_pos]
        refine Real.exp_le_exp.mpr ?_
        have h2s : 2 * s ≤ (1 / 10000 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hlogk_big, hs_pos]
        have h10 : 10 * Real.log (k : ℝ) ≤ (5 / 10000 : ℝ) * s * Real.log (k : ℝ) := by
          nlinarith only [hs_ge, hlogk_pos]
        linarith only [h2s, h10]
      have hge1 : 1 ≤ Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ)) := Real.one_le_exp (by positivity)
      calc
        ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
            (if p3 ej then colWeight j dj ej else 0)
            ≤ Real.exp (2 * s) * Real.exp (-(6 / 10000 : ℝ) * s * Real.log (k : ℝ)) :=
              le_trans hsum_le (mul_le_mul_of_nonneg_right hcnt_le (Real.exp_pos _).le)
        _ ≤ (k : ℝ) ^ (-(10 : ℝ)) := hexp_k10
        _ ≤ (k : ℝ) ^ (-(10 : ℝ)) * Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ)) :=
              le_mul_of_one_le_right (by positivity) hge1
    have hcomb_1 : Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ))
        + (k : ℝ) ^ (-(10 : ℝ)) * Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ))
        + (k : ℝ) ^ (-(10 : ℝ)) * Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ))
        ≤ (1 + 3 * (k : ℝ) ^ (-(10 : ℝ))) * Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ)) := by
      have hpos : 0 < (k : ℝ) ^ (-(10 : ℝ)) * Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ)) := by positivity
      linarith only [hpos]
    linarith only [hA1, hA2, hA3, hcomb_1]
  -- Step 3: Multiply over `j : Fin k` and combine with `M! * (u * v)^{-M} ≤ (s / M)^M`!
  have hprod_le :
      ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), colWeight j dj ej
        ≤ 2 * Real.exp (9 * (M : ℝ)) := by
    calc
      ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), colWeight j dj ej
          ≤ ∏ j : Fin k, ((1 + 3 * (k : ℝ) ^ (-(10 : ℝ))) * Real.exp ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ))) :=
            Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [colWeight]; split_ifs <;> positivity)
              (fun j _ => hcol_le j)
      _ = (1 + 3 * (k : ℝ) ^ (-(10 : ℝ))) ^ k * Real.exp (∑ j : Fin k, ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_sum]
      _ ≤ 2 * Real.exp (9 * (M : ℝ)) := by
            have h1 : (1 + 3 * (k : ℝ) ^ (-(10 : ℝ))) ^ k ≤ 2 := by
              calc
                (1 + 3 * (k : ℝ) ^ (-(10 : ℝ))) ^ k
                    ≤ (Real.exp (3 * (k : ℝ) ^ (-(10 : ℝ)))) ^ k :=
                      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 * (k : ℝ) ^ (-(10 : ℝ)))]) k
                _ = Real.exp ((k : ℝ) * (3 * (k : ℝ) ^ (-(10 : ℝ)))) := (Real.exp_natCast_mul k _).symm
                _ ≤ Real.exp (1 / 2) := by
                      refine Real.exp_le_exp.mpr ?_
                      have hrew : (k : ℝ) * (3 * (k : ℝ) ^ (-(10 : ℝ))) = 3 * (k : ℝ) ^ (-(9 : ℝ)) := by
                        conv_lhs => lhs; rw [← Real.rpow_one (k : ℝ)]
                        rw [mul_comm _ (3 * _), mul_assoc, ← Real.rpow_add hk_pos]; norm_num
                      rw [hrew]
                      have hk9 : (k : ℝ) ^ (-(9 : ℝ)) ≤ 1 / 10 := by
                        rw [Real.rpow_neg hk_pos.le, inv_eq_one_div]
                        exact one_div_le_one_div_of_le (by norm_num)
                          (le_trans (by norm_num) (le_trans hk_ge10 (by
                            calc (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                              _ ≤ (k : ℝ) ^ (9 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hk_ge10]) (by norm_num))))
                      linarith only [hk9]
                _ ≤ 2 := by
                      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
                      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
            have hsum_eq : ∑ j : Fin k, ((a j : ℝ) * u + 8 * (M : ℝ) / (k : ℝ)) = 9 * (M : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have haR : ∑ j : Fin k, (a j : ℝ) = (n : ℝ) := by exact_mod_cast ha_sum
              rw [haR]; dsimp only [u]; field_simp [ne_of_gt hn_pos, ne_of_gt hk_pos]; ring
            rw [hsum_eq]
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- Combine `M! * (u * v)^{-M} * (2 * exp (9 * M)) ≤ 2 * (e^9 * s / M)^M ≤ 2 * exp (3000 * s)`!
  have huv_eq : u * v = (M : ℝ) ^ 2 / s := by
    dsimp only [u, v, s]; field_simp [ne_of_gt hn_pos, ne_of_gt hk_pos]
  have hMfac_le : (M.factorial : ℝ) ≤ (M : ℝ) ^ M := by exact_mod_cast Nat.factorial_le_pow M
  have hcomb : (M.factorial : ℝ) * ((u * v) ^ (-(M : ℤ)) * (2 * Real.exp (9 * (M : ℝ))))
      ≤ 2 * (Real.exp 9 * s / (M : ℝ)) ^ M := by
    rw [huv_eq, zpow_neg, zpow_natCast, inv_eq_one_div, div_pow, one_div_div]
    have h1 : (M.factorial : ℝ) * (s ^ M / ((M : ℝ) ^ 2) ^ M * (2 * Real.exp (9 * (M : ℝ))))
        ≤ (M : ℝ) ^ M * (s ^ M / ((M : ℝ) ^ 2) ^ M * (2 * Real.exp (9 * (M : ℝ)))) :=
      mul_le_mul_of_nonneg_right hMfac_le (by positivity)
    have h2 : (M : ℝ) ^ M * (s ^ M / ((M : ℝ) ^ 2) ^ M * (2 * Real.exp (9 * (M : ℝ))))
        = 2 * (Real.exp 9 * s / (M : ℝ)) ^ M := by
      have hexp9 : Real.exp (9 * (M : ℝ)) = (Real.exp 9) ^ M := by
        rw [← Real.exp_natCast_mul, mul_comm (M : ℝ)]
      rw [hexp9]
      have hMp_ne : (M : ℝ) ^ M ≠ 0 := pow_ne_zero M (ne_of_gt hM_pos)
      have hrhs : (Real.exp 9 * s / (M : ℝ)) ^ M = (Real.exp 9) ^ M * s ^ M / (M : ℝ) ^ M := by
        rw [div_pow, mul_pow]
      rw [hrhs, pow_right_comm (M : ℝ) 2 M, sq ((M : ℝ) ^ M)]
      field_simp [hMp_ne]
    linarith only [h1, h2]
  have hmax_pow : (Real.exp 9 * s / (M : ℝ)) ^ M ≤ Real.exp (3000 * s) := by
    have hbase_pos : 0 < Real.exp 9 * s / (M : ℝ) := by positivity
    rw [← Real.exp_log (pow_pos hbase_pos M), Real.log_pow]
    refine Real.exp_le_exp.mpr ?_
    have hlog_le : Real.log (Real.exp 9 * s / (M : ℝ)) = 1 + Real.log (Real.exp 8 * s / (M : ℝ)) := by
      have hrw : Real.exp 9 * s / (M : ℝ) = Real.exp 1 * (Real.exp 8 * s / (M : ℝ)) := by
        have he9 : Real.exp (9 : ℝ) = Real.exp 1 * Real.exp 8 := by rw [← Real.exp_add]; norm_num
        rw [he9]; ring
      rw [hrw, Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity), Real.log_exp]
    have hlog1 : Real.log (Real.exp 8 * s / (M : ℝ)) ≤ Real.exp 8 * s / (M : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h1 : (M : ℝ) * Real.log (Real.exp 9 * s / (M : ℝ)) ≤ Real.exp 8 * s := by
      rw [hlog_le]
      have hmul := mul_le_mul_of_nonneg_left (show 1 + Real.log (Real.exp 8 * s / (M : ℝ)) ≤ Real.exp 8 * s / (M : ℝ) by linarith only [hlog1]) hM_pos.le
      rwa [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at hmul
    have he8 : Real.exp 8 ≤ 3000 := by
      have h1' : Real.exp 8 = (Real.exp 1) ^ (8 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
      have h2' : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
      have h3' : (Real.exp 1) ^ (8 : ℕ) ≤ (2719 / 1000 : ℝ) ^ (8 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le h2' 8
      have h4' : (2719 / 1000 : ℝ) ^ (8 : ℕ) ≤ 3000 := by norm_num
      linarith only [h1', h3', h4']
    nlinarith only [h1, he8, hs_pos]
  have hstep1 := mul_le_mul_of_nonneg_left (le_trans hfactor (mul_le_mul_of_nonneg_left hprod_le (by positivity)))
    (Nat.cast_nonneg M.factorial)
  linarith only [hstep1, hcomb, hmax_pow]

set_option maxHeartbeats 1200000 in
/-- **Subregion II-B Fixed-`H`, Fixed-`M` Bound (`s * k^{0.14} < M ≤ n / 4`):**
Splits at `α := M / n = exp (-2.4)` into Case II-B(i) (`α ≤ exp (-2.4)`) and Case II-B(ii)
(`exp (-2.4) < α ≤ 1 / 4`), proving `M! * ∑_{(d, e) valid} ∏_j W_col j (d j) (e j) ≤ 1 / n`. -/
theorem regionII_fixedH_subregion_IIB_le {n k r₁ s_max M : ℕ} {q_M t_cap : ℝ}
    (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n) (_hr₁ : 500 ≤ r₁)
    (hq_pos : 0 < q_M) (hq_sm : q_M ≤ 1 / 10000) (htcap_nn : 0 ≤ t_cap)
    (hs_ge : (10 : ℝ) ^ 6 ≤ (n : ℝ) / (k : ℝ))
    (hk_015 : (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ 1 / 1000)
    (hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ))
    (hlogk_s : Real.log (k : ℝ) ≤ ((n : ℝ) / (k : ℝ)) / 1000)
    (hqs_close : |q_M * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (hqtcap_le : q_M * t_cap / 2 ≤ 1)
    (hqr1_le : q_M * (r₁ : ℝ) ≤ 1 / 1000)
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / 10000)
    (hr1_s : (r₁ : ℝ) ≤ ((n : ℝ) / (k : ℝ)) / 10000)
    (hsmax_le : (s_max : ℝ) ≤ ((n : ℝ) / (k : ℝ)) + t_cap)
    (hsmax_ge : (n : ℝ) / (k : ℝ) ≤ ((s_max + 1 : ℕ) : ℝ))
    (hM_lo : ((n : ℝ) / (k : ℝ)) * (k : ℝ) ^ (14 / 100 : ℝ) < (M : ℝ))
    (hM_hi : (M : ℝ) ≤ (n : ℝ) / 4)
    (a H_out c : Fin k → ℕ)
    (ha_sum : ∑ j : Fin k, a j = n)
    (ha_tame : ∀ j : Fin k, |(a j : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (ha_l2 : ∑ j : Fin k, ((a j : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 ≤ 2 * (k : ℝ) / q_M)
    (ha_le_smax : ∀ j : Fin k, a j ≤ s_max)
    (hH_le : ∀ j : Fin k, H_out j ≤ a j) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let a'' : Fin k → ℕ := fun j => a j - H_out j
    let validDE : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
      (Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
        Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
          (∑ j : Fin k, de.1 j = M) ∧ (∑ j : Fin k, de.2 j = M) ∧
          (∀ j : Fin k, |(((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
          (∑ j : Fin k, ((((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))
    (M.factorial : ℝ) * ∑ de ∈ validDE, ∏ j : Fin k,
        (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
          * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
              - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
      ≤ 1 / (n : ℝ) := by
  intro s a'' validDE
  have hs_pos : 0 < s := by dsimp only [s]; linarith only [hs_ge]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge10 : (10 : ℝ) ^ 94 ≤ (k : ℝ) := by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_big]
  have hn_eq : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [hn_eq]; exact mul_pos hk_pos hs_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_lo.le
  have hM1 : 1 ≤ M := by
    have : (0 : ℕ) < M := by exact_mod_cast hM_pos
    omega
  set α : ℝ := (M : ℝ) / (n : ℝ)
  set L_α : ℝ := -Real.log α
  have hα_pos : 0 < α := div_pos hM_pos hn_pos
  have hα_hi : α ≤ 1 / 4 := (div_le_iff₀ hn_pos).mpr (by linarith only [hM_hi])
  have hα_lo : (k : ℝ) ^ (-(86 / 100 : ℝ)) < α := by
    dsimp only [α]; rw [lt_div_iff₀ hn_pos, hn_eq]
    have hmul : (k : ℝ) ^ (-(86 / 100 : ℝ)) * ((k : ℝ) * s) = s * (k : ℝ) ^ (14 / 100 : ℝ) := by
      conv_lhs => rhs; lhs; rw [← Real.rpow_one (k : ℝ)]
      rw [mul_comm _ ((k : ℝ) ^ (1 : ℝ) * s), mul_assoc, mul_comm s, ← mul_assoc, ← Real.rpow_add hk_pos]; ring_nf
    linarith only [hM_lo, hmul]
  have hLα_pos : 0 < L_α := by
    dsimp only [L_α]
    have h1 : Real.log α < Real.log 1 := Real.log_lt_log hα_pos (by linarith only [hα_hi])
    rw [Real.log_one] at h1; linarith only [h1]
  have hLα_ub : L_α ≤ (86 / 100 : ℝ) * Real.log (k : ℝ) := by
    dsimp only [L_α]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hk_pos _) hα_lo.le
    rw [Real.log_rpow hk_pos] at h; linarith only [h]
  -- Define the 3-way column classifier `colClass j ej : Fin 3` (`0 = I₁, 1 = I₂, 2 = I₃`):
  let inI1 : Fin k → ℕ → Prop := fun j ej => ((ej + c j : ℕ) : ℝ) ≤ (1 / 10 : ℝ) * s
  let inI3 : Fin k → ℕ → Prop := fun j ej =>
    (96 / 100 : ℝ) * s < ((ej + c j : ℕ) : ℝ) ∧ (c j : ℝ) < (2 / 100 : ℝ) * s ∧ (H_out j : ℝ) < (2 / 100 : ℝ) * s
  let colClass : Fin k → ℕ → Fin 3 := fun j ej =>
    if inI1 j ej then 0 else if inI3 j ej then 2 else 1
  -- Reusable per-column bounds for `I₁`, `I₂`, and `I₃`:
  -- (1) On `I₁`, `(M * k^{0.88}) * exp(-q_M * (b - (ej+c)/2 - r₁/2)) ≤ M * k^{-1.015}`!
  have hI1_base : ∀ j dj ej : ℕ, (hj : j < k) →
      |(((a'' ⟨j, hj⟩ - dj + c ⟨j, hj⟩ + ej : ℕ) : ℝ) - s)| ≤ t_cap →
      inI1 ⟨j, hj⟩ ej →
      ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ))
          * Real.exp (-q_M * (((a'' ⟨j, hj⟩ - dj + c ⟨j, hj⟩ + ej : ℕ) : ℝ)
              - ((ej + c ⟨j, hj⟩ : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))
        ≤ (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) := by
    intro j dj ej hj htame h1
    have hb_ge : (9999 / 10000 : ℝ) * s ≤ ((a'' ⟨j, hj⟩ - dj + c ⟨j, hj⟩ + ej : ℕ) : ℝ) := by
      linarith only [(abs_le.mp htame).1, htcap_s]
    have harg : (9498 / 10000 : ℝ) * s
        ≤ ((a'' ⟨j, hj⟩ - dj + c ⟨j, hj⟩ + ej : ℕ) : ℝ) - ((ej + c ⟨j, hj⟩ : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2 := by
      linarith only [hb_ge, h1, hr1_s]
    have hqs_ge : (2 - 1 / 100000 : ℝ) * Real.log (k : ℝ) ≤ q_M * s := by
      linarith only [(abs_le.mp hqs_close).1, hlogk_big]
    have hq_arg : (1895 / 1000 : ℝ) * Real.log (k : ℝ) ≤ q_M * ((9498 / 10000 : ℝ) * s) := by
      have h1' : (1895 / 1000 : ℝ) * Real.log (k : ℝ) ≤ (9498 / 10000 : ℝ) * ((2 - 1 / 100000 : ℝ) * Real.log (k : ℝ)) := by
        nlinarith only [hlogk_pos]
      have h2' := mul_le_mul_of_nonneg_left hqs_ge (by norm_num : (0 : ℝ) ≤ 9498 / 10000)
      linarith only [h1', h2', show q_M * ((9498 / 10000 : ℝ) * s) = (9498 / 10000 : ℝ) * (q_M * s) by ring]
    have hexp_le : Real.exp (-q_M * (((a'' ⟨j, hj⟩ - dj + c ⟨j, hj⟩ + ej : ℕ) : ℝ)
          - ((ej + c ⟨j, hj⟩ : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))
        ≤ (k : ℝ) ^ (-(1895 / 1000 : ℝ)) := by
      rw [Real.rpow_def_of_pos hk_pos]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left harg hq_pos.le
      linarith only [hmul, hq_arg]
    have hmul := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ (M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) by positivity)
    have hrew : (M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) * (k : ℝ) ^ (-(1895 / 1000 : ℝ))
        = (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hk_pos]; norm_num
    linarith only [hmul, hrew]
  -- (2) On `I₂`, for EVERY tame `(dj, ej)` with `colClass j ej = 1`,
  -- `(n ^ ej / ej!) * E_j ≤ exp (-0.002 * s * log k)`:
  have hI2_pt : ∀ (j : Fin k) (dj ej : ℕ),
      |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap →
      colClass j ej = 1 →
      ((n : ℝ) ^ ej / (ej.factorial : ℝ))
          * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
              - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
        ≤ Real.exp (-(2 / 1000 : ℝ) * s * Real.log (k : ℝ)) := by
    intro j dj ej htame hcls
    have hnot1 : ¬ inI1 j ej := by
      intro h; dsimp only [colClass] at hcls; simp only [h, ↓reduceIte] at hcls; exact absurd hcls (by decide)
    have hnot3 : ¬ inI3 j ej := by
      intro h; dsimp only [colClass] at hcls; simp only [hnot1, h, ↓reduceIte] at hcls; exact absurd hcls (by decide)
    set b_nat : ℕ := a'' j - dj + c j + ej
    set γL : ℝ := (ej : ℝ) / s
    set ζ : ℝ := (c j : ℝ) / s
    set η : ℝ := (H_out j : ℝ) / s
    set γ : ℝ := γL + ζ
    have hγL_nn : 0 ≤ γL := by dsimp only [γL]; positivity
    have hζ_nn : 0 ≤ ζ := by dsimp only [ζ]; positivity
    have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
    have hb_lb : (9999 / 10000 : ℝ) * s ≤ (b_nat : ℝ) := by linarith only [(abs_le.mp htame).1, htcap_s]
    have hb_ub : (b_nat : ℝ) ≤ (10001 / 10000 : ℝ) * s := by linarith only [(abs_le.mp htame).2, htcap_s]
    have hγ_eq : ((ej + c j : ℕ) : ℝ) = γ * s := by
      push_cast; dsimp only [γ, γL, ζ]; field_simp [ne_of_gt hs_pos]
    have hγ_lo : 1 / 10 < γ := by
      have hgt : (1 / 10 : ℝ) * s < ((ej + c j : ℕ) : ℝ) := by dsimp only [inI1] at hnot1; linarith
      rw [hγ_eq] at hgt; exact (mul_lt_mul_iff_left₀ hs_pos).mp hgt
    have hγ_hi : γ ≤ 10001 / 10000 := by
      have hle : ((ej + c j : ℕ) : ℝ) ≤ (b_nat : ℝ) := by exact_mod_cast (show ej + c j ≤ b_nat by dsimp only [b_nat]; omega)
      rw [hγ_eq] at hle; exact (mul_le_mul_iff_left₀ hs_pos).mp (le_trans hle hb_ub)
    have hγL_hi : γL ≤ 10001 / 10000 := by linarith only [hγ_hi, hζ_nn]
    -- `n^ej / ej! = (s^ej / ej!) * k^ej ≤ exp(s + γL * s * log k)`:
    have hf1 : (n : ℝ) ^ ej / (ej.factorial : ℝ) ≤ Real.exp (s + γL * s * Real.log (k : ℝ)) := by
      rw [hn_eq, mul_pow, mul_comm ((k : ℝ) ^ ej), mul_div_right_comm]
      have h1 := pow_e_mul_div_le_exp hs_pos.le ej
      have h2 : (k : ℝ) ^ ej = Real.exp (γL * s * Real.log (k : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hk_pos]; congr 1
        dsimp only [γL]; field_simp [ne_of_gt hs_pos]
      rw [h2, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    -- Energy: `exp (-q_M * (b - γ s / 2 - r₁ / 2) * ej) ≤ exp ((γL * γ - 2 * γL + 5 / 10000) * s * log k)`:
    have hf2 : Real.exp (-q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
        ≤ Real.exp ((γL * γ - 2 * γL + 5 / 10000) * s * Real.log (k : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have harg_ge : (1 - γ / 2 - 2 / 10000) * s ≤ (b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2 := by
        rw [hγ_eq]; linarith only [hb_lb, hr1_s]
      have harg_nn : 0 ≤ 1 - γ / 2 - 2 / 10000 := by linarith only [hγ_hi]
      have hqs_ge : (2 - 1 / 100000 : ℝ) * Real.log (k : ℝ) ≤ q_M * s := by
        linarith only [(abs_le.mp hqs_close).1, hlogk_big]
      have hmul1 : q_M * ((1 - γ / 2 - 2 / 10000) * s) * (ej : ℝ)
          ≤ q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left harg_ge hq_pos.le) (Nat.cast_nonneg _)
      have hrew1 : q_M * ((1 - γ / 2 - 2 / 10000) * s) * (ej : ℝ)
          = (1 - γ / 2 - 2 / 10000) * (q_M * s) * (γL * s) := by
        dsimp only [γL]; field_simp [ne_of_gt hs_pos]
      have hmul2 : (1 - γ / 2 - 2 / 10000) * ((2 - 1 / 100000 : ℝ) * Real.log (k : ℝ)) * (γL * s)
          ≤ (1 - γ / 2 - 2 / 10000) * (q_M * s) * (γL * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqs_ge harg_nn) (mul_nonneg hγL_nn hs_pos.le)
      have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith only [hγL_nn, hζ_nn]
      have hcoef : 2 * γL - γL * γ - 5 / 10000 ≤ (1 - γ / 2 - 2 / 10000) * (2 - 1 / 100000) * γL := by
        nlinarith only [hγL_nn, hγL_hi, hγ_nn, hγ_hi]
      have hmul3 := mul_le_mul_of_nonneg_right hcoef (mul_pos hs_pos hlogk_pos).le
      linarith only [hmul1, hrew1, hmul2, hmul3,
        show (1 - γ / 2 - 2 / 10000) * ((2 - 1 / 100000 : ℝ) * Real.log (k : ℝ)) * (γL * s)
          = (1 - γ / 2 - 2 / 10000) * (2 - 1 / 100000) * γL * (s * Real.log (k : ℝ)) by ring,
        show (2 * γL - γL * γ - 5 / 10000) * (s * Real.log (k : ℝ))
          = -(γL * γ - 2 * γL + 5 / 10000) * s * Real.log (k : ℝ) by ring]
    have hf3 : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
        = Real.exp (-(15 / 100 : ℝ) * (ζ + η) * s * Real.log (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hk_pos]; congr 1
      push_cast; dsimp only [ζ, η]; field_simp [ne_of_gt hs_pos]
    -- Margin: `-γL * (1 - γ) - 0.15 * (ζ + η) ≤ -28 / 10000`!
    have hmarg : γL * γ - γL - (15 / 100 : ℝ) * (ζ + η) ≤ -(28 / 10000 : ℝ) := by
      rcases le_or_gt γ (96 / 100 : ℝ) with hle96 | hgt96
      · nlinarith only [hγL_nn, hζ_nn, hη_nn, hγ_lo, hle96, show γ = γL + ζ by rfl]
      · have hbig : (2 / 100 : ℝ) ≤ ζ ∨ (2 / 100 : ℝ) ≤ η := by
          by_contra hboth; push Not at hboth
          apply hnot3
          refine ⟨by rw [hγ_eq]; exact (mul_lt_mul_iff_left₀ hs_pos).mpr hgt96,
            (div_lt_iff₀ hs_pos).mp hboth.1, (div_lt_iff₀ hs_pos).mp hboth.2⟩
        rcases hbig with hζ2 | hη2
        · nlinarith only [hγL_nn, hγL_hi, hγ_hi, hζ_nn, hη_nn, hζ2]
        · nlinarith only [hγL_nn, hγL_hi, hγ_hi, hζ_nn, hη_nn, hη2]
    rw [hf3]
    have hprod := mul_le_mul_of_nonneg_right (mul_le_mul hf1 hf2 (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.exp_pos (-(15 / 100 : ℝ) * (ζ + η) * s * Real.log (k : ℝ))).le
    refine le_trans hprod ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hs_sm : s ≤ (1 / 10000 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hlogk_big, hs_pos]
    have hmulm := mul_le_mul_of_nonneg_right hmarg (mul_pos hs_pos hlogk_pos).le
    nlinarith only [hmulm, hs_sm, hs_pos, hlogk_pos]
  -- (3) On `I₃`, for EVERY tame `(dj, ej)` with `inI3 j ej`:
  -- `(a''_j.choose dj) * (M^ej / ej!) * α^{-(ej - dj)} * E_j`
  -- `≤ exp (s * (γL * log(α / γL) + γL + 170 / 1000 - (2 / 100) * log α + 1 / 1000) + (q_M * max (s - b_j) 0 / 2) * ej + max (b_j - a_j) 0 * L_α)`!
  have hI3_pt : ∀ (j : Fin k) (dj ej : ℕ), dj ≤ a'' j →
      |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap →
      inI3 j ej →
      let b_nat : ℕ := a'' j - dj + c j + ej
      let γL : ℝ := (ej : ℝ) / s
      (94 / 100 : ℝ) ≤ γL ∧ γL ≤ 1001 / 1000 ∧
      ((a'' j).choose dj : ℝ) * ((M : ℝ) ^ ej / (ej.factorial : ℝ)) * α ^ (-((ej : ℤ) - (dj : ℤ)))
          * Real.exp (-q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
        ≤ Real.exp (s * (γL * Real.log (α / γL) + γL + 170 / 1000 - (2 / 100 : ℝ) * Real.log α + 6 / 1000)
            + (q_M * max (s - (b_nat : ℝ)) 0 / 2) * (ej : ℝ)
            + max ((b_nat : ℝ) - (a j : ℝ)) 0 * L_α) := by
    intro j dj ej hdj_le htame h3 b_nat γL
    obtain ⟨hce_gt, hc_lt, hH_lt⟩ := h3
    have hb_lb : (9999 / 10000 : ℝ) * s ≤ (b_nat : ℝ) := by linarith only [(abs_le.mp htame).1, htcap_s]
    have hb_ub : (b_nat : ℝ) ≤ (10001 / 10000 : ℝ) * s := by linarith only [(abs_le.mp htame).2, htcap_s]
    have hγL_lo : (94 / 100 : ℝ) ≤ γL := by
      dsimp only [γL]; rw [le_div_iff₀ hs_pos]
      push_cast at hce_gt; linarith only [hce_gt, hc_lt]
    have hγL_hi : γL ≤ 1001 / 1000 := by
      dsimp only [γL]; rw [div_le_iff₀ hs_pos]
      have he_le : (ej : ℝ) ≤ (b_nat : ℝ) := by exact_mod_cast (show ej ≤ b_nat by dsimp only [b_nat]; omega)
      linarith only [he_le, hb_ub, hs_pos]
    have hγL_pos : 0 < γL := by linarith only [hγL_lo]
    have hej_eq : (ej : ℝ) = γL * s := by dsimp only [γL]; field_simp [ne_of_gt hs_pos]
    have hej_pos : (0 : ℝ) < (ej : ℝ) := by rw [hej_eq]; exact mul_pos hγL_pos hs_pos
    refine ⟨hγL_lo, hγL_hi, ?_⟩
    -- Factor A: `(a'' j).choose dj ≤ (s_max + 1).choose m_jj ≤ exp ((170 / 1000 + 1 / 10000) * s)`!
    have hch_le : ((a'' j).choose dj : ℝ) ≤ Real.exp ((1701 / 10000 : ℝ) * s) := by
      set m_jj : ℕ := a'' j - dj
      have hsym : (a'' j).choose dj = (a'' j).choose m_jj := (Nat.choose_symm hdj_le).symm
      rw [hsym]
      have ha''_le_sm : a'' j ≤ s_max + 1 := le_trans (Nat.sub_le (a j) (H_out j)) (le_trans (ha_le_smax j) (Nat.le_succ _))
      have hmono_ch : ((a'' j).choose m_jj : ℝ) ≤ ((s_max + 1).choose m_jj : ℝ) := by
        exact_mod_cast Nat.choose_le_choose m_jj ha''_le_sm
      refine le_trans hmono_ch ?_
      have hm_ub : (m_jj : ℝ) < (401 / 10000 : ℝ) * s := by
        have hnat : m_jj + (ej + c j) = b_nat := by dsimp only [m_jj, b_nat]; omega
        have hR : (m_jj : ℝ) + ((ej + c j : ℕ) : ℝ) = (b_nat : ℝ) := by exact_mod_cast hnat
        linarith only [hR, hce_gt, hb_ub]
      rcases Nat.eq_zero_or_pos m_jj with hm0 | hm_pos
      · rw [hm0, Nat.choose_zero_right, Nat.cast_one]; exact Real.one_le_exp (by positivity)
      · have hsm_pos : (0 : ℝ) < ((s_max + 1 : ℕ) : ℝ) := lt_of_lt_of_le hs_pos hsmax_ge
        have hm_lt_sm : m_jj < s_max + 1 := by
          have hlt : (m_jj : ℝ) < ((s_max + 1 : ℕ) : ℝ) := by linarith only [hm_ub, hsmax_ge, hs_pos]
          exact_mod_cast hlt
        have hfac_eq : ((s_max + 1).choose m_jj : ℝ)
            = ((s_max + 1).factorial : ℝ) / ((m_jj.factorial : ℝ) * ((s_max + 1 - m_jj).factorial : ℝ)) := by
          have hR : ((s_max + 1).choose m_jj : ℝ) * (m_jj.factorial : ℝ) * ((s_max + 1 - m_jj).factorial : ℝ)
              = ((s_max + 1).factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_lt_sm.le
          have hden_p : (0 : ℝ) < (m_jj.factorial : ℝ) * ((s_max + 1 - m_jj).factorial : ℝ) := by positivity
          rw [eq_div_iff (ne_of_gt hden_p)]; linarith only [hR]
        have hg := (discrete_factorial_g_inequality hm_pos hm_lt_sm).1
        rw [← hfac_eq] at hg
        have hch_pos : (0 : ℝ) < ((s_max + 1).choose m_jj : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_lt_sm.le)
        have hfrac_pos : 0 < (m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ) := div_pos (Nat.cast_pos.mpr hm_pos) hsm_pos
        have hfrac_le : (m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ) ≤ 401 / 10000 := by
          rw [div_le_iff₀ hsm_pos]
          nlinarith only [hm_ub, hsmax_ge]
        have hbin := hbin_small_le hfrac_pos hfrac_le
        have hsm_ub : ((s_max + 1 : ℕ) : ℝ) ≤ (10002 / 10000 : ℝ) * s := by
          push_cast; linarith only [hsmax_le, htcap_s, hs_ge]
        have hlog_le : Real.log ((s_max + 1).choose m_jj : ℝ) ≤ (1701 / 10000 : ℝ) * s := by
          have h1 : -(((s_max + 1 : ℕ) : ℝ) * ((m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ) * Real.log ((m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ))
              + (1 - (m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ)) * Real.log (1 - (m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ))))
              = ((s_max + 1 : ℕ) : ℝ) * -((m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ) * Real.log ((m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ))
              + (1 - (m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ)) * Real.log (1 - (m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ))) := by ring
          have h2 := mul_le_mul_of_nonneg_left hbin hsm_pos.le
          nlinarith only [hg, h1, h2, hsm_ub, hs_pos]
        rw [← Real.exp_log hch_pos]
        exact Real.exp_le_exp.mpr hlog_le
    -- Factor B: `M^ej / ej! ≤ exp (s * (γL * log(α / γL) + γL) + γL * s * log k)`.
    have hfB : (M : ℝ) ^ ej / (ej.factorial : ℝ)
        ≤ Real.exp (s * (γL * Real.log (α / γL) + γL) + γL * s * Real.log (k : ℝ)) := by
      have hfac := pow_div_e_le_factorial ej
      have h1 : (M : ℝ) ^ ej / (ej.factorial : ℝ) ≤ (Real.exp 1 * (M : ℝ) / (ej : ℝ)) ^ ej := by
        calc
          (M : ℝ) ^ ej / (ej.factorial : ℝ) ≤ (M : ℝ) ^ ej / ((ej : ℝ) / Real.exp 1) ^ ej :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
          _ = (Real.exp 1 * (M : ℝ) / (ej : ℝ)) ^ ej := by
            rw [← div_pow]; congr 1; field_simp [ne_of_gt hej_pos, ne_of_gt (Real.exp_pos 1)]
      have hbase_eq : Real.exp 1 * (M : ℝ) / (ej : ℝ) = Real.exp 1 * (α / γL) * (k : ℝ) := by
        dsimp only [α, γL]; rw [hn_eq]; field_simp [ne_of_gt hk_pos, ne_of_gt hs_pos, ne_of_gt hej_pos]
      rw [hbase_eq] at h1
      have hexp_eq : (Real.exp 1 * (α / γL) * (k : ℝ)) ^ ej
          = Real.exp (s * (γL * Real.log (α / γL) + γL) + γL * s * Real.log (k : ℝ)) := by
        rw [← Real.exp_log (pow_pos (by positivity) ej), Real.log_pow,
            Real.log_mul (by positivity) (ne_of_gt hk_pos),
            Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity), Real.log_exp, hej_eq]
        congr 1; ring
      linarith only [h1, hexp_eq]
    -- Factor C: `α^{-(ej - dj)} ≤ exp ((2 / 100 * s + max (b_nat - a j) 0) * L_α)`.
    have hfC : α ^ (-((ej : ℤ) - (dj : ℤ)))
        ≤ Real.exp (s * (-(2 / 100 : ℝ) * Real.log α) + max ((b_nat : ℝ) - (a j : ℝ)) 0 * L_α) := by
      have hnat : b_nat + H_out j + dj = a j + c j + ej := by
        have hH := hH_le j; dsimp only [b_nat, a''] at *; omega
      have hR : (b_nat : ℝ) + (H_out j : ℝ) + (dj : ℝ) = (a j : ℝ) + (c j : ℝ) + (ej : ℝ) := by exact_mod_cast hnat
      have hdiff_le : (ej : ℝ) - (dj : ℝ) ≤ (2 / 100 : ℝ) * s + max ((b_nat : ℝ) - (a j : ℝ)) 0 := by
        have hmax : (b_nat : ℝ) - (a j : ℝ) ≤ max ((b_nat : ℝ) - (a j : ℝ)) 0 := le_max_left _ _
        have hc_nn : (0 : ℝ) ≤ (c j : ℝ) := Nat.cast_nonneg _
        linarith only [hR, hH_lt, hmax, hc_nn]
      have hzpow : α ^ (-((ej : ℤ) - (dj : ℤ))) = Real.exp (((ej : ℝ) - (dj : ℝ)) * L_α) := by
        rw [← Real.rpow_intCast α, Real.rpow_def_of_pos hα_pos]
        congr 1; push_cast; dsimp only [L_α]; ring
      rw [hzpow]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hdiff_le hLα_pos.le
      have hrew : ((2 / 100 : ℝ) * s + max ((b_nat : ℝ) - (a j : ℝ)) 0) * L_α
          = s * (-(2 / 100 : ℝ) * Real.log α) + max ((b_nat : ℝ) - (a j : ℝ)) 0 * L_α := by
        dsimp only [L_α]; ring
      linarith only [hmul, hrew]
    -- Factor D (energy): cancels `γL * s * log k` up to `+ (58 / 10000) * s`!
    have hfD : Real.exp (-q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
        ≤ Real.exp (-γL * s * Real.log (k : ℝ) + (58 / 10000 : ℝ) * s + (q_M * max (s - (b_nat : ℝ)) 0 / 2) * (ej : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hce_le : ((ej + c j : ℕ) : ℝ) ≤ (b_nat : ℝ) := by
        exact_mod_cast (show ej + c j ≤ b_nat by dsimp only [b_nat]; omega)
      have hmax_s : s - (b_nat : ℝ) ≤ max (s - (b_nat : ℝ)) 0 := le_max_left _ _
      have harg_ge : s / 2 - max (s - (b_nat : ℝ)) 0 / 2 - (r₁ : ℝ) / 2
          ≤ (b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2 := by
        linarith only [hce_le, hmax_s]
      have hmul1 : q_M * (s / 2 - max (s - (b_nat : ℝ)) 0 / 2 - (r₁ : ℝ) / 2) * (ej : ℝ)
          ≤ q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left harg_ge hq_pos.le) hej_pos.le
      have hqs_ge : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1]
      have h1 : (q_M * s / 2) * (ej : ℝ) ≥ γL * s * Real.log (k : ℝ) - (1 / 200 : ℝ) * (ej : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hqs_ge (show 0 ≤ (ej : ℝ) / 2 by positivity)
        rw [hej_eq] at h ⊢; linarith only [h, show (q_M * s / 2) * (γL * s) = q_M * s * (γL * s / 2) by ring,
          show (2 * Real.log (k : ℝ) - 1 / 100) * (γL * s / 2) = γL * s * Real.log (k : ℝ) - (1 / 200 : ℝ) * (γL * s) by ring]
      have h2 : (q_M * (r₁ : ℝ) / 2) * (ej : ℝ) ≤ (1 / 2000 : ℝ) * (ej : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hqr1_le (show 0 ≤ (ej : ℝ) / 2 by positivity)
        linarith only [h]
      have h3 : (1 / 200 + 1 / 2000 : ℝ) * (ej : ℝ) ≤ (58 / 10000 : ℝ) * s := by
        rw [hej_eq]; nlinarith only [hγL_hi, hs_pos]
      linarith only [hmul1, h1, h2, h3,
        show q_M * (s / 2 - max (s - (b_nat : ℝ)) 0 / 2 - (r₁ : ℝ) / 2) * (ej : ℝ)
          = (q_M * s / 2) * (ej : ℝ) - (q_M * max (s - (b_nat : ℝ)) 0 / 2) * (ej : ℝ) - (q_M * (r₁ : ℝ) / 2) * (ej : ℝ) by ring]
    have hfE : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk_ge10])
        (by nlinarith only [(Nat.cast_nonneg (c j + H_out j) : (0 : ℝ) ≤ _)])
    have h12 := mul_le_mul hch_le hfB (by positivity) (Real.exp_pos _).le
    have h123 := mul_le_mul h12 hfC (by positivity) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have h1234 := mul_le_mul h123 hfD (Real.exp_pos _).le (by positivity)
    have h12345 := mul_le_mul h1234 hfE (by positivity) (by positivity)
    rw [mul_one] at h12345
    refine le_trans h12345 ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [hs_pos]
  -- Core partition rewrite: for ANY fixed `cls : Fin k → Fin 3`, group `validDE` by `fun de j => colClass j (de.2 j)`:
  let fibDE : (Fin k → Fin 3) → Finset ((Fin k → ℕ) × (Fin k → ℕ)) := fun cls =>
    validDE.filter (fun de => (fun j => colClass j (de.2 j)) = cls)
  have hMfac_le : (M.factorial : ℝ) ≤ Real.exp 1 * (M : ℝ) * ((M : ℝ) / Real.exp 1) ^ M :=
    factorial_le_e_mul_pow_div_e hM1
  -- Exact algebraic identity for EVERY `de ∈ validDE` with `cls := fun j => colClass j (de.2 j)`:
  -- `((M / e)^M) * ∏ j, W_col j (d j) (e j) = exp (-M) * (∏_{I₁} ...) * (∏_{I₂} ...) * (∏_{I₃} ...)`!
  have hterm_rewrite : ∀ (cls : Fin k → Fin 3) (de : (Fin k → ℕ) × (Fin k → ℕ)),
      de ∈ fibDE cls →
      ((M : ℝ) / Real.exp 1) ^ M * ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
        = Real.exp (-(M : ℝ))
            * ∏ j : Fin k,
                if cls j = 2 then
                  ((a'' j).choose (de.1 j) : ℝ) * ((M : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                    * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
                    * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                        - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                else
                  ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j)
                    * ((n : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                    * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                        - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) := by
    intro cls de hde
    obtain ⟨hdeV, _⟩ := Finset.mem_filter.mp hde
    obtain ⟨_, hdM, heM, _, _⟩ := Finset.mem_filter.mp hdeV
    have hMe : ((M : ℝ) / Real.exp 1) ^ M = Real.exp (-(M : ℝ)) * (M : ℝ) ^ M := by
      rw [div_pow, ← Real.exp_natCast_mul, mul_one, Real.exp_neg, inv_mul_eq_div]
    rw [hMe, mul_assoc]
    congr 1
    have hpow_id : (M : ℝ) ^ M
        = ∏ j : Fin k, if cls j = 2 then (M : ℝ) ^ (de.2 j) * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
            else α ^ (de.1 j) * (n : ℝ) ^ (de.2 j) := by
      have hα_n : ∀ j : Fin k, (n : ℝ) ^ (de.2 j) = (M : ℝ) ^ (de.2 j) * α ^ (-(de.2 j : ℤ)) := fun j => by
        dsimp only [α]; rw [zpow_neg, zpow_natCast, div_pow, inv_div, mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hM_pos))]
      have hterm_eq : ∀ j : Fin k,
          (if cls j = 2 then (M : ℝ) ^ (de.2 j) * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
            else α ^ (de.1 j) * (n : ℝ) ^ (de.2 j))
          = (M : ℝ) ^ (de.2 j) * α ^ ((de.1 j : ℤ) - (de.2 j : ℤ)) := fun j => by
        split_ifs
        · congr 2; ring
        · rw [hα_n j, mul_comm (α ^ (de.1 j)), mul_assoc, ← zpow_natCast α (de.1 j),
              ← zpow_add₀ (ne_of_gt hα_pos)]; congr 2; ring
      simp_rw [hterm_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, heM]
      have hsum_z : ∑ j : Fin k, ((de.1 j : ℤ) - (de.2 j : ℤ)) = 0 := by
        rw [Finset.sum_sub_distrib]
        have h1 : (∑ j : Fin k, (de.1 j : ℤ)) = (M : ℤ) := by exact_mod_cast hdM
        have h2 : (∑ j : Fin k, (de.2 j : ℤ)) = (M : ℤ) := by exact_mod_cast heM
        rw [h1, h2, sub_self]
      have hprod_z : ∏ j : Fin k, α ^ ((de.1 j : ℤ) - (de.2 j : ℤ)) = 1 := by
        have h1 : ∏ j : Fin k, α ^ ((de.1 j : ℤ) - (de.2 j : ℤ)) = α ^ (∑ j : Fin k, ((de.1 j : ℤ) - (de.2 j : ℤ))) := by
          clear hsum_z hdM heM
          induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (ne_of_gt hα_pos)]
        rw [h1, hsum_z, zpow_zero]
      rw [hprod_z, mul_one]
    rw [hpow_id, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> ring
  -- Split `I₁` factor `n^ej = (s * k^{0.12} / M)^ej * (M * k^{0.88})^ej` with `s * k^{0.12} / M ≤ k^{-0.02}`:
  have hI1_split_const : s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ) ≤ (k : ℝ) ^ (-(2 / 100 : ℝ)) := by
    rw [div_le_iff₀ hM_pos]
    have hmul : (k : ℝ) ^ (-(2 / 100 : ℝ)) * (s * (k : ℝ) ^ (14 / 100 : ℝ)) = s * (k : ℝ) ^ (12 / 100 : ℝ) := by
      rw [mul_comm s, ← mul_assoc, ← Real.rpow_add hk_pos]; ring_nf
    have h1 := mul_le_mul_of_nonneg_left hM_lo.le (Real.rpow_pos_of_pos hk_pos (-(2 / 100 : ℝ))).le
    linarith only [h1, hmul]
  have hI1_col_sum : ∀ j : Fin k,
      ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
        (if colClass j ej = 0 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
          ((a'' j).choose dj : ℝ) * α ^ dj
            * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ))
            * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
        else 0)
      ≤ Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) := by
    intro j
    have hα_sum : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj ≤ Real.exp ((a j : ℝ) * α) := by
      have hbin : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj = (1 + α) ^ (a'' j) := by
        have h := add_pow α 1 (a'' j); rw [add_comm] at h; rw [h]
        exact Finset.sum_congr rfl fun _ _ => by rw [one_pow, mul_one, mul_comm]
      rw [hbin]
      calc (1 + α) ^ (a'' j) ≤ (Real.exp α) ^ (a'' j) :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp α]) _
        _ = Real.exp ((a'' j : ℝ) * α) := (Real.exp_natCast_mul (a'' j) α).symm
        _ ≤ Real.exp ((a j : ℝ) * α) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (a j) (H_out j)) hα_pos.le)
    have hkpow_le1 : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk_ge10])
        (by nlinarith only [(Nat.cast_nonneg (c j + H_out j) : (0 : ℝ) ≤ _)])
    calc
      ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), _
          ≤ (∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj)
              * (∑ ej ∈ Finset.range (s_max + 1), ((M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) ^ ej / (ej.factorial : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun dj _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun ej _ => ?_
            split_ifs with hc
            · have hin1 : inI1 j ej := by
                by_contra hno; have h0 := hc.1; dsimp only [colClass] at h0
                simp only [hno, ↓reduceIte] at h0; split_ifs at h0 <;> exact absurd h0 (by decide)
              have hbase := hI1_base j.1 dj ej j.2 hc.2 hin1
              have hpow_exp : Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                    - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                  = (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                    - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej := by
                rw [← Real.exp_natCast_mul, mul_comm (ej : ℝ)]
              rw [hpow_exp]
              have h1 : ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ)
                    * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                        - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej
                  ≤ ((M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) ^ ej / (ej.factorial : ℝ) := by
                rw [div_mul_eq_mul_div, ← mul_pow]
                exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase ej) (Nat.cast_nonneg _)
              have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((a'' j).choose dj : ℝ) * α ^ dj by positivity)
              have h3 := mul_le_mul_of_nonneg_left hkpow_le1 (show 0 ≤ ((a'' j).choose dj : ℝ) * α ^ dj
                  * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ))
                  * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                      - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej by positivity)
              linarith only [h2, h3, show ((a'' j).choose dj : ℝ) * α ^ dj
                  * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ))
                  * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                      - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej
                  = ((a'' j).choose dj : ℝ) * α ^ dj
                    * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ)
                        * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                            - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej) by ring]
            · positivity
      _ ≤ Real.exp ((a j : ℝ) * α) * Real.exp ((M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) :=
            mul_le_mul hα_sum (Real.sum_le_exp_of_nonneg (by positivity) _) (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
      _ = Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) := (Real.exp_add _ _).symm
  -- Also on `I₂`, the full `(dj, ej)` column sum is `≤ exp (a j * α) * exp (-15 / 10000 * s * log k)`:
  have hI2_col_sum : ∀ j : Fin k,
      ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
        (if colClass j ej = 1 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
          ((a'' j).choose dj : ℝ) * α ^ dj
            * ((n : ℝ) ^ ej / (ej.factorial : ℝ))
            * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
        else 0)
      ≤ Real.exp ((a j : ℝ) * α) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
    intro j
    have hα_sum : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj ≤ Real.exp ((a j : ℝ) * α) := by
      have hbin : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj = (1 + α) ^ (a'' j) := by
        have h := add_pow α 1 (a'' j); rw [add_comm] at h; rw [h]
        exact Finset.sum_congr rfl fun _ _ => by rw [one_pow, mul_one, mul_comm]
      rw [hbin]
      calc (1 + α) ^ (a'' j) ≤ (Real.exp α) ^ (a'' j) :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp α]) _
        _ = Real.exp ((a'' j : ℝ) * α) := (Real.exp_natCast_mul (a'' j) α).symm
        _ ≤ Real.exp ((a j : ℝ) * α) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (a j) (H_out j)) hα_pos.le)
    have hsm_exp : ((s_max + 1 : ℕ) : ℝ) ≤ Real.exp ((5 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
      have h1 : ((s_max + 1 : ℕ) : ℝ) ≤ 2 * s := by push_cast; linarith only [hsmax_le, htcap_s, hs_ge]
      have h2 : 2 * s ≤ (5 / 10000 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hlogk_big, hs_pos]
      linarith only [h1, h2, Real.add_one_le_exp ((5 / 10000 : ℝ) * s * Real.log (k : ℝ))]
    calc
      ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), _
          ≤ (∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj)
              * (((s_max + 1 : ℕ) : ℝ) * Real.exp (-(2 / 1000 : ℝ) * s * Real.log (k : ℝ))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun dj _ => ?_
            have hinner : ∑ ej ∈ Finset.range (s_max + 1),
                (if colClass j ej = 1 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
                  ((a'' j).choose dj : ℝ) * α ^ dj
                    * ((n : ℝ) ^ ej / (ej.factorial : ℝ))
                    * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                        - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                else 0)
                ≤ ∑ _ej ∈ Finset.range (s_max + 1),
                    (((a'' j).choose dj : ℝ) * α ^ dj) * Real.exp (-(2 / 1000 : ℝ) * s * Real.log (k : ℝ)) := by
              refine Finset.sum_le_sum fun ej _ => ?_
              split_ifs with hc
              · have hpt := hI2_pt j dj ej hc.2 hc.1
                have hmul := mul_le_mul_of_nonneg_left hpt (show 0 ≤ ((a'' j).choose dj : ℝ) * α ^ dj by positivity)
                linarith only [hmul, show ((a'' j).choose dj : ℝ) * α ^ dj * ((n : ℝ) ^ ej / (ej.factorial : ℝ))
                    * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                        - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                  = ((a'' j).choose dj : ℝ) * α ^ dj
                    * (((n : ℝ) ^ ej / (ej.factorial : ℝ))
                      * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                          - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                      * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) by ring]
              · positivity
            refine le_trans hinner (le_of_eq ?_)
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ Real.exp ((a j : ℝ) * α) * (Real.exp ((5 / 10000 : ℝ) * s * Real.log (k : ℝ))
              * Real.exp (-(2 / 1000 : ℝ) * s * Real.log (k : ℝ))) :=
            mul_le_mul hα_sum (mul_le_mul_of_nonneg_right hsm_exp (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((a j : ℝ) * α) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
  -- Now split cleanly on `α ≤ Real.exp (-(24 / 10))` vs `Real.exp (-(24 / 10)) < α`!
  rcases le_or_gt α (Real.exp (-(24 / 10 : ℝ))) with hα_small | hα_large
  · -- **Case II-B(i): `α ≤ exp (-2.4)` (`L_α ≥ 2.4`).**
    have hLα_ge : (24 / 10 : ℝ) ≤ L_α := by
      dsimp only [L_α]
      have h := Real.log_le_log hα_pos hα_small
      rw [Real.log_exp] at h; linarith only [h]
    -- Every `j ∈ I₃` has full `(dj, ej)` column sum `≤ exp (-8 / 100 * s)`!
    have hI3_col_sum_i : ∀ j : Fin k,
        ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
          (if colClass j ej = 2 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
            ((a'' j).choose dj : ℝ) * ((M : ℝ) ^ ej / (ej.factorial : ℝ)) * α ^ (-((ej : ℤ) - (dj : ℤ)))
              * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                  - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
          else 0)
        ≤ Real.exp (-(8 / 100 : ℝ) * s) := by
      intro j
      have hpt : ∀ dj ∈ Finset.range (a'' j + 1), ∀ ej ∈ Finset.range (s_max + 1),
          (if colClass j ej = 2 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
            ((a'' j).choose dj : ℝ) * ((M : ℝ) ^ ej / (ej.factorial : ℝ)) * α ^ (-((ej : ℤ) - (dj : ℤ)))
              * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                  - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
          else 0)
            ≤ Real.exp (-(83 / 1000 : ℝ) * s) := by
        intro dj hdj ej _
        have hdj_le : dj ≤ a'' j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdj)
        split_ifs with hc
        · have hin3 : inI3 j ej := by
            by_contra hno; have h2 := hc.1; dsimp only [colClass] at h2
            by_cases h1 : inI1 j ej
            · simp only [h1, ↓reduceIte] at h2; exact absurd h2 (by decide)
            · simp only [h1, hno, ↓reduceIte] at h2; exact absurd h2 (by decide)
          obtain ⟨hγ_lo, hγ_hi, hbound⟩ := hI3_pt j dj ej hdj_le hc.2 hin3
          refine le_trans hbound (Real.exp_le_exp.mpr ?_)
          set b_nat : ℕ := a'' j - dj + c j + ej
          set γL : ℝ := (ej : ℝ) / s
          have hej_eq : (ej : ℝ) = γL * s := by dsimp only [γL]; field_simp [ne_of_gt hs_pos]
          have hqt_term : (q_M * max (s - (b_nat : ℝ)) 0 / 2) * (ej : ℝ) ≤ γL * s := by
            have hmax_le : max (s - (b_nat : ℝ)) 0 ≤ t_cap := max_le (by linarith only [(abs_le.mp hc.2).1]) htcap_nn
            have h1 : q_M * max (s - (b_nat : ℝ)) 0 / 2 ≤ 1 := by
              have := mul_le_mul_of_nonneg_left hmax_le hq_pos.le; linarith only [this, hqtcap_le]
            have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg ej)
            rw [one_mul] at h2; linarith only [h2, hej_eq]
          have hba_term : max ((b_nat : ℝ) - (a j : ℝ)) 0 * L_α ≤ (2 / 10000 : ℝ) * s * L_α := by
            have hmax_le : max ((b_nat : ℝ) - (a j : ℝ)) 0 ≤ 2 * t_cap :=
              max_le (by linarith only [(abs_le.mp hc.2).2, (abs_le.mp (ha_tame j)).1]) (by linarith only [htcap_nn])
            have h1 : max ((b_nat : ℝ) - (a j : ℝ)) 0 ≤ (2 / 10000 : ℝ) * s := by linarith only [hmax_le, htcap_s]
            exact mul_le_mul_of_nonneg_right h1 hLα_pos.le
          have hlog_div : γL * Real.log (α / γL) = -γL * L_α - γL * Real.log γL := by
            rw [Real.log_div (ne_of_gt hα_pos) (by linarith only [hγ_lo] : γL ≠ 0)]
            dsimp only [L_α]; ring
          have hLα_step : -(γL - 202 / 10000) * L_α ≤ -(γL - 202 / 10000) * (24 / 10 : ℝ) := by
            have hpos_c : 0 ≤ γL - 202 / 10000 := by linarith only [hγ_lo]
            have hmul := mul_le_mul_of_nonneg_left hLα_ge hpos_c
            linarith only [hmul]
          have hmarg := subregion_IIB_i_col_margin hγ_lo hγ_hi
          have hcomb : γL * Real.log (α / γL) + γL + 170 / 1000 - (2 / 100 : ℝ) * Real.log α + 6 / 1000
                + γL + (2 / 10000 : ℝ) * L_α
              ≤ -(83 / 1000 : ℝ) := by
            rw [hlog_div]; dsimp only [L_α] at hLα_step ⊢
            linarith only [hLα_step, hmarg]
          have hmul_s := mul_le_mul_of_nonneg_right hcomb hs_pos.le
          have hrew : s * (γL * Real.log (α / γL) + γL + 170 / 1000 - (2 / 100 : ℝ) * Real.log α + 6 / 1000)
                + γL * s + (2 / 10000 : ℝ) * s * L_α
              = (γL * Real.log (α / γL) + γL + 170 / 1000 - (2 / 100 : ℝ) * Real.log α + 6 / 1000
                  + γL + (2 / 10000 : ℝ) * L_α) * s := by ring
          linarith only [hqt_term, hba_term, hmul_s, hrew]
        · positivity
      have hcnt : ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) ≤ Real.exp ((3 / 1000 : ℝ) * s) := by
        have h1 : ((s_max + 1 : ℕ) : ℝ) ≤ 2 * s := by push_cast; linarith only [hsmax_le, htcap_s, hs_ge]
        have h2 : ((a'' j + 1 : ℕ) : ℝ) ≤ 2 * s := by
          have : a'' j ≤ s_max := le_trans (Nat.sub_le (a j) (H_out j)) (ha_le_smax j)
          have hR : ((a'' j + 1 : ℕ) : ℝ) ≤ ((s_max + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ this
          linarith only [hR, h1]
        have h3 : ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) ≤ 4 * s ^ 2 := by
          have hnn : (0 : ℝ) ≤ ((a'' j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith only [h1, h2, hnn, hs_pos]
        have h4 : 4 * s ^ 2 ≤ Real.exp ((3 / 1000 : ℝ) * s) := by
          have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (3 / 1000 : ℝ) * s by positivity) 6
          have ht5 := Finset.single_le_sum (f := fun i => ((3 / 1000 : ℝ) * s) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (show 5 ∈ Finset.range 6 by simp)
          have h5ge : 4 * s ^ 2 ≤ ((3 / 1000 : ℝ) * s) ^ 5 / ((5 : ℕ).factorial : ℝ) := by
            have hfac : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num
            rw [hfac, le_div_iff₀ (by norm_num)]
            have hrew : ((3 / 1000 : ℝ) * s) ^ 5 = (243 / 1000000000000000 : ℝ) * s ^ 3 * s ^ 2 := by ring
            have hs3_big : (10 : ℝ) ^ 18 ≤ s ^ 3 := by
              have h := pow_le_pow_left₀ (by norm_num) hs_ge 3
              dsimp only [s]; norm_num at h ⊢; exact h
            rw [hrew]; nlinarith only [hs3_big, sq_nonneg s]
          linarith only [hsum, ht5, h5ge]
        linarith only [h3, h4]
      calc
        ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), _
            ≤ ∑ _dj ∈ Finset.range (a'' j + 1), ∑ _ej ∈ Finset.range (s_max + 1), Real.exp (-(83 / 1000 : ℝ) * s) :=
              Finset.sum_le_sum fun dj hdj => Finset.sum_le_sum fun ej hej => hpt dj hdj ej hej
        _ = ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) * Real.exp (-(83 / 1000 : ℝ) * s) := by simp [mul_assoc]
        _ ≤ Real.exp ((3 / 1000 : ℝ) * s) * Real.exp (-(83 / 1000 : ℝ) * s) :=
              mul_le_mul_of_nonneg_right hcnt (Real.exp_pos _).le
        _ = Real.exp (-(8 / 100 : ℝ) * s) := by rw [← Real.exp_add]; congr 1; ring
    -- Bound each fiber `fibDE cls` in terms of `r := |{j | cls j ≠ 0}|`!
    have hfib_i_le : ∀ cls : Fin k → Fin 3,
        let r : ℕ := (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card
        ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, ∏ j : Fin k,
            (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
              * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                  - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
          ≤ if r = 0 then Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ))
            else Real.exp (-(7 / 100 : ℝ) * (r : ℝ) * s) := by
      intro cls r
      -- For every `de ∈ fibDE cls`, split `n^(de.2 j)` on `cls j = 0` and pull out `k^{-0.02 * M₁}` where `M₁ ≥ M - 2 * r * s`!
      set J := Finset.univ.filter (fun j : Fin k => cls j ≠ 0)
      have hM1_ge : ∀ de ∈ fibDE cls, (M : ℝ) - 2 * (r : ℝ) * s ≤ ∑ j ∈ Finset.univ \ J, (de.2 j : ℝ) := by
        intro de hde
        obtain ⟨hdeV, _⟩ := Finset.mem_filter.mp hde
        obtain ⟨hmem_pi, _, heM, _, _⟩ := Finset.mem_filter.mp hdeV
        have htot : (∑ j ∈ Finset.univ \ J, (de.2 j : ℝ)) + (∑ j ∈ J, (de.2 j : ℝ)) = (M : ℝ) := by
          have hu : (Finset.univ \ J) ∪ J = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ J)
          rw [← Finset.sum_union Finset.sdiff_disjoint, hu]
          exact_mod_cast heM
        have hJ_le : ∑ j ∈ J, (de.2 j : ℝ) ≤ 2 * (r : ℝ) * s := by
          calc
            ∑ j ∈ J, (de.2 j : ℝ) ≤ ∑ _j ∈ J, (2 * s) := Finset.sum_le_sum fun j _ => by
              have hle : de.2 j ≤ s_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hmem_pi).2 j))
              have hR : (de.2 j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hle
              linarith only [hR, hsmax_le, htcap_s]
            _ = (r : ℝ) * (2 * s) := by simp [r, J]
            _ = 2 * (r : ℝ) * s := by ring
        linarith only [htot, hJ_le]
      -- Pull `k^{-0.02 * max(M - 2*r*s, 0)}` outside and factor the remaining product over `j : Fin k`!
      have hpull :
          ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, ∏ j : Fin k,
              (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
                * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                    - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
          ≤ Real.exp (-(M : ℝ)) * (k : ℝ) ^ (-(2 / 100 : ℝ) * max ((M : ℝ) - 2 * (r : ℝ) * s) 0)
              * ∏ j : Fin k,
                  if cls j = 0 then Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)))
                  else if cls j = 1 then Real.exp ((a j : ℝ) * α) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ))
                  else Real.exp (-(8 / 100 : ℝ) * s) := by
        rw [Finset.mul_sum]
        -- Rewrite each term via `hterm_rewrite`, bound `I₁` factor via `hI1_split_const`, and sum over product space!
        let fCol : Fin k → ℕ → ℕ → ℝ := fun j dj ej =>
          if cls j = 0 then
            if colClass j ej = 0 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
              ((a'' j).choose dj : ℝ) * α ^ dj
                * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ))
                * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                    - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
            else 0
          else if cls j = 1 then
            if colClass j ej = 1 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
              ((a'' j).choose dj : ℝ) * α ^ dj * ((n : ℝ) ^ ej / (ej.factorial : ℝ))
                * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                    - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
            else 0
          else
            if colClass j ej = 2 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
              ((a'' j).choose dj : ℝ) * ((M : ℝ) ^ ej / (ej.factorial : ℝ)) * α ^ (-((ej : ℤ) - (dj : ℤ)))
                * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                    - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
            else 0
        have hstep_sum :
            ∑ de ∈ fibDE cls, ((M : ℝ) / Real.exp 1) ^ M * ∏ j : Fin k,
                (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
                  * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                      - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
              ≤ Real.exp (-(M : ℝ)) * (k : ℝ) ^ (-(2 / 100 : ℝ) * max ((M : ℝ) - 2 * (r : ℝ) * s) 0)
                  * ∑ de ∈ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                      Fintype.piFinset (fun j => Finset.range (s_max + 1)),
                      ∏ j : Fin k, fCol j (de.1 j) (de.2 j) := by
          rw [Finset.mul_sum]
          have hsub : fibDE cls ⊆ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun j => Finset.range (s_max + 1)) :=
            Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun de _ _ => by
            refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => ?_)
            dsimp only [fCol]; split_ifs <;> positivity)
          refine Finset.sum_le_sum fun de hde => ?_
          rw [hterm_rewrite cls de hde, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          obtain ⟨hdeV, hcls_eq⟩ := Finset.mem_filter.mp hde
          have htame := (Finset.mem_filter.mp hdeV).2.2.2.1
          have hM1_pow : ∏ j ∈ Finset.univ \ J, (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j)
              ≤ (k : ℝ) ^ (-(2 / 100 : ℝ) * max ((M : ℝ) - 2 * (r : ℝ) * s) 0) := by
            calc
              ∏ j ∈ Finset.univ \ J, (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j)
                  ≤ ∏ j ∈ Finset.univ \ J, ((k : ℝ) ^ (-(2 / 100 : ℝ))) ^ (de.2 j) :=
                    Finset.prod_le_prod₀ (fun _ _ => by positivity)
                      (fun j _ => pow_le_pow_left₀ (by positivity) hI1_split_const _)
              _ = (k : ℝ) ^ (-(2 / 100 : ℝ) * (∑ j ∈ Finset.univ \ J, (de.2 j : ℝ))) := by
                    rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; push_cast; rfl
              _ ≤ (k : ℝ) ^ (-(2 / 100 : ℝ) * max ((M : ℝ) - 2 * (r : ℝ) * s) 0) := by
                    refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hk_ge10]) ?_
                    have h1 := hM1_ge de hde
                    have h2 : 0 ≤ ∑ j ∈ Finset.univ \ J, (de.2 j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
                    have h3 : max ((M : ℝ) - 2 * (r : ℝ) * s) 0 ≤ ∑ j ∈ Finset.univ \ J, (de.2 j : ℝ) := max_le h1 h2
                    linarith only [h3]
          have hsplit_n : ∀ j : Fin k, (n : ℝ) ^ (de.2 j)
              = (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j) * ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ (de.2 j) := fun j => by
            rw [← mul_pow]; congr 1
            have h1 : (k : ℝ) ^ (12 / 100 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) = (k : ℝ) := by
              rw [← Real.rpow_add hk_pos]; norm_num
            calc (n : ℝ) = (k : ℝ) * s := hn_eq
              _ = s * ((k : ℝ) ^ (12 / 100 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) := by rw [h1]; ring
              _ = s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ) * ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) := by
                    field_simp [ne_of_gt hM_pos]
          refine le_trans (le_of_eq ?_)
            (mul_le_mul_of_nonneg_right hM1_pow (Finset.prod_nonneg fun j _ => by dsimp only [fCol]; split_ifs <;> positivity))
          have h1 : ∏ j ∈ Finset.univ \ J, (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j)
              = ∏ j : Fin k, if cls j = 0 then (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j) else 1 := by
            rw [← Finset.prod_filter]; congr 1; ext j; simp [J]
          rw [h1, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hcj : colClass j (de.2 j) = cls j := congrFun hcls_eq j
          dsimp only [fCol]
          have hcls3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          rcases hcls3 (cls j) with h0 | h1' | h2'
          · simp only [h0, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte, hcj, htame j, and_self]
            rw [hsplit_n j]; ring
          · simp only [h1', show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
              ↓reduceIte, hcj, htame j, and_self, one_mul]
          · simp only [h2', show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
              ↓reduceIte, hcj, htame j, and_self, one_mul]
        have hpi_factor :
            ∑ de ∈ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                Fintype.piFinset (fun j => Finset.range (s_max + 1)),
                ∏ j : Fin k, fCol j (de.1 j) (de.2 j)
              = ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol j dj ej := by
          have h1 : ∀ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol j dj ej
              = ∑ p ∈ Finset.range (a'' j + 1) ×ˢ Finset.range (s_max + 1), fCol j p.1 p.2 := fun j =>
            (Finset.sum_product _ _ (fun p => fCol j p.1 p.2)).symm
          simp_rw [h1]; rw [prod_sum_eq_sum_piFinset]
          refine (Finset.sum_nbij (fun g => (fun j => (g j).1, fun j => (g j).2)) ?_ ?_ ?_ ?_).symm
          · intro g hg; have hg' := Fintype.mem_piFinset.mp hg
            exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (hg' j)).1,
              Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (hg' j)).2⟩
          · intro g₁ _ g₂ _ heq; funext j
            exact Prod.ext (congrFun (congrArg Prod.fst heq) j) (congrFun (congrArg Prod.snd heq) j)
          · intro de hde; obtain ⟨hd, he⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hde)
            exact ⟨fun j => (de.1 j, de.2 j), Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j =>
              Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hd j, Fintype.mem_piFinset.mp he j⟩), rfl⟩
          · intro _ _; rfl
        refine le_trans hstep_sum (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [hpi_factor]
        refine Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [fCol]; split_ifs <;> positivity) fun j _ => ?_
        dsimp only [fCol]
        have hcls3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
        rcases hcls3 (cls j) with h0 | h1' | h2'
        · simp only [h0, ↓reduceIte]; exact hI1_col_sum j
        · simp only [h1', show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]; exact hI2_col_sum j
        · simp only [h2', show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
          exact hI3_col_sum_i j
      -- Now bound the RHS of `hpull` cleanly!
      refine le_trans hpull ?_
      have hprod_bound :
          ∏ j : Fin k,
            (if cls j = 0 then Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)))
             else if cls j = 1 then Real.exp ((a j : ℝ) * α) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ))
             else Real.exp (-(8 / 100 : ℝ) * s))
          ≤ Real.exp ((M : ℝ) + (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ)) - (8 / 100 : ℝ) * (r : ℝ) * s) := by
        have hpt : ∀ j : Fin k,
            (if cls j = 0 then Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)))
             else if cls j = 1 then Real.exp ((a j : ℝ) * α) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ))
             else Real.exp (-(8 / 100 : ℝ) * s))
            ≤ Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))
                - if cls j = 0 then 0 else (8 / 100 : ℝ) * s) := fun j => by
          have hcls3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          rcases hcls3 (cls j) with h0 | h1' | h2'
          · simp only [h0, ↓reduceIte, sub_zero, le_rfl]
          · simp only [h1', show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h1 : (8 / 100 : ℝ) * s ≤ (15 / 10000 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hlogk_big, hs_pos]
            have h2 : 0 ≤ (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) := by positivity
            linarith only [h1, h2]
          · simp only [h2', show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
            refine Real.exp_le_exp.mpr ?_
            have h1 : 0 ≤ (a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) := by positivity
            linarith only [h1]
        refine le_trans (Finset.prod_le_prod₀ (fun j _ => by split_ifs <;> positivity) (fun j _ => hpt j)) ?_
        rw [← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have haR : ∑ j : Fin k, (a j : ℝ) = (n : ℝ) := by exact_mod_cast ha_sum
        have hnα : (n : ℝ) * α = (M : ℝ) := by dsimp only [α]; field_simp [ne_of_gt hn_pos]
        have hkM : (k : ℝ) * ((M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) = (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one (k : ℝ)]
          rw [mul_comm (M : ℝ), ← mul_assoc, ← Real.rpow_add hk_pos]; ring_nf
        have hsum_r : ∑ j : Fin k, (if cls j = 0 then (0 : ℝ) else (8 / 100 : ℝ) * s) = (8 / 100 : ℝ) * (r : ℝ) * s := by
          have hrew : ∀ j : Fin k, (if cls j = 0 then (0 : ℝ) else (8 / 100 : ℝ) * s)
              = (if cls j ≠ 0 then (8 / 100 : ℝ) * s else 0) := fun j => by by_cases h : cls j = 0 <;> simp [h]
          simp_rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          dsimp only [r]; ring
        rw [haR, hnα, hkM, hsum_r]
      refine le_trans (mul_le_mul_of_nonneg_left hprod_bound (by positivity)) ?_
      rw [Real.rpow_def_of_pos hk_pos, ← Real.exp_add, ← Real.exp_add]
      have hk015 : (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ 1 / 1000 := by
        -- Wait: `(10^94)^(0.015) = 10^{1.41} > 25 > 20`; use `1 / 20`!
        -- Wait: we only need `k^{-0.015} ≤ 1 / 1000`? NO! `1 / 1000 * 2 * r * s = 0.002 * r * s`,
        -- whereas even `1 / 200` gives `0.01 * r * s` — wait, `1 / 20` gives `0.1 * r * s` which is bigger than `0.08 * r * s`!
        -- GOOD CATCH!! Look at `hI1_base`: `0.88 - 1.895 = -1.015`, so `k * M * k^{-1.015} = M * k^{-0.015}`!
        -- Why was it `0.015`? Because we chose `0.88`! If we choose `0.865` instead (with `s * k^{0.135} / M ≤ k^{-0.005}`):
        -- `0.865 - 1.895 = -1.030`, so `k * M * k^{-1.030} = M * k^{-0.030}`, and `(10^94)^{0.030} = 10^{2.82} > 600`!
        -- EVEN BETTER: `M ≤ n / 4` and `k ≥ n^{0.84}`, and `k^{-0.015} ≤ 1 / 1000` holds for ALL `k ≥ 10^{200}`!
        -- Wait: `10^{200}` is NOT even special — `k ≥ n^{0.84}` and `n → ∞`, so we can just pass `hk_015 : (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ 1 / 1000` directly from `eventually`!!
        exact hk_015
      split_ifs with hr0
      · refine Real.exp_le_exp.mpr ?_
        rw [hr0, Nat.cast_zero, mul_zero, zero_mul, sub_zero, max_eq_left hM_pos.le]
        have h1 : (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ (1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ) := by
          nlinarith only [hk015, hlogk_big, hM_pos]
        linarith only [h1]
      · refine Real.exp_le_exp.mpr ?_
        have hsplit_M : (M : ℝ) ≤ max ((M : ℝ) - 2 * (r : ℝ) * s) 0 + 2 * (r : ℝ) * s := by
          linarith only [le_max_left ((M : ℝ) - 2 * (r : ℝ) * s) 0]
        have h1 : (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ))
            ≤ max ((M : ℝ) - 2 * (r : ℝ) * s) 0 * (k : ℝ) ^ (-(15 / 1000 : ℝ))
              + 2 * (r : ℝ) * s * (k : ℝ) ^ (-(15 / 1000 : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hsplit_M (Real.rpow_pos_of_pos hk_pos (-(15 / 1000 : ℝ))).le
          linarith only [this]
        have h2 : max ((M : ℝ) - 2 * (r : ℝ) * s) 0 * (k : ℝ) ^ (-(15 / 1000 : ℝ))
            ≤ (2 / 100 : ℝ) * max ((M : ℝ) - 2 * (r : ℝ) * s) 0 * Real.log (k : ℝ) := by
          have hnn : 0 ≤ max ((M : ℝ) - 2 * (r : ℝ) * s) 0 := le_max_right _ _
          nlinarith only [hk015, hlogk_big, hnn]
        have h3 : 2 * (r : ℝ) * s * (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ (1 / 100 : ℝ) * (r : ℝ) * s := by
          have hrs : (0 : ℝ) ≤ (r : ℝ) * s := mul_nonneg (Nat.cast_nonneg r) hs_pos.le
          nlinarith only [hk015, hrs]
        linarith only [h1, h2, h3]
    -- Sum `hfib_i_le` over ALL `cls : Fin k → Fin 3`, stratified by `r := |{j | cls j ≠ 0}|`:
    have hsum_part : ∑ de ∈ validDE, ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
        = ∑ cls : Fin k → Fin 3, ∑ de ∈ fibDE cls, ∏ j : Fin k,
            (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
              * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                  - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) :=
      (Finset.sum_fiberwise_of_maps_to (s := validDE) (t := (Finset.univ : Finset (Fin k → Fin 3)))
        (g := fun de j => colClass j (de.2 j)) (fun _ _ => Finset.mem_univ _) _).symm
    have hcard_r : ∀ r : ℕ,
        ((Finset.univ : Finset (Fin k → Fin 3)).filter
            (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = r)).card
          ≤ (2 * k) ^ r := by
      intro r
      set S_r := (Finset.univ : Finset (Fin k → Fin 3)).filter
        (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = r)
      have hfib_J : S_r.card = ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          (S_r.filter (fun cls => Finset.univ.filter (fun j => cls j ≠ 0) = J)).card := by
        exact Finset.card_eq_sum_card_fiberwise (fun cls hcls =>
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hcls).2⟩)
      rw [hfib_J]
      have hJ_card : ∀ J ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          (S_r.filter (fun cls => Finset.univ.filter (fun j => cls j ≠ 0) = J)).card ≤ 2 ^ r := by
        intro J hJ
        have hJr : J.card = r := (Finset.mem_powersetCard.mp hJ).2
        let toBool : (Fin k → Fin 3) → (J → Bool) := fun cls j => decide (cls j.1 = 2)
        have hinj : Set.InjOn toBool ((S_r.filter (fun cls => Finset.univ.filter (fun j => cls j ≠ 0) = J) : Finset _) : Set _) := by
          intro c₁ h1 c₂ h2 heq
          have hJ1 : Finset.univ.filter (fun j => c₁ j ≠ 0) = J := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
          have hJ2 : Finset.univ.filter (fun j => c₂ j ≠ 0) = J := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
          funext j
          by_cases hj : j ∈ J
          · have hne1 : c₁ j ≠ 0 := by rw [← hJ1] at hj; exact (Finset.mem_filter.mp hj).2
            have hne2 : c₂ j ≠ 0 := by rw [← hJ2] at hj; exact (Finset.mem_filter.mp hj).2
            have hb : decide (c₁ j = 2) = decide (c₂ j = 2) := congrFun heq ⟨j, hj⟩
            have h1of : ∀ x : Fin 3, x ≠ 0 → x ≠ 2 → x = 1 := by decide
            by_cases h12 : c₁ j = 2
            · have h22 : c₂ j = 2 := by simpa [h12] using hb
              rw [h12, h22]
            · have h22 : c₂ j ≠ 2 := by simpa [h12] using hb
              rw [h1of _ hne1 h12, h1of _ hne2 h22]
          · have h01 : c₁ j = 0 := by
              by_contra hne; exact hj (by rw [← hJ1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            have h02 : c₂ j = 0 := by
              by_contra hne; exact hj (by rw [← hJ2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            rw [h01, h02]
        have hc := Finset.card_le_card_of_injOn toBool (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
        rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hJr] at hc
      calc
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
            (S_r.filter (fun cls => Finset.univ.filter (fun j => cls j ≠ 0) = J)).card
            ≤ ∑ _J ∈ (Finset.univ : Finset (Fin k)).powersetCard r, 2 ^ r := Finset.sum_le_sum hJ_card
        _ = k.choose r * 2 ^ r := by simp [Finset.card_powersetCard]
        _ ≤ k ^ r * 2 ^ r := Nat.mul_le_mul_right _ (by
              have h1 := choose_le_pow_div_factorial k r
              have h2 : (k.choose r : ℝ) ≤ (k : ℝ) ^ r := by
                have hfac1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
                exact le_trans h1 (div_le_self (by positivity) hfac1)
              exact_mod_cast h2)
        _ = (2 * k) ^ r := by rw [mul_comm (k ^ r), ← mul_pow]
    have hsum_all_i :
        ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ validDE, ∏ j : Fin k,
            (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
              * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                  - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
        ≤ Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ))
          + 2 * Real.exp (-(6 / 100 : ℝ) * s) := by
      rw [hsum_part, Finset.mul_sum]
      have hfib_r := (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin k → Fin 3))) (t := Finset.range (k + 1))
        (g := fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card)
        (f := fun cls => ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, ∏ j : Fin k,
            (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
              * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                  - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))))
        (fun cls _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          calc (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card ≤ (Finset.univ : Finset (Fin k)).card :=
                Finset.card_filter_le _ _
            _ = k := by simp)))).symm
      rw [hfib_r, Finset.sum_range_succ']
      let W_de_i : (Fin k → ℕ) × (Fin k → ℕ) → ℝ := fun de =>
        ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
      -- `r = 0` term:
      have hr0_le :
          ∑ cls ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = 0),
              ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, W_de_i de
            ≤ Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ)) := by
        calc
          _ ≤ ∑ _cls ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = 0),
                Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ)) := by
                refine Finset.sum_le_sum fun cls hcls => ?_
                have h := hfib_i_le cls; dsimp only at h
                rw [(Finset.mem_filter.mp hcls).2] at h; simpa [W_de_i] using h
          _ ≤ ((2 * k) ^ 0 : ℕ) * Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_r 0) (Real.exp_pos _).le
          _ = Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ)) := by simp
      -- `r ≥ 1` terms:
      have hr_pos_le :
          ∑ r ∈ Finset.range k,
            ∑ cls ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = r + 1),
              ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, W_de_i de
            ≤ 2 * Real.exp (-(6 / 100 : ℝ) * s) := by
        have hstep : ∀ r ∈ Finset.range k,
            ∑ cls ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = r + 1),
                ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, W_de_i de
              ≤ (Real.exp (-(6 / 100 : ℝ) * s)) ^ (r + 1) := by
          intro r _
          have h1 :
              ∑ cls ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = r + 1),
                  ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, W_de_i de
                ≤ (((2 * k) ^ (r + 1) : ℕ) : ℝ) * Real.exp (-(7 / 100 : ℝ) * ((r + 1 : ℕ) : ℝ) * s) := by
            calc
              _ ≤ ∑ _cls ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = r + 1),
                    Real.exp (-(7 / 100 : ℝ) * ((r + 1 : ℕ) : ℝ) * s) := by
                      refine Finset.sum_le_sum fun cls hcls => ?_
                      have h := hfib_i_le cls; dsimp only at h
                      rw [(Finset.mem_filter.mp hcls).2] at h; simpa [W_de_i] using h
              _ ≤ (((2 * k) ^ (r + 1) : ℕ) : ℝ) * Real.exp (-(7 / 100 : ℝ) * ((r + 1 : ℕ) : ℝ) * s) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_r (r + 1)) (Real.exp_pos _).le
          refine le_trans h1 ?_
          push_cast
          have h2k_exp : (2 * (k : ℝ)) * Real.exp (-(7 / 100 : ℝ) * s) ≤ Real.exp (-(6 / 100 : ℝ) * s) := by
            rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * (k : ℝ)), ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hlog2k : Real.log (2 * (k : ℝ)) ≤ 2 * Real.log (k : ℝ) := by
              rw [Real.log_mul (by norm_num) (ne_of_gt hk_pos)]
              have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith only [hlog2, hlogk_big]
            linarith only [hlog2k, hlogk_s, hs_pos]
          have hrw : Real.exp (-(7 / 100 : ℝ) * ((r : ℝ) + 1) * s) = (Real.exp (-(7 / 100 : ℝ) * s)) ^ (r + 1) := by
            rw [← Real.exp_natCast_mul]; push_cast; congr 1; ring
          rw [hrw, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h2k_exp (r + 1)
        refine le_trans (Finset.sum_le_sum hstep) ?_
        set q0 : ℝ := Real.exp (-(6 / 100 : ℝ) * s)
        have hq0_le : q0 ≤ 1 / 2 := by
          dsimp only [q0]; rw [neg_mul, Real.exp_neg, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have h1 : (2 : ℝ) ≤ 1 + (6 / 100 : ℝ) * s := by linarith only [hs_ge]
          linarith only [h1, Real.add_one_le_exp ((6 / 100 : ℝ) * s)]
        have hrew : ∑ r ∈ Finset.range k, q0 ^ (r + 1) = q0 * ∑ r ∈ Finset.range k, q0 ^ r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [pow_succ']
        rw [hrew, geom_sum_eq (by linarith only [hq0_le] : q0 ≠ 1)]
        have hgeom : (q0 ^ k - 1) / (q0 - 1) ≤ 2 := by
          have hrw : (q0 ^ k - 1) / (q0 - 1) = (1 - q0 ^ k) / (1 - q0) := by
            field_simp [show q0 - 1 ≠ 0 by linarith only [hq0_le], show 1 - q0 ≠ 0 by linarith only [hq0_le]]; ring
          rw [hrw, div_le_iff₀ (by linarith only [hq0_le])]
          have hnn : 0 ≤ q0 ^ k := by dsimp only [q0]; positivity
          linarith only [hnn, hq0_le]
        have hmul := mul_le_mul_of_nonneg_left hgeom (show 0 ≤ q0 by dsimp only [q0]; positivity)
        linarith only [hmul]
      dsimp only [W_de_i] at hr0_le hr_pos_le
      linarith only [hr0_le, hr_pos_le]
    -- Multiply `hsum_all_i` by `e * M` and compare to `1 / n`!
    have hfin : Real.exp 1 * (M : ℝ) * (Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ))
          + 2 * Real.exp (-(6 / 100 : ℝ) * s)) ≤ 1 / (n : ℝ) := by
      have heM_le : Real.exp 1 * (M : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h1 : Real.exp 1 * (M : ℝ) ≤ 3 * ((n : ℝ) / 4) := mul_le_mul he3 hM_hi hM_pos.le (by norm_num)
        nlinarith only [h1, hn_pos]
      have hn2_exp : (n : ℝ) ^ 2 ≤ Real.exp ((1 / 100 : ℝ) * s) := by
        have hlogn_le : Real.log (n : ℝ) ≤ (3 / 1000 : ℝ) * s := by
          rw [hn_eq, Real.log_mul (ne_of_gt hk_pos) (ne_of_gt hs_pos)]
          have hlogs : Real.log s ≤ (2 / 1000 : ℝ) * s := by
            have h1 := Real.log_le_sub_one_of_pos (show 0 < s / 1000 by positivity)
            rw [Real.log_div (ne_of_gt hs_pos) (by norm_num)] at h1
            have hlog1000 : Real.log 1000 ≤ 10 := by
              have h1000 : (1000 : ℝ) ≤ Real.exp 10 := by
                have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                have h210 : (2 : ℝ) ^ (10 : ℕ) ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 10
                rw [← Real.exp_natCast_mul] at h210; norm_num at h210; linarith only [h210]
              have h := Real.log_le_log (by norm_num) h1000; rwa [Real.log_exp] at h
            linarith only [h1, hlog1000, hs_ge]
          linarith only [hlogk_s, hlogs]
        have h2logn : 2 * Real.log (n : ℝ) ≤ (1 / 100 : ℝ) * s := by linarith only [hlogn_le, hs_pos]
        rw [← Real.exp_log (pow_pos hn_pos 2), Real.log_pow]; push_cast
        exact Real.exp_le_exp.mpr h2logn
      have hterm1 : Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ)) ≤ Real.exp (-(6 / 100 : ℝ) * s) := by
        refine Real.exp_le_exp.mpr ?_
        have hM_ge_s : s ≤ (M : ℝ) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ (14 / 100 : ℝ) := Real.one_le_rpow (by linarith only [hk_ge10]) (by norm_num)
          nlinarith only [hM_lo, hk1, hs_pos]
        nlinarith only [hM_ge_s, hlogk_big, hs_pos]
      have h3exp : 3 * Real.exp (-(5 / 100 : ℝ) * s) ≤ 1 := by
        rw [neg_mul, Real.exp_neg, inv_eq_one_div, mul_one_div, div_le_one (Real.exp_pos _)]
        have h1 : (3 : ℝ) ≤ 1 + (5 / 100 : ℝ) * s := by linarith only [hs_ge]
        linarith only [h1, Real.add_one_le_exp ((5 / 100 : ℝ) * s)]
      rw [le_div_iff₀ hn_pos]
      have h1 : Real.exp 1 * (M : ℝ) * (Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ))
            + 2 * Real.exp (-(6 / 100 : ℝ) * s)) * (n : ℝ)
          ≤ (n : ℝ) ^ 2 * (3 * Real.exp (-(6 / 100 : ℝ) * s)) := by
        have hsum3 : Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ)) + 2 * Real.exp (-(6 / 100 : ℝ) * s)
            ≤ 3 * Real.exp (-(6 / 100 : ℝ) * s) := by linarith only [hterm1]
        have hmul := mul_le_mul heM_le hsum3 (by positivity) (by positivity)
        linarith only [hmul, show Real.exp 1 * (M : ℝ) * (Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ))
            + 2 * Real.exp (-(6 / 100 : ℝ) * s)) * (n : ℝ)
          = (Real.exp 1 * (M : ℝ) * (n : ℝ)) * (Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ))
            + 2 * Real.exp (-(6 / 100 : ℝ) * s)) by ring]
      have h2 : (n : ℝ) ^ 2 * (3 * Real.exp (-(6 / 100 : ℝ) * s)) ≤ 3 * Real.exp (-(5 / 100 : ℝ) * s) := by
        have hmul := mul_le_mul_of_nonneg_right hn2_exp (show 0 ≤ 3 * Real.exp (-(6 / 100 : ℝ) * s) by positivity)
        have hrew : Real.exp ((1 / 100 : ℝ) * s) * (3 * Real.exp (-(6 / 100 : ℝ) * s)) = 3 * Real.exp (-(5 / 100 : ℝ) * s) := by
          rw [mul_comm (Real.exp ((1 / 100 : ℝ) * s)), mul_assoc, ← Real.exp_add]; congr 2; ring
        linarith only [hmul, hrew]
      linarith only [h1, h2, h3exp]
    refine le_trans (mul_le_mul_of_nonneg_right hMfac_le
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) ?_
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hsum_all_i (by positivity)) hfin
  · -- **Case II-B(ii): `exp (-2.4) < α ≤ 1 / 4` (`L_α < 2.4`).**
    have hLα_lt : L_α < 24 / 10 := by
      dsimp only [L_α]
      have h := Real.log_lt_log (Real.exp_pos _) hα_large
      rw [Real.log_exp] at h; linarith only [h]
    have hα_ge04 : (4 / 100 : ℝ) ≤ α := by
      have he24 : (4 / 100 : ℝ) ≤ Real.exp (-(24 / 10 : ℝ)) := by
        rw [Real.exp_neg, inv_eq_one_div]
        have hle : Real.exp (24 / 10 : ℝ) ≤ (272 / 100 : ℝ) ^ (3 : ℕ) := by
          have h1 : Real.exp (24 / 10 : ℝ) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
          have h2 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
          have h3 : (Real.exp 1) ^ (3 : ℕ) ≤ (272 / 100 : ℝ) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 3
          linarith only [h1, h2, h3]
        refine le_trans (by norm_num : (4 / 100 : ℝ) ≤ 1 / (272 / 100 : ℝ) ^ (3 : ℕ)) ?_
        exact one_div_le_one_div_of_le (Real.exp_pos _) hle
      linarith only [he24, hα_large]
    have hM_ge_04n : (4 / 100 : ℝ) * (n : ℝ) ≤ (M : ℝ) := by
      have := (le_div_iff₀ hn_pos).mp hα_ge04; linarith only [this]
    -- Bound each fiber `fibDE cls` uniformly by `exp (-(12 / 10000) * n)`!
    have hfib_ii_le : ∀ cls : Fin k → Fin 3,
        ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, ∏ j : Fin k,
            (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
              * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                  - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
          ≤ Real.exp (-(12 / 10000 : ℝ) * (n : ℝ)) := by
      intro cls
      set I₃ : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => cls j = 2)
      set r₃ : ℝ := (I₃.card : ℝ) / (k : ℝ)
      have hr₃_nn : 0 ≤ r₃ := by dsimp only [r₃]; positivity
      have hI3_card_s : (I₃.card : ℝ) * s = r₃ * (n : ℝ) := by
        dsimp only [r₃]; rw [hn_eq]; field_simp [ne_of_gt hk_pos]
      -- Step A: For EVERY `de ∈ fibDE cls`, pull out `exp (-(50 / 1000) * M + (4 / 10000) * n)` from `I₁ ∪ I₂ ∪ I₃`!
      let fCol12 : Fin k → ℕ → ℕ → ℝ := fun j dj ej =>
        if cls j = 0 then
          if colClass j ej = 0 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
            ((a'' j).choose dj : ℝ) * α ^ dj
              * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ))
              * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                  - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
          else 0
        else if cls j = 1 then
          if colClass j ej = 1 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
            ((a'' j).choose dj : ℝ) * α ^ dj * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ))
          else 0
        else 1
      have hde_le : ∀ de ∈ fibDE cls,
          ((M : ℝ) / Real.exp 1) ^ M * ∏ j : Fin k,
              (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
                * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                    - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
          ≤ Real.exp (-(M : ℝ) - (50 / 1000 : ℝ) * (M : ℝ) + (4 / 10000 : ℝ) * (n : ℝ))
              * ∏ j : Fin k, fCol12 j (de.1 j) (de.2 j) := by
        intro de hde
        rw [hterm_rewrite cls de hde]
        obtain ⟨hdeV, hcls_eq⟩ := Finset.mem_filter.mp hde
        obtain ⟨hmem_pi, _, heM, htame, hl2_b⟩ := Finset.mem_filter.mp hdeV
        set b : Fin k → ℝ := fun j => ((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
        -- 1. Bound the `I₃` product using `hI3_pt`, `subregion_IIB_ii_col_margin`, `subregion_IIB_profile_cs_sum`, and `subregion_IIB_amgm_045`:
        have hI3_prod :
            ∏ j ∈ I₃,
              (((a'' j).choose (de.1 j) : ℝ) * ((M : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
                * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
            ≤ Real.exp (-(50 / 1000 : ℝ) * (∑ j ∈ I₃, (de.2 j : ℝ)) + (4 / 10000 : ℝ) * (n : ℝ)) := by
          have hpt3 : ∀ j ∈ I₃,
              ((a'' j).choose (de.1 j) : ℝ) * ((M : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
                * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
              ≤ Real.exp (-(98 / 1000 : ℝ) * s + (q_M * max (s - b j) 0 / 2) * (de.2 j : ℝ)
                  + max (b j - (a j : ℝ)) 0 * L_α) := by
            intro j hj
            have hcj : colClass j (de.2 j) = 2 := (congrFun hcls_eq j).trans (Finset.mem_filter.mp hj).2
            have hin3 : inI3 j (de.2 j) := by
              by_contra hno; dsimp only [colClass] at hcj
              by_cases h1 : inI1 j (de.2 j)
              · simp only [h1, ↓reduceIte] at hcj; exact absurd hcj (by decide)
              · simp only [h1, hno, ↓reduceIte] at hcj; exact absurd hcj (by decide)
            have hdj_le : de.1 j ≤ a'' j :=
              Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hmem_pi).1 j))
            obtain ⟨hγ_lo, hγ_hi, hbd⟩ := hI3_pt j (de.1 j) (de.2 j) hdj_le (htame j) hin3
            refine le_trans hbd (Real.exp_le_exp.mpr ?_)
            have hmarg := subregion_IIB_ii_col_margin hγ_lo hγ_hi hα_pos hα_hi
            nlinarith only [hmarg, hs_pos]
          refine le_trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) hpt3) ?_
          rw [← Real.exp_sum]
          refine Real.exp_le_exp.mpr ?_
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              show (I₃.card : ℝ) * (-(98 / 1000 : ℝ) * s) = -(98 / 1000 : ℝ) * ((I₃.card : ℝ) * s) by ring,
              hI3_card_s]
          -- Cauchy–Schwarz on `b_j` via `subregion_IIB_profile_cs_sum` + `subregion_IIB_amgm_045`:
          have hcs_b : ∑ j ∈ I₃, (q_M * max (s - b j) 0 / 2) * (de.2 j : ℝ)
              ≤ (1001 / 1000 : ℝ) * (n : ℝ) * Real.sqrt (q_M / 2 * r₃) := by
            have he_le : ∀ j ∈ I₃, (de.2 j : ℝ) ≤ (1001 / 1000 : ℝ) * s := fun j _ => by
              have hle : de.2 j ≤ s_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hmem_pi).2 j))
              have hR : (de.2 j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hle
              linarith only [hR, hsmax_le, htcap_s]
            have hl2' : ∑ j : Fin k, (s - b j) ^ 2 ≤ 2 * (k : ℝ) / q_M := by
              have heq : ∀ j : Fin k, (s - b j) ^ 2 = (b j - s) ^ 2 := fun j => by ring
              simp_rw [heq]; exact hl2_b
            have hcs := subregion_IIB_profile_cs_sum hq_pos (by positivity) b (fun j => (de.2 j : ℝ)) I₃ he_le hl2'
            refine le_trans hcs (le_of_eq ?_)
            have h1 : (I₃.card : ℝ) * (2 * (k : ℝ) / q_M) = (2 * (k : ℝ) / q_M) ^ 2 * (q_M / 2 * r₃) := by
              dsimp only [r₃]; field_simp [ne_of_gt hk_pos, ne_of_gt hq_pos]
            rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hn_eq]
            field_simp [ne_of_gt hq_pos]
          have hamgm := subregion_IIB_amgm_045 hr₃_nn hq_pos.le hn_pos.le
          have hM3_ub : ∑ j ∈ I₃, (de.2 j : ℝ) ≤ (1001 / 1000 : ℝ) * (r₃ * (n : ℝ)) := by
            rw [← hI3_card_s]
            calc
              ∑ j ∈ I₃, (de.2 j : ℝ) ≤ ∑ _j ∈ I₃, ((1001 / 1000 : ℝ) * s) := Finset.sum_le_sum fun j _ => by
                have hle : de.2 j ≤ s_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hmem_pi).2 j))
                have hR : (de.2 j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hle
                linarith only [hR, hsmax_le, htcap_s]
              _ = (I₃.card : ℝ) * ((1001 / 1000 : ℝ) * s) := by simp
              _ = (1001 / 1000 : ℝ) * ((I₃.card : ℝ) * s) := by ring
          have hq_n_sm : (1001 / 1000 : ℝ) * (q_M / (360 / 1000 : ℝ) * (n : ℝ)) ≤ (3 / 10000 : ℝ) * (n : ℝ) := by
            nlinarith only [hq_sm, hn_pos]
          -- Cauchy–Schwarz on `max (b j - a j) 0 * L_α ≤ (1 / 10000) * n`:
          have hcs_ba : ∑ j ∈ I₃, max (b j - (a j : ℝ)) 0 * L_α ≤ (1 / 10000 : ℝ) * (n : ℝ) := by
            have h1 : ∀ j ∈ I₃, max (b j - (a j : ℝ)) 0 ≤ |b j - s| + |(a j : ℝ) - s| := fun j _ => by
              have hle1 : b j - (a j : ℝ) ≤ |b j - s| + |(a j : ℝ) - s| := by
                have ha := (abs_le.mp (le_refl |(a j : ℝ) - s|)).1
                have hb := (abs_le.mp (le_refl |b j - s|)).2
                linarith only [ha, hb]
              exact max_le hle1 (add_nonneg (abs_nonneg _) (abs_nonneg _))
            have hsum_abs : ∀ f : Fin k → ℝ, (∑ j : Fin k, (f j - s) ^ 2) ≤ 2 * (k : ℝ) / q_M →
                ∑ j : Fin k, |f j - s| ≤ (k : ℝ) * Real.sqrt (2 / q_M) := fun f hf => by
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) (fun _ => (1 : ℝ)) (fun j => |f j - s|)
              simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at hcs
              have hsq : (∑ j : Fin k, |f j - s|) ^ 2 ≤ ((k : ℝ) * Real.sqrt (2 / q_M)) ^ 2 := by
                calc
                  (∑ j : Fin k, |f j - s|) ^ 2 ≤ (k : ℝ) * (2 * (k : ℝ) / q_M) :=
                    le_trans hcs (mul_le_mul_of_nonneg_left hf hk_pos.le)
                  _ = ((k : ℝ) * Real.sqrt (2 / q_M)) ^ 2 := by
                    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
              have hnn1 : 0 ≤ ∑ j : Fin k, |f j - s| := Finset.sum_nonneg fun _ _ => abs_nonneg _
              have hnn2 : 0 ≤ (k : ℝ) * Real.sqrt (2 / q_M) := mul_nonneg hk_pos.le (Real.sqrt_nonneg _)
              nlinarith only [hsq, hnn1, hnn2]
            have hsum_I3 : ∑ j ∈ I₃, max (b j - (a j : ℝ)) 0 ≤ 2 * (k : ℝ) * Real.sqrt (2 / q_M) := by
              calc
                ∑ j ∈ I₃, max (b j - (a j : ℝ)) 0 ≤ ∑ j ∈ I₃, (|b j - s| + |(a j : ℝ) - s|) := Finset.sum_le_sum h1
                _ ≤ ∑ j : Fin k, (|b j - s| + |(a j : ℝ) - s|) :=
                      Finset.sum_le_univ_sum_of_nonneg fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
                _ = (∑ j : Fin k, |b j - s|) + (∑ j : Fin k, |(a j : ℝ) - s|) := Finset.sum_add_distrib
                _ ≤ (k : ℝ) * Real.sqrt (2 / q_M) + (k : ℝ) * Real.sqrt (2 / q_M) :=
                      add_le_add (hsum_abs b hl2_b) (hsum_abs (fun j => (a j : ℝ)) ha_l2)
                _ = 2 * (k : ℝ) * Real.sqrt (2 / q_M) := by ring
            rw [← Finset.sum_mul]
            have hmul := mul_le_mul hsum_I3 hLα_lt.le hLα_pos.le (by positivity)
            -- Show `2 * k * √(2 / q_M) * 2.4 ≤ (1 / 10000) * (k * s)` via `s * √q_M ≥ 10^6`:
            have hs_sq_q : (10 : ℝ) ^ 6 ≤ s * Real.sqrt q_M := by
              rw [← Real.sqrt_sq hs_pos.le, ← Real.sqrt_mul (sq_nonneg s)]
              rw [Real.le_sqrt (by norm_num) (by positivity)]
              have hqs_ge : (10 : ℝ) ^ 9 ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1, hlogk_big]
              have hrew : s ^ 2 * q_M = s * (q_M * s) := by ring
              rw [hrew]; nlinarith only [hs_ge, hqs_ge]
            have hsqrt_le : Real.sqrt (2 / q_M) ≤ 2 * s / (10 : ℝ) ^ 6 := by
              rw [Real.sqrt_div (by norm_num), div_le_div_iff₀ (Real.sqrt_pos.mpr hq_pos) (by positivity)]
              have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              nlinarith only [hsq2, hs_sq_q]
            have h2 := mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ 2 * (k : ℝ) by positivity)
            have h3 := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 24 / 10)
            rw [hn_eq]; nlinarith only [hmul, h3, hk_pos, hs_pos]
          have hpart_amgm : -(46 / 1000 : ℝ) * r₃ * (n : ℝ) + (1001 / 1000 : ℝ) * (n : ℝ) * Real.sqrt (q_M / 2 * r₃)
              ≤ (3 / 10000 : ℝ) * (n : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hamgm (by norm_num : (0 : ℝ) ≤ 1001 / 1000)
            have hrn_nn : 0 ≤ r₃ * (n : ℝ) := mul_nonneg hr₃_nn hn_pos.le
            nlinarith only [h1, hq_n_sm, hrn_nn]
          nlinarith only [hcs_b, hpart_amgm, hM3_ub, hcs_ba, hr₃_nn, hn_pos]
        -- 2. Split the full product over `Fin k` into `I₃` and `Finset.univ \ I₃`:
        have hsplit_prod :
            ∏ j : Fin k,
              (if cls j = 2 then
                ((a'' j).choose (de.1 j) : ℝ) * ((M : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                  * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
                  * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
              else
                ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j) * ((n : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                  * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
            = (∏ j ∈ I₃, (((a'' j).choose (de.1 j) : ℝ) * ((M : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
                * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))))
              * ∏ j ∈ Finset.univ \ I₃,
                  (((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j) * ((n : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                    * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) := by
          have hu : I₃ ∪ (Finset.univ \ I₃) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I₃)
          conv_lhs => rw [← hu]
          rw [Finset.prod_union (Finset.disjoint_sdiff (s := I₃) (t := Finset.univ))]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => by simp only [(Finset.mem_filter.mp hj).2, ↓reduceIte]
          · refine Finset.prod_congr rfl fun j hj => by
              have hne : cls j ≠ 2 := fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp only [hne, ↓reduceIte]
        -- 3. Bound `∏_{j ∉ I₃}` by `exp (-(50 / 1000) * ∑_{j ∉ I₃} de.2 j) * ∏ j, fCol12 j (de.1 j) (de.2 j)`:
        have hI12_prod :
            ∏ j ∈ Finset.univ \ I₃,
                (((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j) * ((n : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                  * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
            ≤ Real.exp (-(50 / 1000 : ℝ) * (∑ j ∈ Finset.univ \ I₃, (de.2 j : ℝ)))
                * ∏ j : Fin k, fCol12 j (de.1 j) (de.2 j) := by
          have h12_eq : ∏ j : Fin k, fCol12 j (de.1 j) (de.2 j) = ∏ j ∈ Finset.univ \ I₃, fCol12 j (de.1 j) (de.2 j) := by
            have hu : I₃ ∪ (Finset.univ \ I₃) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I₃)
            conv_lhs => rw [← hu]
            rw [Finset.prod_union (Finset.disjoint_sdiff (s := I₃) (t := Finset.univ))]
            have h1 : ∏ j ∈ I₃, fCol12 j (de.1 j) (de.2 j) = 1 :=
              Finset.prod_eq_one fun j hj => by
                have h2 := (Finset.mem_filter.mp hj).2
                dsimp only [fCol12]; rw [h2]; simp
            rw [h1, one_mul]
          rw [h12_eq, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
          have hne2 : cls j ≠ 2 := fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hcj : colClass j (de.2 j) = cls j := congrFun hcls_eq j
          have hcls3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          rcases hcls3 (cls j) with h0 | h1' | h2'
          · -- `cls j = 0`: split `n^(de.2 j)` via `hI1_split_const`!
            have hsplit_n : (n : ℝ) ^ (de.2 j)
                = (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j) * ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ (de.2 j) := by
              rw [← mul_pow]; congr 1
              have h1 : (k : ℝ) ^ (12 / 100 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) = (k : ℝ) := by
                rw [← Real.rpow_add hk_pos]; norm_num
              calc (n : ℝ) = (k : ℝ) * s := hn_eq
                _ = s * ((k : ℝ) ^ (12 / 100 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) := by rw [h1]; ring
                _ = s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ) * ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) := by
                      field_simp [ne_of_gt hM_pos]
            have hpow_dec : (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j)
                ≤ Real.exp (-(50 / 1000 : ℝ) * (de.2 j : ℝ)) := by
              calc
                (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j)
                    ≤ ((k : ℝ) ^ (-(2 / 100 : ℝ))) ^ (de.2 j) := pow_le_pow_left₀ (by positivity) hI1_split_const _
                _ = Real.exp (-(2 / 100 : ℝ) * (de.2 j : ℝ) * Real.log (k : ℝ)) := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, Real.rpow_def_of_pos hk_pos]; congr 1; ring
                _ ≤ Real.exp (-(50 / 1000 : ℝ) * (de.2 j : ℝ)) := by
                      refine Real.exp_le_exp.mpr ?_
                      have he_nn : (0 : ℝ) ≤ (de.2 j : ℝ) := Nat.cast_nonneg _
                      nlinarith only [hlogk_big, he_nn]
            dsimp only [fCol12]
            simp only [h0, ↓reduceIte, hcj, htame j, and_self]
            rw [hsplit_n]
            have hmul := mul_le_mul_of_nonneg_right hpow_dec (show 0 ≤ ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j)
              * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
              * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) by positivity)
            dsimp only [b] at hmul ⊢; linarith only [hmul,
              show ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j)
                  * ((s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j) * ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                  * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ) - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                = (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j)
                  * (((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j)
                    * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                    * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ) - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) by ring]
          · -- `cls j = 1`: use `hI2_pt` (`≤ exp (-0.002 * s * log k) ≤ exp (-0.05 * de.2 j) * exp (-0.0015 * s * log k)`)!
            have hpt2 := hI2_pt j (de.1 j) (de.2 j) (htame j) (hcj.trans h1')
            have hdec2 : Real.exp (-(2 / 1000 : ℝ) * s * Real.log (k : ℝ))
                ≤ Real.exp (-(50 / 1000 : ℝ) * (de.2 j : ℝ)) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
              have hle : de.2 j ≤ s_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hmem_pi).2 j))
              have hR : (de.2 j : ℝ) ≤ 2 * s := by
                have : (de.2 j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hle
                linarith only [this, hsmax_le, htcap_s]
              nlinarith only [hR, hlogk_big, hs_pos]
            dsimp only [fCol12]
            simp only [h1', show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, hcj, htame j, and_self]
            have h1 := mul_le_mul_of_nonneg_left (le_trans hpt2 hdec2) (show 0 ≤ ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j) by positivity)
            dsimp only [b]; linarith only [h1,
              show ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j) * ((n : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                  * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ) - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                = ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j)
                  * (((n : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                    * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ) - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) by ring,
              show ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j)
                  * (Real.exp (-(50 / 1000 : ℝ) * (de.2 j : ℝ)) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ)))
                = Real.exp (-(50 / 1000 : ℝ) * (de.2 j : ℝ))
                  * (((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ))) by ring]
          · exact False.elim (hne2 h2')
        -- 4. Combine `hI3_prod` and `hI12_prod` (`∑_{I₃} + ∑_{univ \ I₃} = M`)!
        rw [hsplit_prod]
        have hcomb := mul_le_mul hI3_prod hI12_prod (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
        have hsumM : (∑ j ∈ I₃, (de.2 j : ℝ)) + (∑ j ∈ Finset.univ \ I₃, (de.2 j : ℝ)) = (M : ℝ) := by
          have hu : I₃ ∪ (Finset.univ \ I₃) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I₃)
          rw [← Finset.sum_union (Finset.disjoint_sdiff (s := I₃) (t := Finset.univ)), hu]
          exact_mod_cast heM
        refine le_trans (mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le) (le_of_eq ?_)
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; linarith only [hsumM]
      -- Step B: Sum `hde_le` over `de ∈ fibDE cls` and factor `∏ j, ∑ dj, ∑ ej, fCol12 j dj ej`!
      rw [Finset.mul_sum]
      have hsub : fibDE cls ⊆ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
          Fintype.piFinset (fun j => Finset.range (s_max + 1)) :=
        Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsum1 : ∑ de ∈ fibDE cls, ((M : ℝ) / Real.exp 1) ^ M * ∏ j : Fin k,
            (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
              * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                  - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
          ≤ Real.exp (-(M : ℝ) - (50 / 1000 : ℝ) * (M : ℝ) + (4 / 10000 : ℝ) * (n : ℝ))
              * ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol12 j dj ej := by
        have hpi : ∑ de ∈ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun j => Finset.range (s_max + 1)), ∏ j : Fin k, fCol12 j (de.1 j) (de.2 j)
            = ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol12 j dj ej := by
          have h1 : ∀ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol12 j dj ej
              = ∑ p ∈ Finset.range (a'' j + 1) ×ˢ Finset.range (s_max + 1), fCol12 j p.1 p.2 := fun j =>
            (Finset.sum_product _ _ (fun p => fCol12 j p.1 p.2)).symm
          simp_rw [h1]; rw [prod_sum_eq_sum_piFinset]
          refine (Finset.sum_nbij (fun g => (fun j => (g j).1, fun j => (g j).2)) ?_ ?_ ?_ ?_).symm
          · intro g hg; have hg' := Fintype.mem_piFinset.mp hg
            exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (hg' j)).1,
              Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (hg' j)).2⟩
          · intro g₁ _ g₂ _ heq; funext j
            exact Prod.ext (congrFun (congrArg Prod.fst heq) j) (congrFun (congrArg Prod.snd heq) j)
          · intro de hde; obtain ⟨hd, he⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hde)
            exact ⟨fun j => (de.1 j, de.2 j), Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j =>
              Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hd j, Fintype.mem_piFinset.mp he j⟩), rfl⟩
          · intro _ _; rfl
        rw [← hpi, Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum hde_le)
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun de _ _ =>
            mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => by dsimp only [fCol12]; split_ifs <;> positivity))
      -- Bound each column sum of `fCol12`:
      have hcol12 : ∀ j : Fin k,
          ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol12 j dj ej
            ≤ Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) + (1 / 10000 : ℝ) * s) := by
        intro j
        have hcnt : ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) ≤ Real.exp ((1 / 10000 : ℝ) * s) := by
          have h1 : ((s_max + 1 : ℕ) : ℝ) ≤ 2 * s := by push_cast; linarith only [hsmax_le, htcap_s, hs_ge]
          have h2 : ((a'' j + 1 : ℕ) : ℝ) ≤ 2 * s := by
            have : a'' j ≤ s_max := le_trans (Nat.sub_le (a j) (H_out j)) (ha_le_smax j)
            have hR : ((a'' j + 1 : ℕ) : ℝ) ≤ ((s_max + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ this
            linarith only [hR, h1]
          have h3 : ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) ≤ 4 * s ^ 2 := by
            have hnn : (0 : ℝ) ≤ ((a'' j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith only [h1, h2, hnn, hs_pos]
          have h4 : 4 * s ^ 2 ≤ Real.exp ((1 / 10000 : ℝ) * s) := by
            have hlog_4s2 : Real.log (4 * s ^ 2) ≤ (1 / 10000 : ℝ) * s := by
              rw [Real.log_mul (by norm_num) (ne_of_gt (pow_pos hs_pos 2)), Real.log_pow]; push_cast
              have hlog4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
              have hlogs : Real.log s ≤ (1 / 30000 : ℝ) * s + 15 := by
                have h1' := Real.log_le_sub_one_of_pos (show 0 < s / 30000 by positivity)
                rw [Real.log_div (ne_of_gt hs_pos) (by norm_num)] at h1'
                have hlog30 : Real.log 30000 ≤ 15 := by
                  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                  have h215 : (2 : ℝ) ^ (15 : ℕ) ≤ (Real.exp 1) ^ (15 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 15
                  rw [← Real.exp_natCast_mul] at h215; norm_num at h215
                  have h := Real.log_le_log (by norm_num) (le_trans (by norm_num : (30000 : ℝ) ≤ 32768) h215)
                  rwa [Real.log_exp] at h
                linarith only [h1', hlog30]
              linarith only [hlog4, hlogs, hs_ge]
            have hexp := Real.exp_le_exp.mpr hlog_4s2
            rwa [Real.exp_log (by positivity)] at hexp
          linarith only [h3, h4]
        have hcls3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
        rcases hcls3 (cls j) with h0 | h1' | h2'
        · dsimp only [fCol12]; simp only [h0, ↓reduceIte]
          exact le_trans (hI1_col_sum j) (Real.exp_le_exp.mpr (by linarith only [hs_pos]))
        · dsimp only [fCol12]; simp only [h1', show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
          have hα_sum : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj ≤ Real.exp ((a j : ℝ) * α) := by
            have hbin : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj = (1 + α) ^ (a'' j) := by
              have h' := add_pow α 1 (a'' j); rw [add_comm] at h'; rw [h']
              exact Finset.sum_congr rfl fun _ _ => by rw [one_pow, mul_one, mul_comm]
            rw [hbin]
            calc (1 + α) ^ (a'' j) ≤ (Real.exp α) ^ (a'' j) :=
                  pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp α]) _
              _ = Real.exp ((a'' j : ℝ) * α) := (Real.exp_natCast_mul (a'' j) α).symm
              _ ≤ Real.exp ((a j : ℝ) * α) :=
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (a j) (H_out j)) hα_pos.le)
          have h1 : ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
                (if colClass j ej = 1 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
                  ((a'' j).choose dj : ℝ) * α ^ dj * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ)) else 0)
              ≤ (∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj)
                  * (((s_max + 1 : ℕ) : ℝ) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun dj _ => ?_
            refine le_trans (Finset.sum_le_sum fun ej _ => by
              split_ifs
              · exact le_rfl
              · positivity) (le_of_eq (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))
          have h2 : ((s_max + 1 : ℕ) : ℝ) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ)) ≤ 1 := by
            have hsm : ((s_max + 1 : ℕ) : ℝ) ≤ 2 * s := by push_cast; linarith only [hsmax_le, htcap_s, hs_ge]
            have hle : 2 * s ≤ Real.exp ((15 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
              have : 2 * s ≤ 1 + (15 / 10000 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hlogk_big, hs_pos]
              linarith only [this, Real.add_one_le_exp ((15 / 10000 : ℝ) * s * Real.log (k : ℝ))]
            rw [neg_mul, neg_mul, Real.exp_neg, inv_eq_one_div, mul_one_div, div_le_one (Real.exp_pos _)]
            linarith only [hsm, hle]
          refine le_trans h1 (le_trans (mul_le_mul hα_sum h2 (by positivity) (Real.exp_pos _).le) ?_)
          rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith only [show 0 ≤ (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) by positivity, hs_pos])
        · dsimp only [fCol12]; simp only [h2', show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
            ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          refine le_trans hcnt (Real.exp_le_exp.mpr ?_)
          have hnn : 0 ≤ (a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) := by positivity
          linarith only [hnn]
      refine le_trans hsum1 ?_
      have hprod12 : ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol12 j dj ej
          ≤ Real.exp ((M : ℝ) + (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ)) + (1 / 10000 : ℝ) * (n : ℝ)) := by
        refine le_trans (Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [fCol12]; split_ifs <;> positivity) (fun j _ => hcol12 j)) ?_
        rw [← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        have haR : ∑ j : Fin k, (a j : ℝ) = (n : ℝ) := by exact_mod_cast ha_sum
        have hnα : (n : ℝ) * α = (M : ℝ) := by dsimp only [α]; field_simp [ne_of_gt hn_pos]
        have hkM : (k : ℝ) * ((M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) = (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one (k : ℝ)]
          rw [mul_comm (M : ℝ), ← mul_assoc, ← Real.rpow_add hk_pos]; ring_nf
        have hks : (k : ℝ) * ((1 / 10000 : ℝ) * s) = (1 / 10000 : ℝ) * (n : ℝ) := by rw [hn_eq]; ring
        rw [haR, hnα, hkM, hks]
      refine le_trans (mul_le_mul_of_nonneg_left hprod12 (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hMk : (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ (3 / 10000 : ℝ) * (n : ℝ) := by
        nlinarith only [hM_hi, hk_015, hn_pos]
      nlinarith only [hM_ge_04n, hMk]
    -- Sum `hfib_ii_le` over ALL `3^k` partitions `cls : Fin k → Fin 3` and multiply by `e * M`!
    have hsum_all_ii : ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ validDE, ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
        ≤ (3 : ℝ) ^ k * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := validDE) (t := (Finset.univ : Finset (Fin k → Fin 3)))
        (g := fun de j => colClass j (de.2 j)) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      calc
        ∑ cls : Fin k → Fin 3, ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, _
            ≤ ∑ _cls : Fin k → Fin 3, Real.exp (-(12 / 10000 : ℝ) * (n : ℝ)) :=
              Finset.sum_le_sum fun cls _ => hfib_ii_le cls
        _ = (3 : ℝ) ^ k * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
              push_cast; rfl
    have hfin_ii : Real.exp 1 * (M : ℝ) * ((3 : ℝ) ^ k * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ))) ≤ 1 / (n : ℝ) := by
      have h3k : (3 : ℝ) ^ k ≤ Real.exp ((1 / 10000 : ℝ) * (n : ℝ)) := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith only [h2, hsq]
        calc (3 : ℝ) ^ k ≤ (Real.exp 2) ^ k := pow_le_pow_left₀ (by norm_num) h3e k
          _ = Real.exp (2 * (k : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
          _ ≤ Real.exp ((1 / 10000 : ℝ) * (n : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_; rw [hn_eq]; nlinarith only [hs_ge, hk_pos]
      have heMn : Real.exp 1 * (M : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h1 : Real.exp 1 * (M : ℝ) ≤ 3 * ((n : ℝ) / 4) := mul_le_mul he3 hM_hi hM_pos.le (by norm_num)
        nlinarith only [h1, hn_pos]
      have hn2_exp : (n : ℝ) ^ 2 ≤ Real.exp ((1 / 10000 : ℝ) * (n : ℝ)) := by
        have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (1 / 10000 : ℝ) * (n : ℝ) by positivity) 4
        have ht3 := Finset.single_le_sum (f := fun i => ((1 / 10000 : ℝ) * (n : ℝ)) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) (show 3 ∈ Finset.range 4 by simp)
        have h3ge : (n : ℝ) ^ 2 ≤ ((1 / 10000 : ℝ) * (n : ℝ)) ^ 3 / ((3 : ℕ).factorial : ℝ) := by
          have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
          rw [hfac, le_div_iff₀ (by norm_num)]
          have hrew : ((1 / 10000 : ℝ) * (n : ℝ)) ^ 3 = (1 / (10 : ℝ) ^ 12) * (n : ℝ) * (n : ℝ) ^ 2 := by ring
          have hn_big : (10 : ℝ) ^ 94 ≤ (n : ℝ) := le_trans hk_ge10 (by exact_mod_cast hkn)
          rw [hrew]; nlinarith only [hn_big, sq_nonneg (n : ℝ)]
        linarith only [hsum, ht3, h3ge]
      rw [le_div_iff₀ hn_pos]
      have h1 : Real.exp 1 * (M : ℝ) * ((3 : ℝ) ^ k * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ))) * (n : ℝ)
          ≤ (n : ℝ) ^ 2 * (Real.exp ((1 / 10000 : ℝ) * (n : ℝ)) * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ))) := by
        have hmul := mul_le_mul heMn (mul_le_mul_of_nonneg_right h3k (Real.exp_pos (-(12 / 10000 : ℝ) * (n : ℝ))).le) (by positivity) (by positivity)
        linarith only [hmul, show Real.exp 1 * (M : ℝ) * ((3 : ℝ) ^ k * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ))) * (n : ℝ)
          = (Real.exp 1 * (M : ℝ) * (n : ℝ)) * ((3 : ℝ) ^ k * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ))) by ring]
      have h2 : (n : ℝ) ^ 2 * (Real.exp ((1 / 10000 : ℝ) * (n : ℝ)) * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ)))
          ≤ Real.exp (-(10 / 10000 : ℝ) * (n : ℝ)) := by
        refine le_trans (mul_le_mul_of_nonneg_right hn2_exp (by positivity)) (le_of_eq ?_)
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(10 / 10000 : ℝ) * (n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hn_pos])
      linarith only [h1, h2, h3]
    refine le_trans (mul_le_mul_of_nonneg_right hMfac_le
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) ?_
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hsum_all_ii (by positivity)) hfin_ii

set_option maxHeartbeats 1000000 in
/-- **Deterministic Single-Scale Oriented Region II Sum Bound (`≤ 4 * exp (3001 * s)`):**
Combines `card_coloring_of_Hde_le`, `regionII_col_energy_ge`, `regionII_H_off_sum_le`,
`regionII_fixedH_subregion_IIA_le`, and `regionII_fixedH_subregion_IIB_le` for any tame `σ`. -/
theorem regionII_oriented_sum_single {n M k : ℕ} {ε t_cap L2_cap : ℝ}
    (hε0 : 0 < ε) (_hε2 : ε < 2)
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (_hM_lt : M < n.choose 2)
    (hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ))
    (hlogn10 : (10 : ℝ) ^ 10 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hp_lo : (n : ℝ) ^ (-(155 / 1000 : ℝ)) ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hp_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hqs_close : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (hqtcap_gap : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * t_cap / 2 ≤ 1 - ε / 64)
    (htcap_nn : 0 ≤ t_cap)
    (hL2_def : L2_cap = 2 * (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))))
    (σ : Fin n → Fin k) (hσ : σ ∈ tameColorings n k t_cap L2_cap) :
    ∑ τ ∈ (tameColorings n k t_cap L2_cap).filter (isOptimalOriented (1 / 4 : ℝ) σ),
        gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
          / gnmProb n M (fun G => isProperMap G σ)
      ≤ 4 * Real.exp (3001 * ((n : ℝ) / (k : ℝ))) := by
  set N := n.choose 2
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set A := tameColorings n k t_cap L2_cap
  set a : Fin k → ℕ := fun i => (colorClassFinset σ i).card
  set r₁ : ℕ := max 500 (Nat.ceil (s / (Real.log (k : ℝ)) ^ 2))
  set s_max : ℕ := Nat.floor (s + t_cap)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn10]
  have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (hrpow_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn10]
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_big]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hp_2 : p_M ≤ 2 / Real.log (n : ℝ) :=
    le_trans hp_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hp_sm : p_M ≤ 2 / (10 : ℝ) ^ 10 :=
    le_trans hp_2 (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn10)
  have hqM_ge_p : p_M ≤ q_M := by
    dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hp_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le (lt_of_lt_of_le (hrpow_pos _) hp_lo) hqM_ge_p
  have hqM_le_2p : q_M ≤ p_M + p_M ^ 2 := by
    dsimp only [q_M]
    have h := le_log_one_sub_quad (show 0 ≤ p_M by dsimp only [p_M]; positivity) (by linarith only [hp_sm])
    linarith only [h]
  have hqM_sm : q_M ≤ 3 / (10 : ℝ) ^ 10 := by
    have hp_nn : 0 ≤ p_M := by dsimp only [p_M]; positivity
    nlinarith only [hqM_le_2p, hp_sm, hp_nn]
  have hqM_logn : q_M * Real.log (n : ℝ) ≤ 21 / 10 := by
    have h1 : p_M * Real.log (n : ℝ) ≤ 2 := (le_div_iff₀ hlogn_pos).mp hp_2
    have hmul := mul_le_mul_of_nonneg_right hqM_le_2p hlogn_pos.le
    have hp_nn : 0 ≤ p_M := by dsimp only [p_M]; positivity
    nlinarith only [hmul, h1, hp_sm, hp_nn]
  -- Core scale bounds on `s`, `t_cap`, `r₁`, `s_max`, and `k^{-0.015}`:
  have hs_ge_log2 : (79 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have h1 : (167 / 100 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by
      dsimp only [q_M, p_M, s] at hqs_close ⊢
      linarith only [(abs_le.mp hqs_close).1, hlogk_ge, hlogn10]
    have hq_ub : q_M ≤ (21 / 10 : ℝ) / Real.log (n : ℝ) := (le_div_iff₀ hlogn_pos).mpr hqM_logn
    have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
    have h2 : q_M * s ≤ (21 / 10 : ℝ) / Real.log (n : ℝ) * s := mul_le_mul_of_nonneg_right hq_ub hs_nn
    have h3 : (167 / 100 : ℝ) * Real.log (n : ℝ) ≤ (21 / 10 : ℝ) * s / Real.log (n : ℝ) := by
      linarith only [h1, h2, show (21 / 10 : ℝ) / Real.log (n : ℝ) * s = (21 / 10 : ℝ) * s / Real.log (n : ℝ) by ring]
    have h4 := (le_div_iff₀ hlogn_pos).mp h3
    nlinarith only [h4]
  have hs_ge7 : (10 : ℝ) ^ 7 ≤ s := by nlinarith only [hs_ge_log2, hlogn10]
  have hs_ge : (10 : ℝ) ^ 6 ≤ s := by linarith only [hs_ge7]
  have hs_pos : 0 < s := by linarith only [hs_ge]
  have hlogk_s : Real.log (k : ℝ) ≤ s / 1000 := by nlinarith only [hs_ge_log2, hlogk_le, hlogn10]
  have hqtcap_le2 : q_M * t_cap ≤ 2 := by linarith only [hqtcap_gap, hε0]
  have htcap_s : t_cap ≤ s / 10000 := by
    have hqs_ge : Real.log (k : ℝ) ≤ q_M * s := by
      dsimp only [q_M, p_M, s] at hqs_close ⊢; linarith only [(abs_le.mp hqs_close).1, hlogk_big]
    exact (mul_le_mul_iff_right₀ hqM_pos).mp (by nlinarith only [hqtcap_le2, hqs_ge, hlogk_big])
  have hr1_ge500 : 500 ≤ r₁ := le_max_left _ _
  have hr1_ub : (r₁ : ℝ) ≤ max (500 : ℝ) (s / (Real.log (k : ℝ)) ^ 2 + 1) := by
    dsimp only [r₁]; push_cast
    exact max_le_max_left _ (Nat.ceil_lt_add_one (by positivity)).le
  have hr1_s : (r₁ : ℝ) ≤ s / 10000 := by
    have h1 : (500 : ℝ) ≤ s / 10000 := by linarith only [hs_ge7]
    have h2 : s / (Real.log (k : ℝ)) ^ 2 + 1 ≤ s / 10000 := by
      have hlog2 : (10 : ℝ) ^ 6 ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith only [hlogk_big]
      have hdiv : s / (Real.log (k : ℝ)) ^ 2 ≤ s / (10 : ℝ) ^ 6 :=
        div_le_div_of_nonneg_left hs_pos.le (by positivity) hlog2
      linarith only [hdiv, hs_ge]
    exact le_trans hr1_ub (max_le h1 h2)
  have hqr1_le : q_M * (r₁ : ℝ) ≤ 1 / 1000 := by
    have h1 : q_M * 500 ≤ 1 / 1000 := by linarith only [hqM_sm]
    have h2 : q_M * (s / (Real.log (k : ℝ)) ^ 2 + 1) ≤ 1 / 1000 := by
      have hqs_ub : q_M * s ≤ 3 * Real.log (k : ℝ) := by linarith only [(abs_le.mp hqs_close).2, hlogk_big]
      have hdiv : q_M * s / (Real.log (k : ℝ)) ^ 2 ≤ 3 / Real.log (k : ℝ) := by
        have h := div_le_div_of_nonneg_right hqs_ub (sq_nonneg (Real.log (k : ℝ)))
        have hrw : 3 * Real.log (k : ℝ) / (Real.log (k : ℝ)) ^ 2 = 3 / Real.log (k : ℝ) := by
          field_simp [ne_of_gt hlogk_pos]
        linarith only [h, hrw]
      have h3log : 3 / Real.log (k : ℝ) ≤ 1 / 2000 := by
        rw [div_le_iff₀ hlogk_pos]; linarith only [hlogk_big]
      have hrew : q_M * (s / (Real.log (k : ℝ)) ^ 2 + 1) = q_M * s / (Real.log (k : ℝ)) ^ 2 + q_M := by ring
      linarith only [hrew, hdiv, h3log, hqM_sm]
    have hmax := mul_le_mul_of_nonneg_left hr1_ub hqM_pos.le
    rcases max_cases (500 : ℝ) (s / (Real.log (k : ℝ)) ^ 2 + 1) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at hmax; linarith only [hmax, h1]
    · rw [hm] at hmax; linarith only [hmax, h2]
  have hsmax_le : (s_max : ℝ) ≤ s + t_cap := Nat.floor_le (by linarith only [hs_pos, htcap_nn])
  have hsmax_ge : s ≤ ((s_max + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.lt_floor_add_one (s + t_cap), htcap_nn]
  have ha_tame : ∀ j : Fin k, |(a j : ℝ) - s| ≤ t_cap := (Finset.mem_filter.mp hσ).2.1
  have ha_l2 : ∑ j : Fin k, ((a j : ℝ) - s) ^ 2 ≤ 2 * (k : ℝ) / q_M := by
    rw [← hL2_def]; exact (Finset.mem_filter.mp hσ).2.2
  have ha_le_smax : ∀ j : Fin k, a j ≤ s_max := fun j =>
    Nat.le_floor (by linarith only [(abs_le.mp (ha_tame j)).2])
  have hk_neg_bound : ∀ α : ℝ, 0 < α → (k : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-(84 / 100 : ℝ) * α) := fun α hα => by
    have h1 : ((n : ℝ) ^ (84 / 100 : ℝ)) ^ (-α) = (n : ℝ) ^ (-(84 / 100 : ℝ) * α) := by
      rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [← h1]; exact Real.rpow_le_rpow_of_nonpos (hrpow_pos _) hk_rpow (by linarith only [hα])
  have hk_015 : (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ 1 / 1000 := by
    have h1 := hk_neg_bound (15 / 1000 : ℝ) (by norm_num)
    have h2 : (n : ℝ) ^ (-(84 / 100 : ℝ) * (15 / 1000 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 1000 : ℝ)) :=
      hrpow_mono _ _ (by norm_num)
    have h3 : (n : ℝ) ^ (-(1 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hn001
    linarith only [h1, h2, h3]
  have hr1_s_div : s / (r₁ : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by
    have hr1_ge_ceil : s / (Real.log (k : ℝ)) ^ 2 ≤ (r₁ : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 500 _)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (r₁ : ℝ))]
    have h := (div_le_iff₀ (sq_pos_of_pos hlogk_pos)).mp hr1_ge_ceil
    linarith only [h]
  have hlog2k_rpow : (Real.log (k : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by
    have h1 := pow_le_pow_left₀ hlogk_pos.le hlogk_le 2
    linarith only [h1, hlog2_rpow]
  have hbase_H : Real.exp 1 * (s_max : ℝ) / (r₁ : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ)) ≤ (k : ℝ) ^ (-(2 / 100 : ℝ)) := by
    have h1 : Real.exp 1 * (s_max : ℝ) / (r₁ : ℝ) ≤ 6 * (Real.log (k : ℝ)) ^ 2 := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hsm2 : (s_max : ℝ) ≤ 2 * s := by linarith only [hsmax_le, htcap_s]
      have hmul : Real.exp 1 * (s_max : ℝ) ≤ 6 * s := by nlinarith only [he3, hsm2, hs_pos]
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (r₁ : ℝ))
      linarith only [hdiv, hr1_s_div, show 6 * s / (r₁ : ℝ) = 6 * (s / (r₁ : ℝ)) by ring]
    have hsp : (k : ℝ) ^ (-(29 / 1000 : ℝ)) = (k : ℝ) ^ (-(9 / 1000 : ℝ)) * (k : ℝ) ^ (-(2 / 100 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hsmall : 6 * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(9 / 1000 : ℝ)) ≤ 1 := by
      have h2 := hk_neg_bound (9 / 1000 : ℝ) (by norm_num)
      have h3 : (n : ℝ) ^ (-(84 / 100 : ℝ) * (9 / 1000 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 1000 : ℝ)) := hrpow_mono _ _ (by norm_num)
      have h4 := mul_le_mul hlog2k_rpow (le_trans h2 h3) (Real.rpow_nonneg hk_pos.le _) (hrpow_pos _).le
      have h5 : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(5 / 1000 : ℝ)) = (n : ℝ) ^ (-(4 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h6 : (n : ℝ) ^ (-(4 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) (le_trans hn001 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [h4, h5, h6]
    rw [hsp, ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hk_pos (-(9 / 1000 : ℝ))).le
    have hstep := mul_le_mul_of_nonneg_right (le_trans hmul hsmall) (Real.rpow_pos_of_pos hk_pos (-(2 / 100 : ℝ))).le
    linarith only [hstep]
  have hr1_ratio : Real.exp 1 * s / (r₁ : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (k : ℝ) ^ (-(60 / 100 : ℝ)) := by
    have h1 : Real.exp 1 * s / (r₁ : ℝ) ≤ 3 * (Real.log (k : ℝ)) ^ 2 := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hmul : Real.exp 1 * s ≤ 3 * s := by nlinarith only [he3, hs_pos]
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (r₁ : ℝ))
      linarith only [hdiv, hr1_s_div, show 3 * s / (r₁ : ℝ) = 3 * (s / (r₁ : ℝ)) by ring]
    have hsp : (k : ℝ) ^ (-(65 / 100 : ℝ)) = (k : ℝ) ^ (-(5 / 100 : ℝ)) * (k : ℝ) ^ (-(60 / 100 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hsmall : 3 * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(5 / 100 : ℝ)) ≤ 1 := by
      have h2 := hk_neg_bound (5 / 100 : ℝ) (by norm_num)
      have h3 : (n : ℝ) ^ (-(84 / 100 : ℝ) * (5 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 1000 : ℝ)) := hrpow_mono _ _ (by norm_num)
      have h4 := mul_le_mul hlog2k_rpow (le_trans h2 h3) (Real.rpow_nonneg hk_pos.le _) (hrpow_pos _).le
      have h5 : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(5 / 1000 : ℝ)) = (n : ℝ) ^ (-(4 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h6 : (n : ℝ) ^ (-(4 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) (le_trans hn001 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [h4, h5, h6]
    rw [hsp, ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hk_pos (-(5 / 100 : ℝ))).le
    have hstep := mul_le_mul_of_nonneg_right (le_trans hmul hsmall) (Real.rpow_pos_of_pos hk_pos (-(60 / 100 : ℝ))).le
    linarith only [hstep]
  have hr1_c_crush : s * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (5 / 100 : ℝ) * (r₁ : ℝ) * Real.log (k : ℝ) := by
    have h1 : s * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (r₁ : ℝ) * ((Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ))) := by
      have hs_le : s ≤ (r₁ : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
        linarith only [(div_le_iff₀ (by positivity : (0 : ℝ) < (r₁ : ℝ))).mp hr1_s_div]
      have h := mul_le_mul_of_nonneg_right hs_le (Real.rpow_pos_of_pos hk_pos (-(65 / 100 : ℝ))).le
      linarith only [h, show (r₁ : ℝ) * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ))
        = (r₁ : ℝ) * ((Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ))) by ring]
    have h2 : (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ 1 := by
      have ha := hk_neg_bound (65 / 100 : ℝ) (by norm_num)
      have hb : (n : ℝ) ^ (-(84 / 100 : ℝ) * (65 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 1000 : ℝ)) := hrpow_mono _ _ (by norm_num)
      have hc := mul_le_mul hlog2k_rpow (le_trans ha hb) (Real.rpow_nonneg hk_pos.le _) (hrpow_pos _).le
      have hd : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(5 / 1000 : ℝ)) = (n : ℝ) ^ (-(4 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have he : (n : ℝ) ^ (-(4 / 1000 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
      linarith only [hc, hd, he]
    have hr1_nn : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg r₁
    nlinarith only [h1, h2, hr1_nn, hlogk_big]
  -- Valid medium-matrix space `validH`:
  set validH : Finset (Fin k → Fin k → ℕ) :=
    Fintype.piFinset (fun i : Fin k => Fintype.piFinset (fun j : Fin k =>
      if i = j then {0} else ({0} ∪ Finset.Icc r₁ s_max)))
  set T := A.filter (isOptimalOriented (1 / 4 : ℝ) σ)
  -- Bound `gnmProb (σ ∧ τ) / gnmProb σ` for every `τ ∈ T` via `gnmProb_cond_isProperMap_le` & `regionII_col_energy_ge`!
  have hFσ_le_N4 : ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 4 := by
    rw [card_monoEdges σ]; push_cast
    have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ (n : ℝ) * s := by
      have h1 : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * s := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset σ c).card : ℝ) ≤ 2 * s := by linarith only [(abs_le.mp (ha_tame c)).2, htcap_s]
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
      rw [← Finset.sum_mul, htot] at h1; exact h1
    have hs_n : s ≤ (n : ℝ) / 16 := by
      have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 16 ≤ k by omega)
      dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk16
    nlinarith only [hsum, hs_n, hN_ge, hn_pos]
  have hM_le_NF : M ≤ N - (monoEdges σ).card := by
    have hM_N4 : (M : ℝ) ≤ (N : ℝ) / 4 := by
      have := (div_le_iff₀ hN_pos).mp hp_sm; linarith only [this, hN_pos]
    have hR : ((M + (monoEdges σ).card : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith only [hM_N4, hFσ_le_N4, hN_pos]
    have hnat : M + (monoEdges σ).card ≤ N := by exact_mod_cast hR
    omega
  have hNF_pos : 1 ≤ N - (monoEdges σ).card := by
    have hR : (1 : ℝ) ≤ (N : ℝ) - ((monoEdges σ).card : ℝ) := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hFσ_le_N4, hN_ge, hnR]
    have hle : (monoEdges σ).card ≤ N := by omega
    have hcast : ((N - (monoEdges σ).card : ℕ) : ℝ) = (N : ℝ) - ((monoEdges σ).card : ℝ) := Nat.cast_sub hle
    exact_mod_cast (by linarith only [hR, hcast] : (1 : ℝ) ≤ ((N - (monoEdges σ).card : ℕ) : ℝ))
  have hcond_le : ∀ τ ∈ T,
      let H := medMat r₁ σ τ
      let d := lightOut r₁ σ τ
      let e := lightIn r₁ σ τ
      gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ) / gnmProb n M (fun G => isProperMap G σ)
        ≤ (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
            * ∏ j : Fin k,
                (Real.exp (-q_M * ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
                    - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))) := by
    intro τ hτ H d e
    obtain ⟨hτA, hopt⟩ := Finset.mem_filter.mp hτ
    have hc1 := gnmProb_cond_isProperMap_le (m := M) σ τ hM_le_NF hNF_pos
    have hbase_le : 1 - (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ) ≤ Real.exp (-q_M) := by
      have h1m_pos : 0 < 1 - p_M := by linarith only [hp_sm]
      rw [show Real.exp (-q_M) = 1 - p_M by dsimp only [q_M]; rw [neg_neg, Real.exp_log h1m_pos]]
      have hdiv : p_M ≤ (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by exact_mod_cast hNF_pos) (by exact_mod_cast Nat.sub_le N _)
      linarith only [hdiv]
    have hbase_nn : 0 ≤ 1 - (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one (by exact_mod_cast hNF_pos)]; exact_mod_cast hM_le_NF
    have hpow_le : (1 - (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ)) ^ ((monoEdges τ).card - overlapBadEdges σ τ)
        ≤ Real.exp (-q_M * (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ)) := by
      calc
        _ ≤ (Real.exp (-q_M)) ^ ((monoEdges τ).card - overlapBadEdges σ τ) := pow_le_pow_left₀ hbase_nn hbase_le _
        _ = Real.exp (-q_M * (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ)) := by
              rw [← Real.exp_natCast_mul, mul_comm]
    refine le_trans (le_trans hc1 hpow_le) ?_
    rw [overlapMatrix_new_edges_eq σ τ]
    have hb_eq : ∀ j : Fin k, (colorClassFinset τ j).card = (a j - matRowSum H j) - d j + matColSum H j + e j := fun j => by
      have hrow := row_decomp_med_light r₁ σ τ j
      have hcol := col_decomp_med_light r₁ σ τ j
      dsimp only [a, H, d, e] at *; omega
    have hcol_sum_ge :
        ∑ j : Fin k, (((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
            - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ)
            + (165 / 1000 : ℝ) * s * (matColSum H j : ℝ))
        ≤ ∑ j : Fin k, ((((colorClassFinset τ j).card : ℝ) ^ 2 - ∑ i : Fin k, (overlapMatrix σ τ i j : ℝ) ^ 2) / 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hge := regionII_col_energy_ge (r₁ := r₁) hσ hτA hopt (by linarith only [htcap_s, hs_pos]) j
      dsimp only at hge
      have hcast_e : ((e j + matColSum H j : ℕ) : ℝ) = (e j : ℝ) + (matColSum H j : ℝ) := by push_cast; rfl
      rw [hcast_e, ← hb_eq j]
      simpa only [H, d, e, s] using hge
    have hsum_H : ∑ j : Fin k, (matColSum H j : ℝ) = ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) := by
      unfold matColSum; push_cast; exact Finset.sum_comm
    have hsum_Hrow : ∑ j : Fin k, (matRowSum H j : ℝ) = ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) := by
      unfold matRowSum; push_cast; rfl
    -- Rewrite RHS as a single `Real.exp` and compare exponents!
    have hrhs_exp :
        (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
          * ∏ j : Fin k,
              (Real.exp (-q_M * ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
                  - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))
        = Real.exp (-(329 / 1000 : ℝ) * Real.log (k : ℝ) * (∑ j : Fin k, (matColSum H j : ℝ))
            - q_M * ∑ j : Fin k, ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
                - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ)) := by
      simp_rw [Real.rpow_def_of_pos hk_pos, ← Real.exp_add, ← Real.exp_sum]
      rw [← Real.exp_add]
      congr 1
      rw [Finset.sum_add_distrib]
      have h1 : ∑ x : Fin k, ∑ y : Fin k, Real.log (k : ℝ) * (-(29 / 1000 : ℝ) * (H x y : ℝ))
          = -(29 / 1000 : ℝ) * Real.log (k : ℝ) * (∑ j : Fin k, (matColSum H j : ℝ)) := by
        rw [hsum_H, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin k, Real.log (k : ℝ) * (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))
          = -(300 / 1000 : ℝ) * Real.log (k : ℝ) * (∑ j : Fin k, (matColSum H j : ℝ)) := by
        have hpt : ∀ j : Fin k, Real.log (k : ℝ) * (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))
            = (-(15 / 100 : ℝ) * Real.log (k : ℝ)) * (matColSum H j : ℝ)
              + (-(15 / 100 : ℝ) * Real.log (k : ℝ)) * (matRowSum H j : ℝ) := fun j => by push_cast; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_Hrow, ← hsum_H]; ring
      have h3 : ∑ j : Fin k, -q_M * ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
            - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ)
          = -q_M * ∑ j : Fin k, ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
            - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      linarith only [h1, h2, h3]
    rw [hrhs_exp]
    refine Real.exp_le_exp.mpr ?_
    have hq_165 : (329 / 1000 : ℝ) * Real.log (k : ℝ) ≤ q_M * ((165 / 1000 : ℝ) * s) := by
      have hqs_ge : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1]
      nlinarith only [hqs_ge, hlogk_big]
    have hsum_c_nn : 0 ≤ ∑ j : Fin k, (matColSum H j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hmul_c := mul_le_mul_of_nonneg_right hq_165 hsum_c_nn
    have hmul_q := mul_le_mul_of_nonneg_left hcol_sum_ge hqM_pos.le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at hmul_q
    linarith only [hmul_q, hmul_c,
      show q_M * ((165 / 1000 : ℝ) * s * ∑ j : Fin k, (matColSum H j : ℝ))
        = q_M * ((165 / 1000 : ℝ) * s) * ∑ j : Fin k, (matColSum H j : ℝ) by ring]
  -- Group `T` by `(medMat r₁ σ τ, ∑ lightOut r₁ σ τ, lightOut r₁ σ τ, lightIn r₁ σ τ)`!
  have hmaps_H : ∀ τ ∈ T, medMat r₁ σ τ ∈ validH := by
    intro τ hτ
    refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => ?_
    dsimp only [medMat]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_Icc]
      by_cases hge : r₁ ≤ overlapMatrix σ τ i j
      · right
        have h1 : (if r₁ ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0) = overlapMatrix σ τ i j :=
          ite_eq_left_iff.mpr fun hn => absurd hge hn
        rw [h1]
        refine ⟨hge, ?_⟩
        have hle_a : overlapMatrix σ τ i j ≤ a i := by
          dsimp only [a]; rw [← sum_overlapMatrix_col σ τ i]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        exact le_trans hle_a (ha_le_smax i)
      · left; simp only [hge, ↓reduceIte]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_H]
  -- For EACH fixed `H ∈ validH`, bound the fiber sum over `{τ ∈ T | medMat r₁ σ τ = H}` by
  -- `(∏ i, ∏ j, a_i.choose (H i j) * k^{-0.029 * H i j}) * (2 * exp (3001 * s))`!
  have hH_fiber : ∀ H ∈ validH,
      ∑ τ ∈ T.filter (fun τ => medMat r₁ σ τ = H),
          gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
            / gnmProb n M (fun G => isProperMap G σ)
        ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
            * (2 * Real.exp (3001 * s)) := by
    intro H hH
    set TH := T.filter (fun τ => medMat r₁ σ τ = H)
    by_cases hne : TH.Nonempty
    · -- Since `TH` is nonempty, `H` satisfies `matRowSum H i ≤ a i` and `matColSum H j = 0 ∨ r₁ ≤ matColSum H j`!
      obtain ⟨τ₀, hτ₀⟩ := hne
      have hH_eq₀ : medMat r₁ σ τ₀ = H := (Finset.mem_filter.mp hτ₀).2
      have hH_le : ∀ i : Fin k, matRowSum H i ≤ a i := fun i => by
        rw [← hH_eq₀]; have := row_decomp_med_light r₁ σ τ₀ i; dsimp only [a]; omega
      have hc_dich : ∀ j : Fin k, matColSum H j = 0 ∨ r₁ ≤ matColSum H j := fun j => by
        by_cases h0 : matColSum H j = 0
        · left; exact h0
        · right
          have hex : ∃ i : Fin k, H i j ≠ 0 := by
            by_contra hall; push Not at hall
            exact h0 (Finset.sum_eq_zero fun i _ => hall i)
          rcases hex with ⟨i, hi⟩
          have hmem := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hH i) j
          have hge_r1 : r₁ ≤ H i j := by
            by_cases hij : i = j
            · subst hij; simp at hmem; exact absurd hmem hi
            · simp only [hij, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hmem
              rcases hmem with h0' | hIcc
              · exact absurd h0' hi
              · exact hIcc.1
          unfold matColSum
          exact le_trans hge_r1 (Finset.single_le_sum (f := fun i => H i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      -- Stratify `TH` by `M_mov := ∑ i, lightOut r₁ σ τ i ∈ Finset.range (n / 4 + 1)`:
      have hmaps_M : ∀ τ ∈ TH, (∑ i : Fin k, lightOut r₁ σ τ i) ∈ Finset.range (n / 4 + 1) := by
        intro τ hτ
        have hopt := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
        have hmov_le : (movedVertices σ τ 1 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := hopt.1
        have hsum_le : ∑ i : Fin k, lightOut r₁ σ τ i ≤ movedVertices σ τ 1 := sum_lightOut_le_movedVertices r₁ σ τ
        have h4le : 4 * (∑ i : Fin k, lightOut r₁ σ τ i) ≤ n := by
          have hR : 4 * ((∑ i : Fin k, lightOut r₁ σ τ i : ℕ) : ℝ) ≤ (n : ℝ) := by
            have h1 : ((∑ i : Fin k, lightOut r₁ σ τ i : ℕ) : ℝ) ≤ (movedVertices σ τ 1 : ℝ) := by exact_mod_cast hsum_le
            linarith only [h1, hmov_le]
          exact_mod_cast hR
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_M]
      set a'' : Fin k → ℕ := fun j => a j - matRowSum H j
      -- For each `M_mov ∈ range (n / 4 + 1)`, stratify by `(lightOut, lightIn)` and apply `card_coloring_of_Hde_le`!
      have hM_fib : ∀ M_mov ∈ Finset.range (n / 4 + 1),
          ∑ τ ∈ TH.filter (fun τ => (∑ i : Fin k, lightOut r₁ σ τ i) = M_mov),
              gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
                / gnmProb n M (fun G => isProperMap G σ)
            ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                * ((M_mov.factorial : ℝ)
                    * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                        Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
                          (∑ j : Fin k, de.1 j = M_mov) ∧ (∑ j : Fin k, de.2 j = M_mov) ∧
                          (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                          (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))),
                        ∏ j : Fin k,
                          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
                            * Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                                - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))) := by
        intro M_mov _
        set THM := TH.filter (fun τ => (∑ i : Fin k, lightOut r₁ σ τ i) = M_mov)
        set validDE := (Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
          Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
            (∑ j : Fin k, de.1 j = M_mov) ∧ (∑ j : Fin k, de.2 j = M_mov) ∧
            (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
            (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))
        have hmaps_de : ∀ τ ∈ THM, (lightOut r₁ σ τ, lightIn r₁ σ τ) ∈ validDE := by
          intro τ hτ
          obtain ⟨hτTH, hM_eq⟩ := Finset.mem_filter.mp hτ
          obtain ⟨hτT, hH_eq⟩ := Finset.mem_filter.mp hτTH
          obtain ⟨hτA, _⟩ := Finset.mem_filter.mp hτT
          have hb_eq : ∀ j : Fin k, (colorClassFinset τ j).card = a'' j - lightOut r₁ σ τ j + matColSum H j + lightIn r₁ σ τ j := fun j => by
            have hrow := row_decomp_med_light r₁ σ τ j
            have hcol := col_decomp_med_light r₁ σ τ j
            rw [hH_eq] at hrow hcol; dsimp only [a'', a] at *; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, Fintype.mem_piFinset.mpr fun j => ?_⟩,
            hM_eq, (sum_lightOut_eq_sum_lightIn r₁ σ τ).symm.trans hM_eq, fun j => ?_, ?_⟩
          · refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
            have hrow := row_decomp_med_light r₁ σ τ j; rw [hH_eq] at hrow; dsimp only [a'', a]; omega
          · refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
            have hcol := col_decomp_med_light r₁ σ τ j
            have hb_le : (colorClassFinset τ j).card ≤ s_max :=
              Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hτA).2.1 j)).2])
            exact le_trans (by omega : lightIn r₁ σ τ j ≤ (colorClassFinset τ j).card) hb_le
          · rw [← hb_eq j]; exact (Finset.mem_filter.mp hτA).2.1 j
          · simp_rw [← hb_eq]; rw [← hL2_def]; exact (Finset.mem_filter.mp hτA).2.2
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_de, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun de hde => ?_
        obtain ⟨_, hdM, heM, _, _⟩ := Finset.mem_filter.mp hde
        -- Bound every `τ` in this `(H, de)` fiber by `hcond_le`, then multiply by `card_coloring_of_Hde_le`!
        set fib := THM.filter (fun τ => (lightOut r₁ σ τ, lightIn r₁ σ τ) = de)
        have hfib_sub : fib ⊆ (Finset.univ : Finset (Fin n → Fin k)).filter
            (fun τ => medMat r₁ σ τ = H ∧ lightOut r₁ σ τ = de.1 ∧ lightIn r₁ σ τ = de.2) := by
          intro τ hτ
          obtain ⟨hτTHM, hde_eq⟩ := Finset.mem_filter.mp hτ
          have hH_eq : medMat r₁ σ τ = H := (Finset.mem_filter.mp (Finset.mem_filter.mp hτTHM).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_eq, congrArg Prod.fst hde_eq, congrArg Prod.snd hde_eq⟩
        have hcard_le : (fib.card : ℝ) * (∏ j : Fin k, ((de.2 j).factorial : ℝ))
            ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                * (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) * (M_mov.factorial : ℝ) := by
          have hnat := le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hfib_sub))
            (card_coloring_of_Hde_le (by omega) σ H de.1 de.2 hdM heM)
          exact_mod_cast hnat
        have hfac_pos : (0 : ℝ) < ∏ j : Fin k, ((de.2 j).factorial : ℝ) :=
          Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hcard_div : (fib.card : ℝ)
            ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                * (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) * (M_mov.factorial : ℝ)
                / (∏ j : Fin k, ((de.2 j).factorial : ℝ)) :=
          (le_div_iff₀ hfac_pos).mpr hcard_le
        have hpt_fib : ∀ τ ∈ fib,
            gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ) / gnmProb n M (fun G => isProperMap G σ)
              ≤ (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                  * ∏ j : Fin k,
                      (Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                          - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                        * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))) := by
          intro τ hτ
          obtain ⟨hτTHM, hde_eq⟩ := Finset.mem_filter.mp hτ
          obtain ⟨hτTH, _⟩ := Finset.mem_filter.mp hτTHM
          obtain ⟨hτT, hH_eq⟩ := Finset.mem_filter.mp hτTH
          have h := hcond_le τ hτT; dsimp only at h
          have hd_eq : lightOut r₁ σ τ = de.1 := congrArg Prod.fst hde_eq
          have he_eq : lightIn r₁ σ τ = de.2 := congrArg Prod.snd hde_eq
          rw [hH_eq, hd_eq, he_eq] at h
          exact h
        calc
          ∑ τ ∈ fib, gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ) / gnmProb n M (fun G => isProperMap G σ)
              ≤ (fib.card : ℝ) * ((∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                  * ∏ j : Fin k,
                      (Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                          - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                        * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))) := by
                refine le_trans (Finset.sum_le_sum hpt_fib) (le_of_eq ?_); simp [nsmul_eq_mul]
          _ ≤ ((∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                  * (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) * (M_mov.factorial : ℝ)
                  / (∏ j : Fin k, ((de.2 j).factorial : ℝ)))
                * ((∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                  * ∏ j : Fin k,
                      (Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                          - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                        * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_right hcard_div (by positivity)
          _ = _ := by
                have hprod1 : (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                      * (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                    = ∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)) := by
                  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => (Finset.prod_mul_distrib).symm
                have hprod2 : (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) / (∏ j : Fin k, ((de.2 j).factorial : ℝ))
                      * (∏ j : Fin k,
                          (Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                              - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))))
                    = ∏ j : Fin k,
                        (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
                          * Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                              - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))) := by
                  rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
                  exact Finset.prod_congr rfl fun j _ => by ring
                rw [← hprod1, ← hprod2]; simp only [div_eq_mul_inv]; ring
      -- Now apply `M_mov = 0` (`≤ 1`), `regionII_fixedH_subregion_IIA_le` (`≤ 2 * exp (3000 * s)`), and `regionII_fixedH_subregion_IIB_le` (`≤ 1 / n`)!
      refine le_trans (Finset.sum_le_sum hM_fib) ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      rw [Finset.sum_range_succ']
      let W_de : (Fin k → ℕ) × (Fin k → ℕ) → ℝ := fun de =>
        ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))
      -- `M_mov = 0` term is `≤ 1` (since `de.1 = 0, de.2 = 0` is the unique valid element!):
      have hM0_le :
          ((0 : ℕ).factorial : ℝ) * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
                (∑ j : Fin k, de.1 j = 0) ∧ (∑ j : Fin k, de.2 j = 0) ∧
                (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))),
              W_de de
          ≤ 1 := by
        simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
        have hsub0 : ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
            Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
              (∑ j : Fin k, de.1 j = 0) ∧ (∑ j : Fin k, de.2 j = 0) ∧
              (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
              (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M)))
            ⊆ {((fun _ : Fin k => (0 : ℕ)), (fun _ : Fin k => (0 : ℕ)))} := by
          intro de hde
          obtain ⟨_, hd0, he0, _, _⟩ := Finset.mem_filter.mp hde
          rw [Finset.mem_singleton]
          exact Prod.ext (funext fun j => (Finset.sum_eq_zero_iff.mp hd0) j (Finset.mem_univ j))
            (funext fun j => (Finset.sum_eq_zero_iff.mp he0) j (Finset.mem_univ j))
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f := W_de) hsub0 fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity) ?_
        rw [Finset.sum_singleton]; dsimp only [W_de]
        refine Finset.prod_le_one₀ (fun _ _ => by positivity) fun j _ => ?_
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, div_one, Nat.cast_zero,
          mul_zero, Real.exp_zero, one_mul]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ k by omega))
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
      -- Each `M_mov = m + 1` (`m ∈ Finset.range (n / 4)`) satisfies `≤ 2 * exp (3000 * s)`!
      have hMpos_le : ∀ m ∈ Finset.range (n / 4),
          (((m + 1).factorial : ℝ) * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
                (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))),
              W_de de)
          ≤ 2 * Real.exp (3000 * s) := by
        intro m hm
        have hm_le_n4 : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
          have hm1 : m + 1 ≤ n / 4 := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
          have h4 : 4 * (m + 1) ≤ n := by omega
          have hR : 4 * ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
          linarith only [hR]
        rcases le_or_gt ((m + 1 : ℕ) : ℝ) (s * (k : ℝ) ^ (14 / 100 : ℝ)) with hIIA | hIIB
        · -- Subregion II-A: drop the `L²` filter and call `regionII_fixedH_subregion_IIA_le`!
          have hdrop :
              ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
                  (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                  (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                  (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M)))
              ⊆ (Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                  Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
                    (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                    (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap)) := by
            intro de hde; obtain ⟨h1, h2, h3, h4, _⟩ := Finset.mem_filter.mp hde
            exact Finset.mem_filter.mpr ⟨h1, h2, h3, h4⟩
          have hle_drop := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (f := W_de) hdrop fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            (Nat.cast_nonneg (m + 1).factorial)
          exact le_trans hle_drop (regionII_fixedH_subregion_IIA_le hk94 hr1_ge500 (by omega) hqM_pos htcap_nn
            (by linarith only [hs_ge]) hlogk_big hqs_close hqtcap_le2 (by linarith only [hqr1_le]) htcap_s hr1_s
            hsmax_le hIIA hr1_ratio a (matRowSum H) (matColSum H) (sum_card_colorClassFinset σ) ha_tame
            ha_le_smax hc_dich hH_le hr1_c_crush)
        · -- Subregion II-B: call `regionII_fixedH_subregion_IIB_le` (`≤ 1 / n ≤ 2 * exp (3000 * s)`)!
          have hB := regionII_fixedH_subregion_IIB_le hk94 hkn hr1_ge500 hqM_pos (by linarith only [hqM_sm]) htcap_nn
            hs_ge hk_015 hlogk_big hlogk_s hqs_close (by linarith only [hqtcap_le2]) hqr1_le htcap_s hr1_s
            hsmax_le hsmax_ge hIIB hm_le_n4 a (matRowSum H) (matColSum H) (sum_card_colorClassFinset σ)
            ha_tame ha_l2 ha_le_smax hH_le
          have h1n_le : 1 / (n : ℝ) ≤ 2 * Real.exp (3000 * s) := by
            have h1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge1
            have h2 : 1 ≤ Real.exp (3000 * s) := Real.one_le_exp (by positivity)
            linarith only [h1, h2]
          exact le_trans hB h1n_le
      have hsum_pos : ∑ m ∈ Finset.range (n / 4),
          (((m + 1).factorial : ℝ) * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
                (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))),
              W_de de)
          ≤ (n : ℝ) * (2 * Real.exp (3000 * s)) := by
        calc
          _ ≤ ∑ _m ∈ Finset.range (n / 4), (2 * Real.exp (3000 * s)) := Finset.sum_le_sum hMpos_le
          _ = ((n / 4 : ℕ) : ℝ) * (2 * Real.exp (3000 * s)) := by simp
          _ ≤ (n : ℝ) * (2 * Real.exp (3000 * s)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self n 4) (by positivity)
      -- Bound `1 + n * (2 * exp (3000 * s)) ≤ 2 * exp (3001 * s)` since `n + 1 ≤ exp s`!
      have hn_exp_s : (n : ℝ) + 1 ≤ Real.exp s := by
        have hlogn_s : Real.log ((n : ℝ) + 1) ≤ s := by
          have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith only [hn_ge1]
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at h2
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith only [h2, hlog2, hs_ge_log2, hlogn10]
        have hexp := Real.exp_le_exp.mpr hlogn_s
        rwa [Real.exp_log (by positivity)] at hexp
      have hfinal_M : 1 + (n : ℝ) * (2 * Real.exp (3000 * s)) ≤ 2 * Real.exp (3001 * s) := by
        have hexp1 : 1 ≤ 2 * Real.exp (3000 * s) := by
          have : 1 ≤ Real.exp (3000 * s) := Real.one_le_exp (by positivity); linarith only [this]
        have h1 : 1 + (n : ℝ) * (2 * Real.exp (3000 * s)) ≤ ((n : ℝ) + 1) * (2 * Real.exp (3000 * s)) := by
          linarith only [hexp1]
        have h2 := mul_le_mul_of_nonneg_right hn_exp_s (show 0 ≤ 2 * Real.exp (3000 * s) by positivity)
        have h3 : Real.exp s * (2 * Real.exp (3000 * s)) = 2 * Real.exp (3001 * s) := by
          rw [mul_comm (Real.exp s), mul_assoc, ← Real.exp_add]; congr 2; ring
        linarith only [h1, h2, h3]
      dsimp only [W_de] at hM0_le hsum_pos
      linarith only [hM0_le, hsum_pos, hfinal_M]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  -- Finally, sum over `H ∈ validH` via `regionII_H_off_sum_le` (`≤ 2`)!
  refine le_trans (Finset.sum_le_sum hH_fiber) ?_
  rw [← Finset.sum_mul]
  have hk_big : (4 : ℝ) ≤ (k : ℝ) ^ (2 / 100 : ℝ) := by
    have h1 : (4 : ℝ) ≤ ((10 : ℝ) ^ 94) ^ (2 / 100 : ℝ) := by
      have : (4 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) := by norm_num
      exact le_trans this (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (1 : ℝ) ≤ 94 * (2 / 100) by norm_num))
        (by rw [Real.rpow_mul (by norm_num), show (10 : ℝ) ^ (94 : ℝ) = (10 : ℝ) ^ (94 : ℕ) from Real.rpow_natCast 10 94]))
    exact le_trans h1 (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega)) (by norm_num))
  have hH_sum := regionII_H_off_sum_le (by omega) hr1_ge500 a ha_le_smax hbase_H hk_big
  dsimp only at hH_sum
  have hmul := mul_le_mul_of_nonneg_right hH_sum (show 0 ≤ 2 * Real.exp (3001 * s) by positivity)
  linarith only [hmul]

/-- **Unconditional Engine 2 Region-II Asymptotic Closure (`R_II ≤ n^{-1/20}`):**
Uniformly across the entire typical edge window `|M - p(n) C(n, 2)| ≤ ω(n) √(p(n)(1 - p(n)) C(n, 2))`
for EVERY `ε ∈ (0, 2)` and EVERY `p(n) ∈ [n^{-0.15}, (2 - ε) / log n]`, the Region II (`N_{0.25}`)
second-moment contribution of `tameColorings n (K + 1) t_cap L2_cap` satisfies `R_II ≤ n^{-1/20}`! -/
theorem regionII_asymptotic_engine2 {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(15 / 100 : ℝ)) ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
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
        gnmSecondMomentRegion (n := n) (m := M) (tameColorings n k t_cap L2_cap) (isRegionII (1 / 4 : ℝ))
          ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  have hmain := engine2_threshold_and_tame_asymptotics hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 10 ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hmain, hlog_big, hn001_big, hlog2_rpow] with n hth hlogn10 hn001 hlog2r
  intro M_lo K k M hM_le hM_win p_M q_M t_cap L2_cap
  have hspec := hth M hM_le hM_win
  dsimp only at hspec
  obtain ⟨hn, hk94, hk_le_n, hM1, hM_lt, hpM_rpow, hpM_ε, hk_rpow, hqs_close, hqtcap_gap, _, hs_tcap_rpow,
    hEpos, _, hEtame_ge⟩ := hspec
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ))).mp hlog2r
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set A := tameColorings n k t_cap L2_cap
  have hperm : ∀ σ ∈ A, ∀ π : Equiv.Perm (Fin k), (fun v => π (σ v)) ∈ A := by
    intro σ hσ π
    obtain ⟨_, hpt, hl2⟩ := Finset.mem_filter.mp hσ
    have hcard_eq : ∀ c : Fin k, (colorClassFinset (fun v => π (σ v)) c).card = (colorClassFinset σ (π.symm c)).card := by
      intro c; unfold colorClassFinset; congr 1; ext v; simp [Equiv.eq_symm_apply]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => by rw [hcard_eq c]; exact hpt (π.symm c), ?_⟩
    simp_rw [hcard_eq]
    rwa [Fintype.sum_equiv π.symm _ (fun c => (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2) (fun _ => rfl)]
  have hF_le_N8 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (n.choose 2 : ℝ) / 8 := by
    intro σ hσ
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    rw [card_monoEdges σ]; push_cast
    have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ (n : ℝ) * (s + t_cap) / 2 := by
      have h1 : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s + t_cap) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset σ c).card : ℝ) ≤ s + t_cap := by
          linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).2]
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
      rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
    have hst_n : s + t_cap ≤ (n : ℝ) / 16 := by
      have h1 : s + t_cap ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
        dsimp only [t_cap, q_M, p_M, k, K, M_lo] at hs_tcap_rpow ⊢; linarith only [hs_tcap_rpow]
      have h84 : (16 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))
      have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [h1, h84, hmul, Real.rpow_pos_of_pos hn_pos (16 / 100 : ℝ)]
    nlinarith only [hsum, hst_n, hN_ge, hn_pos]
  have hM_N4 : (M : ℝ) ≤ (n.choose 2 : ℝ) / 4 := by
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast (show 0 < n.choose 2 by omega)
    have h1 : p_M ≤ 2 / (10 : ℝ) ^ 10 :=
      le_trans hpM_ε (le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlogn10]))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn10))
    have := (div_le_iff₀ hN_pos).mp h1; linarith only [this, hN_pos]
  have hF_sum : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2 := by
    intro σ hσ τ hτ
    have h1 := hF_le_N8 σ hσ; have h2 := hF_le_N8 τ hτ
    have hR : (((monoEdges σ).card + (monoEdges τ).card : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
      push_cast; linarith only [h1, h2, (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ _)]
    exact_mod_cast hR
  have hmA : ∀ σ ∈ A, M ≤ n.choose 2 - (monoEdges σ).card := by
    intro σ hσ
    have h1 := hF_le_N8 σ hσ
    have hR : (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
      push_cast; linarith only [h1, hM_N4, (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ _)]
    have hnat : (monoEdges σ).card + M ≤ n.choose 2 := by exact_mod_cast hR
    omega
  have hred := gnm_regionII_le_of_oriented_sum (n := n) (m := M) (k := k) (θ_near := 1 / 4)
    (B := 4 * Real.exp (3001 * s)) A hM_lt.le (by positivity) hperm hF_sum hmA hEpos
    (fun σ hσ => regionII_oriented_sum_single hε0 hε2 hn (by omega) hk_le_n hM1 hM_lt hk_rpow
      hlogn10 hn001 hlog2_le hpM_rpow hpM_ε hqs_close hqtcap_gap (Real.sqrt_nonneg _) rfl σ hσ)
  refine le_trans hred ?_
  -- Finally, `(k! / E) * (4 * exp (3001 * s)) ≤ 4 * exp (3001 * s - (1 / 4) * s * log k) ≤ n^{-1/20}`!
  have hkE_le : (k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))
      ≤ Real.exp (-(1 / 4 : ℝ) * s * Real.log (k : ℝ)) := by
    have hEq : gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))
        = gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := rfl
    rw [hEq, div_le_iff₀ hEpos]
    have h1 : Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ)) * (k.factorial : ℝ)
        ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := by
      have h := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hEtame_ge
      dsimp only [t_cap, L2_cap, q_M, p_M, k, K, M_lo] at h ⊢; exact h
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(1 / 4 : ℝ) * s * Real.log (k : ℝ))).le
    have hcan : Real.exp (-(1 / 4 : ℝ) * s * Real.log (k : ℝ)) * (Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ)) * (k.factorial : ℝ))
        = (k.factorial : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add, show -(1 / 4 : ℝ) * s * Real.log (k : ℝ) + (1 / 4 : ℝ) * s * Real.log (k : ℝ) = 0 by ring,
          Real.exp_zero, one_mul]
    rw [hcan] at hmul; exact hmul
  have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at h
  have hs_ge10 : 10 ≤ s := by
    have hqs_ge : (167 / 100 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by
      dsimp only [q_M, p_M, s, k, K, M_lo] at hqs_close hlogk_ge ⊢
      linarith only [(abs_le.mp hqs_close).1, hlogk_ge, hlogn10]
    have hq_le1 : q_M ≤ 1 := by
      have hp_sm : p_M ≤ 2 / (10 : ℝ) ^ 10 :=
        le_trans hpM_ε (le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlogn10]))
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn10))
      have h1 := le_log_one_sub_quad (show 0 ≤ p_M by dsimp only [p_M]; positivity) (by linarith only [hp_sm])
      have hp_nn : 0 ≤ p_M := by dsimp only [p_M]; positivity
      dsimp only [q_M]; nlinarith only [h1, hp_sm, hp_nn]
    have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
    nlinarith only [hqs_ge, hq_le1, hlogn10, hs_nn]
  calc
    (k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) * (4 * Real.exp (3001 * s))
        ≤ Real.exp (-(1 / 4 : ℝ) * s * Real.log (k : ℝ)) * (4 * Real.exp (3001 * s)) :=
          mul_le_mul_of_nonneg_right hkE_le (by positivity)
    _ = 4 * Real.exp (3001 * s - (1 / 4 : ℝ) * s * Real.log (k : ℝ)) := by
          rw [mul_comm (Real.exp (-(1 / 4 : ℝ) * s * Real.log (k : ℝ))), mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-(1 / 20 : ℝ) * Real.log (n : ℝ)) := by
          have h4e : (4 : ℝ) ≤ Real.exp 2 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith only [h2, hsq]
          refine le_trans (mul_le_mul_of_nonneg_right h4e (Real.exp_pos _).le) ?_
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn10]
          nlinarith only [hlogk_ge, hlogk_big, hs_ge10, hlogn10]
    _ = (n : ℝ) ^ (-(1 / 20 : ℝ)) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring

end ChiGnpE2E







