module

public import ChiGnpE2E.Engine1EquitableSecondMoment
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

/-!
# Overlap Landscape (Regions I, II, III), Engine 2 Switching + McDiarmid, and Two-Point Assembly

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Milestone 4B of the end-to-end Lean 4.37.0 formalization of Paper 13
(*Sharp Concentration of the Chromatic Number of Random Graphs up to the Lottery Onset
`p = 2 / ln n`*):

1. **Exact Overlap-Matrix Three-Region Partition on `SimpleGraph (Fin n)`:**
   - `isRegionI r₀ σ τ` (light tables `max M < r₀`),
   - `isRegionII θ_near σ τ` (near-identity cluster `N_{θ_near}`, e.g. `θ_near = 1/4`),
   - `isRegionIII r₀ θ_near σ τ` (intermediate heavy-skeleton tables).
   - `regionI_regionII_disjoint`, `gnm_second_moment_three_region_decomp`, and
     `gnm_equitable_second_moment_three_region_decomp`.
2. **Uniform-Permutation Profile Bridge, Hoeffding's Lemma, and McDiarmid's Permutation
   Concentration on `Equiv.Perm (Fin n)`:**
   - `avg_mapsWithProfile_eq_avg_perm`: exact orbit-stabilizer identity bridging uniform random
     colorings of profile `b` to uniform `π : Equiv.Perm (Fin n)`.
   - `hoeffding_lemma_finset`: first-principles proof of Hoeffding's MGF lemma
     `E[exp(lam * (W - E[W]))] ≤ exp(lam² * c² / 8)`.
   - `perm_mcdiarmid_mgf` & `perm_mcdiarmid_concentration`: full first-principles proof of
     McDiarmid's permutation bounded-differences inequality
     `P(|f π - E[f]| ≥ t) ≤ 2 * exp(-2 * t² / (n * c²))` on `Equiv.Perm (Fin n)`.
   - Centered bilinear functional `Q0` (`centered_bilinear_identity`, `sum_perm_Q0_eq_zero`,
     `Q0_swap_diff_exact`, `Q0_swap_lipschitz`, `perm_Q0_mcdiarmid_tail`).
3. **Engine 2 — Zero-Leak 1D Transposition Switching, Chebyshev Association, and Finite
   Poisson-Domination Exponential-Tilt Bound:**
   - `zero_leak_switching_double_count`, `zero_leak_switching_card_ratio`,
     `chebyshev_sum_antitone_monotone`, `chebyshev_sum_antitone_exp`,
     and `engine2_finite_exp_tilt_bound`.
4. **Region II (`N_{0.25}` Cluster) & Region III (Heavy-Skeleton Multi-Giant) Bridged to
   `overlapMatrix σ τ`:**
   - Optimal matching (`exists_optimal_perm_overlapMatrix`, `overlapMatrix_optimal_three_m_le`),
     exact new-edge conditional bound (`gnmProb_cond_isProperMap_le`), exact diagonal/permutation
     cluster contribution (`gnm_diagonal_cluster_contribution`),
   - Subregion II-A coupled margin (`subregion_IIA_coupled_bound`) and Subregion II-B margins
     (`bounded_sum_sq_le_extremal`, `subregion_IIB_N025_margin`,
     `subregion_IIB_cauchy_schwarz_amgm_exact`, `subregion_IIB_profile_cs_sum`),
   - Region III Stirling-free factorial `g`-inequality, `α_G ≤ 0.75` secant decoupling, and
     multi-giant Regime G1 & G2 margins (`discrete_factorial_g_inequality`,
     `alpha_G_secant_decoupling`, `region_III_multigiant_cauchy_schwarz`,
     `region_III_regime_G1_margin`, `region_III_regime_G2_margin`).
5. **Master Paley–Zygmund Two-Point Concentration & Quiet-Planting Assembly on
   `SimpleGraph (Fin n)`:**
   - `gnmProb_chromaticNumber_two_point_of_sm`, `gnmProb_chromaticNumber_two_point_of_three_regions`,
   - `main_two_point_gnm_of_three_region_bounds`, `main_two_point_gnp_of_window_sm`,
     `main_two_point_gnp_of_window_three_region_bounds`,
   - `gnmProb_chebyshev_ratio_lln` and `gnm_quiet_planting_tv_le_half_sqrt_sm`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical

/-! ### Part 1: Exact Overlap-Matrix Three-Region Partition on `SimpleGraph (Fin n)` -/

/-- Region I (light / near-independent overlap tables): every cell `overlapMatrix σ τ i j < r₀`. -/
def isRegionI {n k : ℕ} (r₀ : ℕ) (σ τ : Fin n → Fin k) : Prop :=
  ∀ i j : Fin k, overlapMatrix σ τ i j < r₀

/-- Number of vertices moved off the diagonal alignment `π : Equiv.Perm (Fin k)`:
`movedVertices σ τ π = n - ∑ i, overlapMatrix σ τ i (π i)`. -/
noncomputable def movedVertices {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin k)) : ℕ :=
  n - ∑ i : Fin k, overlapMatrix σ τ i (π i)

/-- Region II (near-identity cluster `N_{θ_near}`): some color-label alignment `π ∈ S_k` moves
at most `θ_near * n` vertices (in Paper 13, `θ_near = 1 / 4`). -/
def isRegionII {n k : ℕ} (θ_near : ℝ) (σ τ : Fin n → Fin k) : Prop :=
  ∃ π : Equiv.Perm (Fin k), (movedVertices σ τ π : ℝ) ≤ θ_near * (n : ℝ)

/-- Region III (intermediate heavy-skeleton tables): neither Region I nor Region II. -/
def isRegionIII {n k : ℕ} (r₀ : ℕ) (θ_near : ℝ) (σ τ : Fin n → Fin k) : Prop :=
  ¬ isRegionI r₀ σ τ ∧ ¬ isRegionII θ_near σ τ

theorem sum_overlapMatrix_perm_le_n {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin k)) :
    ∑ i : Fin k, overlapMatrix σ τ i (π i) ≤ n := by
  calc
    ∑ i : Fin k, overlapMatrix σ τ i (π i)
        ≤ ∑ i : Fin k, ∑ j : Fin k, overlapMatrix σ τ i j :=
          Finset.sum_le_sum fun i _ =>
            Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ (π i))
    _ = n := sum_overlapMatrix_total σ τ

/-- **Disjointness of Regions I and II:**
Whenever `k * (r₀ - 1) < (1 - θ_near) * n`, no pair `(σ, τ)` can lie in both Region I and Region II. -/
theorem regionI_regionII_disjoint {n k r₀ : ℕ} {θ_near : ℝ}
    (hsep : ((k * (r₀ - 1) : ℕ) : ℝ) < (1 - θ_near) * (n : ℝ))
    (σ τ : Fin n → Fin k) :
    ¬ (isRegionI r₀ σ τ ∧ isRegionII θ_near σ τ) := by
  rintro ⟨hI, ⟨π, hII⟩⟩
  have hdiag_le : ∑ i : Fin k, overlapMatrix σ τ i (π i) ≤ k * (r₀ - 1) := by
    calc
      ∑ i : Fin k, overlapMatrix σ τ i (π i)
          ≤ ∑ _i : Fin k, (r₀ - 1) := Finset.sum_le_sum fun i _ => by
            have := hI i (π i); omega
      _ = k * (r₀ - 1) := by simp
  have hle_n := sum_overlapMatrix_perm_le_n σ τ π
  have hmov_cast : (movedVertices σ τ π : ℝ)
      = (n : ℝ) - ((∑ i : Fin k, overlapMatrix σ τ i (π i) : ℕ) : ℝ) := by
    unfold movedVertices
    rw [Nat.cast_sub hle_n]
  have hdiagR : ((∑ i : Fin k, overlapMatrix σ τ i (π i) : ℕ) : ℝ) ≤ ((k * (r₀ - 1) : ℕ) : ℝ) := by
    exact_mod_cast hdiag_le
  linarith

/-- Second-moment ratio contribution of an arbitrary pair predicate `P : (Fin n → Fin k) → (Fin n → Fin k) → Prop`
for a coloring subset `A` in `G(n, m)`. -/
noncomputable def gnmSecondMomentRegion {n m k : ℕ} (A : Finset (Fin n → Fin k))
    (P : (Fin n → Fin k) → (Fin n → Fin k) → Prop) : ℝ :=
  let E := gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))
  let w : (Fin n → Fin k) → ℝ := fun σ => gnmProb n m (fun G => isProperMap G σ) / E
  ∑ σ ∈ A, ∑ τ ∈ A,
    if P σ τ then
      w σ * w τ * hypergeomOverlapRatio (n.choose 2) m (monoEdges σ).card (monoEdges τ).card
        (overlapBadEdges σ τ)
    else 0

/-- **Exact Three-Region Second-Moment Decomposition in `G(n, m)`:**
Whenever Regions I and II are disjoint (`k * (r₀ - 1) < (1 - θ_near) * n`), the exact `G(n, m)`
second-moment ratio of ANY coloring subset `A ⊆ (Fin n → Fin k)` decomposes identically as
`E[Y_A²] / E[Y_A]² = R_I(A) + R_II(A) + R_III(A)`. -/
theorem gnm_second_moment_three_region_decomp {n m k r₀ : ℕ} {θ_near : ℝ}
    (A : Finset (Fin n → Fin k))
    (hsep : ((k * (r₀ - 1) : ℕ) : ℝ) < (1 - θ_near) * (n : ℝ))
    (hF : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2)
    (hm : ∀ σ ∈ A, m ≤ n.choose 2 - (monoEdges σ).card)
    (hEpos : 0 < gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) :
    gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
        / (gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
      = gnmSecondMomentRegion (n := n) (m := m) A (isRegionI r₀)
        + gnmSecondMomentRegion (n := n) (m := m) A (isRegionII θ_near)
        + gnmSecondMomentRegion (n := n) (m := m) A (isRegionIII r₀ θ_near) := by
  rw [gnm_coloringSubset_second_moment_ratio_eq A hF hm hEpos]
  unfold gnmSecondMomentRegion
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have hdisj := regionI_regionII_disjoint hsep σ τ
  by_cases h1 : isRegionI r₀ σ τ
  · have h2 : ¬ isRegionII θ_near σ τ := fun h => hdisj ⟨h1, h⟩
    have h3 : ¬ isRegionIII r₀ θ_near σ τ := fun h => h.1 h1
    simp [h1, h2, h3]
  · by_cases h2 : isRegionII θ_near σ τ
    · have h3 : ¬ isRegionIII r₀ θ_near σ τ := fun h => h.2 h2
      simp [h1, h2, h3]
    · have h3 : isRegionIII r₀ θ_near σ τ := ⟨h1, h2⟩
      simp [h1, h2, h3]

/-- Specialized exact three-region decomposition for `equitableColoringCount` in `G(n, m)`. -/
theorem gnm_equitable_second_moment_three_region_decomp {n m k r₀ : ℕ} {θ_near : ℝ}
    (hk : 0 < k)
    (hsep : ((k * (r₀ - 1) : ℕ) : ℝ) < (1 - θ_near) * (n : ℝ))
    (hF : 2 * equitableMonoPairs n k ≤ n.choose 2)
    (hm : m ≤ n.choose 2 - equitableMonoPairs n k)
    (hne : (equitableColorings n k).Nonempty) :
    gnmExp n m (fun G => (equitableColoringCount G k : ℝ) ^ 2)
        / (gnmExp n m (fun G => (equitableColoringCount G k : ℝ))) ^ 2
      = gnmSecondMomentRegion (n := n) (m := m) (equitableColorings n k) (isRegionI r₀)
        + gnmSecondMomentRegion (n := n) (m := m) (equitableColorings n k) (isRegionII θ_near)
        + gnmSecondMomentRegion (n := n) (m := m) (equitableColorings n k) (isRegionIII r₀ θ_near) := by
  have hcard_pos : (0 : ℝ) < ((equitableColorings n k).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hch_pos : (0 : ℝ) < ((n.choose 2 - equitableMonoPairs n k).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hN_pos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hEpos : 0 < gnmExp n m (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ)) := by
    change 0 < gnmExp n m (fun G => (equitableColoringCount G k : ℝ))
    rw [gnmExp_equitableColoringCount hk]; positivity
  exact gnm_second_moment_three_region_decomp (equitableColorings n k) hsep
    (fun σ hσ τ hτ => by rw [card_monoEdges_of_equitable hk hσ, card_monoEdges_of_equitable hk hτ]; omega)
    (fun σ hσ => by rw [card_monoEdges_of_equitable hk hσ]; exact hm)
    hEpos

/-! ### Part 2: Uniform-Permutation Profile Bridge, Hoeffding's Lemma, & McDiarmid on `S_n` -/

/-- Set of all colorings `τ : Fin n → Fin k` with exact class-size profile `b : Fin k → ℕ`. -/
noncomputable def mapsWithProfile {n k : ℕ} (b : Fin k → ℕ) : Finset (Fin n → Fin k) :=
  (Finset.univ : Finset (Fin n → Fin k)).filter (fun τ => ∀ j : Fin k, (colorClassFinset τ j).card = b j)

/-- **Exact Uniform-Permutation Profile Bridge:**
For any base coloring `τ₀ : Fin n → Fin k` with profile `b`, every coloring `τ ∈ mapsWithProfile b`
is reached by the EXACT SAME number `∏ j, (b j)!` of permutations `π : Equiv.Perm (Fin n)` via
`v ↦ τ₀ (π v)`. Consequently, the uniform average over `mapsWithProfile b` equals the uniform
average over `Equiv.Perm (Fin n)` identically! -/
theorem avg_mapsWithProfile_eq_avg_perm {n k : ℕ} (b : Fin k → ℕ) (τ₀ : Fin n → Fin k)
    (hτ₀ : τ₀ ∈ mapsWithProfile (n := n) b) (Φ : (Fin n → Fin k) → ℝ) :
    (∑ τ ∈ mapsWithProfile (n := n) b, Φ τ) / ((mapsWithProfile (n := n) b).card : ℝ)
      = (∑ π : Equiv.Perm (Fin n), Φ (fun v => τ₀ (π v))) / (n.factorial : ℝ) := by
  have hb : ∀ j : Fin k, (colorClassFinset τ₀ j).card = b j := (Finset.mem_filter.mp hτ₀).2
  have hsum_b : ∑ j : Fin k, b j = n := by
    simp_rw [← hb]; exact sum_card_colorClassFinset τ₀
  have hcard_prod := card_maps_with_profile_mul_prod_factorial b hsum_b
  have hmap_in : ∀ π : Equiv.Perm (Fin n), (fun v => τ₀ (π v)) ∈ mapsWithProfile b := by
    intro π
    rw [mapsWithProfile, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    rw [← hb j]
    refine Finset.card_bij (fun v _ => π v) ?_ ?_ ?_
    · intro v hv; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
    · intro u _ v _ h; exact π.injective h
    · intro w hw
      refine ⟨π.symm w, ?_, π.apply_symm_apply w⟩
      simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      simpa using hw
  -- Every fiber `{π : Equiv.Perm (Fin n) | τ₀ ∘ π = τ}` has exact cardinality `∏ j, (b j)!`.
  have hfiber_card : ∀ τ ∈ mapsWithProfile b,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => (fun v => τ₀ (π v)) = τ)).card
        = ∏ j : Fin k, (b j).factorial := by
    intro τ hτ
    have hτb : ∀ j : Fin k, (colorClassFinset τ j).card = b j := (Finset.mem_filter.mp hτ).2
    -- Construct a bijection from `{π | τ₀ ∘ π = τ}` to `∀ j, {v // τ v = j} ≃ {w // τ₀ w = j}`.
    let F := {π : Equiv.Perm (Fin n) // (fun v => τ₀ (π v)) = τ}
    let G := ∀ j : Fin k, {v : Fin n // τ v = j} ≃ {w : Fin n // τ₀ w = j}
    have hEquiv : F ≃ G :=
      { toFun := fun π j =>
          { toFun := fun v => ⟨π.1 v.1, by have := congrFun π.2 v.1; exact this.trans v.2⟩
            invFun := fun w => ⟨π.1.symm w.1, by
              have h := congrFun π.2 (π.1.symm w.1)
              rw [Equiv.apply_symm_apply] at h
              exact h.symm.trans w.2⟩
            left_inv := fun v => Subtype.ext (π.1.symm_apply_apply v.1)
            right_inv := fun w => Subtype.ext (π.1.apply_symm_apply w.1) }
        invFun := fun g =>
          ⟨{ toFun := fun v => (g (τ v) ⟨v, rfl⟩).1
             invFun := fun w => ((g (τ₀ w)).symm ⟨w, rfl⟩).1
             left_inv := fun v => by
               have hw : τ₀ (g (τ v) ⟨v, rfl⟩).1 = τ v := (g (τ v) ⟨v, rfl⟩).2
               have : ∀ (j : Fin k) (hv : τ v = j),
                   ((g j).symm ⟨(g (τ v) ⟨v, rfl⟩).1, hw.trans hv⟩).1 = v := by
                 intro j hv; subst hv
                 exact congrArg Subtype.val ((g (τ v)).symm_apply_apply ⟨v, rfl⟩)
               exact this (τ₀ (g (τ v) ⟨v, rfl⟩).1) hw.symm
             right_inv := fun w => by
               have hv : τ ((g (τ₀ w)).symm ⟨w, rfl⟩).1 = τ₀ w := ((g (τ₀ w)).symm ⟨w, rfl⟩).2
               have : ∀ (j : Fin k) (hj : τ₀ w = j),
                   (g j ⟨((g (τ₀ w)).symm ⟨w, rfl⟩).1, hv.trans hj⟩).1 = w := by
                 intro j hj; subst hj
                 exact congrArg Subtype.val ((g (τ₀ w)).apply_symm_apply ⟨w, rfl⟩)
               exact this (τ ((g (τ₀ w)).symm ⟨w, rfl⟩).1) hv.symm },
           funext fun v => (g (τ v) ⟨v, rfl⟩).2⟩
        left_inv := fun π => by
          apply Subtype.ext; apply Equiv.ext; intro v; rfl
        right_inv := fun g => by
          funext j; apply Equiv.ext; intro ⟨v, hv⟩
          apply Subtype.ext; cases hv; rfl }
    have hcard_F : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => (fun v => τ₀ (π v)) = τ)).card = Fintype.card F := by
      rw [Fintype.card_subtype]
    have hcard_G : Fintype.card G = ∏ j : Fin k, (b j).factorial := by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hc1 : Fintype.card {v : Fin n // τ v = j} = b j := by
        rw [← hτb j, colorClassFinset, Fintype.card_subtype]
      have hc2 : Fintype.card {w : Fin n // τ₀ w = j} = b j := by
        rw [← hb j, colorClassFinset, Fintype.card_subtype]
      let e1 : {v : Fin n // τ v = j} ≃ Fin (b j) := Fintype.equivOfCardEq (by rw [hc1, Fintype.card_fin])
      let e2 : {w : Fin n // τ₀ w = j} ≃ Fin (b j) := Fintype.equivOfCardEq (by rw [hc2, Fintype.card_fin])
      have heq : ({v : Fin n // τ v = j} ≃ {w : Fin n // τ₀ w = j}) ≃ Equiv.Perm (Fin (b j)) :=
        { toFun := fun f => (e1.symm.trans f).trans e2
          invFun := fun f => (e1.trans f).trans e2.symm
          left_inv := fun f => by ext x; simp
          right_inv := fun f => by ext x; simp }
      rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]
    rw [hcard_F, Fintype.card_congr hEquiv, hcard_G]
  have hsum_eq :
      ∑ π : Equiv.Perm (Fin n), Φ (fun v => τ₀ (π v))
        = (∏ j : Fin k, ((b j).factorial : ℝ)) * ∑ τ ∈ mapsWithProfile b, Φ τ := by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := mapsWithProfile b) (g := fun π v => τ₀ (π v))
      (f := fun π => Φ (fun v => τ₀ (π v))) (fun π _ => hmap_in π)).symm
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hcongr : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => (fun v => τ₀ (π v)) = τ), Φ (fun v => τ₀ (π v)) = Φ τ := by
      intro π hπ
      rw [(Finset.mem_filter.mp hπ).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hfiber_card τ hτ]
    push_cast; rfl
  have hprod_pos : (0 : ℝ) < ∏ j : Fin k, ((b j).factorial : ℝ) :=
    Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcard_pos : (0 : ℝ) < ((mapsWithProfile b).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨τ₀, hτ₀⟩)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcard_R : ((mapsWithProfile (n := n) b).card : ℝ) * (∏ j : Fin k, ((b j).factorial : ℝ))
      = (n.factorial : ℝ) := by
    have h : (mapsWithProfile (n := n) b).card * ∏ j : Fin k, (b j).factorial = n.factorial := hcard_prod
    exact_mod_cast h
  rw [hsum_eq, ← hcard_R]
  field_simp [ne_of_gt hcard_pos, ne_of_gt hprod_pos]

/-- **Hoeffding's Lemma on Finite Probability Distributions:**
For any finite weights `w : ι → ℝ` (`w i ≥ 0`, `∑_{i ∈ s} w i = 1`) and values `X : ι → ℝ`
bounded in `[a, b]` with `b - a ≤ c` and mean `μ = ∑_{i ∈ s} w i * X i`, for EVERY `lam : ℝ`:
`∑_{i ∈ s} w i * exp (lam * (X i - μ)) ≤ exp (lam² * c² / 8)`. -/
theorem hoeffding_lemma_finset {ι : Type*} (s : Finset ι) (w X : ι → ℝ) {a b c : ℝ}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hX_lo : ∀ i ∈ s, a ≤ X i) (hX_hi : ∀ i ∈ s, X i ≤ b) (hba : b - a ≤ c) (lam : ℝ) :
    let μ := ∑ i ∈ s, w i * X i
    ∑ i ∈ s, w i * Real.exp (lam * (X i - μ)) ≤ Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  intro μ
  set Z : ℝ → ℝ := fun t => ∑ i ∈ s, w i * Real.exp (t * (X i - μ))
  set N1 : ℝ → ℝ := fun t => ∑ i ∈ s, w i * (X i - μ) * Real.exp (t * (X i - μ))
  set N2 : ℝ → ℝ := fun t => ∑ i ∈ s, w i * (X i - μ) ^ 2 * Real.exp (t * (X i - μ))
  have hZ_pos : ∀ t : ℝ, 0 < Z t := by
    intro t
    by_contra hle
    push Not at hle
    have hnn : ∀ i ∈ s, 0 ≤ w i * Real.exp (t * (X i - μ)) := fun i hi =>
      mul_nonneg (hw_nn i hi) (Real.exp_pos _).le
    have h0 : Z t = 0 := le_antisymm hle (Finset.sum_nonneg hnn)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0
    have hw0 : ∀ i ∈ s, w i = 0 := fun i hi =>
      (mul_eq_zero.mp (hall i hi)).resolve_right (ne_of_gt (Real.exp_pos _))
    have : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero hw0
    linarith
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (N1 t) t := fun t => by
    have hterm : ∀ i ∈ s, HasDerivAt (fun u : ℝ => w i * Real.exp (u * (X i - μ)))
        (w i * (X i - μ) * Real.exp (t * (X i - μ))) t := fun i _ => by
      have hlin : HasDerivAt (fun u : ℝ => u * (X i - μ)) (X i - μ) t := by
        simpa using (hasDerivAt_id t).mul_const (X i - μ)
      convert (hlin.exp).const_mul (w i) using 1; ring
    simpa [Z, N1] using HasDerivAt.fun_sum hterm
  have hN1_deriv : ∀ t : ℝ, HasDerivAt N1 (N2 t) t := fun t => by
    have hterm : ∀ i ∈ s, HasDerivAt (fun u : ℝ => w i * (X i - μ) * Real.exp (u * (X i - μ)))
        (w i * (X i - μ) ^ 2 * Real.exp (t * (X i - μ))) t := fun i _ => by
      have hlin : HasDerivAt (fun u : ℝ => u * (X i - μ)) (X i - μ) t := by
        simpa using (hasDerivAt_id t).mul_const (X i - μ)
      convert (hlin.exp).const_mul (w i * (X i - μ)) using 1; ring
    simpa [N1, N2] using HasDerivAt.fun_sum hterm
  set ψ : ℝ → ℝ := fun t => Real.log (Z t)
  set ψ' : ℝ → ℝ := fun t => N1 t / Z t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t =>
    (hZ_deriv t).log (ne_of_gt (hZ_pos t))
  have hψ'_deriv : ∀ t : ℝ, HasDerivAt ψ' ((N2 t * Z t - N1 t ^ 2) / Z t ^ 2) t := fun t => by
    have hq := (hN1_deriv t).div (hZ_deriv t) (ne_of_gt (hZ_pos t))
    convert hq using 1; ring
  -- Popoviciu variance bound: `(N2 t * Z t - N1 t ^ 2) / Z t ^ 2 ≤ c ^ 2 / 4` for all `t : ℝ`.
  have hvar_le : ∀ t : ℝ, (N2 t * Z t - N1 t ^ 2) / Z t ^ 2 ≤ c ^ 2 / 4 := by
    intro t
    set m := (a + b) / 2 - μ
    have hZ_ne : Z t ≠ 0 := ne_of_gt (hZ_pos t)
    have hid : (N2 t * Z t - N1 t ^ 2) / Z t ^ 2
        = (∑ i ∈ s, (w i * Real.exp (t * (X i - μ)) / Z t) * ((X i - μ) - m) ^ 2)
          - (N1 t / Z t - m) ^ 2 := by
      have h1 : ∑ i ∈ s, (w i * Real.exp (t * (X i - μ)) / Z t) * ((X i - μ) - m) ^ 2
          = N2 t / Z t - 2 * m * (N1 t / Z t) + m ^ 2 := by
        have hsplit : ∀ i ∈ s,
            (w i * Real.exp (t * (X i - μ)) / Z t) * ((X i - μ) - m) ^ 2
              = (w i * (X i - μ) ^ 2 * Real.exp (t * (X i - μ))) / Z t
                - 2 * m * ((w i * (X i - μ) * Real.exp (t * (X i - μ))) / Z t)
                + m ^ 2 * ((w i * Real.exp (t * (X i - μ))) / Z t) := fun i _ => by ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
        change N2 t / Z t - 2 * m * (N1 t / Z t) + m ^ 2 * (Z t / Z t) = _
        rw [div_self hZ_ne, mul_one]
      rw [h1]; field_simp [hZ_ne]; ring
    rw [hid]
    have hpt : ∑ i ∈ s, (w i * Real.exp (t * (X i - μ)) / Z t) * ((X i - μ) - m) ^ 2 ≤ c ^ 2 / 4 := by
      calc
        ∑ i ∈ s, (w i * Real.exp (t * (X i - μ)) / Z t) * ((X i - μ) - m) ^ 2
            ≤ ∑ i ∈ s, (w i * Real.exp (t * (X i - μ)) / Z t) * (c ^ 2 / 4) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hp_nn : 0 ≤ w i * Real.exp (t * (X i - μ)) / Z t :=
                div_nonneg (mul_nonneg (hw_nn i hi) (Real.exp_pos _).le) (hZ_pos t).le
              have hdiff : |(X i - μ) - m| ≤ c / 2 := by
                have hrew : (X i - μ) - m = X i - (a + b) / 2 := by dsimp only [m]; ring
                rw [hrew, abs_le]
                have hlo := hX_lo i hi; have hhi := hX_hi i hi
                constructor <;> linarith
              have hsq : ((X i - μ) - m) ^ 2 ≤ c ^ 2 / 4 := by
                have hc_nn : 0 ≤ c := by linarith [hX_lo i hi, hX_hi i hi]
                have h1 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
                rw [sq_abs] at h1; linarith
              exact mul_le_mul_of_nonneg_left hsq hp_nn
        _ = (Z t / Z t) * (c ^ 2 / 4) := by rw [← Finset.sum_mul, ← Finset.sum_div]
        _ = c ^ 2 / 4 := by rw [div_self hZ_ne, one_mul]
    nlinarith [sq_nonneg (N1 t / Z t - m)]
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ, Z]; simp [hw_sum]
  have hψ'0 : ψ' 0 = 0 := by
    dsimp only [ψ', N1, Z]
    have hnum : ∑ i ∈ s, w i * (X i - μ) * Real.exp (0 * (X i - μ)) = 0 := by
      simp only [zero_mul, Real.exp_zero, mul_one]
      have hsplit : ∀ i ∈ s, w i * (X i - μ) = w i * X i - μ * w i := fun i _ => by ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, mul_one]
      dsimp only [μ]; ring
    rw [hnum, zero_div]
  -- `g(t) := c² / 4 * t - ψ'(t)` is monotone and `g(0) = 0`.
  let g : ℝ → ℝ := fun t => c ^ 2 / 4 * t - ψ' t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (c ^ 2 / 4 - (N2 t * Z t - N1 t ^ 2) / Z t ^ 2) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => c ^ 2 / 4 * u) (c ^ 2 / 4) t := by
      simpa using (hasDerivAt_id t).const_mul (c ^ 2 / 4)
    exact h1.fun_sub (hψ'_deriv t)
  have hg_mono : Monotone g := monotone_of_deriv_nonneg
    (fun t => (hg_deriv t).differentiableAt)
    (fun t => by rw [(hg_deriv t).deriv]; linarith [hvar_le t])
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [mul_zero, hψ'0, sub_self]
  let f : ℝ → ℝ := fun t => c ^ 2 / 8 * t ^ 2 - ψ t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => c ^ 2 / 8 * u ^ 2) (c ^ 2 / 4 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (c ^ 2 / 8) using 1; ring
    exact h1.fun_sub (hψ_deriv t)
  have hf0 : f 0 = 0 := by dsimp only [f]; rw [zero_pow (by decide), mul_zero, hψ0, sub_self]
  have hlog_le : ψ lam ≤ lam ^ 2 * c ^ 2 / 8 := by
    rcases le_or_gt 0 lam with hlam | hlam
    · have hf_mono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun t => (hf_deriv t).differentiableAt.continuousAt).continuousOn
        (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [interior_Ici] at ht; rw [(hf_deriv t).deriv]; linarith [hg_mono ht.le])
      have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hlam) hlam
      dsimp only [f] at h0; linarith
    · have hf_anti : AntitoneOn f (Set.Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (continuous_iff_continuousAt.mpr fun t => (hf_deriv t).differentiableAt.continuousAt).continuousOn
        (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [interior_Iic] at ht; rw [(hf_deriv t).deriv]; linarith [hg_mono ht.le])
      have h0 := hf_anti (Set.mem_Iic.mpr hlam.le) (Set.mem_Iic.mpr le_rfl) hlam.le
      dsimp only [f] at h0; linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (hZ_pos lam)] at hexp

/-- Extend a permutation `σ : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))` fixing `Fin.last n`. -/
private def extendPermLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (σ i))
  invFun := Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (σ.symm i))
  left_inv := fun x => by
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp
    · simp
  right_inv := fun x => by
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp
    · simp

private lemma extendPermLast_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendPermLast σ (Fin.last n) = Fin.last n := by
  simp [extendPermLast]

private lemma extendPermLast_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPermLast σ (Fin.castSucc i) = Fin.castSucc (σ i) := by
  simp [extendPermLast]

private lemma extendPermLast_mul_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : Fin n) :
    extendPermLast (σ * Equiv.swap u v)
      = extendPermLast σ * Equiv.swap (Fin.castSucc u) (Fin.castSucc v) := by
  apply Equiv.ext
  intro x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · have hu : Fin.last n ≠ Fin.castSucc u := (Fin.castSucc_lt_last u).ne'
    have hv : Fin.last n ≠ Fin.castSucc v := (Fin.castSucc_lt_last v).ne'
    simp [Equiv.Perm.mul_apply, extendPermLast_last, Equiv.swap_apply_of_ne_of_ne hu hv]
  · simp only [Equiv.Perm.mul_apply, extendPermLast_castSucc]
    by_cases hiu : i = u
    · subst hiu; simp [Equiv.swap_apply_left, extendPermLast_castSucc]
    · by_cases hiv : i = v
      · subst hiv; simp [Equiv.swap_apply_right, extendPermLast_castSucc]
      · have h1 : Fin.castSucc i ≠ Fin.castSucc u := fun h => hiu (Fin.castSucc_inj.mp h)
        have h2 : Fin.castSucc i ≠ Fin.castSucc v := fun h => hiv (Fin.castSucc_inj.mp h)
        simp [Equiv.swap_apply_of_ne_of_ne hiu hiv, Equiv.swap_apply_of_ne_of_ne h1 h2,
          extendPermLast_castSucc]

/-- Restrict a permutation of `Fin (n + 1)` fixing `Fin.last n` to `Fin n`. -/
private def restrictPermLast {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hfix : τ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) where
  toFun := fun i => (τ (Fin.castSucc i)).castPred (by
    intro h; have := τ.injective (h.trans hfix.symm); exact (Fin.castSucc_lt_last i).ne this)
  invFun := fun i => (τ.symm (Fin.castSucc i)).castPred (by
    intro h
    have hfix_inv : τ.symm (Fin.last n) = Fin.last n := by
      simpa [hfix] using (τ.symm_apply_apply (Fin.last n))
    have := τ.symm.injective (h.trans hfix_inv.symm)
    exact (Fin.castSucc_lt_last i).ne this)
  left_inv := fun i => by
    apply Fin.castSucc_inj.mp
    simp [Fin.castSucc_castPred]
  right_inv := fun i => by
    apply Fin.castSucc_inj.mp
    simp [Fin.castSucc_castPred]

private lemma restrictPermLast_castSucc {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hfix : τ (Fin.last n) = Fin.last n) (i : Fin n) :
    Fin.castSucc (restrictPermLast τ hfix i) = τ (Fin.castSucc i) := by
  simp [restrictPermLast, Fin.castSucc_castPred]

/-- Bijection between `Fin (n + 1) × Equiv.Perm (Fin n)` and `Equiv.Perm (Fin (n + 1))`
factoring out `π (Fin.last n) = w` via `(w, σ) ↦ Equiv.swap w (Fin.last n) * extendPermLast σ`. -/
private def permSplitLastEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun := fun p => Equiv.swap p.1 (Fin.last n) * extendPermLast p.2
  invFun := fun π =>
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (π (Fin.last n)) (Fin.last n) * π
    have hfix : τ (Fin.last n) = Fin.last n := by
      simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    (π (Fin.last n), restrictPermLast τ hfix)
  left_inv := fun ⟨w, σ⟩ => by
    apply Prod.ext
    · simp [Equiv.Perm.mul_apply, extendPermLast_last]
    · apply Equiv.ext; intro i
      apply Fin.castSucc_inj.mp
      dsimp only
      rw [restrictPermLast_castSucc, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          extendPermLast_last, Equiv.swap_apply_right, Equiv.Perm.mul_apply,
          extendPermLast_castSucc]
      simp
  right_inv := fun π => by
    apply Equiv.ext; intro x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [Equiv.Perm.mul_apply, extendPermLast_last]
    · simp only [Equiv.Perm.mul_apply, extendPermLast_castSucc, restrictPermLast_castSucc]
      simp

/-- **McDiarmid's Permutation MGF Inequality on `Equiv.Perm (Fin n)` (First-Principles):**
For every `n : ℕ`, `c ≥ 0`, and every transposition-`c`-Lipschitz function
`f : Equiv.Perm (Fin n) → ℝ` (`|f (π * Equiv.swap u v) - f π| ≤ c`), writing
`μ := (∑ π : Equiv.Perm (Fin n), f π) / n!`, for EVERY `lam : ℝ`:
`(∑ π : Equiv.Perm (Fin n), exp (lam * (f π - μ))) / n! ≤ exp (n * lam² * c² / 8)`. -/
theorem perm_mcdiarmid_mgf : ∀ (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ) {c : ℝ}
    (_hc : 0 ≤ c)
    (_hlip : ∀ (π : Equiv.Perm (Fin n)) (u v : Fin n),
      |f (π * Equiv.swap u v) - f π| ≤ c) (lam : ℝ),
    let μ := (∑ π : Equiv.Perm (Fin n), f π) / (n.factorial : ℝ)
    (∑ π : Equiv.Perm (Fin n), Real.exp (lam * (f π - μ))) / (n.factorial : ℝ)
      ≤ Real.exp ((n : ℝ) * lam ^ 2 * c ^ 2 / 8)
  | 0, f, c, hc, _, lam => by
    intro μ
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext π; simp [Subsingleton.elim π 1]
    have hμ : μ = f 1 := by dsimp only [μ]; rw [hcard]; simp
    rw [hcard, hμ]; simp
  | n + 1, f, c, hc, hlip, lam => by
    intro μ
    set g : Fin (n + 1) → Equiv.Perm (Fin n) → ℝ :=
      fun w σ => f (Equiv.swap w (Fin.last n) * extendPermLast σ)
    set μw : Fin (n + 1) → ℝ := fun w => (∑ σ : Equiv.Perm (Fin n), g w σ) / (n.factorial : ℝ)
    have hfac_n : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hfac_n1 : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
    have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hfac_succ : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    -- 1. Transport sums over `S_{n+1}` to `∑ w, ∑ σ`.
    have hsum_f : ∑ π : Equiv.Perm (Fin (n + 1)), f π
        = ∑ w : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n), g w σ := by
      have hprod : ∑ p : Fin (n + 1) × Equiv.Perm (Fin n), g p.1 p.2
          = ∑ w : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n), g w σ := Fintype.sum_prod_type _
      rw [← hprod]
      exact (Fintype.sum_equiv (permSplitLastEquiv n) (fun p => g p.1 p.2) f (fun _ => rfl)).symm
    have hμ_avg : μ = ∑ w : Fin (n + 1), (1 / ((n + 1 : ℕ) : ℝ)) * μw w := by
      dsimp only [μ, μw]
      rw [hsum_f, hfac_succ, Finset.sum_div, ← Finset.mul_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    -- 2. Each fiber `σ ↦ g w σ` is transposition-`c`-Lipschitz on `S_n`.
    have hlip_w : ∀ (w : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (u v : Fin n),
        |g w (σ * Equiv.swap u v) - g w σ| ≤ c := by
      intro w σ u v
      dsimp only [g]
      rw [extendPermLast_mul_swap, ← mul_assoc]
      exact hlip (Equiv.swap w (Fin.last n) * extendPermLast σ) (Fin.castSucc u) (Fin.castSucc v)
    -- 3. Any two conditional means `μw w₁, μw w₂` differ by at most `c` via single-swap fiber coupling!
    have hmean_diff : ∀ w₁ w₂ : Fin (n + 1), |μw w₂ - μw w₁| ≤ c := by
      intro w₁ w₂
      -- Define coupling bijection `Ψ : S_n → S_n` such that `π_{w₂}(Ψ σ) = π_{w₁}(σ) * swap last (π_{w₁}(σ)⁻¹ w₂)`.
      let π₁ : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) :=
        fun σ => Equiv.swap w₁ (Fin.last n) * extendPermLast σ
      let Φ : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) :=
        fun σ => π₁ σ * Equiv.swap (Fin.last n) ((π₁ σ).symm w₂)
      have hΦ_last : ∀ σ : Equiv.Perm (Fin n), Φ σ (Fin.last n) = w₂ := fun σ => by
        simp [Φ, Equiv.Perm.mul_apply]
      let Ψ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) :=
        fun σ => ((permSplitLastEquiv n).symm (Φ σ)).2
      have hΦ_eq : ∀ σ : Equiv.Perm (Fin n),
          Equiv.swap w₂ (Fin.last n) * extendPermLast (Ψ σ) = Φ σ := fun σ => by
        have h1 : ((permSplitLastEquiv n).symm (Φ σ)).1 = w₂ := by
          simp [permSplitLastEquiv, hΦ_last σ]
        have h2 := (permSplitLastEquiv n).apply_symm_apply (Φ σ)
        change Equiv.swap ((permSplitLastEquiv n).symm (Φ σ)).1 (Fin.last n)
            * extendPermLast ((permSplitLastEquiv n).symm (Φ σ)).2 = Φ σ at h2
        rwa [h1] at h2
      have hΨ_inj : Function.Injective Ψ := by
        intro σ₁ σ₂ hEq
        have hΦeq : Φ σ₁ = Φ σ₂ := by rw [← hΦ_eq σ₁, ← hΦ_eq σ₂, hEq]
        -- Recover `π₁ σ` from `Φ σ` via `Φ σ * swap last ((Φ σ)⁻¹ w₁)`!
        have hrec : ∀ σ : Equiv.Perm (Fin n),
            Φ σ * Equiv.swap (Fin.last n) ((Φ σ).symm w₁) = π₁ σ := by
          intro σ
          by_cases hw : w₁ = w₂
          · subst hw
            have hsym : (π₁ σ).symm w₁ = Fin.last n := by
              apply (π₁ σ).injective; simp [π₁, Equiv.Perm.mul_apply, extendPermLast_last]
            have hΦ1 : Φ σ = π₁ σ := by dsimp only [Φ]; rw [hsym, Equiv.swap_self]; exact mul_one _
            rw [hΦ1, hsym, Equiv.swap_self]; exact mul_one _
          · have hπ1_last : π₁ σ (Fin.last n) = w₁ := by
              simp [π₁, Equiv.Perm.mul_apply, extendPermLast_last]
            have hv_ne : (π₁ σ).symm w₂ ≠ Fin.last n := by
              intro hEq'
              have := congrArg (π₁ σ) hEq'
              rw [Equiv.apply_symm_apply, hπ1_last] at this
              exact hw this.symm
            have hΦ_sym : (Φ σ).symm w₁ = (π₁ σ).symm w₂ := by
              apply (Φ σ).injective
              rw [Equiv.apply_symm_apply]
              simp [Φ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hπ1_last]
            rw [hΦ_sym]
            simp [Φ, mul_assoc]
        have hπeq : π₁ σ₁ = π₁ σ₂ := by rw [← hrec σ₁, ← hrec σ₂, hΦeq]
        have hext : extendPermLast σ₁ = extendPermLast σ₂ := mul_left_cancel hπeq
        apply Equiv.ext; intro i
        apply Fin.castSucc_inj.mp
        have := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e (Fin.castSucc i)) hext
        simpa [extendPermLast_castSucc] using this
      have hΨ_bij : Function.Bijective Ψ := (Finite.injective_iff_bijective).mp hΨ_inj
      have hsum_reidx : ∑ σ : Equiv.Perm (Fin n), g w₂ σ = ∑ σ : Equiv.Perm (Fin n), g w₂ (Ψ σ) :=
        (Fintype.sum_bijective Ψ hΨ_bij _ _ (fun _ => rfl)).symm
      dsimp only [μw]
      rw [hsum_reidx, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hfac_n,
          div_le_iff₀ hfac_n]
      calc
        |∑ σ : Equiv.Perm (Fin n), (g w₂ (Ψ σ) - g w₁ σ)|
            ≤ ∑ σ : Equiv.Perm (Fin n), |g w₂ (Ψ σ) - g w₁ σ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin n), c := Finset.sum_le_sum fun σ _ => by
              dsimp only [g]
              rw [hΦ_eq σ]
              exact hlip (π₁ σ) (Fin.last n) ((π₁ σ).symm w₂)
        _ = c * (n.factorial : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
                mul_comm]
    -- 4. Apply IH on each fiber `w`, then Hoeffding's lemma on `{μw w}`!
    have hsum_exp :
        ∑ π : Equiv.Perm (Fin (n + 1)), Real.exp (lam * (f π - μ))
          = ∑ w : Fin (n + 1), Real.exp (lam * (μw w - μ))
              * ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * (g w σ - μw w)) := by
      have h1 : ∑ π : Equiv.Perm (Fin (n + 1)), Real.exp (lam * (f π - μ))
          = ∑ w : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * (g w σ - μ)) := by
        have hprod : ∑ p : Fin (n + 1) × Equiv.Perm (Fin n), Real.exp (lam * (g p.1 p.2 - μ))
            = ∑ w : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n), Real.exp (lam * (g w σ - μ)) :=
          Fintype.sum_prod_type _
        rw [← hprod]
        exact (Fintype.sum_equiv (permSplitLastEquiv n)
          (fun p => Real.exp (lam * (g p.1 p.2 - μ)))
          (fun π => Real.exp (lam * (f π - μ))) (fun _ => rfl)).symm
      rw [h1]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    have hIH_step :
        (∑ π : Equiv.Perm (Fin (n + 1)), Real.exp (lam * (f π - μ))) / ((n + 1).factorial : ℝ)
          ≤ (∑ w : Fin (n + 1), (1 / ((n + 1 : ℕ) : ℝ)) * Real.exp (lam * (μw w - μ)))
              * Real.exp ((n : ℝ) * lam ^ 2 * c ^ 2 / 8) := by
      rw [hsum_exp, hfac_succ, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ => ?_
      have hih := perm_mcdiarmid_mgf n (g w) hc (hlip_w w) lam
      have hrew : Real.exp (lam * (μw w - μ)) * (∑ σ : Equiv.Perm (Fin n), Real.exp (lam * (g w σ - μw w)))
            / (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))
          = (1 / ((n + 1 : ℕ) : ℝ)) * Real.exp (lam * (μw w - μ))
              * ((∑ σ : Equiv.Perm (Fin n), Real.exp (lam * (g w σ - μw w))) / (n.factorial : ℝ)) := by
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hih (by positivity)
    -- Apply Hoeffding's lemma to `w ↦ μw w` with range `[a, b]` of width `≤ c`:
    have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨w_min, _, hw_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1))) μw hne
    obtain ⟨w_max, _, hw_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1))) μw hne
    have hba : μw w_max - μw w_min ≤ c := (abs_le.mp (hmean_diff w_min w_max)).2
    have hhoeff := hoeffding_lemma_finset (Finset.univ : Finset (Fin (n + 1)))
      (fun _ => 1 / ((n + 1 : ℕ) : ℝ)) μw
      (fun _ _ => by positivity)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
            div_self (ne_of_gt hnp1_pos)])
      (fun w _ => hw_min w (Finset.mem_univ w))
      (fun w _ => hw_max w (Finset.mem_univ w))
      hba lam
    rw [← hμ_avg] at hhoeff
    have hcomb := le_trans hIH_step (mul_le_mul_of_nonneg_right hhoeff (Real.exp_pos _).le)
    refine le_trans hcomb (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **McDiarmid's Permutation Bounded-Differences Concentration Inequality on `Equiv.Perm (Fin n)`:**
For every `n ≥ 1`, `c > 0`, `t ≥ 0`, and every transposition-`c`-Lipschitz function
`f : Equiv.Perm (Fin n) → ℝ` with mean `μ := (∑ π, f π) / n!`:
`#({π : Equiv.Perm (Fin n) | t ≤ |f π - μ|}) / n! ≤ 2 * exp(-2 * t² / (n * c²))`. -/
theorem perm_mcdiarmid_concentration {n : ℕ} (hn : 1 ≤ n)
    (f : Equiv.Perm (Fin n) → ℝ) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hlip : ∀ (π : Equiv.Perm (Fin n)) (u v : Fin n),
      |f (π * Equiv.swap u v) - f π| ≤ c) :
    let μ := (∑ π : Equiv.Perm (Fin n), f π) / (n.factorial : ℝ)
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ |f π - μ|)).card : ℝ)
        / (n.factorial : ℝ)
      ≤ 2 * Real.exp (-2 * t ^ 2 / ((n : ℝ) * c ^ 2)) := by
  intro μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  set lam : ℝ := 4 * t / ((n : ℝ) * c ^ 2)
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  -- Upper tail: `P(f π - μ ≥ t) ≤ exp(-2 t² / (n c²))`
  have htail : ∀ (g : Equiv.Perm (Fin n) → ℝ),
      (∀ π u v, |g (π * Equiv.swap u v) - g π| ≤ c) →
      let μg := (∑ π : Equiv.Perm (Fin n), g π) / (n.factorial : ℝ)
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ g π - μg)).card : ℝ)
          / (n.factorial : ℝ)
        ≤ Real.exp (-2 * t ^ 2 / ((n : ℝ) * c ^ 2)) := by
    intro g hglip μg
    have hmgf := perm_mcdiarmid_mgf n g hc.le hglip lam
    have hmk : Real.exp (lam * t)
        * ((((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ g π - μg)).card : ℝ)
            / (n.factorial : ℝ))
        ≤ (∑ π : Equiv.Perm (Fin n), Real.exp (lam * (g π - μg))) / (n.factorial : ℝ) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hfac_pos.le
      calc
        Real.exp (lam * t)
            * (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ g π - μg)).card : ℝ)
            = ∑ _π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ g π - μg),
                Real.exp (lam * t) := by simp [mul_comm]
        _ ≤ ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ g π - μg),
                Real.exp (lam * (g π - μg)) := by
              refine Finset.sum_le_sum fun π hπ => Real.exp_le_exp.mpr ?_
              exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hπ).2 hlam_nn
        _ ≤ ∑ π : Equiv.Perm (Fin n), Real.exp (lam * (g π - μg)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    have hle := le_trans hmk hmgf
    have hdiv := (le_div_iff₀' (Real.exp_pos (lam * t))).mpr hle
    refine le_trans hdiv (le_of_eq ?_)
    rw [← Real.exp_sub]; congr 1
    dsimp only [lam]; field_simp [ne_of_gt hn_pos, ne_of_gt hc]; ring
  have hup := htail f hlip
  have hdn_lip : ∀ π u v, |(-f (π * Equiv.swap u v)) - (-f π)| ≤ c := fun π u v => by
    have hrew : -f (π * Equiv.swap u v) - -f π = -(f (π * Equiv.swap u v) - f π) := by ring
    rw [hrew, abs_neg]; exact hlip π u v
  have hdn := htail (fun π => -f π) hdn_lip
  have hμneg : (∑ π : Equiv.Perm (Fin n), -f π) / (n.factorial : ℝ) = -μ := by
    dsimp only [μ]; rw [Finset.sum_neg_distrib, neg_div]
  rw [hμneg] at hdn
  -- Union bound: `{t ≤ |f π - μ|} ⊆ {t ≤ f π - μ} ∪ {t ≤ -f π - (-μ)}`
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ |f π - μ|)
      ⊆ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ f π - μ))
        ∪ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ -f π - -μ)) := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hπ ⊢
    rcases le_abs.mp hπ with h | h
    · left; exact h
    · right; linarith
  have hcard_le : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ |f π - μ|)).card : ℝ)
      ≤ (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ f π - μ)).card : ℝ)
        + (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ -f π - -μ)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hdiv_le := div_le_div_of_nonneg_right hcard_le hfac_pos.le
  rw [add_div] at hdiv_le
  linarith

/-! #### Centered Bilinear Functional `Q0` on `overlapMatrix σ (τ ∘ π)` -/

/-- Centered row weight `x_i = (|C_i(σ)| - 1) - 2 F(σ) / n`. -/
noncomputable def centeredX {n k : ℕ} (σ : Fin n → Fin k) (i : Fin k) : ℝ :=
  (((colorClassFinset σ i).card : ℝ) - 1) - (2 * ((monoEdges σ).card : ℝ)) / (n : ℝ)

/-- Centered column weight `y_j = (|C_j(τ)| - 1) - 2 F(τ) / n`. -/
noncomputable def centeredY {n k : ℕ} (τ : Fin n → Fin k) (j : Fin k) : ℝ :=
  (((colorClassFinset τ j).card : ℝ) - 1) - (2 * ((monoEdges τ).card : ℝ)) / (n : ℝ)

/-- Centered bilinear functional `Q₀(π) = ∑_{i, j} M(σ, τ ∘ π)_{ij} * x_i * y_j`. -/
noncomputable def Q0 {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k,
    (overlapMatrix σ (fun v => τ (π v)) i j : ℝ) * centeredX σ i * centeredY τ j

private lemma sum_overlapMatrix_perm_col {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n))
    (i : Fin k) :
    ∑ j : Fin k, overlapMatrix σ (fun v => τ (π v)) i j = (colorClassFinset σ i).card :=
  sum_overlapMatrix_col σ (fun v => τ (π v)) i

private lemma sum_overlapMatrix_perm_row {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n))
    (j : Fin k) :
    ∑ i : Fin k, overlapMatrix σ (fun v => τ (π v)) i j = (colorClassFinset τ j).card := by
  rw [sum_overlapMatrix_row σ (fun v => τ (π v)) j]
  refine Finset.card_bij (fun v _ => π v) ?_ ?_ ?_
  · intro v hv; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
  · intro u _ v _ h; exact π.injective h
  · intro w hw
    refine ⟨π.symm w, ?_, π.apply_symm_apply w⟩
    simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    simpa using hw

private lemma sum_overlapMatrix_weighted {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n))
    (f g : Fin k → ℝ) :
    ∑ i : Fin k, ∑ j : Fin k, (overlapMatrix σ (fun v => τ (π v)) i j : ℝ) * f i * g j
      = ∑ v : Fin n, f (σ v) * g (τ (π v)) := by
  have hfiber : ∀ i j : Fin k,
      (overlapMatrix σ (fun v => τ (π v)) i j : ℝ) * f i * g j
        = ∑ v ∈ Finset.univ.filter (fun v : Fin n => σ v = i ∧ τ (π v) = j), f (σ v) * g (τ (π v)) := by
    intro i j
    unfold overlapMatrix
    rw [Finset.sum_congr rfl (fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv; rw [hv.1, hv.2])]
    simp [mul_assoc]
  simp_rw [hfiber]
  have hpair : ∑ i : Fin k, ∑ j : Fin k,
        ∑ v ∈ Finset.univ.filter (fun v : Fin n => σ v = i ∧ τ (π v) = j), f (σ v) * g (τ (π v))
      = ∑ p : Fin k × Fin k,
        ∑ v ∈ Finset.univ.filter (fun v : Fin n => (σ v, τ (π v)) = p), f (σ v) * g (τ (π v)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v; simp [Prod.ext_iff]
  rw [hpair]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

private lemma Q0_eq_vertex_sum_e2e {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) :
    Q0 σ τ π = ∑ v : Fin n, centeredX σ (σ v) * centeredY τ (τ (π v)) :=
  sum_overlapMatrix_weighted σ τ π (centeredX σ) (centeredY τ)

private lemma sum_class_centeredX {n k : ℕ} (hn : 0 < n) (σ : Fin n → Fin k) :
    ∑ i : Fin k, ((colorClassFinset σ i).card : ℝ) * centeredX σ i = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold centeredX
  have hsplit : ∀ i : Fin k,
      ((colorClassFinset σ i).card : ℝ)
        * (((colorClassFinset σ i).card : ℝ) - 1 - 2 * ((monoEdges σ).card : ℝ) / (n : ℝ))
      = ((colorClassFinset σ i).card : ℝ) * (((colorClassFinset σ i).card : ℝ) - 1)
        - (2 * ((monoEdges σ).card : ℝ) / (n : ℝ)) * ((colorClassFinset σ i).card : ℝ) := fun i => by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ i : Fin k, ((colorClassFinset σ i).card : ℝ) * (((colorClassFinset σ i).card : ℝ) - 1)
      = 2 * ((monoEdges σ).card : ℝ) := by
    rw [card_monoEdges, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [choose_two_cast]; ring
  have h2 : ∑ i : Fin k, ((colorClassFinset σ i).card : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_card_colorClassFinset σ
  rw [h1, h2]; field_simp [hn_ne]; ring

/-- **Exact Centered Bilinear Identity on `Equiv.Perm (Fin n)` (Paper 13 Eq. (4.3)):**
`∑_{i, j} M(σ, τ ∘ π)_{ij} * (a_i - 1) * (b_j - 1) = 4 * F(σ) * F(τ) / n + Q₀(π)`. -/
theorem centered_bilinear_identity {n k : ℕ} (hn : 0 < n)
    (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) :
    ∑ i : Fin k, ∑ j : Fin k,
        (overlapMatrix σ (fun v => τ (π v)) i j : ℝ)
          * (((colorClassFinset σ i).card : ℝ) - 1)
          * (((colorClassFinset τ j).card : ℝ) - 1)
      = 4 * ((monoEdges σ).card : ℝ) * ((monoEdges τ).card : ℝ) / (n : ℝ) + Q0 σ τ π := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  set xbar : ℝ := 2 * ((monoEdges σ).card : ℝ) / (n : ℝ)
  set ybar : ℝ := 2 * ((monoEdges τ).card : ℝ) / (n : ℝ)
  have hterm : ∀ i j : Fin k,
      (overlapMatrix σ (fun v => τ (π v)) i j : ℝ)
          * (((colorClassFinset σ i).card : ℝ) - 1) * (((colorClassFinset τ j).card : ℝ) - 1)
        = (overlapMatrix σ (fun v => τ (π v)) i j : ℝ) * centeredX σ i * centeredY τ j
          + ybar * ((overlapMatrix σ (fun v => τ (π v)) i j : ℝ) * centeredX σ i)
          + xbar * ((overlapMatrix σ (fun v => τ (π v)) i j : ℝ) * centeredY τ j)
          + (xbar * ybar) * (overlapMatrix σ (fun v => τ (π v)) i j : ℝ) := by
    intro i j; unfold centeredX centeredY; dsimp only [xbar, ybar]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hX : ∑ i : Fin k, ∑ j : Fin k,
      (overlapMatrix σ (fun v => τ (π v)) i j : ℝ) * centeredX σ i = 0 := by
    have h1 : ∀ i : Fin k, ∑ j : Fin k, (overlapMatrix σ (fun v => τ (π v)) i j : ℝ) * centeredX σ i
        = ((colorClassFinset σ i).card : ℝ) * centeredX σ i := fun i => by
      rw [← Finset.sum_mul]; congr 1; exact_mod_cast sum_overlapMatrix_perm_col σ τ π i
    simp_rw [h1]; exact sum_class_centeredX hn σ
  have hY : ∑ i : Fin k, ∑ j : Fin k,
      (overlapMatrix σ (fun v => τ (π v)) i j : ℝ) * centeredY τ j = 0 := by
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin k, ∑ i : Fin k, (overlapMatrix σ (fun v => τ (π v)) i j : ℝ) * centeredY τ j
        = ((colorClassFinset τ j).card : ℝ) * centeredY τ j := fun j => by
      rw [← Finset.sum_mul]; congr 1; exact_mod_cast sum_overlapMatrix_perm_row σ τ π j
    simp_rw [h1]; exact sum_class_centeredX hn τ
  have hN : ∑ i : Fin k, ∑ j : Fin k, (overlapMatrix σ (fun v => τ (π v)) i j : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_overlapMatrix_total σ (fun v => τ (π v))
  change Q0 σ τ π + ybar * _ + xbar * _ + _ = _
  rw [hX, hY, hN]
  dsimp only [xbar, ybar]; field_simp [hn_ne]; ring

/-- Exact zero group-sum of `Q₀` over `Equiv.Perm (Fin n)`. -/
theorem sum_perm_Q0_eq_zero {n k : ℕ} (σ τ : Fin n → Fin k) :
    ∑ π : Equiv.Perm (Fin n), Q0 σ τ π = 0 := by
  simp_rw [Q0_eq_vertex_sum_e2e]
  rw [Finset.sum_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine Finset.sum_eq_zero fun v _ => ?_
    simp_rw [← Finset.mul_sum]
    suffices h : ∑ π : Equiv.Perm (Fin n), centeredY τ (τ (π v)) = 0 by rw [h, mul_zero]
    let w₀ : Fin n := ⟨0, hn⟩
    have hcard_eq : ∀ w : Fin n,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π v = w)).card
          = (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π v = w₀)).card := fun w => by
      refine Finset.card_bij (fun π _ => Equiv.swap w w₀ * π) ?_ ?_ ?_
      · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simp [Equiv.Perm.mul_apply, hπ]
      · intro π₁ _ π₂ _ heq; exact mul_left_cancel heq
      · intro π' hπ'
        refine ⟨Equiv.swap w w₀ * π', ?_, by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ' ⊢
        simp [Equiv.Perm.mul_apply, hπ']
    have hfib : ∑ π : Equiv.Perm (Fin n), centeredY τ (τ (π v))
        = ∑ w : Fin n,
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π v = w)).card : ℝ)
              * centeredY τ (τ w) := by
      have h := (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (t := (Finset.univ : Finset (Fin n)))
        (g := fun π => π v) (f := fun π => centeredY τ (τ (π v)))
        (fun _ _ => Finset.mem_univ _)).symm
      rw [h]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_congr rfl (fun π hπ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ; rw [hπ])]
      simp
    have hsum_v : ∑ w : Fin n, centeredY τ (τ w) = 0 := by
      have h1 : ∑ j : Fin k, ((colorClassFinset τ j).card : ℝ) * centeredY τ j = 0 :=
        sum_class_centeredX hn τ
      have h2 : ∑ j : Fin k, ((colorClassFinset τ j).card : ℝ) * centeredY τ j
          = ∑ w : Fin n, centeredY τ (τ w) := by
        have hf : ∀ j : Fin k, ((colorClassFinset τ j).card : ℝ) * centeredY τ j
            = ∑ w ∈ Finset.univ.filter (fun w : Fin n => τ w = j), centeredY τ (τ w) := fun j => by
          unfold colorClassFinset
          rw [Finset.sum_congr rfl (fun w hw => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw; rw [hw])]
          simp
        simp_rw [hf]; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      linarith
    rw [hfib]; simp_rw [hcard_eq, ← Finset.mul_sum]; rw [hsum_v, mul_zero]

/-- Exact transposition difference formula for `Q₀`. -/
theorem Q0_swap_diff_exact {n k : ℕ} (σ τ : Fin n → Fin k)
    (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π
      = (centeredX σ (σ u) - centeredX σ (σ v))
          * (centeredY τ (τ (π v)) - centeredY τ (τ (π u))) := by
  by_cases huv : u = v
  · subst huv; have h1 : π * Equiv.swap u u = π := by ext w; simp
    rw [h1, sub_self]; ring
  · rw [Q0_eq_vertex_sum_e2e, Q0_eq_vertex_sum_e2e, ← Finset.sum_sub_distrib]
    have hzero : ∀ w : Fin n, w ∉ ({u, v} : Finset (Fin n)) →
        centeredX σ (σ w) * centeredY τ (τ ((π * Equiv.swap u v) w))
          - centeredX σ (σ w) * centeredY τ (τ (π w)) = 0 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hw.1 hw.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Fin n))) (fun w _ hw => hzero w hw),
        Finset.sum_pair huv]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

/-- Uniform transposition Lipschitz bound for `Q₀`. -/
theorem Q0_swap_lipschitz {n k : ℕ} (σ τ : Fin n → Fin k)
    (π : Equiv.Perm (Fin n)) (u v : Fin n) {Δ_x Δ_y : ℝ}
    (hx : ∀ i₁ i₂ : Fin k, |centeredX σ i₁ - centeredX σ i₂| ≤ Δ_x)
    (hy : ∀ j₁ j₂ : Fin k, |centeredY τ j₁ - centeredY τ j₂| ≤ Δ_y) :
    |Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π| ≤ Δ_x * Δ_y := by
  rw [Q0_swap_diff_exact, abs_mul]
  exact mul_le_mul (hx (σ u) (σ v)) (hy (τ (π v)) (τ (π u))) (abs_nonneg _)
    (le_trans (abs_nonneg _) (hx (σ u) (σ v)))

/-- **Direct McDiarmid Exponential Tail for `Q₀` on `Equiv.Perm (Fin n)` (Paper 13 §4 Step 2):**
If every class of `σ` and `τ` has size at most `s_max > 0`, then `|Q₀(π * swap u v) - Q₀(π)| ≤ s_max²`
and for every `t ≥ 0` and `n ≥ 1`:
`P_{Unif(S_n)}(|Q₀(π)| ≥ t) ≤ 2 * exp(-2 * t² / (n * s_max⁴))`. -/
theorem perm_Q0_mcdiarmid_tail {n k : ℕ} (hn : 1 ≤ n) (σ τ : Fin n → Fin k) {s_max t : ℝ}
    (hs : 0 < s_max) (ht : 0 ≤ t)
    (hσ : ∀ i : Fin k, ((colorClassFinset σ i).card : ℝ) ≤ s_max)
    (hτ : ∀ j : Fin k, ((colorClassFinset τ j).card : ℝ) ≤ s_max) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => t ≤ |Q0 σ τ π|)).card : ℝ)
        / (n.factorial : ℝ)
      ≤ 2 * Real.exp (-2 * t ^ 2 / ((n : ℝ) * (s_max ^ 2) ^ 2)) := by
  have hx : ∀ i₁ i₂ : Fin k, |centeredX σ i₁ - centeredX σ i₂| ≤ s_max := fun i₁ i₂ => by
    unfold centeredX
    have hrew : ((colorClassFinset σ i₁).card : ℝ) - 1 - 2 * ((monoEdges σ).card : ℝ) / (n : ℝ)
        - (((colorClassFinset σ i₂).card : ℝ) - 1 - 2 * ((monoEdges σ).card : ℝ) / (n : ℝ))
        = ((colorClassFinset σ i₁).card : ℝ) - ((colorClassFinset σ i₂).card : ℝ) := by ring
    rw [hrew, abs_le]
    have h1 := hσ i₁; have h2 := hσ i₂
    have hn1 : (0 : ℝ) ≤ ((colorClassFinset σ i₁).card : ℝ) := Nat.cast_nonneg _
    have hn2 : (0 : ℝ) ≤ ((colorClassFinset σ i₂).card : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  have hy : ∀ j₁ j₂ : Fin k, |centeredY τ j₁ - centeredY τ j₂| ≤ s_max := fun j₁ j₂ => by
    unfold centeredY
    have hrew : ((colorClassFinset τ j₁).card : ℝ) - 1 - 2 * ((monoEdges τ).card : ℝ) / (n : ℝ)
        - (((colorClassFinset τ j₂).card : ℝ) - 1 - 2 * ((monoEdges τ).card : ℝ) / (n : ℝ))
        = ((colorClassFinset τ j₁).card : ℝ) - ((colorClassFinset τ j₂).card : ℝ) := by ring
    rw [hrew, abs_le]
    have h1 := hτ j₁; have h2 := hτ j₂
    have hn1 : (0 : ℝ) ≤ ((colorClassFinset τ j₁).card : ℝ) := Nat.cast_nonneg _
    have hn2 : (0 : ℝ) ≤ ((colorClassFinset τ j₂).card : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  have hlip : ∀ (π : Equiv.Perm (Fin n)) (u v : Fin n),
      |Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π| ≤ s_max ^ 2 := fun π u v => by
    rw [sq]; exact Q0_swap_lipschitz σ τ π u v hx hy
  have hmc := perm_mcdiarmid_concentration hn (Q0 σ τ) (pow_pos hs 2) ht hlip
  have hμ0 : (∑ π : Equiv.Perm (Fin n), Q0 σ τ π) / (n.factorial : ℝ) = 0 := by
    rw [sum_perm_Q0_eq_zero, zero_div]
  simpa [hμ0] using hmc

/-! ### Part 3: Engine 2 — Zero-Leak 1D Transposition Switching & Chebyshev Association -/

/-- Light-table single-transposition switching relation on `Equiv.Perm (Fin n)`:
`π'` is obtained from `π` by a single transposition reducing `overlapBadEdges` by `1` while keeping
all cell counts `≤ 2`. -/
def LightSwitch {n k : ℕ} (σ τ : Fin n → Fin k) (π π' : Equiv.Perm (Fin n)) : Prop :=
  (∀ i j : Fin k, overlapMatrix σ (fun v => τ (π v)) i j ≤ 2) ∧
  (∀ i j : Fin k, overlapMatrix σ (fun v => τ (π' v)) i j ≤ 2) ∧
  ∃ u v : Fin n, π' = π * Equiv.swap u v ∧
    overlapBadEdges σ (fun w => τ (π w)) = overlapBadEdges σ (fun w => τ (π' w)) + 1

/-- Shrinking cutoff stratum
`E0 σ τ Q_max Δ_Q m = {π ∈ S_n | max M(π) ≤ 2 ∧ C(π) = m ∧ |Q₀(π)| ≤ Q_max - m * Δ_Q}`. -/
noncomputable def E0 {n k : ℕ} (σ τ : Fin n → Fin k) (Q_max Δ_Q : ℝ) (m : ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π =>
    (∀ i j : Fin k, overlapMatrix σ (fun v => τ (π v)) i j ≤ 2) ∧
    overlapBadEdges σ (fun v => τ (π v)) = m ∧
    |Q0 σ τ π| ≤ Q_max - (m : ℝ) * Δ_Q)

noncomputable def forwardSwitchDeg {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun π' => LightSwitch σ τ π π')).card

noncomputable def backwardSwitchDeg {n k : ℕ} (σ τ : Fin n → Fin k) (π' : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun π => LightSwitch σ τ π π')).card

/-- **Zero-Leak Switching Double-Counting Inequality on `Equiv.Perm (Fin n)`:**
Under `|Q₀(π * swap u v) - Q₀(π)| ≤ Δ_Q`, every forward switch from `E0(m)` (`m ≥ 1`) lands
strictly inside `E0(m - 1)` (zero boundary leakage), yielding
`∑_{π ∈ E0(m)} F₂(π) ≤ ∑_{π' ∈ E0(m - 1)} B₂(π')`. -/
theorem zero_leak_switching_double_count {n k : ℕ} (σ τ : Fin n → Fin k)
    (Q_max Δ_Q : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hlip : ∀ (π : Equiv.Perm (Fin n)) (u v : Fin n),
      |Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π| ≤ Δ_Q) :
    ∑ π ∈ E0 σ τ Q_max Δ_Q m, forwardSwitchDeg σ τ π
      ≤ ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), backwardSwitchDeg σ τ π' := by
  have hzero_leak : ∀ π ∈ E0 σ τ Q_max Δ_Q m, ∀ π' : Equiv.Perm (Fin n),
      LightSwitch σ τ π π' → π' ∈ E0 σ τ Q_max Δ_Q (m - 1) := by
    intro π hπ π' hsw
    rcases hsw with ⟨_, hle2', u, v, rfl, hN2⟩
    simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    refine ⟨hle2', by omega, ?_⟩
    have hstep := hlip π u v
    have htri : |Q0 σ τ (π * Equiv.swap u v)|
        ≤ |Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π| + |Q0 σ τ π| := by
      simpa using abs_add_le (Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π) (Q0 σ τ π)
    rw [Nat.cast_sub hm, Nat.cast_one]
    linarith [hπ.2.2]
  have hlhs : ∑ π ∈ E0 σ τ Q_max Δ_Q m, forwardSwitchDeg σ τ π
      = ∑ π ∈ E0 σ τ Q_max Δ_Q m,
          ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), if LightSwitch σ τ π π' then 1 else 0 := by
    refine Finset.sum_congr rfl fun π hπ => ?_
    unfold forwardSwitchDeg
    rw [Finset.card_filter]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun π' _ hnot => ?_
    split_ifs with hsw
    · exact False.elim (hnot (hzero_leak π hπ π' hsw))
    · rfl
  have hrhs : ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), backwardSwitchDeg σ τ π'
      = ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1),
          ∑ π : Equiv.Perm (Fin n), if LightSwitch σ τ π π' then 1 else 0 := by
    refine Finset.sum_congr rfl fun π' _ => by unfold backwardSwitchDeg; rw [Finset.card_filter]
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_le_sum fun π' _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Zero-leak stratum cardinality ratio bound `f_lo * |E0(m)| ≤ b_hi * |E0(m - 1)|`. -/
theorem zero_leak_switching_card_ratio {n k : ℕ} (σ τ : Fin n → Fin k)
    (Q_max Δ_Q f_lo b_hi : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hlip : ∀ (π : Equiv.Perm (Fin n)) (u v : Fin n),
      |Q0 σ τ (π * Equiv.swap u v) - Q0 σ τ π| ≤ Δ_Q)
    (hF : ∀ π ∈ E0 σ τ Q_max Δ_Q m, f_lo ≤ (forwardSwitchDeg σ τ π : ℝ))
    (hB : ∀ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), (backwardSwitchDeg σ τ π' : ℝ) ≤ b_hi) :
    f_lo * ((E0 σ τ Q_max Δ_Q m).card : ℝ)
      ≤ b_hi * ((E0 σ τ Q_max Δ_Q (m - 1)).card : ℝ) := by
  have hdcR : (∑ π ∈ E0 σ τ Q_max Δ_Q m, (forwardSwitchDeg σ τ π : ℝ))
      ≤ ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), (backwardSwitchDeg σ τ π' : ℝ) := by
    exact_mod_cast zero_leak_switching_double_count σ τ Q_max Δ_Q hm hlip
  have hlo : f_lo * ((E0 σ τ Q_max Δ_Q m).card : ℝ)
      ≤ ∑ π ∈ E0 σ τ Q_max Δ_Q m, (forwardSwitchDeg σ τ π : ℝ) := by
    calc
      f_lo * ((E0 σ τ Q_max Δ_Q m).card : ℝ)
          = ∑ _π ∈ E0 σ τ Q_max Δ_Q m, f_lo := by simp [mul_comm]
      _ ≤ ∑ π ∈ E0 σ τ Q_max Δ_Q m, (forwardSwitchDeg σ τ π : ℝ) := Finset.sum_le_sum hF
  have hhi : ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), (backwardSwitchDeg σ τ π' : ℝ)
      ≤ b_hi * ((E0 σ τ Q_max Δ_Q (m - 1)).card : ℝ) := by
    calc
      ∑ π' ∈ E0 σ τ Q_max Δ_Q (m - 1), (backwardSwitchDeg σ τ π' : ℝ)
          ≤ ∑ _π' ∈ E0 σ τ Q_max Δ_Q (m - 1), b_hi := Finset.sum_le_sum hB
      _ = b_hi * ((E0 σ τ Q_max Δ_Q (m - 1)).card : ℝ) := by simp [mul_comm]
  exact le_trans hlo (le_trans hdcR hhi)

/-- Weighted 1D Chebyshev sum inequality (antitone × monotone). -/
theorem chebyshev_sum_antitone_monotone {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (w Φ ψ : ι → ℝ)
    (hw : ∀ m ∈ s, 0 ≤ w m) (hΦ : Antitone Φ) (hψ : Monotone ψ) :
    (∑ m ∈ s, w m * Φ m * ψ m) * (∑ m ∈ s, w m)
      ≤ (∑ m ∈ s, w m * Φ m) * (∑ m ∈ s, w m * ψ m) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (Φ i - Φ j) * (ψ j - ψ i) := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    have hw_nn : 0 ≤ w i * w j := mul_nonneg (hw i hi) (hw j hj)
    rcases le_total i j with hij | hji
    · exact mul_nonneg (mul_nonneg hw_nn (sub_nonneg.mpr (hΦ hij))) (sub_nonneg.mpr (hψ hij))
    · rw [mul_assoc]
      exact mul_nonneg hw_nn
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hΦ hji)) (sub_nonpos.mpr (hψ hji)))
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, w i * w j * (Φ i - Φ j) * (ψ j - ψ i)
      = 2 * ((∑ i ∈ s, w i * Φ i) * (∑ j ∈ s, w j * ψ j)
          - (∑ i ∈ s, w i * Φ i * ψ i) * (∑ j ∈ s, w j)) := by
    have hsplit : ∀ i j : ι,
        w i * w j * (Φ i - Φ j) * (ψ j - ψ i)
          = (w i * Φ i) * (w j * ψ j) + (w i * ψ i) * (w j * Φ j)
            - (w i * Φ i * ψ i) * w j - w i * (w j * Φ j * ψ j) := fun i j => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- 1D Chebyshev exponential-tilt association bound. -/
theorem chebyshev_sum_antitone_exp (s : Finset ℕ) (w Φ : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ m ∈ s, 0 ≤ w m) (hΦ : Antitone Φ) :
    (∑ m ∈ s, w m * Φ m * Real.exp (t * (m : ℝ))) * (∑ m ∈ s, w m)
      ≤ (∑ m ∈ s, w m * Φ m) * (∑ m ∈ s, w m * Real.exp (t * (m : ℝ))) :=
  chebyshev_sum_antitone_monotone s w Φ (fun m => Real.exp (t * (m : ℝ))) hw hΦ
    (fun _ _ hab => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) ht))

/-- **Engine 2 Finite Poisson-Domination Exponential-Tilt Bound (Paper 13 §4 Step 4):**
Given any non-negative stratum probabilities `P : ℕ → ℝ` on `{0, ..., C_max}` satisfying the
Poisson-ratio recursion `m * P(m) ≤ α * P(m - 1)` for all `1 ≤ m ≤ C_max` (`α > 0`), for every
tilt `t ≥ 0`:
`(∑_{m=0}^{C_max} P(m) * exp(t * m)) * (∑_{m=0}^{C_max} exp(-α) * α^m / m!)`
`≤ (∑_{m=0}^{C_max} P(m)) * exp(α * (exp t - 1))`. -/
theorem engine2_finite_exp_tilt_bound (C_max : ℕ) (P : ℕ → ℝ) {α t : ℝ}
    (hα : 0 < α) (ht : 0 ≤ t)
    (hP_nn : ∀ m ≤ C_max, 0 ≤ P m)
    (hratio : ∀ m : ℕ, 1 ≤ m → m ≤ C_max → (m : ℝ) * P m ≤ α * P (m - 1)) :
    (∑ m ∈ Finset.range (C_max + 1), P m * Real.exp (t * (m : ℝ)))
        * (∑ m ∈ Finset.range (C_max + 1), Real.exp (-α) * α ^ m / (m.factorial : ℝ))
      ≤ (∑ m ∈ Finset.range (C_max + 1), P m) * Real.exp (α * (Real.exp t - 1)) := by
  set w : ℕ → ℝ := fun m => Real.exp (-α) * α ^ m / (m.factorial : ℝ)
  have hw_pos : ∀ m : ℕ, 0 < w m := fun m => by
    dsimp only [w]; have : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    positivity
  -- Define `Φ(m) := P(m) / w(m)` on `m ≤ C_max`, extended constantly as `0` for `m > C_max`.
  set Φ : ℕ → ℝ := fun m => if m ≤ C_max then P m / w m else 0
  have hΦ_anti : Antitone Φ := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hka ih =>
      refine le_trans ?_ ih
      by_cases hk1 : k + 1 ≤ C_max
      · have hk : k ≤ C_max := by omega
        dsimp only [Φ]
        simp only [hk1, hk, ↓reduceIte]
        rw [div_le_div_iff₀ (hw_pos (k + 1)) (hw_pos k)]
        have hw_rel : w (k + 1) * ((k + 1 : ℕ) : ℝ) = α * w k := by
          dsimp only [w]
          have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ k
          rw [hfac, pow_succ]
          have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hkf_ne : (k.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos k))
          field_simp [hk1_ne, hkf_ne]
        have hr := hratio (k + 1) (by omega) hk1
        simp only [Nat.add_sub_cancel] at hr
        have hstep : P (k + 1) * w k * ((k + 1 : ℕ) : ℝ) ≤ P k * w (k + 1) * ((k + 1 : ℕ) : ℝ) := by
          calc
            P (k + 1) * w k * ((k + 1 : ℕ) : ℝ)
                = (((k + 1 : ℕ) : ℝ) * P (k + 1)) * w k := by ring
            _ ≤ (α * P k) * w k := mul_le_mul_of_nonneg_right hr (hw_pos k).le
            _ = P k * (α * w k) := by ring
            _ = P k * (w (k + 1) * ((k + 1 : ℕ) : ℝ)) := by rw [← hw_rel]
            _ = P k * w (k + 1) * ((k + 1 : ℕ) : ℝ) := by ring
        exact le_of_mul_le_mul_right hstep (by positivity)
      · dsimp only [Φ]
        simp only [hk1, ↓reduceIte]
        split_ifs with hk
        · exact div_nonneg (hP_nn k hk) (hw_pos k).le
        · exact le_rfl
  have hcheb := chebyshev_sum_antitone_exp (Finset.range (C_max + 1)) w Φ ht
    (fun m _ => (hw_pos m).le) hΦ_anti
  have hrew1 : ∑ m ∈ Finset.range (C_max + 1), w m * Φ m * Real.exp (t * (m : ℝ))
      = ∑ m ∈ Finset.range (C_max + 1), P m * Real.exp (t * (m : ℝ)) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle : m ≤ C_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    dsimp only [Φ]; simp only [hle, ↓reduceIte, mul_div_cancel₀ _ (ne_of_gt (hw_pos m))]
  have hrew2 : ∑ m ∈ Finset.range (C_max + 1), w m * Φ m
      = ∑ m ∈ Finset.range (C_max + 1), P m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle : m ≤ C_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    dsimp only [Φ]; simp only [hle, ↓reduceIte, mul_div_cancel₀ _ (ne_of_gt (hw_pos m))]
  rw [hrew1, hrew2] at hcheb
  have hpois_mgf : ∑ m ∈ Finset.range (C_max + 1), w m * Real.exp (t * (m : ℝ))
      ≤ Real.exp (α * (Real.exp t - 1)) := by
    have hterm : ∀ m : ℕ, w m * Real.exp (t * (m : ℝ))
        = Real.exp (-α) * ((α * Real.exp t) ^ m / (m.factorial : ℝ)) := fun m => by
      dsimp only [w]
      rw [mul_pow, ← Real.exp_natCast_mul]
      have : (m : ℝ) * t = t * (m : ℝ) := mul_comm _ _
      rw [this]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_le : ∑ m ∈ Finset.range (C_max + 1), (α * Real.exp t) ^ m / (m.factorial : ℝ)
        ≤ Real.exp (α * Real.exp t) :=
      Real.sum_le_exp_of_nonneg (by positivity) (C_max + 1)
    calc
      Real.exp (-α) * ∑ m ∈ Finset.range (C_max + 1), (α * Real.exp t) ^ m / (m.factorial : ℝ)
          ≤ Real.exp (-α) * Real.exp (α * Real.exp t) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = Real.exp (α * (Real.exp t - 1)) := by rw [← Real.exp_add]; congr 1; ring
  have hP_sum_nn : 0 ≤ ∑ m ∈ Finset.range (C_max + 1), P m :=
    Finset.sum_nonneg fun m hm => hP_nn m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  exact le_trans hcheb (mul_le_mul_of_nonneg_left hpois_mgf hP_sum_nn)

/-! ### Part 4: Region II (`N_{0.25}` Cluster) & Region III (Heavy-Skeleton Multi-Giant) -/

/-- **Optimal Matching Existence on `overlapMatrix σ τ`:**
For any two colorings `σ, τ : Fin n → Fin k`, there exists a color permutation `π ∈ S_k`
maximizing `∑ i, overlapMatrix σ τ i (π i)`, and re-indexing `τ' := π.symm ∘ τ` satisfies the
2-swap optimality condition `M_{ij} + M_{ji} ≤ M_{ii} + M_{jj}` for all `i, j : Fin k`. -/
theorem exists_optimal_perm_overlapMatrix {n k : ℕ} (σ τ : Fin n → Fin k) :
    ∃ π : Equiv.Perm (Fin k),
      (∀ π' : Equiv.Perm (Fin k),
        ∑ i : Fin k, overlapMatrix σ τ i (π' i) ≤ ∑ i : Fin k, overlapMatrix σ τ i (π i)) ∧
      (∀ i j : Fin k,
        overlapMatrix σ (fun v => π.symm (τ v)) i j + overlapMatrix σ (fun v => π.symm (τ v)) j i
          ≤ overlapMatrix σ (fun v => π.symm (τ v)) i i + overlapMatrix σ (fun v => π.symm (τ v)) j j) := by
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin k))).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨π, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin k)))
    (fun π' => ∑ i : Fin k, overlapMatrix σ τ i (π' i)) hne
  refine ⟨π, fun π' => hmax π' (Finset.mem_univ π'), fun i j => ?_⟩
  have hrew : ∀ a b : Fin k, overlapMatrix σ (fun v => π.symm (τ v)) a b = overlapMatrix σ τ a (π b) := by
    intro a b; unfold overlapMatrix; congr 1; ext v
    simp [Equiv.symm_apply_eq]
  simp_rw [hrew]
  by_cases hij : i = j
  · subst hij; exact le_rfl
  · have hswap := hmax (π * Equiv.swap i j) (Finset.mem_univ _)
    have hdiff : ∑ r ∈ (Finset.univ : Finset (Fin k)) \ {i, j}, overlapMatrix σ τ r ((π * Equiv.swap i j) r)
        = ∑ r ∈ (Finset.univ : Finset (Fin k)) \ {i, j}, overlapMatrix σ τ r (π r) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hnot := (Finset.mem_sdiff.mp hr).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
    have hsplit : ∀ f : Fin k → ℕ,
        ∑ r : Fin k, f r = f i + f j + ∑ r ∈ (Finset.univ : Finset (Fin k)) \ {i, j}, f r := fun f => by
      have hu : ({i, j} : Finset (Fin k)) ∪ (Finset.univ \ {i, j}) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      conv_lhs => rw [← hu]
      rw [Finset.sum_union (Finset.disjoint_sdiff (s := ({i, j} : Finset (Fin k))) (t := Finset.univ)),
          Finset.sum_pair hij]
    rw [hsplit (fun r => overlapMatrix σ τ r ((π * Equiv.swap i j) r)),
        hsplit (fun r => overlapMatrix σ τ r (π r)), hdiff] at hswap
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hswap
    omega

/-- **Optimal-Matching 2-Swap Bound `3 * M_{ij} ≤ a_i + b_j` (Paper 13 Theorem 5.1):**
For any matrix `M` satisfying 2-swap optimality `M_{ij} + M_{ji} ≤ M_{ii} + M_{jj}`, every
off-diagonal entry (`i ≠ j`) satisfies `3 * M_{ij} + M_{ji} ≤ a_i + b_j` and `3 * M_{ij} ≤ a_i + b_j`. -/
theorem optimal_matching_three_m_le_row_plus_col {k : ℕ} (M : Fin k → Fin k → ℝ)
    (hM_nn : ∀ i j : Fin k, 0 ≤ M i j)
    (hswap : ∀ i j : Fin k, M i j + M j i ≤ M i i + M j j)
    {i j : Fin k} (hij : i ≠ j) :
    3 * M i j + M j i ≤ (∑ r : Fin k, M i r) + (∑ c : Fin k, M c j)
    ∧ 3 * M i j ≤ (∑ r : Fin k, M i r) + (∑ c : Fin k, M c j) := by
  have hrow : M i i + M i j ≤ ∑ r : Fin k, M i r := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset (Fin k))) (fun r _ _ => hM_nn i r)
    rwa [Finset.sum_pair hij] at h
  have hcol : M j j + M i j ≤ ∑ c : Fin k, M c j := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j, i} : Finset (Fin k))) (fun c _ _ => hM_nn c j)
    rwa [Finset.sum_pair hij.symm] at h
  have h2 := hswap i j
  have hji := hM_nn j i
  exact ⟨by linarith, by linarith⟩

/-- Direct graph-theoretic optimal-matching off-diagonal bound on `overlapMatrix σ τ`. -/
theorem overlapMatrix_optimal_three_m_le {n k : ℕ} (σ τ : Fin n → Fin k)
    (hswap : ∀ i j : Fin k,
      overlapMatrix σ τ i j + overlapMatrix σ τ j i ≤ overlapMatrix σ τ i i + overlapMatrix σ τ j j)
    {i j : Fin k} (hij : i ≠ j) :
    3 * overlapMatrix σ τ i j ≤ (colorClassFinset σ i).card + (colorClassFinset τ j).card := by
  have h := (optimal_matching_three_m_le_row_plus_col
    (fun a b => (overlapMatrix σ τ a b : ℝ))
    (fun _ _ => Nat.cast_nonneg _)
    (fun a b => by exact_mod_cast hswap a b) hij).2
  have hr : ∑ r : Fin k, (overlapMatrix σ τ i r : ℝ) = ((colorClassFinset σ i).card : ℝ) := by
    exact_mod_cast sum_overlapMatrix_col σ τ i
  have hc : ∑ c : Fin k, (overlapMatrix σ τ c j : ℝ) = ((colorClassFinset τ j).card : ℝ) := by
    exact_mod_cast sum_overlapMatrix_row σ τ j
  rw [hr, hc] at h
  exact_mod_cast h

/-- Exact new-edge decomposition `F(τ) - C(σ, τ) = ∑_j (b_j² - ∑_i m_{ij}²) / 2`. -/
theorem overlapMatrix_new_edges_eq {n k : ℕ} (σ τ : Fin n → Fin k) :
    (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ)
      = ∑ j : Fin k, ((((colorClassFinset τ j).card : ℝ) ^ 2
          - ∑ i : Fin k, (overlapMatrix σ τ i j : ℝ) ^ 2) / 2) := by
  have hle := (overlapBadEdges_le_monoEdges σ τ).2
  rw [Nat.cast_sub hle, card_monoEdges, overlapBadEdges, Finset.sum_comm]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : ∑ i : Fin k, (overlapMatrix σ τ i j : ℝ) = ((colorClassFinset τ j).card : ℝ) := by
    exact_mod_cast sum_overlapMatrix_row σ τ j
  have h1 : (((colorClassFinset τ j).card.choose 2 : ℕ) : ℝ)
      = (((colorClassFinset τ j).card : ℝ) ^ 2 - ((colorClassFinset τ j).card : ℝ)) / 2 := by
    rw [choose_two_cast]; ring
  have h2 : ∑ i : Fin k, (((overlapMatrix σ τ i j).choose 2 : ℕ) : ℝ)
      = (∑ i : Fin k, (overlapMatrix σ τ i j : ℝ) ^ 2 - ((colorClassFinset τ j).card : ℝ)) / 2 := by
    have hpt : ∀ i : Fin k, (((overlapMatrix σ τ i j).choose 2 : ℕ) : ℝ)
        = ((overlapMatrix σ τ i j : ℝ) ^ 2 - (overlapMatrix σ τ i j : ℝ)) / 2 := fun i => by
      rw [choose_two_cast]; ring
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, hcol]
  rw [h1, h2]; ring

/-- **Exact Conditional Properness Upper Bound in `G(n, m)` (Paper 13 §5.1):**
For ANY two colorings `σ, τ` with `m ≤ C(n, 2) - F(σ)` and `1 ≤ C(n, 2) - F(σ)`:
`P_{G(n, m)}(σ, τ proper) / P_{G(n, m)}(σ proper) ≤ (1 - m / (C(n, 2) - F(σ)))^{F(τ) - C(σ, τ)}`. -/
theorem gnmProb_cond_isProperMap_le {n m k : ℕ} (σ τ : Fin n → Fin k)
    (hm : m ≤ n.choose 2 - (monoEdges σ).card) (hpos : 1 ≤ n.choose 2 - (monoEdges σ).card) :
    gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
        / gnmProb n m (fun G => isProperMap G σ)
      ≤ (1 - (m : ℝ) / ((n.choose 2 - (monoEdges σ).card : ℕ) : ℝ))
          ^ ((monoEdges τ).card - overlapBadEdges σ τ) := by
  rw [gnmProb_isProperMap_and, gnmProb_isProperMap, ← card_monoEdges σ]
  have hN_pos : ((n.choose 2).choose m : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  rw [div_div_div_cancel_right₀ hN_pos]
  have hle := (overlapBadEdges_le_monoEdges σ τ).2
  have hidx : n.choose 2 - ((monoEdges σ).card + (monoEdges τ).card - overlapBadEdges σ τ)
      = (n.choose 2 - (monoEdges σ).card) - ((monoEdges τ).card - overlapBadEdges σ τ) := by omega
  rw [hidx]
  exact choose_sub_div_choose_le_pow hm hpos _

/-- **Exact Diagonal / Permutation-Equivalent Cluster Contribution in `G(n, m)`:**
For any coloring subset `A ⊆ (Fin n → Fin k)` that is closed under color permutations and consists
of surjective colorings (e.g. `equitableColorings n k` when `k ≤ n`), the exact contribution of
all pairs `(σ, τ)` with `∃ π : Equiv.Perm (Fin k), τ = π ∘ σ` (i.e. `movedVertices = 0`) to
`E[Y_A²] / E[Y_A]²` equals `k! / E[Y_A] = 1 / E[Z_A]`. -/
theorem gnm_diagonal_cluster_contribution {n m k : ℕ} (A : Finset (Fin n → Fin k))
    (hsurj : ∀ σ ∈ A, Function.Surjective σ)
    (hperm : ∀ σ ∈ A, ∀ π : Equiv.Perm (Fin k), (fun v => π (σ v)) ∈ A)
    (hEpos : 0 < gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) :
    let E := gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))
    (∑ σ ∈ A, ∑ τ ∈ A,
        if ∃ π : Equiv.Perm (Fin k), τ = (fun v => π (σ v)) then
          gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ) / E ^ 2
        else 0)
      = (k.factorial : ℝ) / E := by
  intro E
  have hEne : E ≠ 0 := ne_of_gt hEpos
  have hinner : ∀ σ ∈ A,
      (∑ τ ∈ A,
          if ∃ π : Equiv.Perm (Fin k), τ = (fun v => π (σ v)) then
            gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ) / E ^ 2
          else 0)
        = (k.factorial : ℝ) * gnmProb n m (fun G => isProperMap G σ) / E ^ 2 := by
    intro σ hσ
    let orbit : Finset (Fin n → Fin k) := Finset.univ.image (fun π : Equiv.Perm (Fin k) => fun v => π (σ v))
    have horb_sub : orbit ⊆ A := by
      intro τ hτ
      rcases Finset.mem_image.mp hτ with ⟨π, _, rfl⟩
      exact hperm σ hσ π
    have hinj : Function.Injective (fun π : Equiv.Perm (Fin k) => (fun v => π (σ v))) := by
      intro π₁ π₂ hEq
      apply Equiv.ext; intro c
      rcases hsurj σ hσ c with ⟨v, rfl⟩
      exact congrFun hEq v
    have horb_card : orbit.card = k.factorial := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hfilter_eq : A.filter (fun τ => ∃ π : Equiv.Perm (Fin k), τ = (fun v => π (σ v))) = orbit := by
      ext τ; simp only [Finset.mem_filter, orbit, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, π, rfl⟩; exact ⟨π, rfl⟩
      · rintro ⟨π, rfl⟩; exact ⟨hperm σ hσ π, π, rfl⟩
    rw [← Finset.sum_filter, hfilter_eq]
    have hprob_eq : ∀ τ ∈ orbit,
        gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
          = gnmProb n m (fun G => isProperMap G σ) := by
      intro τ hτ
      rcases Finset.mem_image.mp hτ with ⟨π, _, rfl⟩
      unfold gnmProb; congr 1
      refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
      ext G; simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      exact and_iff_left_of_imp fun h u v hadj heq => h u v hadj (π.injective heq)
    rw [Finset.sum_congr rfl (fun τ hτ => by rw [hprob_eq τ hτ]),
        Finset.sum_const, nsmul_eq_mul, horb_card, mul_div_assoc]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, ← Finset.mul_sum]
  have hsum_prob : ∑ σ ∈ A, gnmProb n m (fun G => isProperMap G σ) = E := by
    dsimp only [E]
    rw [gnmExp_coloringSubsetCount]
    refine Finset.sum_congr rfl fun σ _ => gnmProb_isProperMap σ
  rw [hsum_prob]
  field_simp [hEne]

/-- **Subregion II-A Symmetrized Pair-Deficit & Coupled `-1/8` Margin (Paper 13 §5.1):**
Bridged directly to non-negative overlap matrices `M` (including `overlapMatrix σ τ`). -/
theorem subregion_IIA_coupled_bound {k : ℕ} (M : Fin k → Fin k → ℝ)
    (hM_nn : ∀ i j : Fin k, 0 ≤ M i j) {s : ℝ}
    (ha_ge : ∀ i : Fin k, s ≤ ∑ j : Fin k, M i j)
    (hb_ge : ∀ j : Fin k, s ≤ ∑ i : Fin k, M i j)
    (he_le : ∀ i : Fin k, (∑ j ∈ Finset.univ.erase i, M i j) ≤ (1 / 4 : ℝ) * s)
    (hf_le : ∀ j : Fin k, (∑ i ∈ Finset.univ.erase j, M i j) ≤ s) :
    let a : Fin k → ℝ := fun i => ∑ j : Fin k, M i j
    let b : Fin k → ℝ := fun j => ∑ i : Fin k, M i j
    let e : Fin k → ℝ := fun i => ∑ j ∈ Finset.univ.erase i, M i j
    let f : Fin k → ℝ := fun j => ∑ i ∈ Finset.univ.erase j, M i j
    let Δ₂ : ℝ := (1 / 2 : ℝ) * ∑ i : Fin k, (a i ^ 2 - ∑ j : Fin k, M i j ^ 2)
                + (1 / 2 : ℝ) * ∑ j : Fin k, (b j ^ 2 - ∑ i : Fin k, M i j ^ 2)
    ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          M i j * (a i + b j - (e i + f j) / 2 - min (e i) (f j)) ≤ Δ₂
    ∧ s * (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j) - Δ₂
        ≤ -(1 / 8 : ℝ) * s * (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j) := by
  intro a b e f Δ₂
  let d : Fin k → ℝ := fun i => M i i
  have ha_split : ∀ i : Fin k, a i = d i + e i := fun i =>
    (Finset.add_sum_erase Finset.univ (fun j => M i j) (Finset.mem_univ i)).symm
  have hb_split : ∀ j : Fin k, b j = d j + f j := fun j =>
    (Finset.add_sum_erase Finset.univ (fun i => M i j) (Finset.mem_univ j)).symm
  have hrow_sq : ∀ i : Fin k,
      a i ^ 2 - ∑ j : Fin k, M i j ^ 2 = 2 * d i * e i + e i ^ 2 - ∑ j ∈ Finset.univ.erase i, M i j ^ 2 := fun i => by
    have hsq : ∑ j : Fin k, M i j ^ 2 = d i ^ 2 + ∑ j ∈ Finset.univ.erase i, M i j ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun j => M i j ^ 2) (Finset.mem_univ i)).symm
    rw [ha_split i, hsq]; ring
  have hcol_sq : ∀ j : Fin k,
      b j ^ 2 - ∑ i : Fin k, M i j ^ 2 = 2 * d j * f j + f j ^ 2 - ∑ i ∈ Finset.univ.erase j, M i j ^ 2 := fun j => by
    have hsq : ∑ i : Fin k, M i j ^ 2 = d j ^ 2 + ∑ i ∈ Finset.univ.erase j, M i j ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun i => M i j ^ 2) (Finset.mem_univ j)).symm
    rw [hb_split j, hsq]; ring
  have hswap_off : ∀ (G : Fin k → Fin k → ℝ),
      ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, G i j = ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, G i j := fun G => by
    have h1 : ∀ i : Fin k, ∑ j ∈ Finset.univ.erase i, G i j = ∑ j : Fin k, if i ≠ j then G i j else 0 := fun i => by
      rw [← Finset.sum_filter]; congr 1; ext j; simp [ne_comm]
    have h2 : ∀ j : Fin k, ∑ i ∈ Finset.univ.erase j, G i j = ∑ i : Fin k, if i ≠ j then G i j else 0 := fun j => by
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    simp_rw [h1, h2]; exact Finset.sum_comm
  have hde : ∑ i : Fin k, d i * e i = ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * d i :=
    Finset.sum_congr rfl fun i _ => by dsimp only [e]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hdf : ∑ j : Fin k, d j * f j = ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * d j := by
    rw [hswap_off (fun i j => M i j * d j)]
    exact Finset.sum_congr rfl fun j _ => by dsimp only [f]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hid : Δ₂ = (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * (d i + d j))
        + (1 / 2 : ℝ) * ∑ i : Fin k, e i ^ 2 + (1 / 2 : ℝ) * ∑ j : Fin k, f j ^ 2
        - ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j ^ 2 := by
    dsimp only [Δ₂]
    simp_rw [hrow_sq, hcol_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h2e : ∑ i : Fin k, 2 * d i * e i = 2 * ∑ i : Fin k, d i * e i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2f : ∑ j : Fin k, 2 * d j * f j = 2 * ∑ j : Fin k, d j * f j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hsum_d : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * (d i + d j)
        = (∑ i : Fin k, d i * e i) + (∑ j : Fin k, d j * f j) := by
      rw [hde, hdf, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2e, h2f, (hswap_off (fun i j => M i j ^ 2)).symm]; linarith [hsum_d]
  have he_sq : ∑ i : Fin k, e i ^ 2 = ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * e i :=
    Finset.sum_congr rfl fun i _ => by
      rw [sq]; conv_lhs => rhs; dsimp only [e]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hf_sq : ∑ j : Fin k, f j ^ 2 = ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * f j := by
    rw [hswap_off (fun i j => M i j * f j)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [sq]; conv_lhs => rhs; dsimp only [f]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hM_le_min : ∀ i : Fin k, ∀ j ∈ Finset.univ.erase i, M i j ≤ min (e i) (f j) := fun i j hj =>
    le_min (Finset.single_le_sum (fun r _ => hM_nn i r) hj)
      (Finset.single_le_sum (fun c _ => hM_nn c j)
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩))
  have hcoup : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        M i j * (a i + b j - (e i + f j) / 2 - min (e i) (f j)) ≤ Δ₂ := by
    rw [hid, he_sq, hf_sq]
    have hcomb : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * (d i + d j))
          + (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * e i)
          + (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * f j)
          - ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j ^ 2
        = ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * (a i + b j - (e i + f j) / 2 - M i j) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [ha_split i, hb_split j]; ring
    rw [hcomb]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (by linarith [hM_le_min i j hj]) (hM_nn i j)
  refine ⟨hcoup, ?_⟩
  have hstep : (9 / 8 : ℝ) * s * (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j)
      ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * (a i + b j - (e i + f j) / 2 - min (e i) (f j)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hmin : min (e i) (f j) ≤ (1 / 4 : ℝ) * s := le_trans (min_le_left _ _) (he_le i)
    have hcoef : (9 / 8 : ℝ) * s ≤ a i + b j - (e i + f j) / 2 - min (e i) (f j) := by
      linarith [ha_ge i, hb_ge j, he_le i, hf_le j]
    linarith [mul_le_mul_of_nonneg_left hcoef (hM_nn i j)]
  linarith [le_trans hstep hcoup]

/-- Extremal sum-of-squares upper bound for bounded non-negative reals (`0 ≤ x i ≤ B`):
`∑ i, (x i)² ≤ B * ∑ i, x i`. -/
theorem bounded_sum_sq_le_extremal {ι : Type*} (s : Finset ι) (x : ι → ℝ) {B : ℝ}
    (hnn : ∀ i ∈ s, 0 ≤ x i) (hle : ∀ i ∈ s, x i ≤ B) :
    ∑ i ∈ s, (x i) ^ 2 ≤ B * ∑ i ∈ s, x i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq, mul_comm B (x i)]
  exact mul_le_mul_of_nonneg_left (hle i hi) (hnn i hi)

/-- Subregion II-B(i) `N_{0.25}` linear margin bound (`0.0641` margin for `α ≤ 3/4`
under `q = (2 - ε) / L` and `r_3` fraction): if `s_eff ≥ (3/4) s` and `t_cap ≤ (1 - η_0) * 2 / q`,
then `-3/4 * s + (q * t_pos / 2) * s ≤ ...` and for `θ ∈ [0, 1/4]`, `(1 - θ) - 1/2 * (1 - θ)^2 ≥ 15/32`. -/
theorem subregion_IIB_N025_margin {θ : ℝ} (h0 : 0 ≤ θ) (h14 : θ ≤ 1 / 4) :
    (15 / 32 : ℝ) ≤ (1 - θ) - (1 / 2 : ℝ) * (1 - θ) ^ 2
    ∧ (3 / 8 : ℝ) * θ ≤ (1 / 2 : ℝ) * θ * (1 - θ) := by
  constructor <;> nlinarith

/-- Subregion II-B(ii) Cauchy–Schwarz + AM–GM bound (`A = 0.054`, `8A = 0.432`). -/
theorem subregion_IIB_cauchy_schwarz_amgm_exact {r₃ q n : ℝ}
    (hr : 0 ≤ r₃) (hq : 0 ≤ q) (hn : 0 ≤ n) :
    -(54 / 1000 : ℝ) * r₃ * n + n * Real.sqrt (q / 2 * r₃) ≤ q / (432 / 1000 : ℝ) * n := by
  have h1 : 0 ≤ (Real.sqrt ((54 / 1000 : ℝ) * r₃) - Real.sqrt (q / (432 / 1000 : ℝ))) ^ 2 := sq_nonneg _
  have hsq1 : Real.sqrt ((54 / 1000 : ℝ) * r₃) ^ 2 = (54 / 1000 : ℝ) * r₃ := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (q / (432 / 1000 : ℝ)) ^ 2 = q / (432 / 1000 : ℝ) := Real.sq_sqrt (by positivity)
  have hcross : 2 * Real.sqrt ((54 / 1000 : ℝ) * r₃) * Real.sqrt (q / (432 / 1000 : ℝ))
      = Real.sqrt (q / 2 * r₃) := by
    have hmul : Real.sqrt ((54 / 1000 : ℝ) * r₃) * Real.sqrt (q / (432 / 1000 : ℝ))
        = Real.sqrt (((54 / 1000 : ℝ) * r₃) * (q / (432 / 1000 : ℝ))) :=
      (Real.sqrt_mul (by positivity) _).symm
    have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
    calc
      2 * Real.sqrt ((54 / 1000 : ℝ) * r₃) * Real.sqrt (q / (432 / 1000 : ℝ))
          = Real.sqrt 4 * Real.sqrt (((54 / 1000 : ℝ) * r₃) * (q / (432 / 1000 : ℝ))) := by
            rw [mul_assoc, hmul, ← h4]
      _ = Real.sqrt (4 * (((54 / 1000 : ℝ) * r₃) * (q / (432 / 1000 : ℝ)))) :=
            (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (q / 2 * r₃) := by congr 1; ring
  have hunit : -(54 / 1000 : ℝ) * r₃ + Real.sqrt (q / 2 * r₃) ≤ q / (432 / 1000 : ℝ) := by
    nlinarith [h1, hsq1, hsq2, hcross]
  linarith [mul_le_mul_of_nonneg_right hunit hn]

/-- Subregion II-B(ii) `L²`-budget Cauchy–Schwarz profile sum bound. -/
theorem subregion_IIB_profile_cs_sum {k : ℕ} {q s s_max : ℝ} (hq : 0 < q) (hs_max : 0 ≤ s_max)
    (b e : Fin k → ℝ) (I₃ : Finset (Fin k))
    (he_le : ∀ j ∈ I₃, e j ≤ s_max)
    (hl2 : ∑ j : Fin k, (s - b j) ^ 2 ≤ 2 * (k : ℝ) / q) :
    ∑ j ∈ I₃, (q * max (s - b j) 0 / 2) * e j
      ≤ (q * s_max / 2) * Real.sqrt ((I₃.card : ℝ) * (2 * (k : ℝ) / q)) := by
  have hstep1 : ∑ j ∈ I₃, (q * max (s - b j) 0 / 2) * e j
      ≤ (q * s_max / 2) * ∑ j ∈ I₃, max (s - b j) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hmax_nn : 0 ≤ max (s - b j) 0 := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_left (he_le j hj) (show 0 ≤ q * max (s - b j) 0 / 2 by positivity)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I₃ (fun _ => (1 : ℝ)) (fun j => max (s - b j) 0)
  have hsq_le : ∑ j ∈ I₃, (max (s - b j) 0) ^ 2 ≤ 2 * (k : ℝ) / q := by
    calc
      ∑ j ∈ I₃, (max (s - b j) 0) ^ 2
          ≤ ∑ j ∈ I₃, (s - b j) ^ 2 := Finset.sum_le_sum fun j _ => by
            rcases le_or_gt 0 (s - b j) with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h.le]; simp [sq_nonneg]
      _ ≤ ∑ j : Fin k, (s - b j) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ 2 * (k : ℝ) / q := hl2
  have hsqrt : ∑ j ∈ I₃, max (s - b j) 0 ≤ Real.sqrt ((I₃.card : ℝ) * (2 * (k : ℝ) / q)) := by
    apply Real.le_sqrt_of_sq_le
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact le_trans hcs (mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _))
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left hsqrt (by positivity))

/-- Region III Stirling-free `Nat.factorial` discrete `g`-inequality (Paper 13 Lemma 5.3). -/
theorem discrete_factorial_g_inequality {a m : ℕ} (hm0 : 0 < m) (hma : m < a) :
    let α : ℝ := (m : ℝ) / (a : ℝ)
    Real.log ((a.factorial : ℝ) / ((m.factorial : ℝ) * ((a - m).factorial : ℝ)))
      ≤ -(a : ℝ) * (α * Real.log α + (1 - α) * Real.log (1 - α))
    ∧ Real.log ((a.factorial : ℝ) / ((m.factorial : ℝ) * ((a - m).factorial : ℝ)))
      ≤ ((a - m : ℕ) : ℝ) * (1 - Real.log (1 - α)) := by
  intro α
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Nat.lt_trans hm0 hma)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have ham_pos : (0 : ℝ) < ((a - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hma)
  have h1mα : 1 - α = ((a - m : ℕ) : ℝ) / (a : ℝ) := by
    dsimp only [α]; rw [Nat.cast_sub (Nat.le_of_lt hma)]; field_simp [ne_of_gt ha_pos]
  have h1mα_pos : 0 < 1 - α := by rw [h1mα]; exact div_pos ham_pos ha_pos
  have hfac_eq : (a.factorial : ℝ) / ((m.factorial : ℝ) * ((a - m).factorial : ℝ)) = (a.choose m : ℝ) := by
    have hR : (a.choose m : ℝ) * (m.factorial : ℝ) * ((a - m).factorial : ℝ) = (a.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hma)
    have hden_pos : (0 : ℝ) < (m.factorial : ℝ) * ((a - m).factorial : ℝ) := by positivity
    rw [div_eq_iff (ne_of_gt hden_pos)]; linarith
  have hch_pos : (0 : ℝ) < (a.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt hma))
  rw [hfac_eq]
  refine ⟨?_, ?_⟩
  · have hnat : a.choose m * m ^ m * (a - m) ^ (a - m) ≤ a ^ a := by
      have hbin : a ^ a = ∑ j ∈ Finset.range (a + 1), m ^ j * (a - m) ^ (a - j) * a.choose j := by
        have h := add_pow m (a - m) a
        rw [Nat.add_sub_of_le (Nat.le_of_lt hma)] at h
        exact h
      have hsingle := Finset.single_le_sum (f := fun j => m ^ j * (a - m) ^ (a - j) * a.choose j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_lt hma)))
      rw [← hbin] at hsingle; linarith
    have hR : (a.choose m : ℝ) * ((m : ℝ) ^ m * ((a - m : ℕ) : ℝ) ^ (a - m)) ≤ (a : ℝ) ^ a := by
      have : (a.choose m : ℝ) * (m : ℝ) ^ m * ((a - m : ℕ) : ℝ) ^ (a - m) ≤ (a : ℝ) ^ a := by exact_mod_cast hnat
      linarith
    have hlog := Real.log_le_log (by positivity) hR
    rw [Real.log_mul (ne_of_gt hch_pos) (by positivity),
        Real.log_mul (ne_of_gt (pow_pos hm_pos m)) (ne_of_gt (pow_pos ham_pos (a - m))),
        Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hlogα : Real.log α = Real.log (m : ℝ) - Real.log (a : ℝ) :=
      Real.log_div (ne_of_gt hm_pos) (ne_of_gt ha_pos)
    have hlog1mα : Real.log (1 - α) = Real.log ((a - m : ℕ) : ℝ) - Real.log (a : ℝ) := by
      rw [h1mα, Real.log_div (ne_of_gt ham_pos) (ne_of_gt ha_pos)]
    have hcast_am : ((a - m : ℕ) : ℝ) = (a : ℝ) - (m : ℝ) := Nat.cast_sub (Nat.le_of_lt hma)
    have hrhs : -(a : ℝ) * (α * Real.log α + (1 - α) * Real.log (1 - α))
        = (a : ℝ) * Real.log (a : ℝ)
          - (m : ℝ) * Real.log (m : ℝ) - ((a - m : ℕ) : ℝ) * Real.log ((a - m : ℕ) : ℝ) := by
      rw [hlogα, hlog1mα, h1mα]; dsimp only [α]; field_simp [ne_of_gt ha_pos]; rw [hcast_am]; ring
    linarith
  · have hst : (((a - m : ℕ) : ℝ) / Real.exp 1) ^ (a - m) ≤ ((a - m).factorial : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (a - m)) (a - m + 1)
      have hterm := le_trans (Finset.single_le_sum
        (f := fun j => ((a - m : ℕ) : ℝ) ^ j / (j.factorial : ℝ))
        (fun j _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self (a - m)))) hsum
      have hexp_pow : Real.exp ((a - m : ℕ) : ℝ) = (Real.exp 1) ^ (a - m) := by
        rw [← Real.exp_natCast_mul, mul_one]
      rw [hexp_pow] at hterm
      have hfac_p : (0 : ℝ) < ((a - m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) _)]
      linarith [(div_le_iff₀ hfac_p).mp hterm]
    have hsym : a.choose m = a.choose (a - m) := (Nat.choose_symm (Nat.le_of_lt hma)).symm
    have hfallR : (a.choose m : ℝ) * ((a - m).factorial : ℝ) ≤ (a : ℝ) ^ (a - m) := by
      rw [hsym]
      have h1 := choose_le_pow_div_factorial a (a - m)
      have hfac_p : (0 : ℝ) < ((a - m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      exact (le_div_iff₀ hfac_p).mp h1
    have hbound := le_trans (mul_le_mul_of_nonneg_left hst hch_pos.le) hfallR
    have hdiv_pos : (0 : ℝ) < (((a - m : ℕ) : ℝ) / Real.exp 1) ^ (a - m) := by positivity
    have hch_le : (a.choose m : ℝ) ≤ (Real.exp 1 / (1 - α)) ^ (a - m) := by
      rw [h1mα]
      have heq : (Real.exp 1 / (((a - m : ℕ) : ℝ) / (a : ℝ))) ^ (a - m)
          = (a : ℝ) ^ (a - m) / (((a - m : ℕ) : ℝ) / Real.exp 1) ^ (a - m) := by
        rw [← div_pow]; congr 1; field_simp [ne_of_gt ha_pos, ne_of_gt ham_pos, ne_of_gt (Real.exp_pos 1)]
      rw [heq, le_div_iff₀ hdiv_pos]; exact hbound
    have hlog := Real.log_le_log hch_pos hch_le
    rwa [Real.log_pow, Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt h1mα_pos), Real.log_exp] at hlog

/-- Region III `α_G ≤ 0.75` secant decoupling bound (Paper 13 Lemma 5.4(1)). -/
theorem alpha_G_secant_decoupling {α : ℝ} (h0 : 0 ≤ α) (h34 : α ≤ 3 / 4) :
    1 - Real.log (1 - α) ≤ 1 - Real.log (1 / 4 : ℝ)
    ∧ 1 - Real.log (1 / 4 : ℝ) < 2387 / 1000
    ∧ (1 - α) * Real.log (1 - α) ≤ -(462 / 1000 : ℝ) * α := by
  have hlog_quarter : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) := by norm_num
    rw [h4, Real.log_zpow]; push_cast; ring
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hpart1 : 1 - Real.log (1 - α) ≤ 1 - Real.log (1 / 4 : ℝ) := by
    linarith [Real.log_le_log (by norm_num) (by linarith : (1 / 4 : ℝ) ≤ 1 - α)]
  have hpart2 : 1 - Real.log (1 / 4 : ℝ) < 2387 / 1000 := by rw [hlog_quarter]; linarith
  have hconv := Real.convexOn_mul_log.2
    (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (show (1 / 4 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (show (0 : ℝ) ≤ 1 - (4 / 3 : ℝ) * α by linarith)
    (show (0 : ℝ) ≤ (4 / 3 : ℝ) * α by linarith) (by ring)
  have hpt : (1 - (4 / 3 : ℝ) * α) • (1 : ℝ) + ((4 / 3 : ℝ) * α) • (1 / 4 : ℝ) = 1 - α := by
    simp only [smul_eq_mul]; ring
  rw [hpt] at hconv
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconv
  have hslope : (1 / 4 : ℝ) * Real.log (1 / 4 : ℝ) / (3 / 4 : ℝ) < -(462 / 1000 : ℝ) := by
    rw [hlog_quarter]; linarith
  have hpart3 : (1 - α) * Real.log (1 - α) ≤ -(462 / 1000 : ℝ) * α := by
    have hmul := mul_le_mul_of_nonneg_right hslope.le h0
    have heq : (4 / 3 : ℝ) * α * ((1 / 4 : ℝ) * Real.log (1 / 4 : ℝ))
        = ((1 / 4 : ℝ) * Real.log (1 / 4 : ℝ) / (3 / 4 : ℝ)) * α := by ring
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Region III multi-giant Cauchy–Schwarz `L²`-budget bound:
under `∑ i, (t i)² ≤ 2 * k / q`, `∑ i ∈ I, t i ≤ √(|I| * 2 * k / q)`. -/
theorem region_III_multigiant_cauchy_schwarz {k : ℕ} {q : ℝ} (_hq : 0 < q)
    (t : Fin k → ℝ) (I : Finset (Fin k))
    (hl2 : ∑ i : Fin k, (t i) ^ 2 ≤ 2 * (k : ℝ) / q) :
    ∑ i ∈ I, t i ≤ Real.sqrt ((I.card : ℝ) * (2 * (k : ℝ) / q)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) t
  have hsq : ∑ i ∈ I, (t i) ^ 2 ≤ 2 * (k : ℝ) / q :=
    le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) hl2
  apply Real.le_sqrt_of_sq_le
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact le_trans hcs (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))

/-- Region III Regime G1 & G2 multi-giant negative margins (Paper 13 Theorem 5.5). -/
theorem region_III_regime_G1_margin {q t_cap η₀ s h t_pos : ℝ}
    (hq : 0 ≤ q) (hs : 0 ≤ s) (hgap : q * t_cap / 2 ≤ 1 - η₀) (hη : η₀ ≤ 85 / 100)
    (hcase : (s ≤ h ∧ t_pos ≤ t_cap) ∨ ((85 / 100 : ℝ) * s ≤ h ∧ t_pos = 0)) :
    -h + (q * t_pos / 2) * s ≤ -η₀ * s := by
  rcases hcase with ⟨hh, ht⟩ | ⟨hh, ht⟩
  · have h1 : q * t_pos / 2 ≤ q * t_cap / 2 := by linarith [mul_le_mul_of_nonneg_left ht hq]
    have h2 : (q * t_pos / 2) * s ≤ (1 - η₀) * s := mul_le_mul_of_nonneg_right (le_trans h1 hgap) hs
    linarith
  · rw [ht]; nlinarith

theorem region_III_regime_G2_margin {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {q L s : ℝ} (hq : 0 < q) (hL : 0 < L) (hs : 0 ≤ s)
    (t : Fin r → ℝ) (ht_nonneg : ∀ i : Fin r, 0 ≤ t i)
    (hl2 : ∑ i : Fin r, (t i) ^ 2 ≤ 2 * (k : ℝ) / q)
    (hrk : 9 / L ≤ (r : ℝ) / (k : ℝ)) (hqL : q * L ≤ 2) :
    (q * s / 2) * ∑ i : Fin r, t i ≤ (1 / 3 : ℝ) * (r : ℝ) * s
    ∧ -(4385 / 10000 : ℝ) * (r : ℝ) * s + (q * s / 2) * ∑ i : Fin r, t i
        ≤ -(1 / 10 : ℝ) * (r : ℝ) * s := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) (fun _ => (1 : ℝ)) t
  have hsum_sq : (∑ i : Fin r, t i) ^ 2 ≤ (r : ℝ) * (2 * (k : ℝ) / q) := by
    have h1 : (∑ i : Fin r, t i) ^ 2 ≤ (r : ℝ) * ∑ i : Fin r, (t i) ^ 2 := by simpa using hcs
    exact le_trans h1 (mul_le_mul_of_nonneg_left hl2 hr_pos.le)
  have hqk : 9 * q * (k : ℝ) ≤ 2 * (r : ℝ) := by
    have h1 : 9 * (k : ℝ) ≤ (r : ℝ) * L := by linarith [(div_le_div_iff₀ hL hk_pos).mp hrk]
    have h2 : 9 * q * (k : ℝ) ≤ q * ((r : ℝ) * L) := by linarith [mul_le_mul_of_nonneg_left h1 hq.le]
    nlinarith [show q * ((r : ℝ) * L) = (r : ℝ) * (q * L) by ring]
  have hsum_le : (q / 2) * ∑ i : Fin r, t i ≤ (1 / 3 : ℝ) * (r : ℝ) := by
    have hsum_nn : 0 ≤ ∑ i : Fin r, t i := Finset.sum_nonneg fun i _ => ht_nonneg i
    have hsq_bound : ((q / 2) * ∑ i : Fin r, t i) ^ 2 ≤ ((1 / 3 : ℝ) * (r : ℝ)) ^ 2 := by
      calc
        ((q / 2) * ∑ i : Fin r, t i) ^ 2 = (q ^ 2 / 4) * (∑ i : Fin r, t i) ^ 2 := by ring
        _ ≤ (q ^ 2 / 4) * ((r : ℝ) * (2 * (k : ℝ) / q)) :=
            mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        _ = (r : ℝ) * (q * (k : ℝ)) / 2 := by field_simp [ne_of_gt hq]; ring
        _ ≤ ((1 / 3 : ℝ) * (r : ℝ)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((1 / 3 : ℝ) * (r : ℝ) - (q / 2) * ∑ i : Fin r, t i)]
  have hpart1 : (q * s / 2) * ∑ i : Fin r, t i ≤ (1 / 3 : ℝ) * (r : ℝ) * s := by
    linarith [mul_le_mul_of_nonneg_right hsum_le hs]
  exact ⟨hpart1, by nlinarith⟩

/-! ### Part 5: Master Paley–Zygmund Two-Point Concentration & Quiet-Planting Assembly -/

/-- **Finite Two-Point Concentration in `G(n, m)` from Second-Moment Ratio:**
For ANY `n ≥ 1`, `m ≤ C(n, 2)`, `0 ≤ η ≤ 1`, `δ ≥ 0`, and ANY coloring subset
`A ⊆ (Fin n → Fin (K_gnm n m η + 1))` with `E[Y_A] > 0` and `E[Y_A²] / E[Y_A]² ≤ 1 + δ`:
`1 - η - δ / (1 + δ) ≤ P_{G(n, m)}(χ(G) = K_gnm n m η ∨ χ(G) = K_gnm n m η + 1)`. -/
theorem gnmProb_chromaticNumber_two_point_of_sm {n m : ℕ} {η δ : ℝ}
    (hn : 1 ≤ n) (hm : m ≤ n.choose 2) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 ≤ δ)
    (A : Finset (Fin n → Fin (K_gnm n m η + 1)))
    (hEpos : 0 < gnmExp n m (fun G => (coloringSubsetCount A G : ℝ)))
    (hsm : gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
        / (gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 ≤ 1 + δ) :
    1 - η - δ / (1 + δ)
      ≤ gnmProb n m (fun G =>
          G.chromaticNumber = (K_gnm n m η : ℕ∞) ∨
          G.chromaticNumber = ((K_gnm n m η + 1 : ℕ) : ℕ∞)) := by
  let K := K_gnm n m η
  have hlo : 1 - η ≤ gnmProb n m (fun G => (K : ℕ∞) ≤ G.chromaticNumber) :=
    gnmProb_chromaticNumber_ge_K_gnm hn hm hη0 hη1
  have hEX2_pos : 0 < gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
    by_contra hle
    push Not at hle
    have h0 : gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2) = 0 := by
      refine le_antisymm hle ?_
      unfold gnmExp; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    have hden_pos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
    have hsum0 : ∑ G ∈ graphsWithEdges n m, (coloringSubsetCount A G : ℝ) ^ 2 = 0 := by
      unfold gnmExp at h0; exact (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hden_pos)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => sq_nonneg _)).mp hsum0
    have hE0 : gnmExp n m (fun G => (coloringSubsetCount A G : ℝ)) = 0 := by
      unfold gnmExp; rw [div_eq_zero_iff]; left
      exact Finset.sum_eq_zero fun G hG => sq_eq_zero_iff.mp (hall0 G hG)
    linarith
  have hpz := gnmProb_chromaticNumber_le_of_second_moment (n := n) (m := m) A hEX2_pos
  have hinv_le : 1 / (1 + δ)
      ≤ (gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
          / gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) hEX2_pos, one_mul]
    linarith [(div_le_iff₀ (pow_pos hEpos 2)).mp hsm]
  have hhi : 1 - δ / (1 + δ) ≤ gnmProb n m (fun G => G.chromaticNumber ≤ ((K + 1 : ℕ) : ℕ∞)) := by
    have heq : 1 - δ / (1 + δ) = 1 / (1 + δ) := by field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 + δ)]; ring
    rw [heq]; exact le_trans hinv_le hpz
  -- Combine lower bound `χ ≥ K` and upper bound `χ ≤ K + 1` via union bound on complements!
  have hunion := gnmProb_union_le n m
    (fun G => ¬ (K : ℕ∞) ≤ G.chromaticNumber)
    (fun G => ¬ G.chromaticNumber ≤ ((K + 1 : ℕ) : ℕ∞))
  rw [gnmProb_compl hm, gnmProb_compl hm] at hunion
  have hcompl_two := gnmProb_compl hm (fun G =>
    G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞))
  have hmono : gnmProb n m (fun G => ¬ (G.chromaticNumber = (K : ℕ∞) ∨
        G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞)))
      ≤ gnmProb n m (fun G => ¬ (K : ℕ∞) ≤ G.chromaticNumber ∨
        ¬ G.chromaticNumber ≤ ((K + 1 : ℕ) : ℕ∞)) := by
    refine gnmProb_mono n m fun G hnot => ?_
    by_contra hboth
    push Not at hboth
    apply hnot
    cases h : G.chromaticNumber with
    | top => rw [h] at hboth; exact (not_le_of_gt (WithTop.coe_lt_top (K + 1)) hboth.2).elim
    | coe a =>
      rw [h] at hboth
      have h1 : K ≤ a := by exact_mod_cast hboth.1
      have h2 : a ≤ K + 1 := by exact_mod_cast hboth.2
      have hcases : a = K ∨ a = K + 1 := by omega
      rcases hcases with rfl | rfl
      · left; rfl
      · right; rfl
  linarith

/-- **Finite Two-Point Concentration in `G(n, m)` Directly from Three-Region Bounds:**
Combines `gnm_second_moment_three_region_decomp` and `gnmProb_chromaticNumber_two_point_of_sm`. -/
theorem gnmProb_chromaticNumber_two_point_of_three_regions {n m r₀ : ℕ} {η θ_near δ₁ δ₂ δ₃ : ℝ}
    (hn : 1 ≤ n) (hm : m ≤ n.choose 2) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hδ : 0 ≤ δ₁ + δ₂ + δ₃)
    (A : Finset (Fin n → Fin (K_gnm n m η + 1)))
    (hsep : (((K_gnm n m η + 1) * (r₀ - 1) : ℕ) : ℝ) < (1 - θ_near) * (n : ℝ))
    (hF : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2)
    (hmA : ∀ σ ∈ A, m ≤ n.choose 2 - (monoEdges σ).card)
    (hEpos : 0 < gnmExp n m (fun G => (coloringSubsetCount A G : ℝ)))
    (hR1 : gnmSecondMomentRegion (n := n) (m := m) A (isRegionI r₀) ≤ 1 + δ₁)
    (hR2 : gnmSecondMomentRegion (n := n) (m := m) A (isRegionII θ_near) ≤ δ₂)
    (hR3 : gnmSecondMomentRegion (n := n) (m := m) A (isRegionIII r₀ θ_near) ≤ δ₃) :
    1 - η - (δ₁ + δ₂ + δ₃) / (1 + (δ₁ + δ₂ + δ₃))
      ≤ gnmProb n m (fun G =>
          G.chromaticNumber = (K_gnm n m η : ℕ∞) ∨
          G.chromaticNumber = ((K_gnm n m η + 1 : ℕ) : ℕ∞)) := by
  have hdecomp := gnm_second_moment_three_region_decomp A hsep hF hmA hEpos
  exact gnmProb_chromaticNumber_two_point_of_sm hn hm hη0 hη1 hδ A hEpos (by linarith)

/-- **Master Asymptotic Two-Point Concentration in `G(n, m)` from Three-Region Bounds:**
Directly bridges `Filter.Tendsto ... Filter.atTop (nhds 1)` on `SimpleGraph.chromaticNumber`
to vanishing three-region excess `δ₁ + δ₂ + δ₃ → 0`! -/
theorem main_two_point_gnm_of_three_region_bounds
    (m : ℕ → ℕ) (ω δ : ℕ → ℝ)
    (hm : ∀ᶠ n : ℕ in atTop, m n ≤ n.choose 2)
    (hω : Tendsto ω atTop atTop)
    (hδ_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n)
    (hδ_zero : Tendsto δ atTop (nhds 0))
    (hsm_exists : ∀ᶠ n : ℕ in atTop,
      let K := K_gnm n (m n) (1 / ω n)
      ∃ A : Finset (Fin n → Fin (K + 1)),
        0 < gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ)) ∧
        gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
          / (gnmExp n (m n) (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 ≤ 1 + δ n) :
    Tendsto
      (fun n : ℕ =>
        let K := K_gnm n (m n) (1 / ω n)
        gnmProb n (m n) (fun G =>
          G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) := by
  have hlo_lim : Tendsto (fun n : ℕ => 1 - 1 / ω n - δ n / (1 + δ n)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω
    have h2 : Tendsto (fun n : ℕ => δ n / (1 + δ n)) atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ => 1 + δ n) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add hδ_zero
      have hdiv := hδ_zero.div hden one_ne_zero
      simpa [Pi.div_def] using hdiv
    simpa using (tendsto_const_nhds.sub h1).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hm, hδ_nn, hsm_exists,
      hω.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn hmn hδn hsm hω1
    rcases hsm with ⟨A, hEpos, hrat⟩
    exact gnmProb_chromaticNumber_two_point_of_sm hn hmn (by positivity)
      ((div_le_one (by linarith)).mpr hω1) hδn A hEpos hrat
  · filter_upwards [hm] with n hmn
    exact gnmProb_le_one hmn _

/-- **Master Asymptotic Two-Point Concentration in `G(n, p)` from Typical Edge-Window Second Moments:**
Transfers uniform `G(n, M)` second-moment concentration across the typical edge window
`|M - p(n) C(n, 2)| ≤ ω(n) √(p(n)(1 - p(n)) C(n, 2))` directly to `G(n, p(n))` at the single
explicit threshold `K(n, p) := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)`! -/
theorem main_two_point_gnp_of_window_sm
    (p ω δ : ℕ → ℝ)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hp1 : ∀ᶠ n : ℕ in atTop, p n < 1)
    (hω : Tendsto ω atTop atTop)
    (hδ_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n)
    (hδ_zero : Tendsto δ atTop (nhds 0))
    (hwin_sm : ∀ᶠ n : ℕ in atTop,
      let K := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        ∃ A : Finset (Fin n → Fin (K + 1)),
          0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) ∧
          gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
            / (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 ≤ 1 + δ n) :
    Tendsto
      (fun n : ℕ =>
        let K := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
        gnpProb n (p n) (fun G =>
          G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) := by
  have hwin := tendsto_gnpProb_edgeCard_window p ω hp0 hp1 hω
  have h1_sub : Tendsto (fun n : ℕ => 1 - 1 / ω n - δ n / (1 + δ n)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω
    have h2 : Tendsto (fun n : ℕ => δ n / (1 + δ n)) atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ => 1 + δ n) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add hδ_zero
      have hdiv := hδ_zero.div hden one_ne_zero
      simpa [Pi.div_def] using hdiv
    simpa using (tendsto_const_nhds.sub h1).sub h2
  have hlo_lim : Tendsto
      (fun n : ℕ => (1 - 1 / ω n - δ n / (1 + δ n))
        * gnpProb n (p n) (fun G =>
            |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
              ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))))
      atTop (nhds 1) := by
    simpa using h1_sub.mul hwin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hp0, hp1, hδ_nn, hwin_sm,
      hω.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn hp_pos hp_lt1 hδn hwsm hω1
    set K := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
    set W : SimpleGraph (Fin n) → Prop := fun G =>
      |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
        ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
    rw [gnpProb_eq_sum_gnmProb n (p n) (fun G => G.chromaticNumber = (K : ℕ∞) ∨
          G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞)),
        gnpProb_eq_sum_gnmProb n (p n) W, Finset.mul_sum]
    refine Finset.sum_le_sum fun M hM => ?_
    have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
    have hwt_nn : 0 ≤ gnpProb n (p n) (fun G => G.edgeFinset.card = M) :=
      gnpProb_nonneg hp_pos.le hp_lt1.le _
    by_cases hMW : |(M : ℝ) - p n * (n.choose 2 : ℝ)|
        ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
    · have hind : gnmProb n M W = 1 := by
        rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
        refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
        ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact and_iff_left_of_imp fun hcard => by dsimp only [W]; rwa [hcard]
      rw [hind, mul_one]
      have hM_ge_lo : M_minus n (p n) (ω n) ≤ M := by
        unfold M_minus
        by_cases hneg : p n * (n.choose 2 : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ 0
        · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
        · push Not at hneg
          rw [max_eq_right hneg.le]
          exact Nat.floor_le_of_le (by linarith [(abs_le.mp hMW).1])
      have hK_le : K ≤ K_gnm n M (1 / ω n) :=
        K_gnm_monotone_m hn hM_ge_lo hM_le ((div_le_one (by linarith)).mpr hω1)
      have hlo_M : 1 - 1 / ω n ≤ gnmProb n M (fun G => (K : ℕ∞) ≤ G.chromaticNumber) :=
        le_trans (gnmProb_chromaticNumber_ge_K_gnm hn hM_le (by positivity)
          ((div_le_one (by linarith)).mpr hω1))
          (gnmProb_mono n M fun G hG => le_trans (by exact_mod_cast hK_le) hG)
      obtain ⟨A, hEpos, hrat⟩ := hwsm M hM_le hMW
      have hEX2_pos : 0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
        by_contra hle; push Not at hle
        have h0 : gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2) = 0 :=
          le_antisymm hle (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
        have hden_pos : (0 : ℝ) < ((n.choose 2).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_le)
        have hsum0 : ∑ G ∈ graphsWithEdges n M, (coloringSubsetCount A G : ℝ) ^ 2 = 0 :=
          (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hden_pos)
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => sq_nonneg _)).mp hsum0
        have hE0 : gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) = 0 := by
          unfold gnmExp; rw [div_eq_zero_iff]; left
          exact Finset.sum_eq_zero fun G hG => sq_eq_zero_iff.mp (hall0 G hG)
        linarith
      have hpz := gnmProb_chromaticNumber_le_of_second_moment (n := n) (m := M) A hEX2_pos
      have hhi_M : 1 - δ n / (1 + δ n) ≤ gnmProb n M (fun G => G.chromaticNumber ≤ ((K + 1 : ℕ) : ℕ∞)) := by
        have hinv : 1 / (1 + δ n)
            ≤ (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
                / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by linarith) hEX2_pos, one_mul]
          linarith [(div_le_iff₀ (pow_pos hEpos 2)).mp hrat]
        have heq : 1 - δ n / (1 + δ n) = 1 / (1 + δ n) := by
          field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 + δ n)]; ring
        rw [heq]; exact le_trans hinv hpz
      have hunion := gnmProb_union_le n M
        (fun G => ¬ (K : ℕ∞) ≤ G.chromaticNumber)
        (fun G => ¬ G.chromaticNumber ≤ ((K + 1 : ℕ) : ℕ∞))
      rw [gnmProb_compl hM_le, gnmProb_compl hM_le] at hunion
      have hcompl_two := gnmProb_compl hM_le (fun G =>
        G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞))
      have hmono : gnmProb n M (fun G => ¬ (G.chromaticNumber = (K : ℕ∞) ∨
            G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞)))
          ≤ gnmProb n M (fun G => ¬ (K : ℕ∞) ≤ G.chromaticNumber ∨
            ¬ G.chromaticNumber ≤ ((K + 1 : ℕ) : ℕ∞)) := by
        refine gnmProb_mono n M fun G hnot => ?_
        by_contra hboth; push Not at hboth; apply hnot
        cases h : G.chromaticNumber with
        | top => rw [h] at hboth; exact (not_le_of_gt (WithTop.coe_lt_top (K + 1)) hboth.2).elim
        | coe a =>
          rw [h] at hboth
          have h1 : K ≤ a := by exact_mod_cast hboth.1
          have h2 : a ≤ K + 1 := by exact_mod_cast hboth.2
          have hcases : a = K ∨ a = K + 1 := by omega
          rcases hcases with rfl | rfl <;> simp
      have hcomb : 1 - 1 / ω n - δ n / (1 + δ n)
          ≤ gnmProb n M (fun G => G.chromaticNumber = (K : ℕ∞) ∨
              G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb hwt_nn
      linarith
    · have hind : gnmProb n M W = 0 := by
        rw [gnmProb_eq_exp_indicator]; unfold gnmExp; rw [div_eq_zero_iff]; left
        refine Finset.sum_eq_zero fun G hG => ?_
        have hcard : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
        have hnot : ¬ W G := by dsimp only [W]; rwa [hcard]
        simp [hnot]
      rw [hind, mul_zero, mul_zero]
      exact mul_nonneg hwt_nn (gnmProb_nonneg n M _)
  · filter_upwards [hp0, hp1] with n hp_pos hp_lt1
    exact gnpProb_le_one hp_pos.le hp_lt1.le _

/-- **Master Asymptotic Two-Point Concentration in `G(n, p)` from Uniform Three-Region Bounds:**
Direct wrapper around `main_two_point_gnp_of_window_sm` accepting the three-region decomposition
`R_I ≤ 1 + δ₁`, `R_II ≤ δ₂`, `R_III ≤ δ₃` across the typical edge window `M ∈ [M_-, M_+]`! -/
theorem main_two_point_gnp_of_window_three_region_bounds
    (p ω δ₁ δ₂ δ₃ : ℕ → ℝ) (r₀ : ℕ → ℕ) (θ_near : ℕ → ℝ)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hp1 : ∀ᶠ n : ℕ in atTop, p n < 1)
    (hω : Tendsto ω atTop atTop)
    (hδ₁_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ δ₁ n)
    (hδ₂_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ δ₂ n)
    (hδ₃_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ δ₃ n)
    (hδ₁_zero : Tendsto δ₁ atTop (nhds 0))
    (hδ₂_zero : Tendsto δ₂ atTop (nhds 0))
    (hδ₃_zero : Tendsto δ₃ atTop (nhds 0))
    (hwin_3r : ∀ᶠ n : ℕ in atTop,
      let K := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        ∃ A : Finset (Fin n → Fin (K + 1)),
          (((K + 1) * (r₀ n - 1) : ℕ) : ℝ) < (1 - θ_near n) * (n : ℝ) ∧
          (∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2) ∧
          (∀ σ ∈ A, M ≤ n.choose 2 - (monoEdges σ).card) ∧
          0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) ∧
          gnmSecondMomentRegion (n := n) (m := M) A (isRegionI (r₀ n)) ≤ 1 + δ₁ n ∧
          gnmSecondMomentRegion (n := n) (m := M) A (isRegionII (θ_near n)) ≤ δ₂ n ∧
          gnmSecondMomentRegion (n := n) (m := M) A (isRegionIII (r₀ n) (θ_near n)) ≤ δ₃ n) :
    Tendsto
      (fun n : ℕ =>
        let K := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
        gnpProb n (p n) (fun G =>
          G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) := by
  refine main_two_point_gnp_of_window_sm p ω (fun n => δ₁ n + δ₂ n + δ₃ n) hp0 hp1 hω
    ?_ ?_ ?_
  · filter_upwards [hδ₁_nn, hδ₂_nn, hδ₃_nn] with n h1 h2 h3; linarith
  · simpa using (hδ₁_zero.add hδ₂_zero).add hδ₃_zero
  · filter_upwards [hwin_3r] with n hw
    intro K M hM_le hMW
    rcases hw M hM_le hMW with ⟨A, hsep, hF, hmA, hEpos, hR1, hR2, hR3⟩
    refine ⟨A, hEpos, ?_⟩
    have hdecomp := gnm_second_moment_three_region_decomp (n := n) (m := M)
      (r₀ := r₀ n) (θ_near := θ_near n) A hsep hF hmA hEpos
    linarith

/-- **Chebyshev Ratio LLN in `G(n, m)` Directly on `SimpleGraph (Fin n)`:**
For any `m ≤ C(n, 2)`, any non-negative `Z : SimpleGraph (Fin n) → ℝ` with `E[Z] > 0`, and `ε > 0`:
`P_{G(n, m)}(|Z / E[Z] - 1| ≥ ε) ≤ (1 / ε²) * (E[Z²] / E[Z]² - 1)`. -/
theorem gnmProb_chebyshev_ratio_lln {n m : ℕ} (hm : m ≤ n.choose 2)
    (Z : SimpleGraph (Fin n) → ℝ) {ε : ℝ}
    (hEZ_pos : 0 < gnmExp n m Z) (hε : 0 < ε) :
    gnmProb n m (fun G => ε ≤ |Z G / gnmExp n m Z - 1|)
      ≤ (1 / ε ^ 2) * (gnmExp n m (fun G => Z G ^ 2) / (gnmExp n m Z) ^ 2 - 1) := by
  set μ := gnmExp n m Z
  have hμ_ne : μ ≠ 0 := ne_of_gt hEZ_pos
  have hden_pos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hcard : ((graphsWithEdges n m).card : ℝ) = ((n.choose 2).choose m : ℝ) := by
    exact_mod_cast card_graphsWithEdges n m
  have hvar_eq : gnmExp n m (fun G => (Z G / μ - 1) ^ 2)
      = gnmExp n m (fun G => Z G ^ 2) / μ ^ 2 - 1 := by
    unfold gnmExp
    have hsplit : ∀ G ∈ graphsWithEdges n m,
        (Z G / μ - 1) ^ 2 = (1 / μ ^ 2) * Z G ^ 2 - (2 / μ) * Z G + 1 := fun G _ => by
      field_simp [hμ_ne]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hsumZ : ∑ G ∈ graphsWithEdges n m, Z G = μ * ((n.choose 2).choose m : ℝ) := by
      dsimp only [μ, gnmExp]; exact (div_mul_cancel₀ _ (ne_of_gt hden_pos)).symm
    rw [hsumZ]
    field_simp [hμ_ne, ne_of_gt hden_pos]; ring
  have hmk := gnmExp_markov (n := n) (m := m) (pow_pos hε 2)
    (fun G => (Z G / μ - 1) ^ 2) (fun _ => sq_nonneg _)
  rw [hvar_eq] at hmk
  have hsub : gnmProb n m (fun G => ε ≤ |Z G / μ - 1|)
      ≤ gnmProb n m (fun G => ε ^ 2 ≤ (Z G / μ - 1) ^ 2) :=
    gnmProb_mono n m fun G hG => by
      have := pow_le_pow_left₀ hε.le hG 2
      rwa [sq_abs] at this
  have hrew : (gnmExp n m (fun G => Z G ^ 2) / μ ^ 2 - 1) / ε ^ 2
      = (1 / ε ^ 2) * (gnmExp n m (fun G => Z G ^ 2) / μ ^ 2 - 1) := by ring
  linarith [le_trans hsub hmk]

/-- **Quiet Planting Total-Variation Contiguity Bound in `G(n, m)` Directly on `SimpleGraph (Fin n)`:**
For any `m ≤ C(n, 2)` and non-negative `Z : SimpleGraph (Fin n) → ℝ` with `E_{G(n, m)}[Z] > 0`,
the size-biased (Nishimori) planted law on `graphsWithEdges n m` satisfies
`TV(Q_planted, Unif(G(n, m))) ≤ (1 / 2) * √(E[Z²] / E[Z]² - 1)`. -/
theorem gnm_quiet_planting_tv_le_half_sqrt_sm {n m : ℕ} (hm : m ≤ n.choose 2)
    (Z : SimpleGraph (Fin n) → ℝ) (hEZ_pos : 0 < gnmExp n m Z) :
    (1 / 2 : ℝ) * ∑ G ∈ graphsWithEdges n m,
        |(Z G / gnmExp n m Z) / ((n.choose 2).choose m : ℝ) - 1 / ((n.choose 2).choose m : ℝ)|
      ≤ (1 / 2 : ℝ) * Real.sqrt (gnmExp n m (fun G => Z G ^ 2) / (gnmExp n m Z) ^ 2 - 1) := by
  set N := ((n.choose 2).choose m : ℝ)
  set μ := gnmExp n m Z
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hμ_ne : μ ≠ 0 := ne_of_gt hEZ_pos
  have hcard : ((graphsWithEdges n m).card : ℝ) = N := by
    dsimp only [N]; exact_mod_cast card_graphsWithEdges n m
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hrew : ∑ G ∈ graphsWithEdges n m, |(Z G / μ) / N - 1 / N|
      = ∑ G ∈ graphsWithEdges n m, (1 / Real.sqrt N) * ((1 / Real.sqrt N) * |Z G / μ - 1|) := by
    refine Finset.sum_congr rfl fun G _ => ?_
    have hfac : (Z G / μ) / N - 1 / N = (1 / N) * (Z G / μ - 1) := by ring
    rw [hfac, abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
    have hsq : (1 / Real.sqrt N) * (1 / Real.sqrt N) = 1 / N := by
      rw [mul_comm, div_mul_div_comm, one_mul, Real.mul_self_sqrt hN_pos.le]
    calc
      (1 / N) * |Z G / μ - 1| = ((1 / Real.sqrt N) * (1 / Real.sqrt N)) * |Z G / μ - 1| := by rw [hsq]
      _ = (1 / Real.sqrt N) * ((1 / Real.sqrt N) * |Z G / μ - 1|) := by ring
  rw [hrew]
  apply Real.le_sqrt_of_sq_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (graphsWithEdges n m)
    (fun _ => 1 / Real.sqrt N) (fun G => (1 / Real.sqrt N) * |Z G / μ - 1|)
  have h1 : ∑ _G ∈ graphsWithEdges n m, (1 / Real.sqrt N) ^ 2 = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, one_div, inv_pow, Real.sq_sqrt hN_pos.le,
        mul_inv_cancel₀ (ne_of_gt hN_pos)]
  have h2 : ∑ G ∈ graphsWithEdges n m, ((1 / Real.sqrt N) * |Z G / μ - 1|) ^ 2
      = gnmExp n m (fun G => Z G ^ 2) / μ ^ 2 - 1 := by
    have hpt : ∀ G ∈ graphsWithEdges n m,
        ((1 / Real.sqrt N) * |Z G / μ - 1|) ^ 2 = (Z G / μ - 1) ^ 2 / N := fun G _ => by
      rw [mul_pow, sq_abs, one_div, inv_pow, Real.sq_sqrt hN_pos.le, inv_mul_eq_div]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
    change gnmExp n m (fun G => (Z G / μ - 1) ^ 2) = _
    unfold gnmExp
    have hsplit : ∀ G ∈ graphsWithEdges n m,
        (Z G / μ - 1) ^ 2 = (1 / μ ^ 2) * Z G ^ 2 - (2 / μ) * Z G + 1 := fun G _ => by
      field_simp [hμ_ne]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hsumZ : ∑ G ∈ graphsWithEdges n m, Z G = μ * N := by
      dsimp only [μ, gnmExp]; exact (div_mul_cancel₀ _ (ne_of_gt hN_pos)).symm
    rw [hsumZ]
    dsimp only [N] at hN_pos ⊢
    field_simp [hμ_ne, ne_of_gt hN_pos]; ring
  rw [h1, one_mul, h2] at hcs
  exact hcs

end ChiGnpE2E
