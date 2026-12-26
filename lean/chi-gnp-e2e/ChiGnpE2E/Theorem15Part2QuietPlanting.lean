module

public import ChiGnpE2E.Theorem15Part1LLNAndCLT
import Mathlib.Tactic

/-!
# Theorem 1.5 Part (2): Quiet Planting, Joint Contiguity, Sharp IT Thresholds, and Prior/Ensemble Dichotomy

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves the complete Part (2) of Theorem 1.5 across the full density range
`n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n` on native Mathlib `SimpleGraph (Fin n)`:
- Exact generative definitions of posterior-tilted (Nishimori) planted graphs
  `G*_tame(n, M, k)`, `G*_all(n, M, k)`, `G*_eq(n, M, k)`, uniform planting `G*_unif(n, M, k)`,
  naive binomial planting `G*_naive(n, p, k)`, and edge-density-matched binomial planting
  `G*_match(n, p, k)` and `G*_eq,match(n, p, k)`, together with native total variation distance
  `tvDist` and joint graph-coloring total variation distance `tvDistJoint`.
- Exact Bayes' rule Radon–Nikodym identity (`plantedGnmWeight_eq_radon_nikodym`), planting lemma
  (`tvDist_plantedGnm_le_half_sqrt`), data-processing subset comparison, and exact joint
  cancellation (`tvDistJoint_le`).
- `main_thm_1_5_2_quiet_planting_all_and_joint_gnm`: uniform-`M` `TV(G*_tame, G(n, M)) → 0`,
  `TV(G*_all, G(n, M)) → 0`, joint contiguity `TV((G*_all, σ*), (G_null, σ_null)) → 0`, and sharp
  information-theoretic converse `TV(G*_all(n, M, k'), G(n, M)) → 1` for all `2 ≤ k' ≤ K(n, M) - 1`.
- `main_thm_1_5_2_quiet_planting_equitable_gnm`: uniform-`M` `TV(G*_eq, G(n, M)) → 0` for
  `k ≥ K_eq(n, M) + 1`, and sharp IT converse `TV(G*_eq(n, M, k'), G(n, M)) → 1` for all
  `2 ≤ k' ≤ K_eq(n, M) - 1`.
- `main_thm_1_5_2_unif_planting_failure_gnm`: whenever `p(n) ≫ n^{-1/2} log n` (and
  `p(n) ≤ (2 - ε) / log n`), uniform planting fails at `k = K(n, m) + 1`:
  `TV(G*_unif(n, m, K(n, m) + 1), G(n, m)) → 1`.
- `main_thm_1_5_2_gnp_naive_vs_matched_planting`: in `G(n, p)`, naive planting fails for any prior
  (`TV(G*_naive, G(n, p)) → 1`), whereas edge-density-matched planting is quiet for both tame and
  equitable priors (`TV(G*_match, G(n, p)) → 0` and `TV(G*_eq,match, G(n, p)) → 0`).
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical BigOperators

/-! ### Part 1: Native Planted Distributions, Total Variation Distance, and Exact Bayes' Rule -/

/-- Exact total variation distance `TV(μ, ν) = (1/2) ∑_G |μ(G) - ν(G)|` on `SimpleGraph (Fin n)`. -/
noncomputable def tvDist {n : ℕ} (μ ν : SimpleGraph (Fin n) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ G : SimpleGraph (Fin n), |μ G - ν G|

/-- Exact joint total variation distance on `(SimpleGraph (Fin n), Fin n → Fin k)`. -/
noncomputable def tvDistJoint {n k : ℕ}
    (μ ν : SimpleGraph (Fin n) → (Fin n → Fin k) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ G : SimpleGraph (Fin n), ∑ σ : Fin n → Fin k, |μ G σ - ν G σ|

/-- Uniform point-mass weight of `G(n, M)` on `SimpleGraph (Fin n)`. -/
noncomputable def gnmUnifWeight (n M : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  if G.edgeFinset.card = M then 1 / (((n.choose 2).choose M : ℕ) : ℝ) else 0

/-- Posterior-tilted (Nishimori) prior `π^A_{n, M}(σ) ∝ C(N - F(σ), M)` supported on `A`. -/
noncomputable def plantedPriorWeight {n k : ℕ} (M : ℕ) (A : Finset (Fin n → Fin k))
    (σ : Fin n → Fin k) : ℝ :=
  if σ ∈ A then
    (((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ)
      / ∑ τ ∈ A, (((n.choose 2 - (monoEdges τ).card).choose M : ℕ) : ℝ)
  else 0

/-- Uniform `M`-edge planted kernel: given `σ`, sample `M` edges uniformly outside `monoEdges σ`. -/
noncomputable def plantedKernelGnm {n k : ℕ} (M : ℕ) (σ : Fin n → Fin k)
    (G : SimpleGraph (Fin n)) : ℝ :=
  if G.edgeFinset.card = M ∧ isProperMap G σ then
    1 / (((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ)
  else 0

/-- Marginal law of the Nishimori planted graph `G*_A(n, M)` on `SimpleGraph (Fin n)`. -/
noncomputable def plantedGnmWeight {n k : ℕ} (M : ℕ) (A : Finset (Fin n → Fin k))
    (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ σ : Fin n → Fin k, plantedPriorWeight M A σ * plantedKernelGnm M σ G

/-- Marginal law of `G*_all(n, M, k)`. -/
noncomputable def plantedAllGnmWeight (n M k : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  plantedGnmWeight M (Finset.univ : Finset (Fin n → Fin k)) G

/-- Marginal law of `G*_tame(n, M, k, t_cap, L2_cap)`. -/
noncomputable def plantedTameGnmWeight (n M k : ℕ) (t_cap L2_cap : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  plantedGnmWeight M (tameColorings n k t_cap L2_cap) G

/-- Marginal law of `G*_eq(n, M, k)`. -/
noncomputable def plantedEqGnmWeight (n M k : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  plantedGnmWeight M (equitableColorings n k) G

/-- Joint planted law `(G*_all(n, M, k), σ*)`. -/
noncomputable def jointPlantedAllWeight (n M k : ℕ)
    (G : SimpleGraph (Fin n)) (σ : Fin n → Fin k) : ℝ :=
  plantedPriorWeight M (Finset.univ : Finset (Fin n → Fin k)) σ * plantedKernelGnm M σ G

/-- Joint null law `(G_null, σ_null)`: draw `G ~ G(n, M)`, then if `G` is `k`-colorable draw `σ`
uniformly among proper `k`-colorings of `G` (and otherwise put point mass on the constant map `0`). -/
noncomputable def jointNullAllWeight (n M k : ℕ) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (σ : Fin n → Fin k) : ℝ :=
  if 0 < Fintype.card (G.Coloring (Fin k)) then
    if isProperMap G σ then gnmUnifWeight n M G / (Fintype.card (G.Coloring (Fin k)) : ℝ) else 0
  else
    if σ = fun _ => ⟨0, hk⟩ then gnmUnifWeight n M G else 0

/-- Uniform-prior planted graph `G*_unif(n, M, k)`: draw `σ* ~ Unif([k]^n)` and, when feasible
(`M ≤ N - F(σ*)`), sample `M` edges uniformly outside `monoEdges σ*` (otherwise fallback to `⊥`). -/
noncomputable def plantedUnifGnmWeight (n M k : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  (1 / ((k : ℝ) ^ n)) * ∑ σ : Fin n → Fin k,
    if M ≤ n.choose 2 - (monoEdges σ).card then plantedKernelGnm M σ G
    else if G = ⊥ then 1 else 0

/-- Binomial planted kernel: include each non-monochromatic edge of `σ` independently with probability `p'`. -/
noncomputable def plantedKernelGnp {n k : ℕ} (p' : ℝ) (σ : Fin n → Fin k)
    (G : SimpleGraph (Fin n)) : ℝ :=
  if isProperMap G σ then
    p' ^ G.edgeFinset.card * (1 - p') ^ (n.choose 2 - (monoEdges σ).card - G.edgeFinset.card)
  else 0

/-- Naive binomial planted graph `G*_naive(n, p, π)` for any prior weight `π` on `Fin n → Fin k`. -/
noncomputable def plantedNaiveGnpWeight {n k : ℕ} (p : ℝ) (π : (Fin n → Fin k) → ℝ)
    (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ σ : Fin n → Fin k, π σ * plantedKernelGnp p σ G

/-- Edge-density-matched edge probability `p_plant(σ) := p N / (N - F(σ))`. -/
noncomputable def pPlant {n k : ℕ} (p : ℝ) (σ : Fin n → Fin k) : ℝ :=
  p * (n.choose 2 : ℝ) / ((n.choose 2 - (monoEdges σ).card : ℕ) : ℝ)

/-- Edge-density-matched binomial planted graph `G*_match(n, p, m, A)`: draw `σ* ~ π^A_{n, m}` and
include each non-monochromatic edge independently with probability `p_plant(σ*)`. -/
noncomputable def plantedMatchGnpWeight {n k : ℕ} (p : ℝ) (m : ℕ) (A : Finset (Fin n → Fin k))
    (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ σ : Fin n → Fin k, plantedPriorWeight m A σ * plantedKernelGnp (pPlant p σ) σ G

/-- Edge-density-matched equitable binomial planted graph `G*_eq,match(n, p, k)`: draw `σ*` uniformly
from `equitableColorings n k` and include each non-monochromatic edge independently with probability
`p_plant(σ*)`. -/
noncomputable def plantedEqMatchGnpWeight (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  (1 / ((equitableColorings n k).card : ℝ)) *
    ∑ σ ∈ equitableColorings n k, plantedKernelGnp (pPlant p σ) σ G

/-! ### Part 2: Exact Structural Identities for TV Distance, Bayes' Rule, and Planted Kernels -/

theorem tvDist_nonneg {n : ℕ} (μ ν : SimpleGraph (Fin n) → ℝ) : 0 ≤ tvDist μ ν := by
  unfold tvDist; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem tvDist_triangle {n : ℕ} (μ ρ ν : SimpleGraph (Fin n) → ℝ) :
    tvDist μ ν ≤ tvDist μ ρ + tvDist ρ ν := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun G _ => ?_) (by norm_num)
  exact abs_sub_le (μ G) (ρ G) (ν G)

/-- Standard variational lower bound on TV distance: for any event `E`, whenever `∑ μ = 1 = ∑ ν`,
`|(∑_{G : E G} μ G) - (∑_{G : E G} ν G)| ≤ tvDist μ ν`. -/
theorem tvDist_ge_event_diff {n : ℕ} (μ ν : SimpleGraph (Fin n) → ℝ)
    (hμ : ∑ G : SimpleGraph (Fin n), μ G = 1) (hν : ∑ G : SimpleGraph (Fin n), ν G = 1)
    (E : SimpleGraph (Fin n) → Prop) :
    |(∑ G ∈ Finset.univ.filter E, μ G) - (∑ G ∈ Finset.univ.filter E, ν G)| ≤ tvDist μ ν := by
  set S := Finset.univ.filter E
  have hsum_compl : (∑ G ∈ Sᶜ, (μ G - ν G)) = -(∑ G ∈ S, (μ G - ν G)) := by
    have htot : ∑ G : SimpleGraph (Fin n), (μ G - ν G) = 0 := by
      rw [Finset.sum_sub_distrib, hμ, hν, sub_self]
    have hsplit := Finset.sum_add_sum_compl S (fun G => μ G - ν G)
    linarith only [htot, hsplit]
  have h1 : |∑ G ∈ S, (μ G - ν G)| ≤ ∑ G ∈ S, |μ G - ν G| := Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ G ∈ S, (μ G - ν G)| ≤ ∑ G ∈ Sᶜ, |μ G - ν G| := by
    rw [← abs_neg, ← hsum_compl]; exact Finset.abs_sum_le_sum_abs _ _
  have htot_abs : ∑ G ∈ S, |μ G - ν G| + ∑ G ∈ Sᶜ, |μ G - ν G| = ∑ G : SimpleGraph (Fin n), |μ G - ν G| :=
    Finset.sum_add_sum_compl S (fun G => |μ G - ν G|)
  rw [← Finset.sum_sub_distrib]
  unfold tvDist; linarith only [h1, h2, htot_abs]

theorem tvDist_le_one_of_prob {n : ℕ} (μ ν : SimpleGraph (Fin n) → ℝ)
    (hμ0 : ∀ G, 0 ≤ μ G) (hν0 : ∀ G, 0 ≤ ν G)
    (hμ1 : ∑ G : SimpleGraph (Fin n), μ G = 1) (hν1 : ∑ G : SimpleGraph (Fin n), ν G = 1) :
    tvDist μ ν ≤ 1 := by
  unfold tvDist
  have hle : ∑ G : SimpleGraph (Fin n), |μ G - ν G| ≤ ∑ G : SimpleGraph (Fin n), (μ G + ν G) := by
    refine Finset.sum_le_sum fun G _ => ?_
    have := abs_sub (μ G) (ν G)
    rw [abs_of_nonneg (hμ0 G), abs_of_nonneg (hν0 G)] at this
    exact this
  rw [Finset.sum_add_distrib, hμ1, hν1] at hle
  linarith only [hle]

/-- Exact sum of `gnmUnifWeight` over all graphs is `1` whenever `M ≤ C(n, 2)`. -/
theorem sum_gnmUnifWeight {n M : ℕ} (hM : M ≤ n.choose 2) :
    ∑ G : SimpleGraph (Fin n), gnmUnifWeight n M G = 1 := by
  unfold gnmUnifWeight
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = M) = graphsWithEdges n M := rfl
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_graphsWithEdges n M]
  have hpos : (0 : ℝ) < (((n.choose 2).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM)
  exact mul_one_div_cancel hpos.ne'

/-- Exact number of `M`-edge graphs for which `σ` is proper equals `C(C(n, 2) - F(σ), M)`. -/
theorem card_graphsWithEdges_isProperMap {n M k : ℕ} (hM : M ≤ n.choose 2) (σ : Fin n → Fin k) :
    ((graphsWithEdges n M).filter (fun G => isProperMap G σ)).card
      = (n.choose 2 - (monoEdges σ).card).choose M := by
  have h := gnmProb_isProperMap (n := n) (m := M) σ
  rw [← card_monoEdges σ] at h
  unfold gnmProb at h
  have hden : (((n.choose 2).choose M : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos hM)).ne'
  have heq : ((((graphsWithEdges n M).filter (fun G => isProperMap G σ)).card : ℕ) : ℝ)
      = (((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ) :=
    (div_left_inj₀ hden).mp h
  exact_mod_cast heq

/-- If `G` has `M` edges and `σ` is proper for `G`, then `M ≤ C(n, 2) - F(σ)`. -/
theorem edgeCard_le_choose_two_sub_monoEdges {n k : ℕ} {G : SimpleGraph (Fin n)}
    {σ : Fin n → Fin k} (hprop : isProperMap G σ) :
    G.edgeFinset.card ≤ n.choose 2 - (monoEdges σ).card := by
  have hdisj : Disjoint (monoEdges σ) G.edgeFinset :=
    (isProperMap_iff_disjoint_monoEdges G σ).mp hprop
  have hsub : monoEdges σ ∪ G.edgeFinset ⊆ edgePairs n :=
    Finset.union_subset (monoEdges_subset_edgePairs σ) (fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he
      exact mem_edgePairs_iff.mpr (G.not_isDiag_of_mem_edgeSet he))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, card_edgePairs] at hcard
  omega

/-- Exact normalization of `plantedKernelGnm`: sums to `1` whenever `M ≤ C(n, 2) - F(σ)`. -/
theorem sum_plantedKernelGnm {n M k : ℕ} {σ : Fin n → Fin k}
    (hfeas : M ≤ n.choose 2 - (monoEdges σ).card) :
    ∑ G : SimpleGraph (Fin n), plantedKernelGnm M σ G = 1 := by
  have hM : M ≤ n.choose 2 := le_trans hfeas (Nat.sub_le _ _)
  unfold plantedKernelGnm
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = M ∧ isProperMap G σ)
      = (graphsWithEdges n M).filter (fun G => isProperMap G σ) := by
    ext G; simp [graphsWithEdges]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_graphsWithEdges_isProperMap hM σ]
  have hpos : (0 : ℝ) < (((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hfeas)
  exact mul_one_div_cancel hpos.ne'

/-- Exact edge-count slice sum of `plantedKernelGnp`: summing over `M`-edge graphs gives the exact
binomial probability `Bin(N - F(σ), p', M)`. -/
theorem sum_plantedKernelGnp_edgeCard {n M k : ℕ} (hM : M ≤ n.choose 2) (p' : ℝ) (σ : Fin n → Fin k) :
    ∑ G ∈ graphsWithEdges n M, plantedKernelGnp p' σ G
      = (((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ)
          * p' ^ M * (1 - p') ^ (n.choose 2 - (monoEdges σ).card - M) := by
  unfold plantedKernelGnp
  rw [← Finset.sum_filter]
  have hcongr : ∑ G ∈ (graphsWithEdges n M).filter (fun G => isProperMap G σ),
        p' ^ G.edgeFinset.card * (1 - p') ^ (n.choose 2 - (monoEdges σ).card - G.edgeFinset.card)
      = ∑ _G ∈ (graphsWithEdges n M).filter (fun G => isProperMap G σ),
        p' ^ M * (1 - p') ^ (n.choose 2 - (monoEdges σ).card - M) := by
    refine Finset.sum_congr rfl fun G hG => ?_
    have hcard : G.edgeFinset.card = M := (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
    rw [hcard]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_graphsWithEdges_isProperMap hM σ]; ring

/-- Exact normalization of `plantedKernelGnp`: sums to `1` over all `SimpleGraph (Fin n)`. -/
theorem sum_plantedKernelGnp {n k : ℕ} (p' : ℝ) (σ : Fin n → Fin k) :
    ∑ G : SimpleGraph (Fin n), plantedKernelGnp p' σ G = 1 := by
  have hpart : ∑ G : SimpleGraph (Fin n), plantedKernelGnp p' σ G
      = ∑ M ∈ Finset.range (n.choose 2 + 1), ∑ G ∈ graphsWithEdges n M, plantedKernelGnp p' σ G := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext G; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, graphsWithEdges,
        Finset.mem_filter, true_and, true_iff]
      exact ⟨G.edgeFinset.card, Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G), rfl⟩
    · intro M₁ _ M₂ _ hne
      change Disjoint (graphsWithEdges n M₁) (graphsWithEdges n M₂)
      rw [Finset.disjoint_left]
      intro G h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  set N' := n.choose 2 - (monoEdges σ).card
  have hN'_le : N' ≤ n.choose 2 := Nat.sub_le _ _
  have hslice : ∑ M ∈ Finset.range (n.choose 2 + 1), ∑ G ∈ graphsWithEdges n M, plantedKernelGnp p' σ G
      = ∑ M ∈ Finset.range (N' + 1),
          ((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M) := by
    have hsub : Finset.range (N' + 1) ⊆ Finset.range (n.choose 2 + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun M hM => ?_
      have hM_le : M ≤ n.choose 2 := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)) hN'_le
      exact sum_plantedKernelGnp_edgeCard hM_le p' σ
    · intro M hM hnot
      have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
      rw [sum_plantedKernelGnp_edgeCard hM_le p' σ]
      have hgt : N' < M := by rw [Finset.mem_range] at hnot; omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
  rw [hslice]
  have hbin := add_pow p' (1 - p') N'
  rw [add_sub_cancel, one_pow] at hbin
  exact (Finset.sum_congr rfl fun M _ => by ring).trans hbin.symm

/-- Exact identity: `∑ τ ∈ A, C(N - F(τ), M) = C(N, M) * gnmExp n M (coloringSubsetCount A)`. -/
theorem sum_choose_sub_monoEdges_eq {n M k : ℕ} (hM : M ≤ n.choose 2) (A : Finset (Fin n → Fin k)) :
    ∑ τ ∈ A, (((n.choose 2 - (monoEdges τ).card).choose M : ℕ) : ℝ)
      = (((n.choose 2).choose M : ℕ) : ℝ) * gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) := by
  rw [gnmExp_coloringSubsetCount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← card_monoEdges τ]
  have hden : (((n.choose 2).choose M : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hM)).ne'
  exact (mul_div_cancel₀ _ hden).symm

/-- **EXACT BAYES' RULE RADON–NIKODYM IDENTITY:**
For any subset `A` of `k`-colorings with `E_{G(n, M)}[Y_A] > 0`, for EVERY `G : SimpleGraph (Fin n)`:
`plantedGnmWeight M A G = gnmUnifWeight n M G * (coloringSubsetCount A G / E_{G(n, M)}[Y_A])`! -/
theorem plantedGnmWeight_eq_radon_nikodym {n M k : ℕ} (hM : M ≤ n.choose 2)
    (A : Finset (Fin n → Fin k))
    (hEpos : 0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)))
    (G : SimpleGraph (Fin n)) :
    plantedGnmWeight M A G
      = gnmUnifWeight n M G
          * ((coloringSubsetCount A G : ℝ) / gnmExp n M (fun H => (coloringSubsetCount A H : ℝ))) := by
  unfold plantedGnmWeight plantedPriorWeight plantedKernelGnm gnmUnifWeight
  have hS : ∑ τ ∈ A, (((n.choose 2 - (monoEdges τ).card).choose M : ℕ) : ℝ)
      = (((n.choose 2).choose M : ℕ) : ℝ) * gnmExp n M (fun H => (coloringSubsetCount A H : ℝ)) :=
    sum_choose_sub_monoEdges_eq hM A
  have hch_pos : (0 : ℝ) < (((n.choose 2).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM)
  by_cases hcard : G.edgeFinset.card = M
  · simp only [hcard, true_and, ite_true]
    rw [coloringSubsetCount_eq_sum_indicator]
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [show ∑ σ ∈ A, ((((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ)
          / ∑ τ ∈ A, (((n.choose 2 - (monoEdges τ).card).choose M : ℕ) : ℝ))
          * (if isProperMap G σ then 1 / (((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ) else 0)
        = ∑ σ ∈ A, (if isProperMap G σ then (1 : ℝ) else 0)
          / ((((n.choose 2).choose M : ℕ) : ℝ) * gnmExp n M (fun H => (coloringSubsetCount A H : ℝ))) from by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hS]
      split_ifs with hprop
      · have hfeas : M ≤ n.choose 2 - (monoEdges σ).card := by
          rw [← hcard]; exact edgeCard_le_choose_two_sub_monoEdges hprop
        have hcpos : (0 : ℝ) < (((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos hfeas)
        field_simp [hcpos.ne', hch_pos.ne', hEpos.ne']
      · simp]
    rw [← Finset.sum_div]
    field_simp [hch_pos.ne', hEpos.ne']
  · simp only [hcard, false_and, ite_false, mul_zero, Finset.sum_const_zero, zero_mul]

/-- Exact sum of `plantedGnmWeight` over all graphs is `1` whenever `E[Y_A] > 0`. -/
theorem sum_plantedGnmWeight {n M k : ℕ} (hM : M ≤ n.choose 2) (A : Finset (Fin n → Fin k))
    (hEpos : 0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) :
    ∑ G : SimpleGraph (Fin n), plantedGnmWeight M A G = 1 := by
  have hcongr : ∑ G : SimpleGraph (Fin n), plantedGnmWeight M A G
      = ∑ G : SimpleGraph (Fin n), gnmUnifWeight n M G
          * ((coloringSubsetCount A G : ℝ) / gnmExp n M (fun H => (coloringSubsetCount A H : ℝ))) :=
    Finset.sum_congr rfl fun G _ => plantedGnmWeight_eq_radon_nikodym hM A hEpos G
  rw [hcongr]
  unfold gnmUnifWeight
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = M) = graphsWithEdges n M := rfl
  rw [hfilt]
  simp_rw [one_div_mul_eq_div, div_div, ← Finset.sum_div]
  have hEeq : ∑ G ∈ graphsWithEdges n M, (coloringSubsetCount A G : ℝ)
      = (((n.choose 2).choose M : ℕ) : ℝ) * gnmExp n M (fun H => (coloringSubsetCount A H : ℝ)) := by
    unfold gnmExp
    exact (mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.choose_pos hM)).ne').symm
  rw [hEeq, mul_comm (gnmExp n M _)]
  exact div_self (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hM)) hEpos).ne'

/-- **EXACT PLANTING LEMMA (ACHLIOPTAS–COJA-OGHLAN):**
`TV(G*_A(n, M), G(n, M)) = (1/2) E_{G(n, M)}[|Y_A / E[Y_A] - 1|] ≤ (1/2) √(E[Y_A²] / E[Y_A]² - 1)`! -/
theorem tvDist_plantedGnm_le_half_sqrt {n M k : ℕ} (hM : M ≤ n.choose 2)
    (A : Finset (Fin n → Fin k))
    (hEpos : 0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) :
    tvDist (plantedGnmWeight M A) (gnmUnifWeight n M)
      ≤ (1 / 2 : ℝ) * Real.sqrt
          (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
            / (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 - 1) := by
  set μ := gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))
  have htv_eq : tvDist (plantedGnmWeight M A) (gnmUnifWeight n M)
      = (1 / 2 : ℝ) * gnmExp n M (fun G => |(coloringSubsetCount A G : ℝ) / μ - 1|) := by
    unfold tvDist
    congr 1
    have hpt : ∀ G : SimpleGraph (Fin n),
        |plantedGnmWeight M A G - gnmUnifWeight n M G|
          = gnmUnifWeight n M G * |(coloringSubsetCount A G : ℝ) / μ - 1| := by
      intro G
      rw [plantedGnmWeight_eq_radon_nikodym hM A hEpos G,
        show gnmUnifWeight n M G * ((coloringSubsetCount A G : ℝ) / μ) - gnmUnifWeight n M G
          = gnmUnifWeight n M G * ((coloringSubsetCount A G : ℝ) / μ - 1) by ring,
        abs_mul, abs_of_nonneg (by unfold gnmUnifWeight; split_ifs <;> positivity)]
    simp_rw [hpt]
    unfold gnmUnifWeight gnmExp
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = M) = graphsWithEdges n M := rfl
    rw [hfilt, ← Finset.mul_sum, one_div_mul_eq_div]
  rw [htv_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  -- Cauchy–Schwarz: `(E[|X|])² ≤ E[X²] = E[Y²]/μ² - 1`!
  have hch_pos : (0 : ℝ) < (((n.choose 2).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM)
  have hcard_eq : ((graphsWithEdges n M).card : ℝ) = (((n.choose 2).choose M : ℕ) : ℝ) := by
    exact_mod_cast card_graphsWithEdges n M
  have hcs : (gnmExp n M (fun G => |(coloringSubsetCount A G : ℝ) / μ - 1|)) ^ 2
      ≤ gnmExp n M (fun G => ((coloringSubsetCount A G : ℝ) / μ - 1) ^ 2) := by
    unfold gnmExp
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hch_pos) hch_pos]
    have hsum := Finset.sum_mul_sq_le_sq_mul_sq (graphsWithEdges n M)
      (fun _ => (1 : ℝ)) (fun G => |(coloringSubsetCount A G : ℝ) / μ - 1|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hsum
    rw [hcard_eq] at hsum
    nlinarith only [hsum, hch_pos]
  have hvar : gnmExp n M (fun G => ((coloringSubsetCount A G : ℝ) / μ - 1) ^ 2)
      = gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2) / μ ^ 2 - 1 := by
    have hpt : ∀ G : SimpleGraph (Fin n),
        ((coloringSubsetCount A G : ℝ) / μ - 1) ^ 2
          = (coloringSubsetCount A G : ℝ) ^ 2 / μ ^ 2 - 2 * ((coloringSubsetCount A G : ℝ) / μ) + 1 := fun G => by ring
    unfold gnmExp
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcard_eq, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div, add_div, sub_div,
      div_self hch_pos.ne', div_right_comm, mul_div_assoc, div_right_comm _ μ]
    have hμ_eq : (∑ G ∈ graphsWithEdges n M, (coloringSubsetCount A G : ℝ)) / (((n.choose 2).choose M : ℕ) : ℝ) = μ := rfl
    rw [hμ_eq, div_self hEpos.ne']; ring
  rw [hvar] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- **SUBSET DATA-PROCESSING BOUND:**
For `A ⊆ B` with `0 < E[Y_A]`, `TV(G*_B(n, M), G*_A(n, M)) ≤ (E[Y_B] - E[Y_A]) / E[Y_A]`. -/
theorem tvDist_plantedGnm_subset_le {n M k : ℕ} (hM : M ≤ n.choose 2)
    {A B : Finset (Fin n → Fin k)} (hAB : A ⊆ B)
    (hEA : 0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) :
    tvDist (plantedGnmWeight M B) (plantedGnmWeight M A)
      ≤ (gnmExp n M (fun G => (coloringSubsetCount B G : ℝ))
          - gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)))
        / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) := by
  set μA := gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))
  set μB := gnmExp n M (fun G => (coloringSubsetCount B G : ℝ))
  have hY_le : ∀ G : SimpleGraph (Fin n), (coloringSubsetCount A G : ℝ) ≤ (coloringSubsetCount B G : ℝ) := fun G => by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hAB)
  have hμ_le : μA ≤ μB := by
    unfold μA μB gnmExp
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => hY_le G) (Nat.cast_nonneg _)
  have hEB : 0 < μB := lt_of_lt_of_le hEA hμ_le
  unfold tvDist
  have hpt : ∀ G : SimpleGraph (Fin n),
      |plantedGnmWeight M B G - plantedGnmWeight M A G|
        ≤ gnmUnifWeight n M G * (((coloringSubsetCount B G : ℝ) - (coloringSubsetCount A G : ℝ)) / μB
            + (coloringSubsetCount A G : ℝ) * (1 / μA - 1 / μB)) := by
    intro G
    rw [plantedGnmWeight_eq_radon_nikodym hM B hEB G, plantedGnmWeight_eq_radon_nikodym hM A hEA G,
      ← mul_sub, abs_mul, abs_of_nonneg (by unfold gnmUnifWeight; split_ifs <;> positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold gnmUnifWeight; split_ifs <;> positivity)
    have hsplit : (coloringSubsetCount B G : ℝ) / μB - (coloringSubsetCount A G : ℝ) / μA
        = ((coloringSubsetCount B G : ℝ) - (coloringSubsetCount A G : ℝ)) / μB
          - (coloringSubsetCount A G : ℝ) * (1 / μA - 1 / μB) := by
      field_simp [hEA.ne', hEB.ne']; ring
    rw [hsplit]
    have h1 := abs_sub (((coloringSubsetCount B G : ℝ) - (coloringSubsetCount A G : ℝ)) / μB)
      ((coloringSubsetCount A G : ℝ) * (1 / μA - 1 / μB))
    have hnn1 : 0 ≤ ((coloringSubsetCount B G : ℝ) - (coloringSubsetCount A G : ℝ)) / μB :=
      div_nonneg (sub_nonneg.mpr (hY_le G)) hEB.le
    have hnn2 : 0 ≤ (coloringSubsetCount A G : ℝ) * (1 / μA - 1 / μB) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (one_div_le_one_div_of_le hEA hμ_le))
    rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2] at h1
    exact h1
  have hsum := Finset.sum_le_sum fun G (_ : G ∈ Finset.univ) => hpt G
  have heval : ∑ G : SimpleGraph (Fin n), gnmUnifWeight n M G
        * (((coloringSubsetCount B G : ℝ) - (coloringSubsetCount A G : ℝ)) / μB
            + (coloringSubsetCount A G : ℝ) * (1 / μA - 1 / μB))
      = 2 * ((μB - μA) / μB) := by
    unfold gnmUnifWeight
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = M) = graphsWithEdges n M := rfl
    rw [hfilt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    have hcard_pos : (0 : ℝ) < (((n.choose 2).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM)
    have hsumA : ∑ G ∈ graphsWithEdges n M, (coloringSubsetCount A G : ℝ) = (((n.choose 2).choose M : ℕ) : ℝ) * μA := by
      unfold μA gnmExp; exact (mul_div_cancel₀ _ hcard_pos.ne').symm
    have hsumB : ∑ G ∈ graphsWithEdges n M, (coloringSubsetCount B G : ℝ) = (((n.choose 2).choose M : ℕ) : ℝ) * μB := by
      unfold μB gnmExp; exact (mul_div_cancel₀ _ hcard_pos.ne').symm
    rw [hsumA, hsumB]; field_simp [hcard_pos.ne', hEA.ne', hEB.ne']; ring
  have hle_A : (μB - μA) / μB ≤ (μB - μA) / μA :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hμ_le) hEA hμ_le
  linarith only [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2), heval, hle_A]

/-- **EXACT JOINT CONTIGUITY CANCELLATION IDENTITY:**
Because the `C(N - F(σ), M)` factors cancel identically in Bayes' rule,
`TV((G*_all, σ*), (G_null, σ_null)) ≤ TV(G*_all, G(n, M)) + P_{G(n, M)}(Y_all(G, k) = 0)`! -/
theorem tvDistJoint_all_le {n M k : ℕ} (hM : M ≤ n.choose 2) (hk : 1 ≤ k)
    (hEpos : 0 < gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))) :
    tvDistJoint (jointPlantedAllWeight n M k) (jointNullAllWeight n M k hk)
      ≤ tvDist (plantedAllGnmWeight n M k) (gnmUnifWeight n M)
        + gnmProb n M (fun G => Fintype.card (G.Coloring (Fin k)) = 0) := by
  have hY_eq : ∀ G : SimpleGraph (Fin n),
      (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k)) G : ℝ)
        = (Fintype.card (G.Coloring (Fin k)) : ℝ) := fun G => by
    rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
  have hE_eq : gnmExp n M (fun G => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k)) G : ℝ))
      = gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
    unfold gnmExp; congr 1; exact Finset.sum_congr rfl fun G _ => hY_eq G
  have hEpos' : 0 < gnmExp n M (fun G => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k)) G : ℝ)) := by
    rwa [hE_eq]
  have hS : ∑ τ ∈ (Finset.univ : Finset (Fin n → Fin k)),
        (((n.choose 2 - (monoEdges τ).card).choose M : ℕ) : ℝ)
      = (((n.choose 2).choose M : ℕ) : ℝ) * gnmExp n M (fun H => (Fintype.card (H.Coloring (Fin k)) : ℝ)) := by
    rw [sum_choose_sub_monoEdges_eq hM, hE_eq]
  have hch_pos : (0 : ℝ) < (((n.choose 2).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM)
  -- For EVERY graph `G`, evaluate `∑ σ, |jointPlanted G σ - jointNull G σ|`:
  have hinner : ∀ G : SimpleGraph (Fin n),
      ∑ σ : Fin n → Fin k, |jointPlantedAllWeight n M k G σ - jointNullAllWeight n M k hk G σ|
        ≤ |plantedAllGnmWeight n M k G - gnmUnifWeight n M G|
          + (if Fintype.card (G.Coloring (Fin k)) = 0 then gnmUnifWeight n M G else 0) := by
    intro G
    by_cases hYpos : 0 < Fintype.card (G.Coloring (Fin k))
    · have hYne : Fintype.card (G.Coloring (Fin k)) ≠ 0 := hYpos.ne'
      simp only [hYne, ite_false, add_zero]
      have hterm : ∀ σ : Fin n → Fin k,
          |jointPlantedAllWeight n M k G σ - jointNullAllWeight n M k hk G σ|
            = if isProperMap G σ then
                |plantedAllGnmWeight n M k G - gnmUnifWeight n M G| / (Fintype.card (G.Coloring (Fin k)) : ℝ)
              else 0 := by
        intro σ
        unfold jointPlantedAllWeight jointNullAllWeight plantedAllGnmWeight
        rw [plantedGnmWeight_eq_radon_nikodym hM Finset.univ hEpos' G, hY_eq G, hE_eq]
        simp only [hYpos, ite_true]
        unfold plantedPriorWeight plantedKernelGnm gnmUnifWeight
        simp only [Finset.mem_univ, ite_true, hS]
        by_cases hcard : G.edgeFinset.card = M
        · by_cases hprop : isProperMap G σ
          · simp only [hcard, hprop, and_self, ite_true]
            have hfeas : M ≤ n.choose 2 - (monoEdges σ).card := by
              rw [← hcard]; exact edgeCard_le_choose_two_sub_monoEdges hprop
            have hcpos : (0 : ℝ) < (((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos hfeas)
            have hYposR : (0 : ℝ) < (Fintype.card (G.Coloring (Fin k)) : ℝ) := Nat.cast_pos.mpr hYpos
            have hcancel : (((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ)
                  / ((((n.choose 2).choose M : ℕ) : ℝ) * gnmExp n M (fun H => (Fintype.card (H.Coloring (Fin k)) : ℝ)))
                  * (1 / (((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ))
                = (1 / (((n.choose 2).choose M : ℕ) : ℝ)
                    * ((Fintype.card (G.Coloring (Fin k)) : ℝ)
                      / gnmExp n M (fun H => (Fintype.card (H.Coloring (Fin k)) : ℝ))))
                  / (Fintype.card (G.Coloring (Fin k)) : ℝ) := by
              field_simp [hcpos.ne', hch_pos.ne', hEpos.ne', hYposR.ne']
            rw [hcancel, ← sub_div, abs_div, abs_of_pos hYposR]
          · simp [hprop]
        · simp [hcard]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_prop : ((Finset.univ.filter (fun σ : Fin n → Fin k => isProperMap G σ)).card : ℝ)
          = (Fintype.card (G.Coloring (Fin k)) : ℝ) := by
        have := hY_eq G; unfold coloringSubsetCount at this; exact this
      rw [hcard_prop, mul_div_cancel₀ _ (Nat.cast_pos.mpr hYpos).ne']
    · have hY0 : Fintype.card (G.Coloring (Fin k)) = 0 := Nat.eq_zero_of_not_pos hYpos
      simp only [hY0, ite_true]
      have hno_prop : ∀ σ : Fin n → Fin k, ¬ isProperMap G σ := fun σ hprop => by
        have hpos : 0 < Fintype.card (G.Coloring (Fin k)) := by
          rw [Fintype.card_pos_iff]; exact ⟨(coloringEquivProperMap G).symm ⟨σ, hprop⟩⟩
        omega
      have hsum_eq : ∑ σ : Fin n → Fin k, |jointPlantedAllWeight n M k G σ - jointNullAllWeight n M k hk G σ|
          = gnmUnifWeight n M G := by
        let σ₀ : Fin n → Fin k := fun _ => ⟨0, hk⟩
        have hterm : ∀ σ : Fin n → Fin k,
            |jointPlantedAllWeight n M k G σ - jointNullAllWeight n M k hk G σ|
              = if σ = σ₀ then gnmUnifWeight n M G else 0 := by
          intro σ
          unfold jointPlantedAllWeight jointNullAllWeight plantedKernelGnm
          simp only [hno_prop σ, and_false, ite_false, mul_zero, hY0, lt_self_iff_false, zero_sub]
          change |-(if σ = σ₀ then gnmUnifWeight n M G else 0)| = if σ = σ₀ then gnmUnifWeight n M G else 0
          split_ifs
          · rw [abs_neg, abs_of_nonneg (by unfold gnmUnifWeight; split_ifs <;> positivity)]
          · simp
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ σ₀]; simp
      rw [hsum_eq]
      linarith [abs_nonneg (plantedAllGnmWeight n M k G - gnmUnifWeight n M G)]
  unfold tvDistJoint tvDist
  have hsum := Finset.sum_le_sum fun G (_ : G ∈ Finset.univ) => hinner G
  rw [Finset.sum_add_distrib] at hsum
  have hprob0 : ∑ G : SimpleGraph (Fin n),
        (if Fintype.card (G.Coloring (Fin k)) = 0 then gnmUnifWeight n M G else 0)
      = gnmProb n M (fun G => Fintype.card (G.Coloring (Fin k)) = 0) := by
    unfold gnmUnifWeight gnmProb
    rw [← Finset.sum_filter]
    have hfilt : ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => Fintype.card (G.Coloring (Fin k)) = 0),
          (if G.edgeFinset.card = M then 1 / (((n.choose 2).choose M : ℕ) : ℝ) else 0)
        = ∑ _G ∈ (graphsWithEdges n M).filter (fun G => Fintype.card (G.Coloring (Fin k)) = 0),
          (1 / (((n.choose 2).choose M : ℕ) : ℝ)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext G; simp [graphsWithEdges, and_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    congr 3; ext G; simp
  rw [hprob0] at hsum
  have hprob_nn : 0 ≤ gnmProb n M (fun G => Fintype.card (G.Coloring (Fin k)) = 0) := gnmProb_nonneg n M _
  linarith only [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2), hprob_nn]

/-! ### Part 3: Flagship Uniform-`M` Quiet Planting & Sharp IT Converse (All & Equitable) -/

/-- Whenever `2 ≤ n` and `2 ≤ k`, `2 * equitableMonoPairs n k ≤ n.choose 2`, so every `M ≤ N / 2`
admits equitable proper `k`-colorings and both `G*_all(n, M, k)` and `G*_eq(n, M, k)` are
well-defined probability distributions. -/
theorem equitableMonoPairs_le_half_choose_two {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    2 * equitableMonoPairs n k ≤ n.choose 2 := by
  by_cases hkn : k ≤ n
  · have hsq := equitableMonoPairs_sq_identity (n := n) (by omega : 1 ≤ k)
    set r := n % k
    have hr_lt : r < k := Nat.mod_lt n (by omega)
    have hN2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, mul_comm]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    have hmul : 4 * k * equitableMonoPairs n k + 2 * k * n = 2 * n ^ 2 + 2 * (r * (k - r)) := by
      linarith [hsq]
    have hgoal : 4 * k * equitableMonoPairs n k ≤ 2 * k * n.choose 2 := by
      rw [show 2 * k * n.choose 2 = k * (2 * n.choose 2) by ring, hN2]
      by_cases hk2 : k = 2
      · subst hk2
        have hr1 : r * (2 - r) ≤ 1 := by interval_cases r <;> omega
        have hn_ge : n * (n - 1) + n = n ^ 2 := by
          cases n with
          | zero => omega
          | succ m => simp [sq]; ring
        nlinarith [hmul, hr1, hn_ge]
      · have hk3 : 3 ≤ k := by omega
        have hr_le : 2 * (r * (k - r)) ≤ k ^ 2 := by
          have : (2 * r - k : ℤ) ^ 2 ≥ 0 := sq_nonneg _
          have hr_le_k : (r : ℤ) ≤ (k : ℤ) := by exact_mod_cast hr_lt.le
          have hsub : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := by omega
          zify [hr_lt.le]; nlinarith [this]
        have hk2_le : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hkn 2
        have hn_eq : n * (n - 1) + 2 * n = n ^ 2 + n := by
          cases n with
          | zero => omega
          | succ m => simp [sq]; ring
        have h3n : 3 * n ^ 2 ≤ k * (n * (n - 1)) + 2 * k * n := by
          have h1 : k * (n * (n - 1)) + 2 * k * n = k * (n ^ 2 + n) := by
            calc k * (n * (n - 1)) + 2 * k * n = k * (n * (n - 1) + 2 * n) := by ring
              _ = k * (n ^ 2 + n) := by rw [hn_eq]
          rw [h1]; nlinarith
        linarith
    have h4 : k * (2 * equitableMonoPairs n k) ≤ k * n.choose 2 := by linarith
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  · push Not at hkn
    have h0 : equitableMonoPairs n k = 0 := by
      unfold equitableMonoPairs
      have hdiv : n / k = 0 := Nat.div_eq_of_lt hkn
      rw [hdiv]; simp
    rw [h0]; omega

/-- **THEOREM 1.5(2)a — UNIFORM-`M` QUIET PLANTING, JOINT CONTIGUITY, AND SHARP IT CONVERSE FOR `G*_all` AND `G*_tame`:**
Across the full density range `n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n`, uniformly over all
`M ∈ 𝓜 = {M : |M - p(n) C(n, 2)| ≤ ω(n) √(p(n)(1 - p(n)) C(n, 2))}`:
1. For every near-threshold `k ∈ [K(n, M) + 1, K(n, M) + K(n, M) / (1000 log n)]`:
   `TV(G*_tame(n, M, k), G(n, M)) → 0`, `TV(G*_all(n, M, k), G(n, M)) → 0`, and
   `TV((G*_all(n, M, k), σ*), (G_null, σ_null)) → 0` uniformly in `(M, k)`.
2. **Sharp IT converse:** for every `2 ≤ k' ≤ K(n, M) - 1`,
   `TV(G*_all(n, M, k'), G(n, M)) ≥ 1 - 1 / ω(n)` (pinning the IT detection threshold to `{K - 1, K + 1}`)! -/
theorem main_thm_1_5_2_quiet_planting_all_and_joint_gnm {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        ∀ M : ℕ, M ≤ n.choose 2 →
          |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
          (∀ k : ℕ, K_gnm n M (1 / ω n) + 1 ≤ k →
            ((k - K_gnm n M (1 / ω n) : ℕ) : ℝ) ≤ (K_gnm n M (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ)) →
            let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
            let q_M : ℝ := -Real.log (1 - p_M)
            let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
            let L2_cap : ℝ := 2 * (k : ℝ) / q_M
            tvDist (plantedTameGnmWeight n M k t_cap L2_cap) (gnmUnifWeight n M) ≤ η ∧
            tvDist (plantedAllGnmWeight n M k) (gnmUnifWeight n M) ≤ η ∧
            ∀ hk1 : 1 ≤ k,
              tvDistJoint (jointPlantedAllWeight n M k) (jointNullAllWeight n M k hk1) ≤ η) ∧
          (∀ k' : ℕ, 2 ≤ k' → k' ≤ K_gnm n M (1 / ω n) - 1 →
            1 - η ≤ tvDist (plantedAllGnmWeight n M k') (gnmUnifWeight n M)) := by
  intro η hη
  have hlog_big : ∀ᶠ n : ℕ in atTop,
      max (max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2)) (1000 / η ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hgap_ev : ∀ᶠ n : ℕ in atTop, 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)) ≤ η / 4 := by
    have hpow : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(ε / 96 : ℝ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by positivity)
      refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_def]
      rw [← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring
    have h4 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ))) atTop (nhds 0) := by
      simpa using hpow.const_mul 4
    exact h4.eventually (Iic_mem_nhds (by positivity))
  have hω_big : ∀ᶠ n : ℕ in atTop, max 4 (2 / η) ≤ ω n := hω_top.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev, hgap_ev,
    hp_lo, hp_hi, hω_big, hω_ub] with
    n hn hlog_all hn001 hlog2r hgap_n hplo hphi hω_b hωhi
  have hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    le_trans (le_max_left _ _) hlog_all
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlog_η : 1000 / η ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog_all
  have hω4 : 4 ≤ ω n := le_trans (le_max_left _ _) hω_b
  have hω_η : 2 / η ≤ ω n := le_trans (le_max_right _ _) hω_b
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR, show (n : ℝ) * ((n : ℝ) - 1) / 2 = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 by ring]
  have hN_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [choose_two_cast]; nlinarith only [hn_pos]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
  have hp_le14 : p n ≤ 1 / 4 := by
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0]
    linarith only [hphi, h1]
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
  intro M hM_le hM_win
  -- Standard edge-window bounds on `p_M = M / N`:
  have hpM_bounds : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ) ∧
      (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) ∧ 1 ≤ M ∧ M < n.choose 2 := by
    have hM_ab := abs_le.mp hM_win
    have hpN_ge : 16 * (Real.log (n : ℝ)) ^ 2 ≤ p n * (n.choose 2 : ℝ) := by
      have h1 := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have h43 : (64 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
        le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
      rw [hrw] at h1; nlinarith only [h1, h43, sq_nonneg (Real.log (n : ℝ))]
    have hwin1 : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ (1 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) := by
      have ha : 4 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith only [hpN_ge]
      have hsq1 : Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
      have hb := mul_le_mul hωhi hsq1 (Real.sqrt_nonneg _) hlogn_pos.le
      have hc := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (p n * (n.choose 2 : ℝ)) by linarith only [ha])
        (Real.sqrt_nonneg (p n * (n.choose 2 : ℝ)))
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hc; linarith only [hb, hc]
    have hwin2 : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) / (n.choose 2 : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
      have hsqN : Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]; refine ⟨hn_pos.le, ?_⟩
        have hp1m : p n * (1 - p n) ≤ 1 := by nlinarith only [hp_pos, hp_le14]
        nlinarith only [hN_le, hp1m, hN_pos, hn_pos]
      have hnum := mul_le_mul hωhi hsqN (Real.sqrt_nonneg _) hlogn_pos.le
      have hdiv : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) / (n.choose 2 : ℝ) ≤ 4 * Real.log (n : ℝ) / (n : ℝ) := by
        have ha := div_le_div₀ (by positivity) hnum (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
        have hrw : Real.log (n : ℝ) * (n : ℝ) / ((n : ℝ) ^ 2 / 4) = 4 * Real.log (n : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
        linarith only [ha, hrw]
      have hε_n : 4 * Real.log (n : ℝ) / (n : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hlogn_pos]
        have hlog_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
        have hε_ge : (10 : ℝ) ^ 6 / Real.log (n : ℝ) ≤ ε := by
          have ha : (10 : ℝ) ^ 12 ≤ ε ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp hlog_ε]
          rw [div_le_iff₀ hlogn_pos]; nlinarith only [ha, hε0, hlogn12]
        have hlog3_le_n : 8 * (Real.log (n : ℝ)) ^ 3 ≤ (10 : ℝ) ^ 6 * (n : ℝ) := by
          have ha : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlogn12]
          have hpow : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
            have := pow_le_pow_left₀ hlogn_pos.le ha 3
            rwa [← Real.rpow_natCast ((n : ℝ) ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul hn_pos.le,
              show (1 / 1000 : ℝ) * (3 : ℕ) = 3 / 1000 by norm_num] at this
          have hle_n : (n : ℝ) ^ (3 / 1000 : ℝ) ≤ (n : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (n : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
          linarith only [hpow, hle_n, hn_pos]
        have hm := mul_le_mul_of_nonneg_right hε_ge hn_pos.le
        have h3 := (le_div_iff₀ hlogn_pos).mpr (by linarith only [hlog3_le_n] : 8 * (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) ≤ (10 : ℝ) ^ 6 * (n : ℝ))
        have hrw : (10 : ℝ) ^ 6 * (n : ℝ) / Real.log (n : ℝ) = (10 : ℝ) ^ 6 / Real.log (n : ℝ) * (n : ℝ) := by ring
        nlinarith only [hm, h3, hrw]
      exact le_trans hdiv hε_n
    have hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ) := by
      have h1 : (3 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) ≤ (M : ℝ) := by linarith only [hM_ab.1, hwin1]
      have h2 : (3 / 4 : ℝ) * p n ≤ (M : ℝ) / (n.choose 2 : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith only [h1])
      nlinarith only [h2, hplo, hp_pos]
    have hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
      have h1 : (M : ℝ) / (n.choose 2 : ℝ) ≤ p n + ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) / (n.choose 2 : ℝ) := by
        rw [div_le_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne']; linarith only [hM_ab.2]
      linarith only [h1, hphi, hwin2, show (2 - ε) / Real.log (n : ℝ) + (ε / 2) / Real.log (n : ℝ) = (2 - ε / 2) / Real.log (n : ℝ) by ring]
    have hM1 : 1 ≤ M := by
      have h1 : (3 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) ≤ (M : ℝ) := by linarith only [hM_ab.1, hwin1]
      exact_mod_cast (show (1 : ℝ) ≤ (M : ℝ) by nlinarith only [h1, hpN_ge, hlogn12])
    have hM_lt : M < n.choose 2 := by
      have h1 : (M : ℝ) / (n.choose 2 : ℝ) < 1 := lt_of_le_of_lt hpM_hi (by rw [div_lt_one hlogn_pos]; linarith only [hlogn12, hε0])
      exact_mod_cast (div_lt_one hN_pos).mp h1
    exact ⟨hpM_lo, hpM_hi, hM1, hM_lt⟩
  obtain ⟨hpM_lo, hpM_hi, hM1, hM_lt⟩ := hpM_bounds
  have hsqrt_log : (1 / 2 : ℝ) * Real.sqrt (3 / Real.log (n : ℝ)) ≤ η / 4 := by
    have h1 : 1000 ≤ η ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hη)).mp hlog_η]
    have hsq : 3 / Real.log (n : ℝ) ≤ (η / 2) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hlogn_pos (by norm_num)]; nlinarith only [h1, sq_nonneg η]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at hrt; linarith only [hrt]
  have h3log : 3 / Real.log (n : ℝ) ≤ η / 4 := by
    have h1 : 1000 ≤ η ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hη)).mp hlog_η]
    by_cases hη1 : η ≤ 1
    · rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; nlinarith only [h1, hη, hη1, hlogn_pos]
    · push Not at hη1
      have h2 : 3 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      linarith only [h2, hη1]
  refine ⟨?_, ?_⟩
  · -- Part (1): Quiet planting + joint contiguity for near-threshold `k`!
    intro k hk_lo hk_hi p_M q_M t_cap L2_cap
    have hsm := near_threshold_second_moment_single (k := k) hε0 hε2 hn hM1 hM_lt hlogn hn001 hlog2
      hpM_lo hpM_hi hω4 hωhi hk_lo hk_hi
    dsimp only at hsm
    obtain ⟨_, _, hk_n13, hEt_pos, hgap_k, hrat⟩ := hsm
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hZT_eq : gnmExp n M (fun G => Z_tame G k t_cap L2_cap)
        = gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)) / (k.factorial : ℝ) := by
      unfold Z_tame tameColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
    have hZT2_eq : gnmExp n M (fun G => (Z_tame G k t_cap L2_cap) ^ 2)
        = gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ) ^ 2) / (k.factorial : ℝ) ^ 2 := by
      unfold Z_tame tameColoringCount gnmExp; simp_rw [div_pow]; rw [← Finset.sum_div, div_right_comm]
    have hZall_eq : gnmExp n M (fun G => Z_all G k)
        = gnmExp n M (fun G => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k)) G : ℝ)) / (k.factorial : ℝ) := by
      unfold Z_all Y_all gnmExp
      have hpt : ∀ G : SimpleGraph (Fin n),
          (Fintype.card (G.Coloring (Fin k)) : ℝ) = (coloringSubsetCount Finset.univ G : ℝ) := fun G => by
        rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      simp_rw [hpt]; rw [← Finset.sum_div, div_right_comm]
    have hEYt_pos : 0 < gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)) := by
      rw [hZT_eq] at hEt_pos; exact (div_pos_iff_of_pos_right hfac_pos).mp hEt_pos
    have hrat_Y : gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ) ^ 2)
        / (gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ))) ^ 2 ≤ 1 + 3 / Real.log (n : ℝ) := by
      rw [hZT2_eq, hZT_eq, div_pow, div_div_div_cancel_right₀ (pow_pos hfac_pos 2).ne'] at hrat
      exact hrat
    have htv_tame : tvDist (plantedTameGnmWeight n M k t_cap L2_cap) (gnmUnifWeight n M) ≤ η / 4 := by
      unfold plantedTameGnmWeight
      have h1 := tvDist_plantedGnm_le_half_sqrt hM_le (tameColorings n k t_cap L2_cap) hEYt_pos
      have h2 : Real.sqrt (gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ) ^ 2)
            / (gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ))) ^ 2 - 1)
          ≤ Real.sqrt (3 / Real.log (n : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hrat_Y])
      linarith only [h1, mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2), hsqrt_log]
    have hgap_Y : (gnmExp n M (fun G => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k)) G : ℝ))
          - gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)))
        / gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ))
        ≤ η / 4 := by
      rw [hZall_eq, hZT_eq, ← sub_div, div_div_div_cancel_right₀ hfac_pos.ne'] at hgap_k
      have hmono : (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hk_n13 (by linarith only [hε0])
      linarith only [hgap_k, hgap_n, mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 4)]
    have htv_all_tame : tvDist (plantedAllGnmWeight n M k) (plantedTameGnmWeight n M k t_cap L2_cap) ≤ η / 4 := by
      unfold plantedAllGnmWeight plantedTameGnmWeight
      exact le_trans (tvDist_plantedGnm_subset_le hM_le (Finset.subset_univ _) hEYt_pos) hgap_Y
    have htv_all : tvDist (plantedAllGnmWeight n M k) (gnmUnifWeight n M) ≤ η / 2 := by
      have htri := tvDist_triangle (plantedAllGnmWeight n M k) (plantedTameGnmWeight n M k t_cap L2_cap) (gnmUnifWeight n M)
      linarith only [htri, htv_all_tame, htv_tame]
    refine ⟨by linarith only [htv_tame, hη], by linarith only [htv_all, hη], fun hk1 => ?_⟩
    -- Joint contiguity: bound `P(Y_all = 0) ≤ P(Y_tame = 0) ≤ E[Y_tame²]/E[Y_tame]² - 1 ≤ 3 / log n ≤ η / 4`!
    have hEall_pos : 0 < gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
      have h1 : gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ))
          ≤ gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
        unfold gnmExp
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => ?_) (Nat.cast_nonneg _)
        rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
      exact lt_of_lt_of_le hEYt_pos h1
    have hj := tvDistJoint_all_le hM_le hk1 hEall_pos
    have hprob0 : gnmProb n M (fun G => Fintype.card (G.Coloring (Fin k)) = 0) ≤ 3 / Real.log (n : ℝ) := by
      have hsub : gnmProb n M (fun G => Fintype.card (G.Coloring (Fin k)) = 0)
          ≤ gnmProb n M (fun G => (1 : ℝ) ≤ |(coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)
              / gnmExp n M (fun H => (coloringSubsetCount (tameColorings n k t_cap L2_cap) H : ℝ)) - 1|) := by
        refine gnmProb_mono (n := n) (m := M) fun G h0 => ?_
        have hY0 : coloringSubsetCount (tameColorings n k t_cap L2_cap) G = 0 := by
          have hle : (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ) ≤ (Fintype.card (G.Coloring (Fin k)) : ℝ) := by
            rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
          rw [h0, Nat.cast_zero] at hle; exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
        rw [hY0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_one]
      have hch := gnmProb_chebyshev_ratio_lln hM_le
        (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)) hEYt_pos one_pos
      rw [one_pow, div_one, one_mul] at hch
      linarith only [hsub, hch, hrat_Y]
    linarith only [hj, htv_all, hprob0, h3log, hη]
  · -- Part (2): Sharp IT converse for EVERY `2 ≤ k' ≤ K(n, M) - 1`!
    intro k' hk'2 hk'_le
    have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
    have hK_spec := K_gnm_spec (n := n) (m := M) (η := 1 / ω n) (by omega) hM_le hη1
    have hK_lt : Z_all_gnm n M k' < 1 / ω n := hK_spec.2.2.2 k' (by omega) (by omega)
    have hkn' : k' ≤ n := by have := hK_spec.2.1; omega
    have hM_half : 2 * M ≤ n.choose 2 := by
      have h1 : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 2 :=
        le_trans hpM_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
      have h2 : (2 * M : ℝ) ≤ (n.choose 2 : ℝ) := by
        have := (div_le_iff₀ hN_pos).mp h1; linarith only [this]
      exact_mod_cast h2
    have hF_half : 2 * equitableMonoPairs n k' ≤ n.choose 2 :=
      equitableMonoPairs_le_half_choose_two (by omega) hk'2
    have hZpos := (Z_eq_and_all_gnm_pos (n := n) (m := M) (k := k') (by omega) (by omega)).2
    have hEpos' : 0 < gnmExp n M (fun G => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k')) G : ℝ)) := by
      have hfac_pos : (0 : ℝ) < (k'.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k')
      have hEq : gnmExp n M (fun G => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k')) G : ℝ)) / (k'.factorial : ℝ)
          = Z_all_gnm n M k' := by
        rw [← gnmExp_Z_all_eq]
        unfold Z_all Y_all gnmExp
        have hpt : ∀ G : SimpleGraph (Fin n),
            (Fintype.card (G.Coloring (Fin k')) : ℝ) = (coloringSubsetCount Finset.univ G : ℝ) := fun G => by
          rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
        simp_rw [hpt]; rw [← Finset.sum_div, div_right_comm]
      rw [← hEq] at hZpos
      exact (div_pos_iff_of_pos_right hfac_pos).mp hZpos
    have hsumP := sum_plantedGnmWeight hM_le (Finset.univ : Finset (Fin n → Fin k')) hEpos'
    have hsumN := sum_gnmUnifWeight hM_le
    set E : SimpleGraph (Fin n) → Prop := fun G => G.Colorable k'
    have hP_E : ∑ G ∈ Finset.univ.filter E, plantedAllGnmWeight n M k' G = 1 := by
      rw [← hsumP]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun G _ hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hnotC : ¬ G.Colorable k' := fun h => hnot ⟨Finset.mem_univ _, h⟩
      have hY0 : coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k')) G = 0 := by
        have hc0 : Fintype.card (G.Coloring (Fin k')) = 0 := by
          by_contra hne; exact hnotC ⟨(Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).some⟩
        have h1 : (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k')) G : ℝ) = (Fintype.card (G.Coloring (Fin k')) : ℝ) := by
          rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
        rw [hc0, Nat.cast_zero] at h1; exact_mod_cast h1
      unfold plantedAllGnmWeight
      rw [plantedGnmWeight_eq_radon_nikodym hM_le Finset.univ hEpos' G, hY0]; simp
    have hN_E : ∑ G ∈ Finset.univ.filter E, gnmUnifWeight n M G = gnmProb n M E := by
      unfold gnmUnifWeight gnmProb
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter E).filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = M)
          = (graphsWithEdges n M).filter E := by ext G; simp [graphsWithEdges, and_comm]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hN_le : gnmProb n M E ≤ Z_all_gnm n M k' := by
      have h1 := gnmProb_chromaticNumber_le_exp_unordered (n := n) (m := M) (k := k') hkn'
      have h2 : gnmProb n M E = gnmProb n M (fun G => G.chromaticNumber ≤ (k' : ℕ∞)) := by
        unfold gnmProb; congr 1
        refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
        ext G; simp [E, chromaticNumber_le_iff_colorable_bridge]
      rw [h2]; exact h1
    have h1ω : 1 / ω n ≤ η := by
      rw [div_le_iff₀ (by linarith only [hω4])]
      have := (div_le_iff₀ hη).mp hω_η; linarith only [this, hη]
    have hdiff := tvDist_ge_event_diff (plantedAllGnmWeight n M k') (gnmUnifWeight n M) hsumP hsumN E
    rw [hP_E, hN_E] at hdiff
    have hab := (abs_le.mp hdiff).2
    linarith only [hab, hN_le, hK_lt, h1ω]

/-- **THEOREM 1.5(2)b — UNIFORM-`M` QUIET PLANTING AND SHARP IT CONVERSE FOR `G*_eq`:**
Across `n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n`, uniformly over `M ∈ 𝓜`:
1. For every near-threshold `k ∈ [K_eq(n, M) + 1, K_eq(n, M) + K_eq(n, M) / (1000 log n)]`:
   `TV(G*_eq(n, M, k), G(n, M)) → 0` uniformly in `(M, k)`.
2. **Sharp IT converse:** for every `2 ≤ k' ≤ K_eq(n, M) - 1`,
   `TV(G*_eq(n, M, k'), G(n, M)) ≥ 1 - 1 / ω(n)` (pinning the equitable IT threshold to `{K_eq - 1, K_eq + 1}`)! -/
theorem main_thm_1_5_2_quiet_planting_equitable_gnm {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        ∀ M : ℕ, M ≤ n.choose 2 →
          |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
          (∀ k : ℕ, K_eq_gnm n M (1 / ω n) + 1 ≤ k →
            ((k - K_eq_gnm n M (1 / ω n) : ℕ) : ℝ) ≤ (K_eq_gnm n M (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ)) →
            tvDist (plantedEqGnmWeight n M k) (gnmUnifWeight n M) ≤ η) ∧
          (∀ k' : ℕ, 2 ≤ k' → k' ≤ K_eq_gnm n M (1 / ω n) - 1 →
            1 - η ≤ tvDist (plantedEqGnmWeight n M k') (gnmUnifWeight n M)) := by
  intro η hη
  have hlog_big : ∀ᶠ n : ℕ in atTop,
      max (max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2)) (1000 / η ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hω_big : ∀ᶠ n : ℕ in atTop, max 4 (2 / η) ≤ ω n := hω_top.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev,
    hp_lo, hp_hi, hω_big, hω_ub] with
    n hn hlog_all hn001 hlog2r hplo hphi hω_b hωhi
  have hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    le_trans (le_max_left _ _) hlog_all
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlog_η : 1000 / η ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog_all
  have hω4 : 4 ≤ ω n := le_trans (le_max_left _ _) hω_b
  have hω_η : 2 / η ≤ ω n := le_trans (le_max_right _ _) hω_b
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR, show (n : ℝ) * ((n : ℝ) - 1) / 2 = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 by ring]
  have hN_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [choose_two_cast]; nlinarith only [hn_pos]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
  have hp_le14 : p n ≤ 1 / 4 := by
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0]
    linarith only [hphi, h1]
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
  intro M hM_le hM_win
  have hpM_bounds : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ) ∧
      (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) ∧ 1 ≤ M ∧ M < n.choose 2 := by
    have hM_ab := abs_le.mp hM_win
    have hpN_ge : 16 * (Real.log (n : ℝ)) ^ 2 ≤ p n * (n.choose 2 : ℝ) := by
      have h1 := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have h43 : (64 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
        le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
      rw [hrw] at h1; nlinarith only [h1, h43, sq_nonneg (Real.log (n : ℝ))]
    have hwin1 : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ (1 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) := by
      have ha : 4 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith only [hpN_ge]
      have hsq1 : Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
      have hb := mul_le_mul hωhi hsq1 (Real.sqrt_nonneg _) hlogn_pos.le
      have hc := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (p n * (n.choose 2 : ℝ)) by linarith only [ha])
        (Real.sqrt_nonneg (p n * (n.choose 2 : ℝ)))
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hc; linarith only [hb, hc]
    have hwin2 : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) / (n.choose 2 : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
      have hsqN : Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]; refine ⟨hn_pos.le, ?_⟩
        have hp1m : p n * (1 - p n) ≤ 1 := by nlinarith only [hp_pos, hp_le14]
        nlinarith only [hN_le, hp1m, hN_pos, hn_pos]
      have hnum := mul_le_mul hωhi hsqN (Real.sqrt_nonneg _) hlogn_pos.le
      have hdiv : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) / (n.choose 2 : ℝ) ≤ 4 * Real.log (n : ℝ) / (n : ℝ) := by
        have ha := div_le_div₀ (by positivity) hnum (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
        have hrw : Real.log (n : ℝ) * (n : ℝ) / ((n : ℝ) ^ 2 / 4) = 4 * Real.log (n : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
        linarith only [ha, hrw]
      have hε_n : 4 * Real.log (n : ℝ) / (n : ℝ) ≤ (ε / 2) / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hlogn_pos]
        have hlog_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
        have hε_ge : (10 : ℝ) ^ 6 / Real.log (n : ℝ) ≤ ε := by
          have ha : (10 : ℝ) ^ 12 ≤ ε ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp hlog_ε]
          rw [div_le_iff₀ hlogn_pos]; nlinarith only [ha, hε0, hlogn12]
        have hlog3_le_n : 8 * (Real.log (n : ℝ)) ^ 3 ≤ (10 : ℝ) ^ 6 * (n : ℝ) := by
          have ha : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlogn12]
          have hpow : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
            have := pow_le_pow_left₀ hlogn_pos.le ha 3
            rwa [← Real.rpow_natCast ((n : ℝ) ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul hn_pos.le,
              show (1 / 1000 : ℝ) * (3 : ℕ) = 3 / 1000 by norm_num] at this
          have hle_n : (n : ℝ) ^ (3 / 1000 : ℝ) ≤ (n : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (n : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
          linarith only [hpow, hle_n, hn_pos]
        have hm := mul_le_mul_of_nonneg_right hε_ge hn_pos.le
        have h3 := (le_div_iff₀ hlogn_pos).mpr (by linarith only [hlog3_le_n] : 8 * (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) ≤ (10 : ℝ) ^ 6 * (n : ℝ))
        have hrw : (10 : ℝ) ^ 6 * (n : ℝ) / Real.log (n : ℝ) = (10 : ℝ) ^ 6 / Real.log (n : ℝ) * (n : ℝ) := by ring
        nlinarith only [hm, h3, hrw]
      exact le_trans hdiv hε_n
    have hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ) := by
      have h1 : (3 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) ≤ (M : ℝ) := by linarith only [hM_ab.1, hwin1]
      have h2 : (3 / 4 : ℝ) * p n ≤ (M : ℝ) / (n.choose 2 : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith only [h1])
      nlinarith only [h2, hplo, hp_pos]
    have hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
      have h1 : (M : ℝ) / (n.choose 2 : ℝ) ≤ p n + ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) / (n.choose 2 : ℝ) := by
        rw [div_le_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne']; linarith only [hM_ab.2]
      linarith only [h1, hphi, hwin2, show (2 - ε) / Real.log (n : ℝ) + (ε / 2) / Real.log (n : ℝ) = (2 - ε / 2) / Real.log (n : ℝ) by ring]
    have hM1 : 1 ≤ M := by
      have h1 : (3 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) ≤ (M : ℝ) := by linarith only [hM_ab.1, hwin1]
      exact_mod_cast (show (1 : ℝ) ≤ (M : ℝ) by nlinarith only [h1, hpN_ge, hlogn12])
    have hM_lt : M < n.choose 2 := by
      have h1 : (M : ℝ) / (n.choose 2 : ℝ) < 1 := lt_of_le_of_lt hpM_hi (by rw [div_lt_one hlogn_pos]; linarith only [hlogn12, hε0])
      exact_mod_cast (div_lt_one hN_pos).mp h1
    exact ⟨hpM_lo, hpM_hi, hM1, hM_lt⟩
  obtain ⟨hpM_lo, hpM_hi, hM1, hM_lt⟩ := hpM_bounds
  have hsqrt_log : (1 / 2 : ℝ) * Real.sqrt (3 / Real.log (n : ℝ)) ≤ η := by
    have h1 : 1000 ≤ η ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hη)).mp hlog_η]
    have hsq : 3 / Real.log (n : ℝ) ≤ (2 * η) ^ 2 := by
      rw [div_le_iff₀ hlogn_pos]; nlinarith only [h1, sq_nonneg η]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at hrt; linarith only [hrt]
  refine ⟨?_, ?_⟩
  · -- Part (1): Quiet planting for `G*_eq(n, M, k)` via `near_threshold_eq_second_moment_single`!
    intro k hk_lo hk_hi
    have hsm := near_threshold_eq_second_moment_single (k := k) hε0 hε2 hn hM1 hM_lt hlogn hn001 hlog2
      hpM_lo hpM_hi hω4 hωhi hk_lo hk_hi
    dsimp only at hsm
    obtain ⟨_, hEeq_pos, hrat⟩ := hsm
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hZeq_eq : gnmExp n M (fun G => Z_eq G k)
        = gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ)) / (k.factorial : ℝ) := by
      unfold Z_eq equitableColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
    have hZeq2_eq : gnmExp n M (fun G => (Z_eq G k) ^ 2)
        = gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ) ^ 2) / (k.factorial : ℝ) ^ 2 := by
      unfold Z_eq equitableColoringCount gnmExp; simp_rw [div_pow]; rw [← Finset.sum_div, div_right_comm]
    have hEY_pos : 0 < gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ)) := by
      rw [hZeq_eq] at hEeq_pos; exact (div_pos_iff_of_pos_right hfac_pos).mp hEeq_pos
    have hrat_Y : gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ) ^ 2)
        / (gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ))) ^ 2 ≤ 1 + 3 / Real.log (n : ℝ) := by
      rw [hZeq2_eq, hZeq_eq, div_pow, div_div_div_cancel_right₀ (pow_pos hfac_pos 2).ne'] at hrat
      exact hrat
    unfold plantedEqGnmWeight
    have h1 := tvDist_plantedGnm_le_half_sqrt hM_le (equitableColorings n k) hEY_pos
    have h2 : Real.sqrt (gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ) ^ 2)
          / (gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ))) ^ 2 - 1)
        ≤ Real.sqrt (3 / Real.log (n : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hrat_Y])
    linarith only [h1, mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2), hsqrt_log]
  · -- Part (2): Sharp equitable IT converse for EVERY `2 ≤ k' ≤ K_eq(n, M) - 1`!
    intro k' hk'2 hk'_le
    have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
    have hK_spec := K_eq_gnm_spec (n := n) (m := M) (η := 1 / ω n) (by omega) hM_le hη1
    have hK_lt : Z_eq_gnm n M k' < 1 / ω n := hK_spec.2.2.2 k' (by omega) (by omega)
    have hkn' : k' ≤ n := by have := hK_spec.2.1; omega
    have hM_half : 2 * M ≤ n.choose 2 := by
      have h1 : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 2 :=
        le_trans hpM_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0])
      have h2 : (2 * M : ℝ) ≤ (n.choose 2 : ℝ) := by
        have := (div_le_iff₀ hN_pos).mp h1; linarith only [this]
      exact_mod_cast h2
    have hF_half : 2 * equitableMonoPairs n k' ≤ n.choose 2 :=
      equitableMonoPairs_le_half_choose_two (by omega) hk'2
    have hZpos := (Z_eq_and_all_gnm_pos (n := n) (m := M) (k := k') (by omega) (by omega)).1
    have hfac_pos : (0 : ℝ) < (k'.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k')
    have hEpos' : 0 < gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k') G : ℝ)) := by
      have hEq : gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k') G : ℝ)) / (k'.factorial : ℝ)
          = Z_eq_gnm n M k' := by
        rw [Z_eq_gnm_eq_div_factorial]; rfl
      rw [← hEq] at hZpos
      exact (div_pos_iff_of_pos_right hfac_pos).mp hZpos
    have hsumP := sum_plantedGnmWeight hM_le (equitableColorings n k') hEpos'
    have hsumN := sum_gnmUnifWeight hM_le
    set E : SimpleGraph (Fin n) → Prop := fun G => isEquitablyColorable G k'
    have hP_E : ∑ G ∈ Finset.univ.filter E, plantedEqGnmWeight n M k' G = 1 := by
      rw [← hsumP]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun G _ hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hnotE : ¬ isEquitablyColorable G k' := fun h => hnot ⟨Finset.mem_univ _, h⟩
      have hY0 : coloringSubsetCount (equitableColorings n k') G = 0 := by
        by_contra hne
        exact hnotE ((isEquitablyColorable_iff_pos G).mpr (Nat.pos_of_ne_zero hne))
      unfold plantedEqGnmWeight
      rw [plantedGnmWeight_eq_radon_nikodym hM_le (equitableColorings n k') hEpos' G, hY0]; simp
    have hN_E : ∑ G ∈ Finset.univ.filter E, gnmUnifWeight n M G = gnmProb n M E := by
      unfold gnmUnifWeight gnmProb
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter E).filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = M)
          = (graphsWithEdges n M).filter E := by ext G; simp [graphsWithEdges, and_comm]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hN_le : gnmProb n M E ≤ Z_eq_gnm n M k' := by
      rw [gnmProb_eq_exp_indicator, Z_eq_gnm_eq_div_factorial]
      unfold gnmExp
      rw [div_right_comm]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun G _ => ?_
      split_ifs with hG
      · have hpos : 0 < equitableColoringCount G k' := (isEquitablyColorable_iff_pos G).mp hG
        have hge : (k'.factorial : ℝ) ≤ (equitableColoringCount G k' : ℝ) := by
          exact_mod_cast factorial_le_equitableColoringCount_of_pos (by omega) hkn' hpos
        exact (one_le_div hfac_pos).mpr hge
      · positivity
    have h1ω : 1 / ω n ≤ η := by
      rw [div_le_iff₀ (by linarith only [hω4])]
      have := (div_le_iff₀ hη).mp hω_η; linarith only [this, hη]
    have hdiff := tvDist_ge_event_diff (plantedEqGnmWeight n M k') (gnmUnifWeight n M) hsumP hsumN E
    rw [hP_E, hN_E] at hdiff
    have hab := (abs_le.mp hdiff).2
    linarith only [hab, hN_le, hK_lt, h1ω]

/-! ### Part 4: Uniform-Prior Planting Failure (`G*_unif(n, m, K(n, m) + 1)`) -/

/-- Exact count of assignments `σ : Fin n → Fin k` satisfying one equality `σ a = σ c` (`a ≠ c`):
equals `k^(n - 1)`. -/
private lemma card_maps_eq_one_pair {n k : ℕ} {a c : Fin n} (hac : a ≠ c) :
    ((Finset.univ : Finset (Fin n → Fin k)).filter (fun σ => σ a = σ c)).card = k ^ (n - 1) := by
  let S := ({x : Fin n // x ≠ a} → Fin k)
  let fwd : {σ : Fin n → Fin k // σ a = σ c} → S := fun ⟨σ, _⟩ x => σ x.1
  let bwd : S → {σ : Fin n → Fin k // σ a = σ c} := fun f =>
    ⟨fun x => if hx : x = a then f ⟨c, hac.symm⟩ else f ⟨x, hx⟩, by
      simp [hac.symm]⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ heq => Subtype.ext (funext fun x => ?_), fun f => ⟨bwd f, funext fun ⟨x, hx⟩ => by simp [fwd, bwd, hx]⟩⟩
    change σ₁ x = σ₂ x
    by_cases hx : x = a
    · subst hx; rw [h₁, h₂]; exact congrFun heq ⟨c, hac.symm⟩
    · exact congrFun heq ⟨x, hx⟩
  have hcard : Fintype.card {σ : Fin n → Fin k // σ a = σ c} = Fintype.card S :=
    Fintype.card_of_bijective hbij
  rw [Fintype.card_subtype] at hcard
  have hS : Fintype.card S = k ^ (n - 1) := by
    dsimp only [S]
    rw [Fintype.card_fun, Fintype.card_fin]
    have hsub : Fintype.card {x : Fin n // x ≠ a} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hsub]
  exact hcard.trans hS

/-- Exact count of assignments `σ : Fin n → Fin k` satisfying two independent equalities
`σ a = σ c ∧ σ b = σ d` (where `a ≠ b` and `c, d ∉ {a, b}`): equals `k^(n - 2)`. -/
private lemma card_maps_eq_two_pairs {n k : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    ((Finset.univ : Finset (Fin n → Fin k)).filter (fun σ => σ a = σ c ∧ σ b = σ d)).card = k ^ (n - 2) := by
  let S := ({x : Fin n // x ≠ a ∧ x ≠ b} → Fin k)
  let fwd : {σ : Fin n → Fin k // σ a = σ c ∧ σ b = σ d} → S := fun ⟨σ, _⟩ x => σ x.1
  let bwd : S → {σ : Fin n → Fin k // σ a = σ c ∧ σ b = σ d} := fun f =>
    ⟨fun x => if hxa : x = a then f ⟨c, hca, hcb⟩ else if hxb : x = b then f ⟨d, hda, hdb⟩ else f ⟨x, hxa, hxb⟩,
      by simp [hab.symm, hca, hcb, hda, hdb]⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ heq => Subtype.ext (funext fun x => ?_), fun f => ⟨bwd f, funext fun ⟨x, hx⟩ => by simp [fwd, bwd, hx.1, hx.2]⟩⟩
    change σ₁ x = σ₂ x
    by_cases hxa : x = a
    · subst hxa; rw [h₁.1, h₂.1]; exact congrFun heq ⟨c, hca, hcb⟩
    · by_cases hxb : x = b
      · subst hxb; rw [h₁.2, h₂.2]; exact congrFun heq ⟨d, hda, hdb⟩
      · exact congrFun heq ⟨x, hxa, hxb⟩
  have hcard : Fintype.card {σ : Fin n → Fin k // σ a = σ c ∧ σ b = σ d} = Fintype.card S :=
    Fintype.card_of_bijective hbij
  rw [Fintype.card_subtype] at hcard
  have hS : Fintype.card S = k ^ (n - 2) := by
    dsimp only [S]
    rw [Fintype.card_fun, Fintype.card_fin]
    have hsub : Fintype.card {x : Fin n // x ≠ a ∧ x ≠ b} = n - 2 := by
      have hfilt : (Finset.univ.filter (fun x : Fin n => x ≠ a ∧ x ≠ b)) = (Finset.univ \ ({a, b} : Finset (Fin n))) := by
        ext x; simp
      rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hab]
    rw [hsub]
  exact hcard.trans hS

/-- Characterization of `s(u, v) ∈ monoEdges σ` for non-diagonal `u ≠ v`. -/
private lemma mk_mem_monoEdges_iff {n k : ℕ} {σ : Fin n → Fin k} {u v : Fin n} (huv : u ≠ v) :
    s(u, v) ∈ monoEdges σ ↔ σ u = σ v := by
  constructor
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨c, _, hc⟩
    rw [mem_indepEdges_iff] at hc
    have hu : σ u = c := (Finset.mem_filter.mp (hc.2 u (Sym2.mem_mk_left u v))).2
    have hv : σ v = c := (Finset.mem_filter.mp (hc.2 v (Sym2.mem_mk_right u v))).2
    exact hu.trans hv.symm
  · intro heq
    refine Finset.mem_biUnion.mpr ⟨σ u, Finset.mem_univ _, ?_⟩
    rw [mem_indepEdges_iff]
    refine ⟨by simpa [Sym2.mk_isDiag_iff] using huv, fun w hw => ?_⟩
    rw [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · simp [colorClassFinset]
    · simp [colorClassFinset, heq]

/-- **EXACT PAIRWISE-INDEPENDENCE MEAN & VARIANCE OF `F(σ)` UNDER `Unif([k]^n)`:**
For `n ≥ 2` and `k ≥ 1`, under `σ ~ Unif([k]^n)`:
`∑ σ, ((monoEdges σ).card - N / k)² ≤ (N / k) * k^n`! -/
theorem unif_monoEdges_var_sum_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ∑ σ : Fin n → Fin k, (((monoEdges σ).card : ℝ) - (n.choose 2 : ℝ) / (k : ℝ)) ^ 2
      ≤ ((n.choose 2 : ℝ) / (k : ℝ)) * (k : ℝ) ^ n := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : ∀ e ∈ edgePairs n,
      ∑ σ : Fin n → Fin k, (if e ∈ monoEdges σ then (1 : ℝ) else 0) = (k : ℝ) ^ (n - 1) := by
    intro e he
    have hnd : ¬ e.IsDiag := mem_edgePairs_iff.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
      have hcongr : ∑ σ : Fin n → Fin k, (if s(u, v) ∈ monoEdges σ then (1 : ℝ) else 0)
          = ((Finset.univ.filter (fun σ : Fin n → Fin k => σ u = σ v)).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => by simp
        ext σ; simp [mk_mem_monoEdges_iff huv]
      rw [hcongr, card_maps_eq_one_pair huv]; push_cast; rfl
  have h2 : ∀ e₁ ∈ edgePairs n, ∀ e₂ ∈ edgePairs n, e₁ ≠ e₂ →
      ∑ σ : Fin n → Fin k, (if e₁ ∈ monoEdges σ then (1 : ℝ) else 0) * (if e₂ ∈ monoEdges σ then (1 : ℝ) else 0)
        = (k : ℝ) ^ (n - 2) := by
    intro e₁ he₁ e₂ he₂ hne
    have hnd₁ : ¬ e₁.IsDiag := mem_edgePairs_iff.mp he₁
    have hnd₂ : ¬ e₂.IsDiag := mem_edgePairs_iff.mp he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have h1ne : u₁ ≠ v₁ := by simpa [Sym2.mk_isDiag_iff] using hnd₁
        have h2ne : u₂ ≠ v₂ := by simpa [Sym2.mk_isDiag_iff] using hnd₂
        -- Find `(a, b, c, d)` with `a ≠ b`, `c, d ∉ {a, b}`, and `(σ u₁ = σ v₁ ∧ σ u₂ = σ v₂) ↔ (σ a = σ c ∧ σ b = σ d)`:
        have hex : ∃ a b c d : Fin n, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
            ∀ σ : Fin n → Fin k, (σ u₁ = σ v₁ ∧ σ u₂ = σ v₂) ↔ (σ a = σ c ∧ σ b = σ d) := by
          by_cases hu12 : u₁ = u₂
          · subst hu12
            have hv12 : v₁ ≠ v₂ := fun h => hne (by subst h; rfl)
            exact ⟨v₁, v₂, u₁, u₁, hv12, h1ne, h2ne, h1ne, h2ne, fun σ => by simp [eq_comm]⟩
          · by_cases hu1v2 : u₁ = v₂
            · subst hu1v2
              have hv1u2 : v₁ ≠ u₂ := fun h => hne (by subst h; rw [Sym2.eq_swap])
              exact ⟨v₁, u₂, u₁, u₁, hv1u2, h1ne, h2ne.symm, h1ne, h2ne.symm, fun σ => by simp [eq_comm]⟩
            · by_cases hv1u2 : v₁ = u₂
              · subst hv1u2
                have hu1v2' : u₁ ≠ v₂ := hu1v2
                exact ⟨u₁, v₂, v₁, v₁, hu1v2', h1ne.symm, h2ne, h1ne.symm, h2ne, fun σ => by simp [eq_comm]⟩
              · by_cases hv1v2 : v₁ = v₂
                · subst hv1v2
                  exact ⟨u₁, u₂, v₁, v₁, hu12, h1ne.symm, h2ne.symm, h1ne.symm, h2ne.symm, fun σ => by simp [eq_comm]⟩
                · exact ⟨u₁, u₂, v₁, v₂, hu12, h1ne.symm, hv1u2, Ne.symm hu1v2, h2ne.symm, fun σ => Iff.rfl⟩
        obtain ⟨a, b, c, d, hab, hca, hcb, hda, hdb, hiff⟩ := hex
        have hcongr : ∑ σ : Fin n → Fin k,
              (if s(u₁, v₁) ∈ monoEdges σ then (1 : ℝ) else 0) * (if s(u₂, v₂) ∈ monoEdges σ then (1 : ℝ) else 0)
            = ((Finset.univ.filter (fun σ : Fin n → Fin k => σ a = σ c ∧ σ b = σ d)).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [mk_mem_monoEdges_iff h1ne, mk_mem_monoEdges_iff h2ne]
          by_cases hp : σ u₁ = σ v₁ ∧ σ u₂ = σ v₂
          · have hq := (hiff σ).mp hp; simp [hp.1, hp.2, hq.1, hq.2]
          · have hnq : ¬ (σ a = σ c ∧ σ b = σ d) := fun h => hp ((hiff σ).mpr h)
            by_cases h1p : σ u₁ = σ v₁
            · have h2p : ¬ σ u₂ = σ v₂ := fun h => hp ⟨h1p, h⟩
              simp [h1p, h2p, hnq]
            · simp [h1p, hnq]
        rw [hcongr, card_maps_eq_two_pairs hab hca hcb hda hdb]; push_cast; rfl
  -- Compute `∑ σ, F(σ)` and `∑ σ, F(σ)²`:
  have hF_repr : ∀ σ : Fin n → Fin k,
      ((monoEdges σ).card : ℝ) = ∑ e ∈ edgePairs n, (if e ∈ monoEdges σ then (1 : ℝ) else 0) := fun σ => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (monoEdges_subset_edgePairs σ)]
  have hsum1 : ∑ σ : Fin n → Fin k, ((monoEdges σ).card : ℝ) = (n.choose 2 : ℝ) * (k : ℝ) ^ (n - 1) := by
    simp_rw [hF_repr]
    rw [Finset.sum_comm]
    have hcongr : ∑ e ∈ edgePairs n, ∑ σ : Fin n → Fin k, (if e ∈ monoEdges σ then (1 : ℝ) else 0)
        = ∑ _e ∈ edgePairs n, (k : ℝ) ^ (n - 1) := Finset.sum_congr rfl fun e he => h1 e he
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_edgePairs]
  have hsum2 : ∑ σ : Fin n → Fin k, ((monoEdges σ).card : ℝ) ^ 2
      = (n.choose 2 : ℝ) * (k : ℝ) ^ (n - 1) + (n.choose 2 : ℝ) * ((n.choose 2 : ℝ) - 1) * (k : ℝ) ^ (n - 2) := by
    have hsq : ∀ σ : Fin n → Fin k, ((monoEdges σ).card : ℝ) ^ 2
        = ∑ e₁ ∈ edgePairs n, ∑ e₂ ∈ edgePairs n,
            (if e₁ ∈ monoEdges σ then (1 : ℝ) else 0) * (if e₂ ∈ monoEdges σ then (1 : ℝ) else 0) := fun σ => by
      rw [hF_repr σ, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e₁ _ => Finset.mul_sum _ _ _
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hinner : ∀ e₁ ∈ edgePairs n,
        ∑ σ : Fin n → Fin k, ∑ e₂ ∈ edgePairs n,
            (if e₁ ∈ monoEdges σ then (1 : ℝ) else 0) * (if e₂ ∈ monoEdges σ then (1 : ℝ) else 0)
          = (k : ℝ) ^ (n - 1) + ((n.choose 2 : ℝ) - 1) * (k : ℝ) ^ (n - 2) := by
      intro e₁ he₁
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ he₁]
      have hdiag : ∑ σ : Fin n → Fin k,
            (if e₁ ∈ monoEdges σ then (1 : ℝ) else 0) * (if e₁ ∈ monoEdges σ then (1 : ℝ) else 0)
          = (k : ℝ) ^ (n - 1) := by
        rw [← h1 e₁ he₁]
        refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
      have hoff : ∑ e₂ ∈ (edgePairs n).erase e₁, ∑ σ : Fin n → Fin k,
            (if e₁ ∈ monoEdges σ then (1 : ℝ) else 0) * (if e₂ ∈ monoEdges σ then (1 : ℝ) else 0)
          = ((n.choose 2 : ℝ) - 1) * (k : ℝ) ^ (n - 2) := by
        have hc : ∑ e₂ ∈ (edgePairs n).erase e₁, ∑ σ : Fin n → Fin k,
              (if e₁ ∈ monoEdges σ then (1 : ℝ) else 0) * (if e₂ ∈ monoEdges σ then (1 : ℝ) else 0)
            = ∑ _e₂ ∈ (edgePairs n).erase e₁, (k : ℝ) ^ (n - 2) :=
          Finset.sum_congr rfl fun e₂ he₂ =>
            h2 e₁ he₁ e₂ (Finset.mem_of_mem_erase he₂) (Finset.ne_of_mem_erase he₂).symm
        rw [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem he₁, card_edgePairs,
          Nat.cast_sub (Nat.choose_pos hn)]
        simp
      rw [hdiag, hoff]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, card_edgePairs]; ring
  -- Expand variance sum!
  have hexp : ∑ σ : Fin n → Fin k, (((monoEdges σ).card : ℝ) - (n.choose 2 : ℝ) / (k : ℝ)) ^ 2
      = (∑ σ : Fin n → Fin k, ((monoEdges σ).card : ℝ) ^ 2)
        - 2 * ((n.choose 2 : ℝ) / (k : ℝ)) * (∑ σ : Fin n → Fin k, ((monoEdges σ).card : ℝ))
        + ((n.choose 2 : ℝ) / (k : ℝ)) ^ 2 * (k : ℝ) ^ n := by
    have hpt : ∀ σ : Fin n → Fin k, (((monoEdges σ).card : ℝ) - (n.choose 2 : ℝ) / (k : ℝ)) ^ 2
        = ((monoEdges σ).card : ℝ) ^ 2 - 2 * ((n.choose 2 : ℝ) / (k : ℝ)) * ((monoEdges σ).card : ℝ)
          + ((n.choose 2 : ℝ) / (k : ℝ)) ^ 2 := fun _ => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hexp, hsum1, hsum2]
  have hkn1 : (k : ℝ) ^ n = (k : ℝ) * (k : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  have hkn2 : (k : ℝ) ^ (n - 1) = (k : ℝ) * (k : ℝ) ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    ring
  have hvar_eq : (n.choose 2 : ℝ) * (k : ℝ) ^ (n - 1)
        + (n.choose 2 : ℝ) * ((n.choose 2 : ℝ) - 1) * (k : ℝ) ^ (n - 2)
        - 2 * ((n.choose 2 : ℝ) / (k : ℝ)) * ((n.choose 2 : ℝ) * (k : ℝ) ^ (n - 1))
        + ((n.choose 2 : ℝ) / (k : ℝ)) ^ 2 * (k : ℝ) ^ n
      = ((n.choose 2 : ℝ) / (k : ℝ)) * (k : ℝ) ^ n - (n.choose 2 : ℝ) * (k : ℝ) ^ (n - 2) := by
    rw [hkn1, hkn2]; field_simp [hk_pos.ne']; ring
  rw [hvar_eq]
  have hnn : 0 ≤ (n.choose 2 : ℝ) * (k : ℝ) ^ (n - 2) := by positivity
  linarith only [hnn]

/-- Exact sum of `plantedUnifGnmWeight` over all graphs is `1` whenever `k ≥ 1`. -/
theorem sum_plantedUnifGnmWeight {n M k : ℕ} (hk : 1 ≤ k) :
    ∑ G : SimpleGraph (Fin n), plantedUnifGnmWeight n M k G = 1 := by
  unfold plantedUnifGnmWeight
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ σ : Fin n → Fin k,
      ∑ G : SimpleGraph (Fin n),
          (if M ≤ n.choose 2 - (monoEdges σ).card then plantedKernelGnm M σ G
           else if G = ⊥ then 1 else 0) = 1 := by
    intro σ
    by_cases hfeas : M ≤ n.choose 2 - (monoEdges σ).card
    · simp only [hfeas, ite_true]; exact sum_plantedKernelGnm hfeas
    · simp only [hfeas, ite_false]; rw [Finset.sum_ite_eq' Finset.univ ⊥]; simp
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  exact one_div_mul_cancel (pow_pos (Nat.cast_pos.mpr hk) n).ne'

/-- Exact hypergeometric step ratio for decreasing `A` by `d`:
`C(A - d, m) / C(A, m) ≤ exp(-d * (m / N))` whenever `A ≤ N` and `m ≤ A`. -/
private lemma choose_sub_div_choose_le_exp {N A d m : ℕ} (hAN : A ≤ N) (hN : 1 ≤ N) (hdm : d + m ≤ A) :
    (((A - d).choose m : ℕ) : ℝ) / ((A.choose m : ℕ) : ℝ) ≤ Real.exp (-(d : ℝ) * ((m : ℝ) / (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  induction d with
  | zero =>
    have hpos : (0 : ℝ) < ((A.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    simp [div_self hpos.ne']
  | succ j ih =>
    have hA_j_pos : 1 ≤ A - j := by omega
    have hstep_nat : (A - j) * (A - j - 1).choose m = (A - j - m) * (A - j).choose m := by
      have h3 : (A - j - 1 + 1) * (A - j - 1).choose (A - j - 1 - m)
          = (A - j - 1 - m + 1) * (A - j - 1 + 1).choose (A - j - 1 - m + 1) := by
        have := Nat.add_one_mul_choose_eq (A - j - 1) (A - j - 1 - m)
        linarith [this]
      rw [show A - j - 1 + 1 = A - j by omega, show A - j - 1 - m + 1 = A - j - m by omega] at h3
      rw [Nat.choose_symm (by omega : m ≤ A - j - 1),
        Nat.choose_symm (by omega : m ≤ A - j)] at h3
      exact h3
    have hstep_R : (((A - (j + 1)).choose m : ℕ) : ℝ) / (((A - j).choose m : ℕ) : ℝ)
        ≤ Real.exp (-((m : ℝ) / (N : ℝ))) := by
      have hch_pos : (0 : ℝ) < (((A - j).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hAj_pos : (0 : ℝ) < ((A - j : ℕ) : ℝ) := Nat.cast_pos.mpr hA_j_pos
      have hcast : ((A - j : ℕ) : ℝ) * (((A - (j + 1)).choose m : ℕ) : ℝ)
          = ((A - j - m : ℕ) : ℝ) * (((A - j).choose m : ℕ) : ℝ) := by
        rw [show A - (j + 1) = A - j - 1 by omega]; exact_mod_cast hstep_nat
      have hrat : (((A - (j + 1)).choose m : ℕ) : ℝ) / (((A - j).choose m : ℕ) : ℝ)
          = 1 - (m : ℝ) / ((A - j : ℕ) : ℝ) := by
        rw [div_eq_iff hch_pos.ne']
        have hsub : ((A - j - m : ℕ) : ℝ) = ((A - j : ℕ) : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
        rw [hsub] at hcast
        field_simp [hAj_pos.ne']; linarith only [hcast]
      rw [hrat]
      have h1 : (m : ℝ) / (N : ℝ) ≤ (m : ℝ) / ((A - j : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) hAj_pos (by exact_mod_cast (show A - j ≤ N by omega))
      have hexp := Real.add_one_le_exp (-((m : ℝ) / (N : ℝ)))
      linarith only [h1, hexp]
    have hchj_pos : (0 : ℝ) < (((A - j).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hchA_pos : (0 : ℝ) < ((A.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hsplit : (((A - (j + 1)).choose m : ℕ) : ℝ) / ((A.choose m : ℕ) : ℝ)
        = ((((A - (j + 1)).choose m : ℕ) : ℝ) / (((A - j).choose m : ℕ) : ℝ))
          * ((((A - j).choose m : ℕ) : ℝ) / ((A.choose m : ℕ) : ℝ)) := by
      field_simp [hchj_pos.ne', hchA_pos.ne']
    rw [hsplit]
    have hmul := mul_le_mul hstep_R (ih (by omega)) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    refine le_trans hmul (le_of_eq (congrArg Real.exp ?_))
    push_cast; ring

/-- Upper bound `log(k^n / |equitableColorings n k|) ≤ (k / 2) * log(2π * (n/k + 1)) + 3 * k`! -/
private lemma log_k_pow_div_card_equitable_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Real.log ((k : ℝ) ^ n / ((equitableColorings n k).card : ℝ))
      ≤ ((k : ℝ) / 2) * Real.log (2 * Real.pi * ((n / k + 1 : ℕ) : ℝ)) + 3 * (k : ℝ) := by
  set s₀ := n / k
  set r := n % k
  have hs₀1 : 1 ≤ s₀ := Nat.div_pos hkn hk1
  have hr_lt : r < k := Nat.mod_lt n hk1
  have hn1 : 1 ≤ n := le_trans hk1 hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hs_pos : (0 : ℝ) < (n : ℝ) / (k : ℝ) := div_pos hn_pos hk_pos
  have hcard_mul := card_equitableColorings_mul_factorial (n := n) (k := k) hk1
  have hcard_pos : 0 < (equitableColorings n k).card := by
    by_contra h0; push Not at h0
    rw [Nat.le_zero.mp h0, zero_mul, zero_mul, zero_mul, zero_mul] at hcard_mul
    exact (mul_pos (Nat.factorial_pos k) (Nat.factorial_pos n)).ne' hcard_mul.symm
  -- Since `r! * (k - r)! ≤ k!`, we have `k^n / |eq| ≤ k^n * (s₀!)^{k - r} * ((s₀ + 1)!)^r / n!`!
  have hcr : (r.factorial : ℝ) * ((k - r).factorial : ℝ) ≤ (k.factorial : ℝ) := by
    have h1 : 1 ≤ k.choose r := Nat.choose_pos hr_lt.le
    have h2 := Nat.choose_mul_factorial_mul_factorial hr_lt.le
    have h3 : r.factorial * (k - r).factorial ≤ k.factorial := by nlinarith
    exact_mod_cast h3
  have hratio_le : (k : ℝ) ^ n / ((equitableColorings n k).card : ℝ)
      ≤ (k : ℝ) ^ n * (s₀.factorial : ℝ) ^ (k - r) * ((s₀ + 1).factorial : ℝ) ^ r / (n.factorial : ℝ) := by
    have hcast : ((equitableColorings n k).card : ℝ) * (r.factorial : ℝ) * ((k - r).factorial : ℝ)
        * (s₀.factorial : ℝ) ^ (k - r) * ((s₀ + 1).factorial : ℝ) ^ r
        = (k.factorial : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hcard_mul
    have hcard_posR : (0 : ℝ) < ((equitableColorings n k).card : ℝ) := Nat.cast_pos.mpr hcard_pos
    have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hnum_pos : (0 : ℝ) < (k : ℝ) ^ n * (s₀.factorial : ℝ) ^ (k - r) * ((s₀ + 1).factorial : ℝ) ^ r := by
      have : (0 : ℝ) < (s₀.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s₀)
      have : (0 : ℝ) < ((s₀ + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (s₀ + 1))
      positivity
    rw [div_le_div_iff₀ hcard_posR hnf_pos]
    have h1 : ((equitableColorings n k).card : ℝ) * (s₀.factorial : ℝ) ^ (k - r) * ((s₀ + 1).factorial : ℝ) ^ r
        ≥ (n.factorial : ℝ) := by
      have hmul : (((equitableColorings n k).card : ℝ) * (s₀.factorial : ℝ) ^ (k - r) * ((s₀ + 1).factorial : ℝ) ^ r)
            * ((r.factorial : ℝ) * ((k - r).factorial : ℝ))
          = (k.factorial : ℝ) * (n.factorial : ℝ) := by linarith only [hcast]
      have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) * ((k - r).factorial : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)) (Nat.cast_pos.mpr (Nat.factorial_pos (k - r)))
      nlinarith only [hmul, hcr, hrf_pos, hnf_pos, hkf_pos]
    nlinarith only [h1, pow_pos hk_pos n]
  have hlog_le := Real.log_le_log (div_pos (pow_pos hk_pos n) (Nat.cast_pos.mpr hcard_pos)) hratio_le
  have hs₀f_pos : (0 : ℝ) < (s₀.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s₀)
  have hs1f_pos : (0 : ℝ) < ((s₀ + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (s₀ + 1))
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [Real.log_div (by positivity) hnf_pos.ne', Real.log_mul (by positivity) (pow_pos hs1f_pos r).ne',
    Real.log_mul (pow_pos hk_pos n).ne' (pow_pos hs₀f_pos (k - r)).ne',
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_le
  -- Apply `log_factorial_stirling_bounds` to `n`, `s₀`, `s₀ + 1`:
  have hst_n := (log_factorial_stirling_bounds hn1).1
  have hst_0 := (log_factorial_stirling_bounds hs₀1).2
  have hst_1 := (log_factorial_stirling_bounds (show 1 ≤ s₀ + 1 by omega)).2
  have h12_0 : 1 / (12 * (s₀ : ℝ)) ≤ 1 := by
    have : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀1
    rw [div_le_one (by positivity)]; linarith only [this]
  have h12_1 : 1 / (12 * ((s₀ + 1 : ℕ) : ℝ)) ≤ 1 := by
    have : (1 : ℝ) ≤ ((s₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ s₀ + 1 by omega)
    rw [div_le_one (by positivity)]; linarith only [this]
  have hlog2π_n : 0 ≤ (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ)) := by
    have : (1 : ℝ) ≤ 2 * Real.pi * (n : ℝ) := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith only [hpi, hn1R]
    exact mul_nonneg (by norm_num) (Real.log_nonneg this)
  have hlog2π_0 : Real.log (2 * Real.pi * (s₀ : ℝ)) ≤ Real.log (2 * Real.pi * ((s₀ + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by have := Real.pi_pos; have : (0 : ℝ) < (s₀ : ℝ) := Nat.cast_pos.mpr hs₀1; positivity)
      (by have := Real.pi_pos; push_cast; linarith)
  -- Key convexity bound: `(k - r) * s₀ * log s₀ + r * (s₀ + 1) * log (s₀ + 1) ≤ n * log (n / k) + k`:
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hdiv_mod : ((k - r : ℕ) : ℝ) * (s₀ : ℝ) + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ) = (n : ℝ) := by
    have hnat : (k - r) * s₀ + r * (s₀ + 1) = n := by
      have hdm : k * s₀ + r = n := Nat.div_add_mod n k
      have h1 : (k - r) * s₀ + r * s₀ = k * s₀ := by rw [← add_mul, Nat.sub_add_cancel hr_lt.le]
      have h2 : r * (s₀ + 1) = r * s₀ + r := by ring
      omega
    exact_mod_cast hnat
  have hkr_sum : ((k - r : ℕ) : ℝ) + (r : ℝ) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr_lt.le
  have hlog_s₀ : Real.log (s₀ : ℝ) ≤ Real.log s + ((s₀ : ℝ) - s) / s := by
    have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := Nat.cast_pos.mpr hs₀1
    have h1 := Real.log_le_sub_one_of_pos (div_pos hs₀_pos hs_pos)
    rw [Real.log_div hs₀_pos.ne' hs_pos.ne'] at h1
    have h2 : (s₀ : ℝ) / s - 1 = ((s₀ : ℝ) - s) / s := by field_simp [hs_pos.ne']
    linarith only [h1, h2]
  have hlog_s1 : Real.log ((s₀ + 1 : ℕ) : ℝ) ≤ Real.log s + (((s₀ + 1 : ℕ) : ℝ) - s) / s := by
    have hs1_pos : (0 : ℝ) < ((s₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs_pos)
    rw [Real.log_div hs1_pos.ne' hs_pos.ne'] at h1
    have h2 : ((s₀ + 1 : ℕ) : ℝ) / s - 1 = (((s₀ + 1 : ℕ) : ℝ) - s) / s := by field_simp [hs_pos.ne']
    linarith only [h1, h2]
  have hs_lo : (s₀ : ℝ) ≤ s := by
    dsimp only [s, s₀]; rw [le_div_iff₀ hk_pos]
    exact_mod_cast Nat.div_mul_le_self n k
  have hs_hi : s ≤ ((s₀ + 1 : ℕ) : ℝ) := by
    dsimp only [s, s₀]; rw [div_le_iff₀ hk_pos]
    have : n < (n / k + 1) * k := by have := Nat.div_add_mod n k; have := Nat.mod_lt n hk1; nlinarith
    exact_mod_cast this.le
  have hs_ge1 : (1 : ℝ) ≤ s := le_trans (by exact_mod_cast hs₀1) hs_lo
  have hdiff_sq : ((k - r : ℕ) : ℝ) * (s₀ : ℝ) * (((s₀ : ℝ) - s) / s)
        + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ) * ((((s₀ + 1 : ℕ) : ℝ) - s) / s) ≤ (k : ℝ) := by
    have hid : ((k - r : ℕ) : ℝ) * (s₀ : ℝ) * ((s₀ : ℝ) - s)
          + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ) * (((s₀ + 1 : ℕ) : ℝ) - s)
        = ((k - r : ℕ) : ℝ) * ((s₀ : ℝ) - s) ^ 2 + (r : ℝ) * (((s₀ + 1 : ℕ) : ℝ) - s) ^ 2 := by
      have hzero : ((k - r : ℕ) : ℝ) * ((s₀ : ℝ) - s) + (r : ℝ) * (((s₀ + 1 : ℕ) : ℝ) - s) = 0 := by
        have hks : (k : ℝ) * s = (n : ℝ) := mul_div_cancel₀ _ hk_pos.ne'
        calc ((k - r : ℕ) : ℝ) * ((s₀ : ℝ) - s) + (r : ℝ) * (((s₀ + 1 : ℕ) : ℝ) - s)
            = (((k - r : ℕ) : ℝ) * (s₀ : ℝ) + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ)) - (((k - r : ℕ) : ℝ) + (r : ℝ)) * s := by ring
          _ = (n : ℝ) - (k : ℝ) * s := by rw [hdiv_mod, hkr_sum]
          _ = 0 := by rw [hks, sub_self]
      calc ((k - r : ℕ) : ℝ) * (s₀ : ℝ) * ((s₀ : ℝ) - s) + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ) * (((s₀ + 1 : ℕ) : ℝ) - s)
          = ((k - r : ℕ) : ℝ) * ((s₀ : ℝ) - s) ^ 2 + (r : ℝ) * (((s₀ + 1 : ℕ) : ℝ) - s) ^ 2
            + s * (((k - r : ℕ) : ℝ) * ((s₀ : ℝ) - s) + (r : ℝ) * (((s₀ + 1 : ℕ) : ℝ) - s)) := by ring
        _ = ((k - r : ℕ) : ℝ) * ((s₀ : ℝ) - s) ^ 2 + (r : ℝ) * (((s₀ + 1 : ℕ) : ℝ) - s) ^ 2 := by rw [hzero, mul_zero, add_zero]
    have hsq0 : ((s₀ : ℝ) - s) ^ 2 ≤ 1 := by
      have : -1 ≤ (s₀ : ℝ) - s ∧ (s₀ : ℝ) - s ≤ 0 := by push_cast at hs_hi; constructor <;> linarith only [hs_lo, hs_hi]
      nlinarith only [this]
    have hsq1 : (((s₀ + 1 : ℕ) : ℝ) - s) ^ 2 ≤ 1 := by
      have : 0 ≤ ((s₀ + 1 : ℕ) : ℝ) - s ∧ ((s₀ + 1 : ℕ) : ℝ) - s ≤ 1 := by push_cast at hs_hi ⊢; constructor <;> linarith only [hs_lo, hs_hi]
      nlinarith only [this]
    have hnum : ((k - r : ℕ) : ℝ) * (s₀ : ℝ) * ((s₀ : ℝ) - s)
        + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ) * (((s₀ + 1 : ℕ) : ℝ) - s) ≤ (k : ℝ) := by
      rw [hid]
      have h1 := mul_le_mul_of_nonneg_left hsq0 (Nat.cast_nonneg (k - r))
      have h2 := mul_le_mul_of_nonneg_left hsq1 (Nat.cast_nonneg r)
      linarith only [h1, h2, hkr_sum]
    have hdiv : (((k - r : ℕ) : ℝ) * (s₀ : ℝ) * ((s₀ : ℝ) - s)
        + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ) * (((s₀ + 1 : ℕ) : ℝ) - s)) / s ≤ (k : ℝ) := by
      rw [div_le_iff₀ hs_pos]; nlinarith only [hnum, hs_ge1, hk_pos]
    have hrw : ((k - r : ℕ) : ℝ) * (s₀ : ℝ) * (((s₀ : ℝ) - s) / s)
          + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ) * ((((s₀ + 1 : ℕ) : ℝ) - s) / s)
        = (((k - r : ℕ) : ℝ) * (s₀ : ℝ) * ((s₀ : ℝ) - s)
          + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ) * (((s₀ + 1 : ℕ) : ℝ) - s)) / s := by ring
    linarith only [hdiv, hrw]
  have hst0_use : Real.log (s₀.factorial : ℝ)
      ≤ (s₀ : ℝ) * Real.log s + (s₀ : ℝ) * (((s₀ : ℝ) - s) / s) - (s₀ : ℝ)
        + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((s₀ + 1 : ℕ) : ℝ)) + 1 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_s₀ (Nat.cast_nonneg s₀)
    linarith only [hst_0, h1, hlog2π_0, h12_0]
  have hst1_use : Real.log ((s₀ + 1).factorial : ℝ)
      ≤ ((s₀ + 1 : ℕ) : ℝ) * Real.log s + ((s₀ + 1 : ℕ) : ℝ) * ((((s₀ + 1 : ℕ) : ℝ) - s) / s)
        - ((s₀ + 1 : ℕ) : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((s₀ + 1 : ℕ) : ℝ)) + 1 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_s1 (Nat.cast_nonneg (s₀ + 1))
    linarith only [hst_1, h1, h12_1]
  have hm0 := mul_le_mul_of_nonneg_left hst0_use (Nat.cast_nonneg (k - r))
  have hm1 := mul_le_mul_of_nonneg_left hst1_use (Nat.cast_nonneg r)
  have hlog_s_eq : (n : ℝ) * Real.log (k : ℝ) + (n : ℝ) * Real.log s = (n : ℝ) * Real.log (n : ℝ) := by
    dsimp only [s]; rw [Real.log_div hn_pos.ne' hk_pos.ne']; ring
  have hcomb : ((k - r : ℕ) : ℝ) * Real.log (s₀.factorial : ℝ) + (r : ℝ) * Real.log ((s₀ + 1).factorial : ℝ)
      ≤ (n : ℝ) * Real.log s + (k : ℝ) - (n : ℝ) + ((k : ℝ) / 2) * Real.log (2 * Real.pi * ((s₀ + 1 : ℕ) : ℝ)) + (k : ℝ) := by
    have hsum_rhs : ((k - r : ℕ) : ℝ) * ((s₀ : ℝ) * Real.log s + (s₀ : ℝ) * (((s₀ : ℝ) - s) / s) - (s₀ : ℝ)
          + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((s₀ + 1 : ℕ) : ℝ)) + 1)
        + (r : ℝ) * (((s₀ + 1 : ℕ) : ℝ) * Real.log s + ((s₀ + 1 : ℕ) : ℝ) * ((((s₀ + 1 : ℕ) : ℝ) - s) / s)
          - ((s₀ + 1 : ℕ) : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((s₀ + 1 : ℕ) : ℝ)) + 1)
        = (((k - r : ℕ) : ℝ) * (s₀ : ℝ) + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ)) * Real.log s
          + (((k - r : ℕ) : ℝ) * (s₀ : ℝ) * (((s₀ : ℝ) - s) / s) + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ) * ((((s₀ + 1 : ℕ) : ℝ) - s) / s))
          - (((k - r : ℕ) : ℝ) * (s₀ : ℝ) + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ))
          + ((((k - r : ℕ) : ℝ) + (r : ℝ)) / 2) * Real.log (2 * Real.pi * ((s₀ + 1 : ℕ) : ℝ))
          + (((k - r : ℕ) : ℝ) + (r : ℝ)) := by ring
    rw [hdiv_mod, hkr_sum] at hsum_rhs
    linarith only [hm0, hm1, hsum_rhs, hdiff_sq]
  linarith only [hlog_le, hst_n, hlog2π_n, hcomb, hlog_s_eq, hk_pos]

set_option maxHeartbeats 800000 in
/-- **THEOREM 1.5(2)c — UNIFORM-PRIOR PLANTING FAILURE IN `G(n, m)`:**
Whenever `ω_p(n) * n^{-1/2} * log n ≤ p(n) ≤ (2 - ε) / log n` (with `ω_p → ∞`), at
`m(n) := ⌊p(n) C(n, 2)⌋` and `k(n) := K(n, m(n), 1 / ω(n)) + 1`, naive uniform planting
`σ* ~ Unif([k]^n)` is asymptotically **mutually singular** with `G(n, m)`:
`TV(G*_unif(n, m(n), k(n)), G(n, m(n))) → 1`! -/
theorem main_thm_1_5_2_unif_planting_failure_gnm {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω ω_p : ℕ → ℝ)
    (hωp_top : Tendsto ω_p atTop atTop)
    (hp_lo : ∀ᶠ n : ℕ in atTop, ω_p n * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let k := K_gnm n m (1 / ω n) + 1
      tvDist (plantedUnifGnmWeight n m k) (gnmUnifWeight n m)) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hlog_big : ∀ᶠ n : ℕ in atTop,
      max (max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2)) (1000 / η) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hωp_big : ∀ᶠ n : ℕ in atTop, max 1000 (100 / η) ≤ ω_p n := hωp_top.eventually_ge_atTop _
  have hall : ∀ᶠ n : ℕ in atTop,
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let k := K_gnm n m (1 / ω n) + 1
      dist (tvDist (plantedUnifGnmWeight n m k) (gnmUnifWeight n m)) 1 < η := by
    filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev, hωp_big,
      hp_lo, hp_hi, hω_top.eventually_ge_atTop 4, hω_ub] with
      n hn hlog_all hn001 hlog2r hωp_b hplo hphi hω4 hωhi
    set N := n.choose 2
    set m := Nat.floor (p n * (N : ℝ))
    set K := K_gnm n m (1 / ω n)
    set k := K + 1
    have hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_all
    have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
    have hlog_η : 1000 / η ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog_all
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
    have hωp1000 : 1000 ≤ ω_p n := le_trans (le_max_left _ _) hωp_b
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      dsimp only [N]; rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR, show (n : ℝ) * ((n : ℝ) - 1) / 2 = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 by ring]
    have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hn_pos]
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
    have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
      (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
    -- Notice `p n ≥ 1000 n^{-1/2} log n ≥ n^{-2/3} (log n)^2`!
    have hp_n23 : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n := by
      have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hgap : (n : ℝ) ^ (1 / 6 : ℝ) ≥ Real.log (n : ℝ) := by
          have ha : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlogn12]
          exact le_trans ha (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
        have hmul := mul_le_mul_of_nonneg_left hgap (Real.rpow_pos_of_pos hn_pos (-(2 / 3 : ℝ))).le
        rw [← Real.rpow_add hn_pos, show -(2 / 3 : ℝ) + 1 / 6 = -(1 / 2 : ℝ) by norm_num] at hmul
        exact hmul
      have h2 := mul_le_mul_of_nonneg_right h1 hlogn_pos.le
      have hsq : (n : ℝ) ^ (-(2 / 3 : ℝ)) * Real.log (n : ℝ) * Real.log (n : ℝ) = (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by ring
      have h3 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ ω_p n * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) := by
        have hpos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) := by positivity
        have hmul : 1 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) ≤ ω_p n * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hωp1000]) hpos.le
        linarith only [hmul, show ω_p n * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) = ω_p n * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) by ring]
      linarith only [hplo, h2, hsq, h3]
    have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hp_n23
    have hp_le14 : p n ≤ 1 / 4 := by
      have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0]
      linarith only [hphi, h1]
    have hpN_ge : (10 : ℝ) ^ 4 ≤ p n * (N : ℝ) := by
      have h1 := mul_le_mul hp_n23 hN_ge (by positivity) hp_pos.le
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
      rw [hrw] at h1; nlinarith only [h1, h43, hlogn12]
    have hm1 : 1 ≤ m := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ p n * (N : ℝ) by norm_num; linarith only [hpN_ge])
    have hm_le : m ≤ N := Nat.floor_le_of_le (by nlinarith only [hp_le14, hN_pos])
    have hm_lt : m < N := by
      have h1 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
      exact_mod_cast (show (m : ℝ) < (N : ℝ) by linarith only [h1, hN_pos])
    have hpm_ge_half_p : (1 / 2 : ℝ) * p n ≤ (m : ℝ) / (N : ℝ) := by
      have h1 : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
      rw [le_div_iff₀ hN_pos]; linarith only [h1, hpN_ge]
    have hpm_le_p : (m : ℝ) / (N : ℝ) ≤ p n := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
    have hpm_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) / (N : ℝ) := by
      nlinarith only [hpm_ge_half_p, hp_n23]
    have hpm_hi : (m : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) :=
      le_trans hpm_le_p (le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le))
    have hpm_hi3 : (m : ℝ) / (N : ℝ) ≤ 3 / Real.log (n : ℝ) :=
      le_trans hpm_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
    -- Locate `K`, `K - 1`, and `k = K + 1`:
    have hloc := threshold_qs_sharp_location hn hm1 hm_lt hlogn12 hn001 hpm_lo hpm_hi3
      (one_div_le_one_div_of_le (by linarith only [hω4]) hωhi)
      (by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4])
    dsimp only at hloc
    obtain ⟨hK_n13, hK_94, hK_le_Keq, hKeq_le_n, _, hK_qs, _⟩ := hloc
    have hK_qs_1000 : |-Real.log (1 - (m : ℝ) / (N : ℝ)) * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ)| ≤ 1 / 1000 := by
      have h1 : 200 / Real.log (n : ℝ) ≤ 1 / 1000 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      exact le_trans hK_qs h1
    have hK_ge10 : 10 ≤ K := by
      have h1 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      exact_mod_cast (show (10 : ℝ) ≤ (K : ℝ) by linarith only [h1, hK_n13])
    have hk_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := le_trans hK_n13 (by exact_mod_cast (show K ≤ k by omega))
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    set p_m : ℝ := (m : ℝ) / (N : ℝ)
    set q_m : ℝ := -Real.log (1 - p_m)
    have hpm_pos : 0 < p_m := div_pos (Nat.cast_pos.mpr hm1) hN_pos
    have hpm_14 : p_m ≤ 1 / 4 := le_trans hpm_le_p hp_le14
    have hqm_ge : p_m ≤ q_m := by dsimp only [q_m]; linarith only [log_one_sub_le (show p_m < 1 by linarith only [hpm_14])]
    have hqm_le : q_m ≤ (3 / 2 : ℝ) * p_m := by
      dsimp only [q_m]
      have h1 := le_log_one_sub_quad hpm_pos.le (by linarith only [hpm_14])
      nlinarith only [h1, hpm_pos, hpm_14]
    have hqm_pos : 0 < q_m := lt_of_lt_of_le hpm_pos hqm_ge
    have hlogK_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hK_n13; rwa [Real.log_rpow hn_pos] at h
    have hlogK_pos : 0 < Real.log (K : ℝ) := by linarith only [hlogK_ge, hlogn12]
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast (show K ≤ n by omega))
    have hqm_nK_hi : q_m * ((n : ℝ) / (K : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
      linarith only [(abs_le.mp hK_qs_1000).2, hlogK_le, hlogn12]
    have hqm_nK_lo : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_m * ((n : ℝ) / (K : ℝ)) := by
      linarith only [(abs_le.mp hK_qs_1000).1, hlogK_ge, hlogn12]
    -- Hence `k ≤ n / 100` (since `q_m ≤ 9 / (2 log n)` ⇒ `n / K ≥ (1/9) (log n)²`):
    have hkn : k ≤ n := by
      have h1 : (n : ℝ) / (K : ℝ) ≥ (1 / 9 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        have hqm_3 : q_m ≤ 9 / (2 * Real.log (n : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hpm_hi3 (by norm_num : (0 : ℝ) ≤ 3 / 2)
          linarith only [hqm_le, this, show (3 / 2 : ℝ) * (3 / Real.log (n : ℝ)) = 9 / (2 * Real.log (n : ℝ)) by ring]
        have h2 := mul_le_mul_of_nonneg_right hqm_3 (div_nonneg hn_pos.le hK_pos.le)
        rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < 2 * Real.log (n : ℝ) by positivity)] at h2
        have h3 : (1 / 2 : ℝ) * Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) ≤ 9 * ((n : ℝ) / (K : ℝ)) := by
          nlinarith only [hqm_nK_lo, h2, hlogn_pos]
        have hsq : (1 / 2 : ℝ) * Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) = (Real.log (n : ℝ)) ^ 2 := by ring
        linarith only [h3, hsq]
      have hK_le_n2 : (K : ℝ) ≤ (n : ℝ) / 100 := by
        have h2 := (le_div_iff₀ hK_pos).mp h1
        have h3 : (100 : ℝ) ≤ (1 / 9 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
        nlinarith only [h2, h3, hK_pos]
      have hknR : (k : ℝ) ≤ (n : ℝ) := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast [k]; linarith only [hK_le_n2, hnR]
      exact_mod_cast hknR
    have hK_ge_n12 : (1 / 12 : ℝ) * ω_p n * Real.sqrt (n : ℝ) ≤ (K : ℝ) := by
      -- From `q_m * (n / K) ≤ 3 log n` and `q_m ≥ p_m ≥ (1/2) p n ≥ (1/2) ω_p n^{-1/2} log n`:
      have hqm_lo : (1 / 2 : ℝ) * ω_p n * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ q_m := by
        have h1 : (1 / 2 : ℝ) * (ω_p n * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) ≤ p_m := by
          nlinarith only [hpm_ge_half_p, hplo]
        linarith only [h1, hqm_ge]
      have h1 := mul_le_mul_of_nonneg_right hqm_lo (div_nonneg hn_pos.le hK_pos.le)
      have h2 : (1 / 2 : ℝ) * ω_p n * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) * ((n : ℝ) / (K : ℝ)) ≤ 3 * Real.log (n : ℝ) :=
        le_trans h1 hqm_nK_hi
      have hsp : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) = Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      have h3 : (1 / 2 : ℝ) * ω_p n * Real.sqrt (n : ℝ) / (K : ℝ) ≤ 3 := by
        have h4 : ((1 / 2 : ℝ) * ω_p n * Real.sqrt (n : ℝ) / (K : ℝ)) * Real.log (n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
          have hrw : ((1 / 2 : ℝ) * ω_p n * Real.sqrt (n : ℝ) / (K : ℝ)) * Real.log (n : ℝ)
              = (1 / 2 : ℝ) * ω_p n * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)) * Real.log (n : ℝ) / (K : ℝ) := by rw [hsp]; ring
          rw [hrw]; linarith only [h2, show (1 / 2 : ℝ) * ω_p n * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) * ((n : ℝ) / (K : ℝ))
            = (1 / 2 : ℝ) * ω_p n * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)) * Real.log (n : ℝ) / (K : ℝ) by ring]
        exact le_of_mul_le_mul_right h4 hlogn_pos
      have h4 := (div_le_iff₀ hK_pos).mp h3
      linarith only [h4]
    have hK_ge_100 : (100 : ℝ) ≤ (K : ℝ) := by
      have : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn
      nlinarith only [hK_ge_n12, hωp1000, this]
    -- Show `|q_m * (n / k) - 2 log k| ≤ 1 / 100` and `|q_m * (n / (K - 1)) - 2 log (K - 1)| ≤ 1 / 100`:
    have hqs_k : |q_m * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := by
      have h1 : |q_m * ((n : ℝ) / (K : ℝ)) - q_m * ((n : ℝ) / (k : ℝ))| ≤ 3 * Real.log (n : ℝ) / (K : ℝ) := by
        have heq : q_m * ((n : ℝ) / (K : ℝ)) - q_m * ((n : ℝ) / (k : ℝ))
            = (q_m * ((n : ℝ) / (K : ℝ))) * (1 / (k : ℝ)) := by
          have hk_cast : (k : ℝ) = (K : ℝ) + 1 := by exact_mod_cast rfl
          rw [hk_cast]; field_simp [hK_pos.ne', (show (K : ℝ) + 1 ≠ 0 by positivity)]; ring
        rw [heq, abs_of_nonneg (by positivity)]
        have hle1 : 1 / (k : ℝ) ≤ 1 / (K : ℝ) := one_div_le_one_div_of_le hK_pos (by exact_mod_cast (show K ≤ k by omega))
        have hle2 := mul_le_mul hqm_nK_hi hle1 (by positivity) (by positivity)
        linarith only [hle2, show 3 * Real.log (n : ℝ) * (1 / (K : ℝ)) = 3 * Real.log (n : ℝ) / (K : ℝ) by ring]
      have h2 : |Real.log (k : ℝ) - Real.log (K : ℝ)| ≤ 1 / (K : ℝ) := by
        have hk_cast : (k : ℝ) = (K : ℝ) + 1 := by exact_mod_cast rfl
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hK_pos (by linarith only [hk_cast]))),
          ← Real.log_div hk_pos.ne' hK_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hk_pos hK_pos)
        rw [show (k : ℝ) / (K : ℝ) - 1 = 1 / (K : ℝ) by rw [hk_cast]; field_simp [hK_pos.ne']; ring] at hle
        exact hle
      have hsm : 3 * Real.log (n : ℝ) / (K : ℝ) + 2 / (K : ℝ) ≤ 1 / 1000 := by
        have hK_big : (10 : ℝ) ^ 4 * Real.log (n : ℝ) ≤ (K : ℝ) := by
          have ha : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlogn12]
          have hb : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_add hn_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
          nlinarith only [hK_n13, ha, hb, hn001, hlogn12]
        rw [← add_div, div_le_iff₀ hK_pos]; linarith only [hK_big, hlogn12]
      have htri := abs_sub_le (q_m * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ))
        (q_m * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ)) 0
      rw [sub_zero, sub_zero] at htri
      have hdiff_id : (q_m * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ))
          - (q_m * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ))
          = -(q_m * ((n : ℝ) / (K : ℝ)) - q_m * ((n : ℝ) / (k : ℝ))) - 2 * (Real.log (k : ℝ) - Real.log (K : ℝ)) := by ring
      have hdiff_bd : |(q_m * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ))
          - (q_m * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ))| ≤ 1 / 1000 := by
        rw [hdiff_id]
        have ha := abs_sub (-(q_m * ((n : ℝ) / (K : ℝ)) - q_m * ((n : ℝ) / (k : ℝ)))) (2 * (Real.log (k : ℝ) - Real.log (K : ℝ)))
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
        linarith only [ha, h1, h2, hsm, show 2 * (1 / (K : ℝ)) = 2 / (K : ℝ) by ring]
      linarith only [htri, hdiff_bd, hK_qs_1000]
    have hqs_Km1 : |q_m * ((n : ℝ) / ((K - 1 : ℕ) : ℝ)) - 2 * Real.log ((K - 1 : ℕ) : ℝ)| ≤ 1 / 100 := by
      have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hKm1_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ K by omega), Nat.cast_one]
      have hKm1_ge : (K : ℝ) / 2 ≤ ((K - 1 : ℕ) : ℝ) := by linarith only [hKm1_cast, hK_ge_100]
      have h1 : |q_m * ((n : ℝ) / ((K - 1 : ℕ) : ℝ)) - q_m * ((n : ℝ) / (K : ℝ))| ≤ 6 * Real.log (n : ℝ) / (K : ℝ) := by
        have heq : q_m * ((n : ℝ) / ((K - 1 : ℕ) : ℝ)) - q_m * ((n : ℝ) / (K : ℝ))
            = (q_m * ((n : ℝ) / (K : ℝ))) * (1 / ((K - 1 : ℕ) : ℝ)) := by
          rw [hKm1_cast]; field_simp [hK_pos.ne', (show (K : ℝ) - 1 ≠ 0 by linarith only [hK_ge_100])]; ring
        rw [heq, abs_of_nonneg (by positivity)]
        have hle1 : 1 / ((K - 1 : ℕ) : ℝ) ≤ 2 / (K : ℝ) := by
          rw [div_le_div_iff₀ hKm1_pos hK_pos]; linarith only [hKm1_ge]
        have hle2 := mul_le_mul hqm_nK_hi hle1 (by positivity) (by positivity)
        linarith only [hle2, show 3 * Real.log (n : ℝ) * (2 / (K : ℝ)) = 6 * Real.log (n : ℝ) / (K : ℝ) by ring]
      have h2 : |Real.log (K : ℝ) - Real.log ((K - 1 : ℕ) : ℝ)| ≤ 2 / (K : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hKm1_pos (by linarith only [hKm1_cast]))),
          ← Real.log_div hK_pos.ne' hKm1_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hK_pos hKm1_pos)
        rw [show (K : ℝ) / ((K - 1 : ℕ) : ℝ) - 1 = 1 / ((K - 1 : ℕ) : ℝ) by rw [hKm1_cast]; field_simp [(show (K : ℝ) - 1 ≠ 0 by linarith only [hK_ge_100])]; ring] at hle
        have hle1 : 1 / ((K - 1 : ℕ) : ℝ) ≤ 2 / (K : ℝ) := by
          rw [div_le_div_iff₀ hKm1_pos hK_pos]; linarith only [hKm1_ge]
        linarith only [hle, hle1]
      have hsm : 6 * Real.log (n : ℝ) / (K : ℝ) + 4 / (K : ℝ) ≤ 1 / 1000 := by
        have hK_big : (10 : ℝ) ^ 4 * Real.log (n : ℝ) ≤ (K : ℝ) := by
          have ha : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlogn12]
          have hb : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_add hn_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
          nlinarith only [hK_n13, ha, hb, hn001, hlogn12]
        rw [← add_div, div_le_iff₀ hK_pos]; linarith only [hK_big, hlogn12]
      have htri := abs_sub_le (q_m * ((n : ℝ) / ((K - 1 : ℕ) : ℝ)) - 2 * Real.log ((K - 1 : ℕ) : ℝ))
        (q_m * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ)) 0
      rw [sub_zero, sub_zero] at htri
      have hdiff_id : (q_m * ((n : ℝ) / ((K - 1 : ℕ) : ℝ)) - 2 * Real.log ((K - 1 : ℕ) : ℝ))
          - (q_m * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ))
          = (q_m * ((n : ℝ) / ((K - 1 : ℕ) : ℝ)) - q_m * ((n : ℝ) / (K : ℝ))) + 2 * (Real.log (K : ℝ) - Real.log ((K - 1 : ℕ) : ℝ)) := by ring
      have hdiff_bd : |(q_m * ((n : ℝ) / ((K - 1 : ℕ) : ℝ)) - 2 * Real.log ((K - 1 : ℕ) : ℝ))
          - (q_m * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ))| ≤ 1 / 1000 := by
        rw [hdiff_id]
        have ha := abs_add_le (q_m * ((n : ℝ) / ((K - 1 : ℕ) : ℝ)) - q_m * ((n : ℝ) / (K : ℝ))) (2 * (Real.log (K : ℝ) - Real.log ((K - 1 : ℕ) : ℝ)))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
        linarith only [ha, h1, h2, hsm, show 2 * (2 / (K : ℝ)) = 4 / (K : ℝ) by ring]
      linarith only [htri, hdiff_bd, hK_qs_1000]
    -- Define the distinguishing event `E(G)`: existence of a proper `k`-coloring with `≥ n / 4` excess monochromatic pairs!
    set F_bal := equitableMonoPairs n k
    set d_exc := Nat.ceil ((n : ℝ) / 4)
    set E : SimpleGraph (Fin n) → Prop := fun G =>
      ∃ σ : Fin n → Fin k, isProperMap G σ ∧ F_bal + d_exc ≤ (monoEdges σ).card
    -- STEP 1: Lower bound `P_{G*_unif}(E) ≥ 1 - 32 / k`!
    have hP_unif_E : 1 - 32 / (k : ℝ) ≤ ∑ G ∈ Finset.univ.filter E, plantedUnifGnmWeight n m k G := by
      -- First prove `F_bal + d_exc ≤ N / k - n / 8` and `N / k + n / 8 ≤ N - m`:
      have hF_gap : (F_bal : ℝ) + (d_exc : ℝ) + (n : ℝ) / 8 ≤ (N : ℝ) / (k : ℝ) := by
        have hsq := equitableMonoPairs_sq_identity (n := n) hk1
        set r := n % k
        have hr_lt : r < k := Nat.mod_lt n hk1
        have hrr : ((r * (k - r) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 / 4 := by
          have hrR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_lt.le
          have hsub : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hr_lt.le
          rw [Nat.cast_mul, hsub]; nlinarith [sq_nonneg ((r : ℝ) - (k : ℝ) / 2)]
        have hF_ub : (F_bal : ℝ) ≤ (n : ℝ) ^ 2 / (2 * (k : ℝ)) - (n : ℝ) / 2 + (k : ℝ) / 8 := by
          have hR : (k : ℝ) * (2 * (F_bal : ℝ) + (n : ℝ)) = (n : ℝ) ^ 2 + ((r * (k - r) : ℕ) : ℝ) := by exact_mod_cast hsq
          have h1 : 2 * (k : ℝ) * (F_bal : ℝ) ≤ (n : ℝ) ^ 2 - (k : ℝ) * (n : ℝ) + (k : ℝ) ^ 2 / 4 := by linarith only [hR, hrr]
          have h2 : (2 * (k : ℝ)) * ((n : ℝ) ^ 2 / (2 * (k : ℝ)) - (n : ℝ) / 2 + (k : ℝ) / 8)
              = (n : ℝ) ^ 2 - (k : ℝ) * (n : ℝ) + (k : ℝ) ^ 2 / 4 := by field_simp [hk_pos.ne']; ring
          nlinarith only [h1, h2, hk_pos]
        have hNk_eq : (N : ℝ) / (k : ℝ) = (n : ℝ) ^ 2 / (2 * (k : ℝ)) - (n : ℝ) / (2 * (k : ℝ)) := by
          dsimp only [N]; rw [choose_two_cast]; field_simp [hk_pos.ne']
        have hd_ub : (d_exc : ℝ) ≤ (n : ℝ) / 4 + 1 := by
          have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) / 4 by positivity)
          linarith only [this]
        have hk_le_n20 : (k : ℝ) ≤ (n : ℝ) / 20 := by
          have h1 : (1 / 9 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (K : ℝ) := by
            have hqm_3 : q_m ≤ 9 / (2 * Real.log (n : ℝ)) := by
              have := mul_le_mul_of_nonneg_left hpm_hi3 (by norm_num : (0 : ℝ) ≤ 3 / 2)
              linarith only [hqm_le, this, show (3 / 2 : ℝ) * (3 / Real.log (n : ℝ)) = 9 / (2 * Real.log (n : ℝ)) by ring]
            have h2 := mul_le_mul_of_nonneg_right hqm_3 (div_nonneg hn_pos.le hK_pos.le)
            rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < 2 * Real.log (n : ℝ) by positivity)] at h2
            have h3 : (1 / 2 : ℝ) * Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) ≤ 9 * ((n : ℝ) / (K : ℝ)) := by
              nlinarith only [hqm_nK_lo, h2, hlogn_pos]
            have hsq : (1 / 2 : ℝ) * Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) = (Real.log (n : ℝ)) ^ 2 := by ring
            linarith only [h3, hsq]
          have hK_le : (K : ℝ) ≤ (n : ℝ) / 100 := by
            have h2 := (le_div_iff₀ hK_pos).mp h1
            have h3 : (100 : ℝ) ≤ (1 / 9 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
            nlinarith only [h2, h3, hK_pos]
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          push_cast [k]; linarith only [hK_le, hnR]
        have hn_2k : (n : ℝ) / (2 * (k : ℝ)) ≤ (n : ℝ) / 200 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hk100 : (100 : ℝ) ≤ (k : ℝ) := by push_cast [k]; linarith only [hK_ge_100]
          nlinarith only [hk100, hn_pos]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hF_ub, hNk_eq, hd_ub, hk_le_n20, hn_2k, hnR]
      have hfeas_good : ∀ σ : Fin n → Fin k,
          |((monoEdges σ).card : ℝ) - (N : ℝ) / (k : ℝ)| ≤ (n : ℝ) / 8 →
          F_bal + d_exc ≤ (monoEdges σ).card ∧ m ≤ N - (monoEdges σ).card := by
        intro σ hσ
        have hab := abs_le.mp hσ
        constructor
        · exact_mod_cast (show (F_bal : ℝ) + (d_exc : ℝ) ≤ ((monoEdges σ).card : ℝ) by linarith only [hF_gap, hab.1])
        · have hF_le : ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 2 := by
            have hk100 : (100 : ℝ) ≤ (k : ℝ) := by push_cast [k]; linarith only [hK_ge_100]
            have hNk : (N : ℝ) / (k : ℝ) ≤ (N : ℝ) / 100 := div_le_div_of_nonneg_left hN_pos.le (by norm_num) hk100
            have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith only [hab.2, hNk, hN_ge, hnR]
          have hm_le4 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
          have hsum_le : ((monoEdges σ).card : ℝ) + (m : ℝ) ≤ (N : ℝ) := by linarith only [hF_le, hm_le4, hN_pos]
          have hnat : (monoEdges σ).card + m ≤ N := by exact_mod_cast hsum_le
          omega
      set GoodSig := (Finset.univ : Finset (Fin n → Fin k)).filter
        (fun σ => |((monoEdges σ).card : ℝ) - (N : ℝ) / (k : ℝ)| ≤ (n : ℝ) / 8)
      have hP_ge_good : (GoodSig.card : ℝ) / (k : ℝ) ^ n ≤ ∑ G ∈ Finset.univ.filter E, plantedUnifGnmWeight n m k G := by
        unfold plantedUnifGnmWeight
        rw [← Finset.mul_sum, Finset.sum_comm, one_div_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hk_pos.le n)
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ GoodSig)
          (fun σ _ _ => Finset.sum_nonneg fun G _ => by
            split_ifs
            · unfold plantedKernelGnm; split_ifs <;> positivity
            · positivity
            · positivity))
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_le_sum fun σ hσ => ?_
        obtain ⟨hF_ge, hfeas⟩ := hfeas_good σ (Finset.mem_filter.mp hσ).2
        have h1 : ∑ G ∈ Finset.univ.filter E,
              (if m ≤ N - (monoEdges σ).card then plantedKernelGnm m σ G else if G = ⊥ then 1 else 0)
            = ∑ G : SimpleGraph (Fin n), plantedKernelGnm m σ G := by
          simp only [hfeas, ite_true]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun G _ hnot => ?_
          rw [Finset.mem_filter] at hnot
          have hnotP : ¬ isProperMap G σ := fun hp => hnot ⟨Finset.mem_univ _, ⟨σ, hp, hF_ge⟩⟩
          unfold plantedKernelGnm; simp [hnotP]
        rw [h1, sum_plantedKernelGnm hfeas]; simp
      -- Chebyshev on `GoodSigᶜ` using `unif_monoEdges_var_sum_le`:
      have hbad_le : ((GoodSigᶜ).card : ℝ) / (k : ℝ) ^ n ≤ 32 / (k : ℝ) := by
        have hvar := unif_monoEdges_var_sum_le (n := n) (k := k) (by omega) hk1
        have hmarkov : ((GoodSigᶜ).card : ℝ) * ((n : ℝ) / 8) ^ 2
            ≤ ∑ σ : Fin n → Fin k, (((monoEdges σ).card : ℝ) - (N : ℝ) / (k : ℝ)) ^ 2 := by
          have h1 : ((GoodSigᶜ).card : ℝ) * ((n : ℝ) / 8) ^ 2 = ∑ _σ ∈ GoodSigᶜ, ((n : ℝ) / 8) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          rw [h1]
          refine le_trans (Finset.sum_le_sum fun σ hσ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
          have hgt : (n : ℝ) / 8 < |((monoEdges σ).card : ℝ) - (N : ℝ) / (k : ℝ)| := by
            have := Finset.mem_compl.mp hσ
            simp only [GoodSig, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
            exact this
          have := pow_le_pow_left₀ (by positivity) hgt.le 2
          rwa [sq_abs] at this
        have hkn_pos : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk_pos n
        have h2 : ((GoodSigᶜ).card : ℝ) * ((n : ℝ) / 8) ^ 2 ≤ ((N : ℝ) / (k : ℝ)) * (k : ℝ) ^ n :=
          le_trans hmarkov hvar
        have h3 : ((N : ℝ) / (k : ℝ)) / ((n : ℝ) / 8) ^ 2 ≤ 32 / (k : ℝ) := by
          rw [div_div, div_le_div_iff₀ (by positivity) hk_pos]
          nlinarith only [hN_le, hk_pos]
        rw [div_le_iff₀ hkn_pos]
        have h4 : ((GoodSigᶜ).card : ℝ) ≤ (((N : ℝ) / (k : ℝ)) / ((n : ℝ) / 8) ^ 2) * (k : ℝ) ^ n := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact h2
        exact le_trans h4 (mul_le_mul_of_nonneg_right h3 hkn_pos.le)
      have hcard_tot : (GoodSig.card : ℝ) + ((GoodSigᶜ).card : ℝ) = (k : ℝ) ^ n := by
        have h1 := Finset.card_add_card_compl GoodSig
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
        exact_mod_cast h1
      have hkn_pos : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk_pos n
      have hgood_ge : 1 - 32 / (k : ℝ) ≤ (GoodSig.card : ℝ) / (k : ℝ) ^ n := by
        have h1 : (GoodSig.card : ℝ) / (k : ℝ) ^ n = 1 - ((GoodSigᶜ).card : ℝ) / (k : ℝ) ^ n := by
          field_simp [hkn_pos.ne']; linarith only [hcard_tot]
        linarith only [h1, hbad_le]
      exact le_trans hgood_ge hP_ge_good
    -- STEP 2: Upper bound `P_{G(n, m)}(E) ≤ exp(-(1/4) k log k)` via `S_j`-orbit Markov + Stirling + `Z_all_div_Z_eq_gnm_bounds` + `Z_all_gnm_multistep_upper`!
    have hP_null_E : gnmProb n m E ≤ Real.exp (-(1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ)) := by
      -- For each `j ∈ [1, k]`, let `E_j(G) := ∃ τ : Fin n → Fin j, Function.Surjective τ ∧ isProperMap G τ ∧ F_bal + d_exc ≤ (monoEdges τ).card`.
      -- First show `E G → ∃ j ∈ Finset.Icc 1 k, E_j G`:
      have hE_union : ∀ G : SimpleGraph (Fin n), E G →
          ∃ j ∈ Finset.Icc 1 k, ∃ τ : Fin n → Fin j,
            Function.Surjective τ ∧ isProperMap G τ ∧ F_bal + d_exc ≤ (monoEdges τ).card := by
        intro G ⟨σ, hprop, hF⟩
        set img := (Finset.univ : Finset (Fin n)).image σ
        set j := img.card
        have hj1 : 1 ≤ j := Finset.card_pos.mpr ⟨σ ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
        have hjk : j ≤ k := le_trans (Finset.card_le_univ _) (by simp)
        obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (show Fintype.card {c : Fin k // c ∈ img} = j by rw [Fintype.card_coe])
        let τ : Fin n → Fin j := fun v => e ⟨σ v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
        refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjk⟩, τ, ?_, ?_, ?_⟩
        · intro c
          obtain ⟨⟨col, hcol⟩, hc⟩ := e.surjective c
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hcol
          refine ⟨v, ?_⟩
          dsimp only [τ]
          have hsub : (⟨σ v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩ : {c : Fin k // c ∈ img}) = ⟨col, hcol⟩ := Subtype.ext hv
          rw [hsub, hc]
        · intro u v hadj heq
          have hsub := e.injective heq
          exact hprop u v hadj (congrArg Subtype.val hsub)
        · have hmono_eq : monoEdges τ = monoEdges σ := by
            ext x
            induction x using Sym2.ind with
            | _ u v =>
              by_cases huv : u = v
              · subst huv
                have hnot : ∀ {k' : ℕ} (f : Fin n → Fin k'), s(u, u) ∉ monoEdges f := fun f hm => by
                  have := monoEdges_subset_edgePairs f hm
                  simp [edgePairs] at this
                simp [hnot]
              · rw [mk_mem_monoEdges_iff huv, mk_mem_monoEdges_iff huv]
                constructor
                · intro h; exact congrArg Subtype.val (e.injective h)
                · intro h; dsimp only [τ]; congr 1; exact Subtype.ext h
          rwa [hmono_eq]
      -- For each `j ∈ [1, k]`, bound `gnmProb n m E_j ≤ (j^n / j!) * (C(N - (F_bal + d_exc), m) / C(N, m))`:
      have hEj_le : ∀ j ∈ Finset.Icc 1 k,
          gnmProb n m (fun G => ∃ τ : Fin n → Fin j,
              Function.Surjective τ ∧ isProperMap G τ ∧ F_bal + d_exc ≤ (monoEdges τ).card)
            ≤ ((j : ℝ) ^ n / (j.factorial : ℝ))
              * ((((N - (F_bal + d_exc)).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
        intro j hj
        set Aj : Finset (Fin n → Fin j) :=
          Finset.univ.filter (fun τ => Function.Surjective τ ∧ F_bal + d_exc ≤ (monoEdges τ).card)
        have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
        have hmarkov : gnmProb n m (fun G => ∃ τ : Fin n → Fin j,
              Function.Surjective τ ∧ isProperMap G τ ∧ F_bal + d_exc ≤ (monoEdges τ).card)
            ≤ gnmExp n m (fun G => (coloringSubsetCount Aj G : ℝ)) / (j.factorial : ℝ) := by
          rw [gnmProb_eq_exp_indicator]
          unfold gnmExp
          rw [div_right_comm]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun G _ => ?_
          split_ifs with hG
          · obtain ⟨τ, hsurj, hprop, hF⟩ := hG
            let act : Equiv.Perm (Fin j) → (Fin n → Fin j) := fun π v => π (τ v)
            have hinj : Function.Injective act := fun π₁ π₂ h => Equiv.ext fun c => by
              obtain ⟨v, rfl⟩ := hsurj c; exact congrFun h v
            have hsub : (Finset.univ : Finset (Equiv.Perm (Fin j))).image act ⊆ Aj.filter (fun σ => isProperMap G σ) := by
              intro σ hσ
              rcases Finset.mem_image.mp hσ with ⟨π, _, rfl⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.surjective.comp hsurj, ?_⟩,
                fun u v hadj h => hprop u v hadj (π.injective h)⟩
              have hmeq : monoEdges (fun v => π (τ v)) = monoEdges τ := by
                ext x; induction x using Sym2.ind with
                | _ u v =>
                  by_cases huv : u = v
                  · subst huv
                    have hnot : ∀ f : Fin n → Fin j, s(u, u) ∉ monoEdges f := fun f hm => by
                      have := monoEdges_subset_edgePairs f hm; simp [edgePairs] at this
                    simp [hnot]
                  · rw [mk_mem_monoEdges_iff huv, mk_mem_monoEdges_iff huv]; exact π.injective.eq_iff
              rwa [hmeq]
            have hcard_ge : j.factorial ≤ coloringSubsetCount Aj G := by
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
              exact h1
            exact (one_le_div hfac_pos).mpr (by exact_mod_cast hcard_ge)
          · positivity
        refine le_trans hmarkov ?_
        rw [gnmExp_coloringSubsetCount]
        have hchN_pos : (0 : ℝ) < ((N.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le)
        have hsum_le : ∑ τ ∈ Aj, (((N - (∑ c : Fin j, (colorClassFinset τ c).card.choose 2)).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)
            ≤ (j : ℝ) ^ n * ((((N - (F_bal + d_exc)).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
          have hterm : ∀ τ ∈ Aj,
              (((N - (∑ c : Fin j, (colorClassFinset τ c).card.choose 2)).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)
                ≤ (((N - (F_bal + d_exc)).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ) := by
            intro τ hτ
            rw [← card_monoEdges τ]
            refine div_le_div_of_nonneg_right ?_ hchN_pos.le
            exact_mod_cast Nat.choose_le_choose m (Nat.sub_le_sub_left (Finset.mem_filter.mp hτ).2.2 N)
          refine le_trans (Finset.sum_le_sum hterm) ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : Aj.card ≤ j ^ n := by
            have := Finset.card_le_univ Aj
            rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
          exact_mod_cast hle
        have hdiv := div_le_div_of_nonneg_right hsum_le hfac_pos.le
        linarith only [hdiv, show (j : ℝ) ^ n * ((((N - (F_bal + d_exc)).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) / (j.factorial : ℝ)
          = ((j : ℝ) ^ n / (j.factorial : ℝ)) * ((((N - (F_bal + d_exc)).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) by ring]
      -- Monotonicity `j^n / j! ≤ k^n / k!` for `1 ≤ j ≤ k` (since `n / k ≥ (1/6) (log n)² ≥ log n`):
      have hn_div_k_ge_log : Real.log (n : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
        have hqm_3 : q_m ≤ 9 / (2 * Real.log (n : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hpm_hi3 (by norm_num : (0 : ℝ) ≤ 3 / 2)
          linarith only [hqm_le, this, show (3 / 2 : ℝ) * (3 / Real.log (n : ℝ)) = 9 / (2 * Real.log (n : ℝ)) by ring]
        have h1 : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_m * ((n : ℝ) / (k : ℝ)) := by
          have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
            have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_n13; rwa [Real.log_rpow hn_pos] at h
          linarith only [(abs_le.mp hqs_k).1, hlogk_ge, hlogn12]
        have h2 := mul_le_mul_of_nonneg_right hqm_3 (div_nonneg hn_pos.le hk_pos.le)
        rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < 2 * Real.log (n : ℝ) by positivity)] at h2
        nlinarith only [h1, h2, hlogn12]
      have hpow_fac_mono : ∀ j ∈ Finset.Icc 1 k, (j : ℝ) ^ n / (j.factorial : ℝ) ≤ (k : ℝ) ^ n / (k.factorial : ℝ) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        have hstep_all : ∀ t : ℕ, 1 ≤ t → t + 1 ≤ k →
            (t : ℝ) ^ n / (t.factorial : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ n / ((t + 1).factorial : ℝ) := by
          intro t ht1 htk
          have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
          have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have htf_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
          -- `log(((t+1)/t)^n) = n * (-log(1 - 1/(t+1))) ≥ n / (t + 1) ≥ n / k ≥ log n ≥ log(t + 1)`!
          have hlog_step : Real.log ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (((t + 1 : ℕ) : ℝ) / (t : ℝ)) := by
            have hinv : ((t + 1 : ℕ) : ℝ) / (t : ℝ) = (1 - 1 / ((t + 1 : ℕ) : ℝ))⁻¹ := by
              have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; rfl
              rw [hcast]; field_simp [ht_pos.ne', (show (t : ℝ) + 1 ≠ 0 by positivity)]; ring
            have h1 : 1 / ((t + 1 : ℕ) : ℝ) ≤ Real.log (((t + 1 : ℕ) : ℝ) / (t : ℝ)) := by
              rw [hinv, Real.log_inv]
              have hlt1 : 1 / ((t + 1 : ℕ) : ℝ) < 1 := by
                rw [div_lt_one ht1_pos]; exact_mod_cast (show 1 < t + 1 by omega)
              linarith only [log_one_sub_le hlt1]
            have h2 : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / ((t + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left hn_pos.le ht1_pos (by exact_mod_cast htk)
            have h3 : Real.log ((t + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
              Real.log_le_log ht1_pos (by exact_mod_cast (le_trans htk hkn))
            have h4 := mul_le_mul_of_nonneg_left h1 hn_pos.le
            rw [mul_one_div] at h4
            linarith only [h3, hn_div_k_ge_log, h2, h4]
          have hpow_ge : ((t + 1 : ℕ) : ℝ) ≤ (((t + 1 : ℕ) : ℝ) / (t : ℝ)) ^ n := by
            have h1 := Real.exp_le_exp.mpr hlog_step
            rwa [Real.exp_log ht1_pos, ← Real.log_pow, Real.exp_log (pow_pos (div_pos ht1_pos ht_pos) n)] at h1
          have hstep : (t : ℝ) ^ n * ((t + 1 : ℕ) : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ n := by
            rw [div_pow, le_div_iff₀ (pow_pos ht_pos n)] at hpow_ge
            linarith only [hpow_ge, mul_comm ((t + 1 : ℕ) : ℝ) ((t : ℝ) ^ n)]
          rw [Nat.factorial_succ, Nat.cast_mul, div_le_div_iff₀ htf_pos (mul_pos ht1_pos htf_pos)]
          nlinarith only [hstep, htf_pos]
        -- Chain `hstep_all` from `j` to `k`:
        suffices ∀ m' : ℕ, j ≤ m' → m' ≤ k → (j : ℝ) ^ n / (j.factorial : ℝ) ≤ (m' : ℝ) ^ n / (m'.factorial : ℝ) from
          this k hjk le_rfl
        intro m' hjm hm'k
        induction m', hjm using Nat.le_induction with
        | base => exact le_rfl
        | succ t hjt ih => exact le_trans (ih (by omega)) (hstep_all t (by omega) hm'k)
      have hP_E_sum : gnmProb n m E
          ≤ (k : ℝ) * ((k : ℝ) ^ n / (k.factorial : ℝ))
            * ((((N - (F_bal + d_exc)).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
        -- Union bound over `j ∈ Finset.Icc 1 k`:
        have hsub : gnmProb n m E ≤ ∑ j ∈ Finset.Icc 1 k, gnmProb n m (fun G => ∃ τ : Fin n → Fin j,
            Function.Surjective τ ∧ isProperMap G τ ∧ F_bal + d_exc ≤ (monoEdges τ).card) := by
          unfold gnmProb
          rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hset : (graphsWithEdges n m).filter E ⊆ (Finset.Icc 1 k).biUnion (fun j =>
              (graphsWithEdges n m).filter (fun G => ∃ τ : Fin n → Fin j,
                Function.Surjective τ ∧ isProperMap G τ ∧ F_bal + d_exc ≤ (monoEdges τ).card)) := by
            intro G hG
            obtain ⟨hGm, hGE⟩ := Finset.mem_filter.mp hG
            obtain ⟨j, hj, hGj⟩ := hE_union G hGE
            exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hGm, hGj⟩⟩
          have hnat : ((graphsWithEdges n m).filter E).card ≤ ∑ j ∈ Finset.Icc 1 k,
              ((graphsWithEdges n m).filter (fun G => ∃ τ : Fin n → Fin j,
                Function.Surjective τ ∧ isProperMap G τ ∧ F_bal + d_exc ≤ (monoEdges τ).card)).card :=
            le_trans (Finset.card_le_card hset) Finset.card_biUnion_le
          have hcast : (((graphsWithEdges n m).filter E).card : ℝ)
              ≤ ∑ j ∈ Finset.Icc 1 k,
                  (((graphsWithEdges n m).filter (fun G => ∃ τ : Fin n → Fin j,
                    Function.Surjective τ ∧ isProperMap G τ ∧ F_bal + d_exc ≤ (monoEdges τ).card)).card : ℝ) := by
            exact_mod_cast hnat
          refine le_trans (le_of_eq (by congr 2; ext G; simp)) (le_trans hcast (le_of_eq ?_))
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 2; ext G; simp
        refine le_trans hsub ?_
        have hstep_le : ∀ j ∈ Finset.Icc 1 k,
            (j : ℝ) ^ n / (j.factorial : ℝ) ≤ (k : ℝ) ^ n / (k.factorial : ℝ) := hpow_fac_mono
        refine le_trans (Finset.sum_le_sum fun j hj => le_trans (hEj_le j hj)
          (mul_le_mul_of_nonneg_right (hstep_le j hj) (by positivity))) ?_
        rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]; ring_nf; rfl
      -- Now rewrite in terms of `Z_eq_gnm n m k` and take `log`!
      have hZ_eq_pos_and_div := Z_all_div_Z_eq_gnm_bounds hε0 hε2 hn hk1 hkn hm1 hm_lt hlogn hn001 hlog2 hpm_lo hpm_hi hqs_k
      dsimp only at hZ_eq_pos_and_div
      obtain ⟨hZeq_pos, hZall_pos, hqeff_pos, hdiv_lo, _⟩ := hZ_eq_pos_and_div
      -- Exact formula `Z_eq_gnm n m k = (|eq| / k!) * (C(N - F_bal, m) / C(N, m))`:
      have hZeq_formula : Z_eq_gnm n m k
          = (((equitableColorings n k).card : ℝ) / (k.factorial : ℝ))
            * ((((N - F_bal).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
        rw [Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hk1]
        have hchN_pos : (0 : ℝ) < ((N.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le)
        ring
      have hF_dm_le : d_exc + m ≤ N - F_bal := by
        have hF_half : 2 * F_bal ≤ N := equitableMonoPairs_le_half_choose_two (by omega) (by omega)
        have hd_le : d_exc ≤ n := by
          have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) / 4 by positivity)
          exact_mod_cast (show (d_exc : ℝ) ≤ (n : ℝ) by linarith only [this, (show (10000 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)])
        have hm_le4 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
        have hm_nat : 4 * m ≤ N := by exact_mod_cast (show 4 * (m : ℝ) ≤ (N : ℝ) by linarith only [hm_le4])
        have hn_le_N8 : 8 * n ≤ N := by
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          exact_mod_cast (show 8 * (n : ℝ) ≤ (N : ℝ) by nlinarith only [hN_ge, hnR])
        omega
      have hch_F_pos : (0 : ℝ) < (((N - F_bal).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hchN_pos : (0 : ℝ) < ((N.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le)
      have hcard_eq_pos : (0 : ℝ) < ((equitableColorings n k).card : ℝ) := by
        by_contra hle; push Not at hle
        have h0 : ((equitableColorings n k).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        rw [h0, zero_div, zero_mul] at hZeq_formula; linarith only [hZeq_pos, hZeq_formula]
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hfactor : (k : ℝ) * ((k : ℝ) ^ n / (k.factorial : ℝ))
            * ((((N - (F_bal + d_exc)).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
          = (k : ℝ) * ((k : ℝ) ^ n / ((equitableColorings n k).card : ℝ))
            * ((((N - F_bal - d_exc).choose m : ℕ) : ℝ) / (((N - F_bal).choose m : ℕ) : ℝ))
            * Z_eq_gnm n m k := by
        rw [hZeq_formula, show N - (F_bal + d_exc) = N - F_bal - d_exc by omega]
        field_simp [hfac_pos.ne', hcard_eq_pos.ne', hch_F_pos.ne', hchN_pos.ne']
      rw [hfactor] at hP_E_sum
      have hstep_exp := choose_sub_div_choose_le_exp (N := N) (A := N - F_bal) (d := d_exc) (m := m)
        (Nat.sub_le _ _) (by omega) hF_dm_le
      have hstep_exp2 : Real.exp (-(d_exc : ℝ) * p_m) ≤ Real.exp (-((n : ℝ) / 4) * p_m) := by
        apply Real.exp_le_exp.mpr
        have hd_ge : (n : ℝ) / 4 ≤ (d_exc : ℝ) := Nat.le_ceil _
        nlinarith only [hd_ge, hpm_pos]
      have hstep_comb : (((N - F_bal - d_exc).choose m : ℕ) : ℝ) / (((N - F_bal).choose m : ℕ) : ℝ)
          ≤ Real.exp (-((n : ℝ) / 4) * p_m) := le_trans hstep_exp hstep_exp2
      -- Bound `log(Z_all_gnm n m k)` via `Z_all_gnm_multistep_upper` from `K - 1` to `K + 1` (`d = 2`):
      have hms := Z_all_gnm_multistep_upper (n := n) (M := m) (k := K - 1) (d := 2)
        hn (by omega) (by omega) (by omega) hm1 hm_lt hlogn12 hn001 hpm_lo hpm_hi3 hqs_Km1
      rw [show K - 1 + 2 = k by omega] at hms
      have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
      have hK_spec := K_gnm_spec (n := n) (m := m) (η := 1 / ω n) (by omega) hm_le hη1
      have hZ_Km1_lt : Z_all_gnm n m (K - 1) < 1 := lt_of_lt_of_le (hK_spec.2.2.2 (K - 1) (by omega) (by omega)) hη1
      have hlog_Zall : Real.log (Z_all_gnm n m k)
          ≤ 3 * ((n : ℝ) / (K : ℝ)) * Real.log (K : ℝ) + 3 * Real.log (n : ℝ) := by
        have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_Km1_pos : (0 : ℝ) < Real.log ((K - 1 : ℕ) : ℝ) := by
          have : (2 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ K - 1 by omega)
          exact Real.log_pos (by linarith only [this])
        have hlog_Km1_le : Real.log ((K - 1 : ℕ) : ℝ) ≤ Real.log (K : ℝ) :=
          Real.log_le_log hKm1_pos (by exact_mod_cast (show K - 1 ≤ K by omega))
        have hKm1_ge : (9 / 10 : ℝ) * (K : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
          have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ K by omega), Nat.cast_one]
          linarith only [hcast, hK_ge_100]
        have hlog_ZKm1_neg : Real.log (Z_all_gnm n m (K - 1)) ≤ 0 := Real.log_nonpos hms.1.le hZ_Km1_lt.le
        rw [Real.log_div hms.2.1.ne' hms.1.ne'] at hms
        have h20 : 20 / Real.log ((K - 1 : ℕ) : ℝ) ≤ 1 / 10 := by
          have h1 : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((K - 1 : ℕ) : ℝ) := by
            have ha : Real.log (K : ℝ) - Real.log ((K - 1 : ℕ) : ℝ) ≤ 1 := by
              rw [← Real.log_div hK_pos.ne' hKm1_pos.ne']
              have hle := Real.log_le_sub_one_of_pos (div_pos hK_pos hKm1_pos)
              have h2 : (K : ℝ) / ((K - 1 : ℕ) : ℝ) ≤ 2 := by rw [div_le_iff₀ hKm1_pos]; linarith only [hKm1_ge, hK_pos]
              linarith only [hle, h2]
            linarith only [ha, hlogK_ge, hlogn12]
          rw [div_le_iff₀ hlog_Km1_pos]; linarith only [h1, hlogn12]
        have hrat_nK : (n : ℝ) / ((K - 1 : ℕ) : ℝ) ≤ (10 / 9 : ℝ) * ((n : ℝ) / (K : ℝ)) := by
          rw [div_le_iff₀ hKm1_pos]
          have : (10 / 9 : ℝ) * ((n : ℝ) / (K : ℝ)) * ((K - 1 : ℕ) : ℝ) ≥ (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left hKm1_ge (show 0 ≤ (10 / 9 : ℝ) * ((n : ℝ) / (K : ℝ)) by positivity)
            have hrw : (10 / 9 : ℝ) * ((n : ℝ) / (K : ℝ)) * ((9 / 10 : ℝ) * (K : ℝ)) = (n : ℝ) := by field_simp [hK_pos.ne']
            linarith only [this, hrw]
          exact this
        have hcoef : (2 : ℝ) * (1 + 20 / Real.log ((K - 1 : ℕ) : ℝ)) * ((n : ℝ) / ((K - 1 : ℕ) : ℝ)) * Real.log ((K - 1 : ℕ) : ℝ)
            ≤ 3 * ((n : ℝ) / (K : ℝ)) * Real.log (K : ℝ) := by
          have ha : (2 : ℝ) * (1 + 20 / Real.log ((K - 1 : ℕ) : ℝ)) * ((n : ℝ) / ((K - 1 : ℕ) : ℝ))
              ≤ (2 : ℝ) * (11 / 10 : ℝ) * ((10 / 9 : ℝ) * ((n : ℝ) / (K : ℝ))) := by
            have h1 : (2 : ℝ) * (1 + 20 / Real.log ((K - 1 : ℕ) : ℝ)) ≤ 2 * (11 / 10 : ℝ) := by linarith only [h20]
            exact mul_le_mul h1 hrat_nK (by positivity) (by positivity)
          have hb := mul_le_mul ha hlog_Km1_le hlog_Km1_pos.le (by positivity)
          have hc : (2 : ℝ) * (11 / 10 : ℝ) * ((10 / 9 : ℝ) * ((n : ℝ) / (K : ℝ))) * Real.log (K : ℝ)
              ≤ 3 * ((n : ℝ) / (K : ℝ)) * Real.log (K : ℝ) := by
            have : (0 : ℝ) ≤ ((n : ℝ) / (K : ℝ)) * Real.log (K : ℝ) := by positivity
            nlinarith only [this]
          exact le_trans hb hc
        linarith only [hms.2.2, hlog_ZKm1_neg, hcoef]
      -- Combine all log terms and finish!
      have hlog_comb : Real.log ((k : ℝ) * ((k : ℝ) ^ n / ((equitableColorings n k).card : ℝ))
            * Real.exp (-((n : ℝ) / 4) * p_m) * Z_eq_gnm n m k)
          ≤ -(1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ) := by
        rw [Real.log_mul (by positivity) hZeq_pos.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul hk_pos.ne' (div_pos (pow_pos hk_pos n) hcard_eq_pos).ne', Real.log_exp]
        have hst_card := log_k_pow_div_card_equitable_le hk1 hkn
        rw [Real.log_div hZall_pos.ne' hZeq_pos.ne'] at hdiv_lo
        -- Combine `(k/2) log(2π(s₀+1)) - (k/2) log(1/q_eff) = (k/2) log(2π(s₀+1) q_eff)`:
        set q_eff : ℝ := -Real.log (1 - (m : ℝ) / ((N - F_bal : ℕ) : ℝ))
        have hqeff_le : q_eff ≤ 4 * q_m := by
          have hF_half : 2 * F_bal ≤ N := equitableMonoPairs_le_half_choose_two (by omega) (by omega)
          have hNF_ge : (N : ℝ) / 2 ≤ ((N - F_bal : ℕ) : ℝ) := by
            have h1 : (N : ℝ) - (F_bal : ℝ) = ((N - F_bal : ℕ) : ℝ) := (Nat.cast_sub (by omega)).symm
            have h2 : 2 * (F_bal : ℝ) ≤ (N : ℝ) := by exact_mod_cast hF_half
            linarith only [h1, h2]
          have hpeff_le : (m : ℝ) / ((N - F_bal : ℕ) : ℝ) ≤ 2 * p_m := by
            have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by linarith only [hNF_ge, hN_pos]) hNF_ge
            linarith only [h1, show (m : ℝ) / ((N : ℝ) / 2) = 2 * p_m by dsimp only [p_m]; ring]
          have hpeff_half : (m : ℝ) / ((N - F_bal : ℕ) : ℝ) ≤ 1 / 2 := by linarith only [hpeff_le, hpm_14]
          have h1 := le_log_one_sub_quad (by positivity) hpeff_half
          have h2 : ((m : ℝ) / ((N - F_bal : ℕ) : ℝ)) ^ 2 ≤ (m : ℝ) / ((N - F_bal : ℕ) : ℝ) := by
            nlinarith only [hpeff_half, show (0 : ℝ) ≤ (m : ℝ) / ((N - F_bal : ℕ) : ℝ) by positivity]
          have h3 : q_eff ≤ 2 * ((m : ℝ) / ((N - F_bal : ℕ) : ℝ)) := by dsimp only [q_eff]; linarith only [h1, h2]
          linarith only [h3, hpeff_le, hqm_ge]
        have hs0_le : ((n / k + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / (k : ℝ)) := by
          have h1 : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
            rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
          have h2 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr (by exact_mod_cast hkn)
          push_cast; linarith only [h1, h2]
        have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
          have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_n13; rwa [Real.log_rpow hn_pos] at h
        have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn12]
        have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
        have hprod_le : 2 * Real.pi * ((n / k + 1 : ℕ) : ℝ) * q_eff ≤ 200 * Real.log (k : ℝ) := by
          have hqm_nk : q_m * ((n : ℝ) / (k : ℝ)) ≤ 3 * Real.log (k : ℝ) := by
            linarith only [(abs_le.mp hqs_k).2, hlogk_ge, hlogn12]
          have h1 : ((n / k + 1 : ℕ) : ℝ) * q_eff ≤ 8 * (q_m * ((n : ℝ) / (k : ℝ))) := by
            have := mul_le_mul hs0_le hqeff_le hqeff_pos.le (by positivity)
            linarith only [this, show 2 * ((n : ℝ) / (k : ℝ)) * (4 * q_m) = 8 * (q_m * ((n : ℝ) / (k : ℝ))) by ring]
          have hpi : Real.pi < 4 := Real.pi_lt_four
          nlinarith only [h1, hqm_nk, hpi, hlogk_pos, show (0 : ℝ) ≤ ((n / k + 1 : ℕ) : ℝ) * q_eff by positivity]
        have hlog_prod_le : Real.log (2 * Real.pi * ((n / k + 1 : ℕ) : ℝ)) - Real.log (1 / q_eff)
            ≤ (1 / 20 : ℝ) * Real.log (k : ℝ) := by
          rw [one_div, Real.log_inv, sub_neg_eq_add, ← Real.log_mul (by have := Real.pi_pos; positivity) hqeff_pos.ne']
          have h1 := Real.log_le_log (by have := Real.pi_pos; positivity) hprod_le
          have h2 : Real.log (200 * Real.log (k : ℝ)) ≤ (1 / 20 : ℝ) * Real.log (k : ℝ) := by
            have ha := Real.log_le_sub_one_of_pos (show 0 < (200 * Real.log (k : ℝ)) / (Real.log (k : ℝ)) ^ (1 / 20 : ℝ) by positivity)
            -- Even simpler: `log(200 x) ≤ (1/20) x` for `x ≥ 10^10` via `200 x ≤ exp(x / 20)` using quadratic Taylor!
            rw [Real.log_le_iff_le_exp (by positivity)]
            have hx : (10 : ℝ) ^ 11 ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn12]
            have hts := Real.sum_le_exp_of_nonneg (show 0 ≤ (1 / 20 : ℝ) * Real.log (k : ℝ) by positivity) 3
            simp [Finset.sum_range_succ] at hts
            nlinarith only [hts, hx]
          exact le_trans h1 h2
        -- Edge penalty `-((n/4) * p_m) ≤ -(4 / 10) * k * log k`:
        have hpen : -((n : ℝ) / 4) * p_m ≤ -(4 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) := by
          have hqm_lo_k : (19 / 10 : ℝ) * Real.log (k : ℝ) ≤ q_m * ((n : ℝ) / (k : ℝ)) := by
            linarith only [(abs_le.mp hqs_k).1, hlogk_ge, hlogn12]
          have hpm_ge_qm : (9 / 10 : ℝ) * q_m ≤ p_m := by
            have h1 := le_log_one_sub_quad hpm_pos.le (by linarith only [hpm_14])
            have h2 : p_m ^ 2 ≤ (1 / 10 : ℝ) * p_m := by
              have hpm_sm : p_m ≤ 1 / 10 := le_trans hpm_hi3 (by rw [div_le_iff₀ hlogn_pos]; linarith only [hlogn12])
              nlinarith only [hpm_pos, hpm_sm]
            have h3 : q_m ≤ (11 / 10 : ℝ) * p_m := by dsimp only [q_m]; linarith only [h1, h2]
            linarith only [h3, hpm_pos]
          have h1 : (9 / 10 : ℝ) * (19 / 10 : ℝ) * Real.log (k : ℝ) ≤ p_m * ((n : ℝ) / (k : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hpm_ge_qm (div_nonneg hn_pos.le hk_pos.le)
            nlinarith only [this, hqm_lo_k]
          have h2 := mul_le_mul_of_nonneg_left h1 hk_pos.le
          have hrw : (k : ℝ) * (p_m * ((n : ℝ) / (k : ℝ))) = (n : ℝ) * p_m := by field_simp [hk_pos.ne']
          rw [hrw] at h2
          nlinarith only [h2, hk_pos, hlogk_pos]
        -- Multi-step term `3 * (n / K) * log K ≤ (1 / 20) * k * log k` since `K ≥ (1/12) ω_p √n`:
        have hms_sm : 3 * ((n : ℝ) / (K : ℝ)) * Real.log (K : ℝ) ≤ (1 / 20 : ℝ) * (k : ℝ) * Real.log (k : ℝ) := by
          have hK2 : (144 : ℝ) * (n : ℝ) ≤ (K : ℝ) ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) hK_ge_n12 2
            rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le] at h1
            have h2 : (144 : ℝ) ≤ ((1 / 12 : ℝ) ^ 2 * (ω_p n) ^ 2) := by nlinarith only [hωp1000]
            nlinarith only [h1, h2, hn_pos]
          have h1 : (n : ℝ) / (K : ℝ) ≤ (K : ℝ) / 144 := by
            rw [div_le_div_iff₀ hK_pos (by norm_num)]; linarith only [hK2]
          have hK_le_k : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show K ≤ k by omega)
          have hlogK_le_k : Real.log (K : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hK_pos hK_le_k
          have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)) hlogK_le_k hlogK_pos.le (by positivity)
          nlinarith only [h2, hK_le_k, hlogk_pos]
        -- Small lower-order terms `log k + 7 k + log(10^6 n) + 3 log n ≤ (1 / 20) k log k`:
        have hsmall : Real.log (k : ℝ) + 7 * (k : ℝ) + Real.log ((10 : ℝ) ^ 6 * (n : ℝ)) + 3 * Real.log (n : ℝ)
            ≤ (1 / 20 : ℝ) * (k : ℝ) * Real.log (k : ℝ) := by
          have hlog10 : Real.log ((10 : ℝ) ^ 6 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
            rw [Real.log_mul (by positivity) hn_pos.ne']
            have : Real.log ((10 : ℝ) ^ 6) ≤ (10 : ℝ) ^ 6 := by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ 6)]
            linarith only [this, hlogn12]
          have hlogn_le_k : Real.log (n : ℝ) ≤ (k : ℝ) := by
            have ha : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlogn12]
            exact le_trans ha (le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)) hk_n13)
          have hlogk_big : (10 : ℝ) ^ 11 ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn12]
          have hk100 : (100 : ℝ) ≤ (k : ℝ) := by push_cast [k]; linarith only [hK_ge_100]
          have hsum_le : Real.log (k : ℝ) + 7 * (k : ℝ) + Real.log ((10 : ℝ) ^ 6 * (n : ℝ)) + 3 * Real.log (n : ℝ)
              ≤ 13 * (k : ℝ) := by linarith only [hlogk_le, hlog10, hlogn_le_k]
          have h13 : (13 : ℝ) ≤ (1 / 20 : ℝ) * Real.log (k : ℝ) := by linarith only [hlogk_big]
          have hmul13 := mul_le_mul_of_nonneg_right h13 hk_pos.le
          rw [show ((1 / 20 : ℝ) * Real.log (k : ℝ)) * (k : ℝ) = (1 / 20 : ℝ) * (k : ℝ) * Real.log (k : ℝ) by ring] at hmul13
          exact le_trans hsum_le hmul13
        have hhalf_prod := mul_le_mul_of_nonneg_left hlog_prod_le (show 0 ≤ (k : ℝ) / 2 by positivity)
        have hsum_k : 3 * (k : ℝ) + 4 * (k : ℝ) = 7 * (k : ℝ) := by ring
        have hdiv_lo' : ((k : ℝ) / 2) * Real.log (1 / q_eff) - 4 * (k : ℝ) - Real.log ((10 : ℝ) ^ 6 * (n : ℝ))
            ≤ Real.log (Z_all_gnm n m k) - Real.log (Z_eq_gnm n m k) := hdiv_lo
        have hkl_pos : 0 ≤ (k : ℝ) * Real.log (k : ℝ) := by positivity
        linarith only [hst_card, hdiv_lo', hlog_Zall, hhalf_prod, hpen, hms_sm, hsmall, hsum_k, hkl_pos,
          show ((k : ℝ) / 2) * (Real.log (2 * Real.pi * ((n / k + 1 : ℕ) : ℝ)) - Real.log (1 / q_eff))
            = ((k : ℝ) / 2) * Real.log (2 * Real.pi * ((n / k + 1 : ℕ) : ℝ)) - ((k : ℝ) / 2) * Real.log (1 / q_eff) by ring,
          show ((k : ℝ) / 2) * ((1 / 20 : ℝ) * Real.log (k : ℝ)) = (1 / 40 : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) by ring,
          show -(4 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) = -(4 / 10 : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) by ring,
          show (1 / 20 : ℝ) * (k : ℝ) * Real.log (k : ℝ) = (1 / 20 : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) by ring,
          show -(1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ) = -(1 / 4 : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) by ring]
      have hprod_le : (k : ℝ) * ((k : ℝ) ^ n / ((equitableColorings n k).card : ℝ))
            * ((((N - F_bal - d_exc).choose m : ℕ) : ℝ) / (((N - F_bal).choose m : ℕ) : ℝ)) * Z_eq_gnm n m k
          ≤ (k : ℝ) * ((k : ℝ) ^ n / ((equitableColorings n k).card : ℝ))
            * Real.exp (-((n : ℝ) / 4) * p_m) * Z_eq_gnm n m k := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_comb (by positivity)) hZeq_pos.le
      exact le_trans (le_trans hP_E_sum hprod_le) ((Real.log_le_iff_le_exp (by positivity)).mp hlog_comb)
    -- STEP 3: Variational lower bound `tvDist ≥ P_unif(E) - P_null(E) ≥ 1 - 32 / k - exp(-(1/4) k log k) > 1 - η`!
    have hsumP := sum_plantedUnifGnmWeight (n := n) (M := m) hk1
    have hsumN := sum_gnmUnifWeight hm_le
    have htv_le1 : tvDist (plantedUnifGnmWeight n m k) (gnmUnifWeight n m) ≤ 1 :=
      tvDist_le_one_of_prob _ _
        (fun G => mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => by
          split_ifs
          · unfold plantedKernelGnm; split_ifs <;> positivity
          · positivity
          · positivity))
        (fun G => by unfold gnmUnifWeight; split_ifs <;> positivity) hsumP hsumN
    have hN_E : ∑ G ∈ Finset.univ.filter E, gnmUnifWeight n m G = gnmProb n m E := by
      unfold gnmUnifWeight gnmProb
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter E).filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = m)
          = (graphsWithEdges n m).filter E := by ext G; simp [graphsWithEdges, and_comm]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      congr 3; ext G; simp
    have hdiff := tvDist_ge_event_diff (plantedUnifGnmWeight n m k) (gnmUnifWeight n m) hsumP hsumN E
    have hab : (∑ G ∈ Finset.univ.filter E, plantedUnifGnmWeight n m k G) - gnmProb n m E
        ≤ tvDist (plantedUnifGnmWeight n m k) (gnmUnifWeight n m) := by
      have h1 := (abs_le.mp hdiff).2
      have hP_dec : ∑ G ∈ @Finset.filter _ E (fun _ => Classical.propDecidable _) Finset.univ, plantedUnifGnmWeight n m k G
          = ∑ G ∈ Finset.univ.filter E, plantedUnifGnmWeight n m k G := by
        congr 1; exact Finset.filter_congr_decidable _ _ _
      have hN_dec : ∑ G ∈ @Finset.filter _ E (fun _ => Classical.propDecidable _) Finset.univ, gnmUnifWeight n m G
          = gnmProb n m E := by
        rw [← hN_E]; congr 1; exact Finset.filter_congr_decidable _ _ _
      rw [hP_dec, hN_dec] at h1; exact h1
    have h32k : 32 / (k : ℝ) < η / 2 := by
      have hk_big : 1000 / η ≤ (k : ℝ) := by
        have h1 : Real.log (n : ℝ) ≤ (k : ℝ) := by
          have ha : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2, hlogn12]
          exact le_trans ha (le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)) hk_n13)
        exact le_trans hlog_η h1
      rw [div_lt_iff₀ hk_pos]
      have := (div_le_iff₀ hη).mp hk_big; nlinarith only [this, hη]
    have hexp_sm : Real.exp (-(1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ)) < η / 2 := by
      have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_n13; rwa [Real.log_rpow hn_pos] at h
      have hk100 : (100 : ℝ) ≤ (k : ℝ) := by push_cast [k]; linarith only [hK_ge_100]
      have hstrict : 4 / η ≤ (1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ) := by
        have h1 : 4 / η ≤ Real.log (n : ℝ) := by
          have hpos : 0 < 1 / η := by positivity
          linarith only [hlog_η, show 4 / η ≤ 1000 / η by nlinarith only [hpos, show 4 / η = 4 * (1 / η) by ring, show 1000 / η = 1000 * (1 / η) by ring]]
        nlinarith only [hlogk_ge, h1, hk100, hlogn12]
      have hpos_arg : 0 < (1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ) := lt_of_lt_of_le (by positivity) hstrict
      have h2 : Real.exp (-(1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ)) ≤ 1 / ((1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ)) := by
        rw [show -(1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ) = -((1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ)) by ring,
          Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le hpos_arg (by linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ))])
      have h4 : 1 / ((1 / 4 : ℝ) * (k : ℝ) * Real.log (k : ℝ)) < η / 2 := by
        rw [div_lt_iff₀ hpos_arg]
        have := (div_le_iff₀ hη).mp hstrict; nlinarith only [this, hη]
      exact lt_of_le_of_lt h2 h4
    dsimp only
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htv_le1), neg_sub]
    linarith only [hab, hP_unif_E, hP_null_E, h32k, hexp_sm]
  exact Filter.eventually_atTop.mp hall

/-! ### Part 5: `G(n, p)` Naive Planting Failure vs. Edge-Density-Matched Quiet Planting -/

/-- Exact Binomial Chebyshev inequality on `Finset.range (N' + 1)`:
for any `N' : ℕ`, `p' ∈ [0, 1]`, and `t > 0`,
`∑_{M : t ≤ |M - p' N'|} C(N', M) p'^M (1 - p')^{N' - M} ≤ p' (1 - p') N' / t²`. -/
theorem bin_chebyshev_ge {N' : ℕ} {p' t : ℝ} (hp0 : 0 ≤ p') (hp1 : p' ≤ 1) (ht : 0 < t) :
    ∑ M ∈ Finset.range (N' + 1),
        (if t ≤ |(M : ℝ) - p' * (N' : ℝ)| then
          ((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M)
        else 0)
      ≤ p' * (1 - p') * (N' : ℝ) / t ^ 2 := by
  -- Exact sum = 1, first moment = p' N', second falling moment = N'(N' - 1) p'²:
  have hsum0 : ∑ M ∈ Finset.range (N' + 1), ((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M) = 1 := by
    have h := add_pow p' (1 - p') N'
    rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun M _ => by ring).trans h.symm
  have hsum1 : ∑ M ∈ Finset.range (N' + 1),
        (M : ℝ) * (((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M))
      = p' * (N' : ℝ) := by
    cases N' with
    | zero => simp
    | succ N₁ =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ j ∈ Finset.range (N₁ + 1),
          ((j + 1 : ℕ) : ℝ) * ((((N₁ + 1).choose (j + 1) : ℕ) : ℝ) * p' ^ (j + 1) * (1 - p') ^ (N₁ + 1 - (j + 1)))
            = p' * ((N₁ + 1 : ℕ) : ℝ) * (((N₁.choose j : ℕ) : ℝ) * p' ^ j * (1 - p') ^ (N₁ - j)) := by
        intro j _
        have hch : (j + 1) * (N₁ + 1).choose (j + 1) = (N₁ + 1) * N₁.choose j := by
          have := Nat.add_one_mul_choose_eq N₁ j; linarith
        have hchR : ((j + 1 : ℕ) : ℝ) * (((N₁ + 1).choose (j + 1) : ℕ) : ℝ)
            = ((N₁ + 1 : ℕ) : ℝ) * ((N₁.choose j : ℕ) : ℝ) := by exact_mod_cast hch
        rw [Nat.succ_sub_succ_eq_sub, pow_succ]
        calc ((j + 1 : ℕ) : ℝ) * ((((N₁ + 1).choose (j + 1) : ℕ) : ℝ) * (p' ^ j * p') * (1 - p') ^ (N₁ - j))
            = (((j + 1 : ℕ) : ℝ) * (((N₁ + 1).choose (j + 1) : ℕ) : ℝ)) * (p' ^ j * p' * (1 - p') ^ (N₁ - j)) := by ring
          _ = (((N₁ + 1 : ℕ) : ℝ) * ((N₁.choose j : ℕ) : ℝ)) * (p' ^ j * p' * (1 - p') ^ (N₁ - j)) := by rw [hchR]
          _ = p' * ((N₁ + 1 : ℕ) : ℝ) * (((N₁.choose j : ℕ) : ℝ) * p' ^ j * (1 - p') ^ (N₁ - j)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have h0 : ∑ j ∈ Finset.range (N₁ + 1), ((N₁.choose j : ℕ) : ℝ) * p' ^ j * (1 - p') ^ (N₁ - j) = 1 := by
        have h := add_pow p' (1 - p') N₁; rw [add_sub_cancel, one_pow] at h
        exact (Finset.sum_congr rfl fun j _ => by ring).trans h.symm
      rw [h0, mul_one]
  have hsum2 : ∑ M ∈ Finset.range (N' + 1),
        (M : ℝ) * ((M : ℝ) - 1) * (((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M))
      = (N' : ℝ) * ((N' : ℝ) - 1) * p' ^ 2 := by
    cases N' with
    | zero => simp
    | succ N₁ =>
      cases N₁ with
      | zero => simp [Finset.sum_range_succ]
      | succ N₂ =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have h10 : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) = 0 := by norm_num
        rw [show ((0 + 1 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num, h10, zero_mul, add_zero]
        have hterm : ∀ j ∈ Finset.range (N₂ + 1),
            ((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1)
              * ((((N₂ + 1 + 1).choose (j + 1 + 1) : ℕ) : ℝ) * p' ^ (j + 1 + 1) * (1 - p') ^ (N₂ + 1 + 1 - (j + 1 + 1)))
            = ((N₂ + 1 + 1 : ℕ) : ℝ) * (((N₂ + 1 + 1 : ℕ) : ℝ) - 1) * p' ^ 2
              * (((N₂.choose j : ℕ) : ℝ) * p' ^ j * (1 - p') ^ (N₂ - j)) := by
          intro j _
          have hch1 : (j + 2) * (N₂ + 2).choose (j + 2) = (N₂ + 2) * (N₂ + 1).choose (j + 1) := by
            have := Nat.add_one_mul_choose_eq (N₂ + 1) (j + 1); linarith
          have hch2 : (j + 1) * (N₂ + 1).choose (j + 1) = (N₂ + 1) * N₂.choose j := by
            have := Nat.add_one_mul_choose_eq N₂ j; linarith
          have hch : (j + 2) * (j + 1) * (N₂ + 2).choose (j + 2) = (N₂ + 2) * (N₂ + 1) * N₂.choose j := by
            calc (j + 2) * (j + 1) * (N₂ + 2).choose (j + 2)
                = (j + 1) * ((j + 2) * (N₂ + 2).choose (j + 2)) := by ring
              _ = (j + 1) * ((N₂ + 2) * (N₂ + 1).choose (j + 1)) := by rw [hch1]
              _ = (N₂ + 2) * ((j + 1) * (N₂ + 1).choose (j + 1)) := by ring
              _ = (N₂ + 2) * ((N₂ + 1) * N₂.choose j) := by rw [hch2]
              _ = (N₂ + 2) * (N₂ + 1) * N₂.choose j := by ring
          have hchR : ((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1)
                * (((N₂ + 1 + 1).choose (j + 1 + 1) : ℕ) : ℝ)
              = ((N₂ + 1 + 1 : ℕ) : ℝ) * (((N₂ + 1 + 1 : ℕ) : ℝ) - 1) * ((N₂.choose j : ℕ) : ℝ) := by
            have h1 : (((j + 1 + 1 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
            have h2 : (((N₂ + 1 + 1 : ℕ) : ℝ) - 1) = ((N₂ + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [h1, h2]; exact_mod_cast hch
          rw [show N₂ + 1 + 1 - (j + 1 + 1) = N₂ - j by omega, show p' ^ (j + 1 + 1) = p' ^ 2 * p' ^ j by ring]
          calc ((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1)
                * ((((N₂ + 1 + 1).choose (j + 1 + 1) : ℕ) : ℝ) * (p' ^ 2 * p' ^ j) * (1 - p') ^ (N₂ - j))
              = (((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1) * (((N₂ + 1 + 1).choose (j + 1 + 1) : ℕ) : ℝ))
                * (p' ^ 2 * p' ^ j * (1 - p') ^ (N₂ - j)) := by ring
            _ = (((N₂ + 1 + 1 : ℕ) : ℝ) * (((N₂ + 1 + 1 : ℕ) : ℝ) - 1) * ((N₂.choose j : ℕ) : ℝ))
                * (p' ^ 2 * p' ^ j * (1 - p') ^ (N₂ - j)) := by rw [hchR]
            _ = ((N₂ + 1 + 1 : ℕ) : ℝ) * (((N₂ + 1 + 1 : ℕ) : ℝ) - 1) * p' ^ 2
                * (((N₂.choose j : ℕ) : ℝ) * p' ^ j * (1 - p') ^ (N₂ - j)) := by ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have h0 : ∑ j ∈ Finset.range (N₂ + 1), ((N₂.choose j : ℕ) : ℝ) * p' ^ j * (1 - p') ^ (N₂ - j) = 1 := by
          have h := add_pow p' (1 - p') N₂; rw [add_sub_cancel, one_pow] at h
          exact (Finset.sum_congr rfl fun j _ => by ring).trans h.symm
        rw [h0, mul_one]
  -- Exact variance identity:
  have hvar : ∑ M ∈ Finset.range (N' + 1),
        ((M : ℝ) - p' * (N' : ℝ)) ^ 2 * (((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M))
      = p' * (1 - p') * (N' : ℝ) := by
    have hpt : ∀ M : ℕ, ((M : ℝ) - p' * (N' : ℝ)) ^ 2 * (((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M))
        = (M : ℝ) * ((M : ℝ) - 1) * (((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M))
          + (1 - 2 * p' * (N' : ℝ)) * ((M : ℝ) * (((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M)))
          + (p' * (N' : ℝ)) ^ 2 * (((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M)) := fun M => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum2, hsum1, hsum0]
    ring
  -- Markov on `((M : ℝ) - p' * N')^2`:
  rw [le_div_iff₀ (sq_pos_of_pos ht), ← hvar, Finset.sum_mul]
  refine Finset.sum_le_sum fun M _ => ?_
  have hw_nn : 0 ≤ ((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M) := by
    have : 0 ≤ 1 - p' := by linarith
    positivity
  split_ifs with hM
  · have hsq : t ^ 2 ≤ ((M : ℝ) - p' * (N' : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ ht.le hM 2; rwa [sq_abs] at this
    nlinarith only [hsq, hw_nn]
  · rw [zero_mul]; exact mul_nonneg (sq_nonneg _) hw_nn

/-- **LOCAL CLT BINOMIAL RATIO FOR EDGE-DENSITY-MATCHED PLANTING:**
When `N' = N - F`, `p' = p N / N'` (so `p' N' = p N` identically!), `F ≤ N / 8`, `p ≤ 1 / 4`,
`1 ≤ R`, `|M - p N| ≤ R * σ` (where `σ = √(p (1 - p) N)`), `R * σ ≤ (1 / 8) * p N`, and `20 ≤ σ`:
`|log (Bin(N', p', M) / Bin(N, p, M))| ≤ 60 * R ^ 3 / σ + 4 * R ^ 2 * p * (F / N) + 4 * p * (F / N)`! -/
theorem binomial_ratio_local_clt_close {N F M : ℕ} {p R : ℝ}
    (hN : 200 ≤ N) (hp0 : 0 < p) (hp_14 : p ≤ 1 / 4)
    (hF_N : (F : ℝ) ≤ (N : ℝ) / 8)
    (hR : 1 ≤ R)
    (hσ20 : 20 ≤ Real.sqrt (p * (1 - p) * (N : ℝ)))
    (hdev : |(M : ℝ) - p * (N : ℝ)| ≤ R * Real.sqrt (p * (1 - p) * (N : ℝ)))
    (hR_sm : R * Real.sqrt (p * (1 - p) * (N : ℝ)) ≤ (1 / 8 : ℝ) * (p * (N : ℝ))) :
    let N' := N - F
    let p' : ℝ := p * (N : ℝ) / (N' : ℝ)
    let σ := Real.sqrt (p * (1 - p) * (N : ℝ))
    0 < ((N.choose M : ℕ) : ℝ) * p ^ M * (1 - p) ^ (N - M) ∧
    0 < ((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M) ∧
    |Real.log ((((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M))
        / (((N.choose M : ℕ) : ℝ) * p ^ M * (1 - p) ^ (N - M)))|
      ≤ 400 * R ^ 3 / σ + 4 * R ^ 2 * p * ((F : ℝ) / (N : ℝ)) + 4 * p * ((F : ℝ) / (N : ℝ)) := by
  intro N' p' σ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF_le_N : F ≤ N := by exact_mod_cast (show (F : ℝ) ≤ (N : ℝ) by linarith only [hF_N, hN_pos])
  have hN'_cast : (N' : ℝ) = (N : ℝ) - (F : ℝ) := Nat.cast_sub hF_le_N
  have hN'_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ (N' : ℝ) := by linarith only [hN'_cast, hF_N]
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := lt_of_lt_of_le (by positivity) hN'_ge
  have hN'_100 : 100 ≤ N' := by
    have : (100 : ℝ) ≤ (N' : ℝ) := by
      have hN200 : (200 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith only [hN'_ge, hN200]
    exact_mod_cast this
  have hp'_pos : 0 < p' := div_pos (mul_pos hp0 hN_pos) hN'_pos
  have hp'_eq : p' * (N' : ℝ) = p * (N : ℝ) := div_mul_cancel₀ _ hN'_pos.ne'
  have hp'_le : p' ≤ (8 / 7 : ℝ) * p := by
    dsimp only [p']; rw [div_le_iff₀ hN'_pos]
    have h1 := mul_le_mul_of_nonneg_left hN'_ge hp0.le
    nlinarith only [h1, hp0, hN_pos]
  have hp'_13 : p' ≤ 1 / 3 := by linarith only [hp'_le, hp_14]
  have hp'_lt1 : p' < 1 := by linarith only [hp'_13]
  have h1p : (3 / 4 : ℝ) ≤ 1 - p := by linarith only [hp_14]
  have h1p' : (2 / 3 : ℝ) ≤ 1 - p' := by linarith only [hp'_13]
  set σ' := Real.sqrt (p' * (1 - p') * (N' : ℝ))
  have hσ_pos : 0 < σ := by linarith only [hσ20]
  -- Exact ratio `σ'² / σ² = (1 - p') / (1 - p) = 1 - p F / ((1 - p) N')`!
  have hvar_ratio : (1 - p') / (1 - p) = 1 - p * (F : ℝ) / ((1 - p) * (N' : ℝ)) := by
    have hp'_sub : p' - p = p * (F : ℝ) / (N' : ℝ) := by
      dsimp only [p']; field_simp [hN'_pos.ne']; linarith only [hN'_cast]
    have h1 : (1 - p') / (1 - p) = 1 - (p' - p) / (1 - p) := by field_simp [(show 1 - p ≠ 0 by linarith only [h1p])]; ring
    rw [h1, hp'_sub, div_div, mul_comm (N' : ℝ) (1 - p)]
  set δ_var : ℝ := p * (F : ℝ) / ((1 - p) * (N' : ℝ))
  have hδ_nn : 0 ≤ δ_var := by positivity
  have hδ_ub : δ_var ≤ 2 * p * ((F : ℝ) / (N : ℝ)) := by
    dsimp only [δ_var]
    have h1 : (1 / 2 : ℝ) * (N : ℝ) ≤ (1 - p) * (N' : ℝ) := by nlinarith only [h1p, hN'_ge, hN_pos]
    have h2 := div_le_div_of_nonneg_left (show 0 ≤ p * (F : ℝ) by positivity) (by linarith only [h1, hN_pos]) h1
    linarith only [h2, show p * (F : ℝ) / ((1 / 2 : ℝ) * (N : ℝ)) = 2 * p * ((F : ℝ) / (N : ℝ)) by ring]
  have hδ_le_14 : δ_var ≤ 1 / 4 := by
    have hFN : (F : ℝ) / (N : ℝ) ≤ 1 / 8 := (div_le_iff₀ hN_pos).mpr (by linarith only [hF_N])
    nlinarith only [hδ_ub, hp_14, hFN, hp0]
  have hσ'_sq : σ' ^ 2 = (1 - δ_var) * σ ^ 2 := by
    have h1 : σ' ^ 2 = p' * (1 - p') * (N' : ℝ) := Real.sq_sqrt (by positivity)
    have h2 : σ ^ 2 = p * (1 - p) * (N : ℝ) := Real.sq_sqrt (by positivity)
    rw [h1, h2, show p' * (1 - p') * (N' : ℝ) = (p' * (N' : ℝ)) * (1 - p') by ring, hp'_eq, ← hvar_ratio]
    field_simp [(show 1 - p ≠ 0 by linarith only [h1p])]
  have hσ'_ge : (1 / 2 : ℝ) * σ ≤ σ' := by
    rw [← Real.sqrt_sq (show 0 ≤ (1 / 2 : ℝ) * σ by positivity)]
    have h1 : ((1 / 2 : ℝ) * σ) ^ 2 ≤ σ' ^ 2 := by
      rw [hσ'_sq]; nlinarith only [hδ_le_14, sq_nonneg σ]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (Real.sqrt_nonneg _)] at h2
  have hσ'_le : σ' ≤ σ := by
    have h1 : σ' ^ 2 ≤ σ ^ 2 := by rw [hσ'_sq]; nlinarith only [hδ_nn, sq_nonneg σ]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)] at h2
  have hσ'_10 : 10 ≤ σ' := by linarith only [hσ'_ge, hσ20]
  have hσ'_pos : 0 < σ' := by linarith only [hσ'_10]
  -- Apply `binomial_local_clt_bounds` at `(N, p, M, R)` and `(N', p', M, 2 * R)`!
  have hclt1 := binomial_local_clt_bounds (N := N) (M := M) (p := p) (R := R)
    (by omega) hp0 (by linarith only [hp_14]) hR (by linarith only [hσ20]) hdev
    (by linarith only [hR_sm, show (0 : ℝ) ≤ p * (N : ℝ) by positivity])
    (by
      have : p * (N : ℝ) ≤ (1 - p) * (N : ℝ) := by nlinarith only [hp_14, hN_pos]
      linarith only [hR_sm, this])
  have hdev' : |(M : ℝ) - p' * (N' : ℝ)| ≤ (2 * R) * σ' := by
    rw [hp'_eq]; nlinarith only [hdev, hσ'_ge, hR, hσ_pos]
  have hR_sm'1 : (2 * R) * σ' ≤ (1 / 4 : ℝ) * (p' * (N' : ℝ)) := by
    rw [hp'_eq]
    have h1 := mul_le_mul_of_nonneg_left hσ'_le (show 0 ≤ 2 * R by positivity)
    linarith only [h1, hR_sm, show (2 * R) * σ = 2 * (R * σ) by ring]
  have hR_sm'2 : (2 * R) * σ' ≤ (1 / 4 : ℝ) * ((1 - p') * (N' : ℝ)) := by
    have : p' * (N' : ℝ) ≤ (1 - p') * (N' : ℝ) := by nlinarith only [hp'_13, hN'_pos]
    linarith only [hR_sm'1, this]
  have hclt2 := binomial_local_clt_bounds (N := N') (M := M) (p := p') (R := 2 * R)
    hN'_100 hp'_pos hp'_lt1 (by linarith only [hR]) hσ'_10 hdev' hR_sm'1 hR_sm'2
  dsimp only at hclt1 hclt2
  refine ⟨hclt1.1, hclt2.1, ?_⟩
  rw [Real.log_div hclt2.1.ne' hclt1.1.ne']
  -- Split `log Bin' - log Bin` into LCLT errors + `|log(σ / σ')|` + `(1/2) * |((M - p N)/σ')² - ((M - p N)/σ)²|`:
  have herr_clt : 20 * (2 * R) ^ 3 / σ' + 20 * R ^ 3 / σ ≤ 400 * R ^ 3 / σ := by
    have h1 : 1 / σ' ≤ 2 / σ := by rw [div_le_div_iff₀ hσ'_pos hσ_pos]; linarith only [hσ'_ge]
    have h2 : 20 * (2 * R) ^ 3 / σ' ≤ 320 * R ^ 3 / σ := by
      have ha := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 20 * (2 * R) ^ 3 by positivity)
      linarith only [ha, show 20 * (2 * R) ^ 3 * (1 / σ') = 20 * (2 * R) ^ 3 / σ' by ring,
        show 20 * (2 * R) ^ 3 * (2 / σ) = 320 * R ^ 3 / σ by ring]
    have hR3 : 0 ≤ R ^ 3 / σ := by positivity
    linarith only [h2, hR3, show 320 * R ^ 3 / σ + 20 * R ^ 3 / σ = 340 * R ^ 3 / σ by ring,
      show 400 * R ^ 3 / σ = 340 * R ^ 3 / σ + 60 * (R ^ 3 / σ) by ring]
  have herr_log : |Real.log (σ / σ')| ≤ 4 * p * ((F : ℝ) / (N : ℝ)) := by
    have hsq_rat : (σ / σ') ^ 2 = 1 / (1 - δ_var) := by
      rw [div_pow, hσ'_sq]; field_simp [hσ_pos.ne', (show 1 - δ_var ≠ 0 by linarith only [hδ_le_14])]
    have hlog_eq : Real.log (σ / σ') = -(1 / 2 : ℝ) * Real.log (1 - δ_var) := by
      have h2 : ((2 : ℕ) : ℝ) * Real.log (σ / σ') = -Real.log (1 - δ_var) := by
        rw [← Real.log_pow, hsq_rat, one_div, Real.log_inv]
      push_cast at h2; linarith only [h2]
    rw [hlog_eq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hneg : Real.log (1 - δ_var) ≤ 0 := Real.log_nonpos (by linarith only [hδ_le_14]) (by linarith only [hδ_nn])
    rw [abs_of_nonpos hneg]
    have hquad := le_log_one_sub_quad hδ_nn (by linarith only [hδ_le_14])
    have hle2 : -Real.log (1 - δ_var) ≤ 2 * δ_var := by nlinarith only [hquad, hδ_nn, hδ_le_14]
    have hmul : (1 / 2 : ℝ) * (-Real.log (1 - δ_var)) ≤ δ_var := by linarith only [hle2]
    have hnn : 0 ≤ p * ((F : ℝ) / (N : ℝ)) := by positivity
    linarith only [hmul, hδ_ub, hnn,
      show 2 * p * ((F : ℝ) / (N : ℝ)) = 2 * (p * ((F : ℝ) / (N : ℝ))) by ring,
      show 4 * p * ((F : ℝ) / (N : ℝ)) = 4 * (p * ((F : ℝ) / (N : ℝ))) by ring]
  have herr_quad : |(1 / 2 : ℝ) * (((M : ℝ) - p' * (N' : ℝ)) / σ') ^ 2 - (1 / 2 : ℝ) * (((M : ℝ) - p * (N : ℝ)) / σ) ^ 2|
      ≤ 4 * R ^ 2 * p * ((F : ℝ) / (N : ℝ)) := by
    rw [hp'_eq]
    have hid : (1 / 2 : ℝ) * (((M : ℝ) - p * (N : ℝ)) / σ') ^ 2 - (1 / 2 : ℝ) * (((M : ℝ) - p * (N : ℝ)) / σ) ^ 2
        = (1 / 2 : ℝ) * (((M : ℝ) - p * (N : ℝ)) / σ) ^ 2 * (δ_var / (1 - δ_var)) := by
      rw [div_pow, div_pow, hσ'_sq]
      field_simp [hσ_pos.ne', (show 1 - δ_var ≠ 0 by linarith only [hδ_le_14])]; ring
    have h1d_pos : 0 < 1 - δ_var := by linarith only [hδ_le_14]
    have hδd_nn : 0 ≤ δ_var / (1 - δ_var) := div_nonneg hδ_nn h1d_pos.le
    rw [hid, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hδd_nn)]
    have hsq_le : (((M : ℝ) - p * (N : ℝ)) / σ) ^ 2 ≤ R ^ 2 := by
      have h1 : |((M : ℝ) - p * (N : ℝ)) / σ| ≤ R := by
        rw [abs_div, abs_of_pos hσ_pos, div_le_iff₀ hσ_pos]; exact hdev
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at h2
    have hδ_div : δ_var / (1 - δ_var) ≤ 2 * δ_var := by
      rw [div_le_iff₀ h1d_pos]; nlinarith only [hδ_nn, hδ_le_14]
    have h1 := mul_le_mul hsq_le hδ_div hδd_nn (sq_nonneg R)
    have h2 : (1 / 2 : ℝ) * (((M : ℝ) - p * (N : ℝ)) / σ) ^ 2 * (δ_var / (1 - δ_var)) ≤ R ^ 2 * δ_var := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith only [this, show (1 / 2 : ℝ) * ((((M : ℝ) - p * (N : ℝ)) / σ) ^ 2 * (δ_var / (1 - δ_var)))
        = (1 / 2 : ℝ) * (((M : ℝ) - p * (N : ℝ)) / σ) ^ 2 * (δ_var / (1 - δ_var)) by ring,
        show (1 / 2 : ℝ) * (R ^ 2 * (2 * δ_var)) = R ^ 2 * δ_var by ring]
    have h3 : R ^ 2 * δ_var ≤ R ^ 2 * (2 * p * ((F : ℝ) / (N : ℝ))) := mul_le_mul_of_nonneg_left hδ_ub (sq_nonneg R)
    have hnn : 0 ≤ R ^ 2 * p * ((F : ℝ) / (N : ℝ)) := by positivity
    linarith only [h2, h3, hnn,
      show R ^ 2 * (2 * p * ((F : ℝ) / (N : ℝ))) = 2 * (R ^ 2 * p * ((F : ℝ) / (N : ℝ))) by ring,
      show 4 * R ^ 2 * p * ((F : ℝ) / (N : ℝ)) = 4 * (R ^ 2 * p * ((F : ℝ) / (N : ℝ))) by ring]
  -- Combine via triangle inequality!
  set A2 := Real.log (((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M))
  set A1 := Real.log (((N.choose M : ℕ) : ℝ) * p ^ M * (1 - p) ^ (N - M))
  set B2 := -Real.log (σ' * Real.sqrt (2 * Real.pi)) - (((M : ℝ) - p' * (N' : ℝ)) / σ') ^ 2 / 2
  set B1 := -Real.log (σ * Real.sqrt (2 * Real.pi)) - (((M : ℝ) - p * (N : ℝ)) / σ) ^ 2 / 2
  have hB_diff : B2 - B1 = Real.log (σ / σ')
      - ((1 / 2 : ℝ) * (((M : ℝ) - p' * (N' : ℝ)) / σ') ^ 2 - (1 / 2 : ℝ) * (((M : ℝ) - p * (N : ℝ)) / σ) ^ 2) := by
    dsimp only [B2, B1]
    have h2π : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)
    rw [Real.log_mul hσ'_pos.ne' h2π.ne', Real.log_mul hσ_pos.ne' h2π.ne', Real.log_div hσ_pos.ne' hσ'_pos.ne']
    ring
  have hsplit : A2 - A1 = (A2 - B2) - (A1 - B1) + (B2 - B1) := by ring
  rw [show Real.log (((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M))
      - Real.log (((N.choose M : ℕ) : ℝ) * p ^ M * (1 - p) ^ (N - M)) = A2 - A1 from rfl, hsplit]
  have htri1 := abs_add_le ((A2 - B2) - (A1 - B1)) (B2 - B1)
  have htri2 := abs_sub (A2 - B2) (A1 - B1)
  have htri3 : |B2 - B1| ≤ |Real.log (σ / σ')|
      + |(1 / 2 : ℝ) * (((M : ℝ) - p' * (N' : ℝ)) / σ') ^ 2 - (1 / 2 : ℝ) * (((M : ℝ) - p * (N : ℝ)) / σ) ^ 2| := by
    rw [hB_diff]; exact abs_sub _ _
  have hclt1' : |A1 - B1| ≤ 20 * R ^ 3 / σ := hclt1.2
  have hclt2' : |A2 - B2| ≤ 20 * (2 * R) ^ 3 / σ' := hclt2.2
  linarith only [htri1, htri2, htri3, hclt1', hclt2', herr_clt, herr_log, herr_quad]

set_option maxHeartbeats 1200000 in
/-- **THEOREM 1.5(2)d — `G(n, p)` NAIVE PLANTING FAILURE VS. EDGE-DENSITY-MATCHED QUIET PLANTING:**
Across the full density range `n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n`:
1. **Naive binomial planting fails for EVERY probability prior `π`:** for any near-threshold `k(n)`,
   uniformly over all probability priors `π` on `Fin n → Fin (k n)`,
   `TV(G*_naive(n, p(n), π), G(n, p(n))) ≥ 1 - η` eventually!
2. **Edge-density-matched tame planting is quiet:** for `m(n) := ⌊p(n) C(n, 2)⌋`,
   `TV(G*_match(n, p(n), m(n), T_{m(n)}), G(n, p(n))) → 0`!
3. **Edge-density-matched equitable planting is quiet:** for any near-`K_eq` sequence `k_eq(n)`,
   `TV(G*_eq,match(n, k_eq(n), p(n)), G(n, p(n))) → 0`! -/
theorem main_thm_1_5_2_gnp_naive_vs_matched_planting {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ) (k k_eq : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ)))
    (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n)
    (hkeq_hi : ∀ᶠ n : ℕ in atTop,
      ((k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    (∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        ∀ π : (Fin n → Fin (k n)) → ℝ,
          (∀ σ, 0 ≤ π σ) → (∑ σ, π σ = 1) →
          1 - η ≤ tvDist (plantedNaiveGnpWeight (p n) π) (gnpWeight n (p n))) ∧
    Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
      let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
      let L2_m : ℝ := 2 * (k n : ℝ) / q_m
      tvDist (plantedMatchGnpWeight (p n) m (tameColorings n (k n) t_m L2_m)) (gnpWeight n (p n)))
      atTop (nhds 0) ∧
    Tendsto (fun n : ℕ =>
      tvDist (plantedEqMatchGnpWeight n (k_eq n) (p n)) (gnpWeight n (p n)))
      atTop (nhds 0) := by
  let ω₀ : ℕ → ℝ := fun n => min (ω n) (Real.log (Real.log (n : ℝ)))
  have hloglog_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_nat_atTop
  have hω₀_top : Tendsto ω₀ atTop atTop := Filter.tendsto_atTop.mpr fun b => by
    filter_upwards [hω_top.eventually_ge_atTop b, hloglog_top.eventually_ge_atTop b] with n h1 h2
    exact le_min h1 h2
  have hω₀_le_ω : ∀ n, ω₀ n ≤ ω n := fun n => min_le_left _ _
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hstruct := log_Z_all_unit_edge_linearization hε0 hε2 p ω ω₀ k hp_lo hp_hi hω_top hω_ub hω₀_top hω₀_le_ω hk_lo hk_hi
  -- Helper: `ω₀ n ^ 2 / log n → 0` and `ω₀ n ^ 3 / (n^(2/3) * log n) → 0`:
  have hω₀2_div_log : Tendsto (fun n : ℕ => (ω₀ n) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_log_nat_atTop).congr fun n => by simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h2; positivity
    · filter_upwards [hω₀_top.eventually_ge_atTop 0, tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h1 h2
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 (min_le_right _ _) 2) (by linarith)
  have hω₀_div_log : Tendsto (fun n : ℕ => ω₀ n / Real.log (n : ℝ)) atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_nat_atTop).congr fun n => by simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hω₀_top.eventually_ge_atTop 0, tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h1 h2; positivity
    · filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h2
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · -- PART (1): Naive binomial planting fails for EVERY probability prior `π`!
    intro η hη
    have hσ_big : ∀ᶠ n : ℕ in atTop, 8 / η ≤ (sigma_edge n (p n) (k n)) ^ 2 := by
      have hlo : Tendsto (fun n : ℕ => ((1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 10)
            ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_log_nat_atTop))
      filter_upwards [hstruct, hlo.eventually_ge_atTop (8 / η)] with n hs h1
      exact le_trans h1 (pow_le_pow_left₀ (by positivity) hs.2.2.2.2.2.2.2.1 2)
    filter_upwards [hstruct, hp_lo, hp_hi, hlog_big, hσ_big] with n hs hplo hphi hlog hσ2
    set N := n.choose 2
    set F_bal := equitableMonoPairs n (k n)
    set σ_e := sigma_edge n (p n) (k n)
    have hlog12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog12]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hs.1; omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by have := hs.1; omega))
    have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
    have hp_le14 : p n ≤ 1 / 4 := by
      have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlog12, hε0]
      linarith only [hphi, h1]
    have h1p_pos : 0 < 1 - p n := by linarith only [hp_le14]
    have hσe_pos : 0 < σ_e := lt_of_lt_of_le (by positivity) hs.2.2.2.2.2.2.2.1
    have hF_pos : (0 : ℝ) < (F_bal : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : (F_bal : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      have : σ_e = 0 := by dsimp only [σ_e, sigma_edge]; rw [h0, zero_mul]
      linarith only [hσe_pos, this]
    -- Exact identity `p (1 - p) N / ((1/2) p F_bal)² = 4 / σ_e²`:
    set thr : ℝ := (1 / 2 : ℝ) * p n * (F_bal : ℝ)
    have hthr_pos : 0 < thr := by positivity
    have hcheb_bd : p n * (1 - p n) * (N : ℝ) / thr ^ 2 ≤ 4 / σ_e ^ 2 := by
      have hσe_sq : σ_e ^ 2 = (F_bal : ℝ) ^ 2 * (p n / ((1 - p n) * (N : ℝ))) := by
        dsimp only [σ_e, sigma_edge]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have heq : p n * (1 - p n) * (N : ℝ) / thr ^ 2 = 4 / σ_e ^ 2 := by
        rw [hσe_sq]; dsimp only [thr]; field_simp [hp_pos.ne', h1p_pos.ne', hN_pos.ne', hF_pos.ne']; ring
      exact le_of_eq heq
    intro π hπ0 hπ1
    set E : SimpleGraph (Fin n) → Prop := fun G => (G.edgeFinset.card : ℝ) ≤ p n * (N : ℝ) - thr
    -- Check `∑ G, plantedNaiveGnpWeight (p n) π G = 1` and `∑ G, gnpWeight n (p n) G = 1`:
    have hsumP : ∑ G : SimpleGraph (Fin n), plantedNaiveGnpWeight (p n) π G = 1 := by
      unfold plantedNaiveGnpWeight
      rw [Finset.sum_comm]
      have h1 : ∀ σ : Fin n → Fin (k n), ∑ G : SimpleGraph (Fin n), π σ * plantedKernelGnp (p n) σ G = π σ := fun σ => by
        rw [← Finset.mul_sum, sum_plantedKernelGnp, mul_one]
      simp_rw [h1]; exact hπ1
    have hsumN : ∑ G : SimpleGraph (Fin n), gnpWeight n (p n) G = 1 := sum_gnpWeight n (p n)
    -- Null side: `∑_{G : E G} gnpWeight G ≤ 4 / σ_e²`:
    have hN_E_le : ∑ G ∈ Finset.univ.filter E, gnpWeight n (p n) G ≤ 4 / σ_e ^ 2 := by
      have hpart : ∑ G ∈ Finset.univ.filter E, gnpWeight n (p n) G
          ≤ ∑ M ∈ Finset.range (N + 1),
              (if thr ≤ |(M : ℝ) - p n * (N : ℝ)| then
                ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)
              else 0) := by
        have hbi : ∑ G ∈ Finset.univ.filter E, gnpWeight n (p n) G
            = ∑ M ∈ Finset.range (N + 1), ∑ G ∈ (graphsWithEdges n M).filter E, gnpWeight n (p n) G := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_range, graphsWithEdges]
            constructor
            · intro hE; exact ⟨G.edgeFinset.card, Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G), rfl, hE⟩
            · rintro ⟨M, _, _, hE⟩; exact hE
          · intro M₁ _ M₂ _ hne
            change Disjoint ((graphsWithEdges n M₁).filter E) ((graphsWithEdges n M₂).filter E)
            rw [Finset.disjoint_left]; intro G h1 h2
            exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
              (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
        rw [hbi]
        refine Finset.sum_le_sum fun M hM => ?_
        have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
        by_cases hME : (M : ℝ) ≤ p n * (N : ℝ) - thr
        · have hdev : thr ≤ |(M : ℝ) - p n * (N : ℝ)| := by
            rw [abs_of_nonpos (by linarith only [hME, hthr_pos])]; linarith only [hME]
          simp only [hdev, ite_true]
          have hsub : ∑ G ∈ (graphsWithEdges n M).filter E, gnpWeight n (p n) G
              ≤ ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun G _ _ => gnpWeight_nonneg hp_pos.le (by linarith only [hp_le14]) G
          have heq : ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G
              = ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M) := by
            have := gnpProb_edgeCard_eq (n := n) (p := p n) M
            unfold gnpProb at this; dsimp only [N]
            convert this using 1; congr 1; ext G; simp [graphsWithEdges]
          linarith only [hsub, heq]
        · have hempty : (graphsWithEdges n M).filter E = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro G hG hE
            have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
            dsimp only [E] at hE; rw [hc] at hE; exact hME hE
          rw [hempty, Finset.sum_empty]; split_ifs <;> positivity
      exact le_trans hpart (le_trans (bin_chebyshev_ge hp_pos.le (by linarith only [hp_le14]) hthr_pos) hcheb_bd)
    -- Planted side: for every `σ`, `∑_{G : ¬E G} plantedKernelGnp (p n) σ G ≤ 4 / σ_e²`:
    have hP_E_ge : 1 - 4 / σ_e ^ 2 ≤ ∑ G ∈ Finset.univ.filter E, plantedNaiveGnpWeight (p n) π G := by
      have hcompl : ∑ G ∈ Finset.univ.filter (fun G => ¬ E G), plantedNaiveGnpWeight (p n) π G ≤ 4 / σ_e ^ 2 := by
        unfold plantedNaiveGnpWeight
        rw [Finset.sum_comm]
        have hper_sig : ∀ σ : Fin n → Fin (k n),
            ∑ G ∈ Finset.univ.filter (fun G => ¬ E G), plantedKernelGnp (p n) σ G ≤ 4 / σ_e ^ 2 := by
          intro σ
          set N' := N - (monoEdges σ).card
          have hF_ge : F_bal ≤ (monoEdges σ).card := equitableMonoPairs_le_card_monoEdges hs.2.1 σ
          have hF_le : (monoEdges σ).card ≤ N := by
            have := Finset.card_le_card (monoEdges_subset_edgePairs σ); rwa [card_edgePairs] at this
          have hN'_cast : (N' : ℝ) = (N : ℝ) - ((monoEdges σ).card : ℝ) := Nat.cast_sub hF_le
          have hpart : ∑ G ∈ Finset.univ.filter (fun G => ¬ E G), plantedKernelGnp (p n) σ G
              ≤ ∑ M ∈ Finset.range (N' + 1),
                  (if thr ≤ |(M : ℝ) - p n * (N' : ℝ)| then
                    ((N'.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N' - M)
                  else 0) := by
            have hbi : ∑ G ∈ Finset.univ.filter (fun G => ¬ E G), plantedKernelGnp (p n) σ G
                = ∑ M ∈ Finset.range (N + 1), ∑ G ∈ (graphsWithEdges n M).filter (fun G => ¬ E G), plantedKernelGnp (p n) σ G := by
              rw [← Finset.sum_biUnion]
              · refine Finset.sum_congr ?_ fun _ _ => rfl
                ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                  Finset.mem_range, graphsWithEdges]
                constructor
                · intro hE; exact ⟨G.edgeFinset.card, Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G), rfl, hE⟩
                · rintro ⟨M, _, _, hE⟩; exact hE
              · intro M₁ _ M₂ _ hne
                change Disjoint ((graphsWithEdges n M₁).filter (fun G => ¬ E G)) ((graphsWithEdges n M₂).filter (fun G => ¬ E G))
                rw [Finset.disjoint_left]; intro G h1 h2
                exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
                  (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
            rw [hbi]
            have hsub_rng : Finset.range (N' + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
            rw [← Finset.sum_subset hsub_rng]
            · refine Finset.sum_le_sum fun M hM => ?_
              have hM_le : M ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)) (Nat.sub_le _ _)
              by_cases hMgt : p n * (N : ℝ) - thr < (M : ℝ)
              · have hdev : thr ≤ |(M : ℝ) - p n * (N' : ℝ)| := by
                  have hF_R : (F_bal : ℝ) ≤ ((monoEdges σ).card : ℝ) := by exact_mod_cast hF_ge
                  have h1 : thr ≤ (M : ℝ) - p n * (N' : ℝ) := by
                    rw [hN'_cast]; dsimp only [thr] at hMgt ⊢; nlinarith only [hMgt, hF_R, hp_pos]
                  rw [abs_of_nonneg (by linarith only [h1, hthr_pos])]; exact h1
                simp only [hdev, ite_true]
                have hsub : ∑ G ∈ (graphsWithEdges n M).filter (fun G => ¬ E G), plantedKernelGnp (p n) σ G
                    ≤ ∑ G ∈ graphsWithEdges n M, plantedKernelGnp (p n) σ G :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun G _ _ => by unfold plantedKernelGnp; split_ifs <;> positivity
                rw [sum_plantedKernelGnp_edgeCard hM_le (p n) σ] at hsub
                exact hsub
              · have hempty : (graphsWithEdges n M).filter (fun G => ¬ E G) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro G hG hnotE
                  have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
                  apply hnotE; dsimp only [E]; rw [hc]; exact not_lt.mp hMgt
                rw [hempty, Finset.sum_empty]; split_ifs <;> positivity
            · intro M hM hnot
              have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
              have hM_gt : N' < M := by rw [Finset.mem_range] at hnot; omega
              refine Finset.sum_eq_zero fun G hG => ?_
              have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
              unfold plantedKernelGnp
              split_ifs with hprop
              · exfalso; have := edgeCard_le_choose_two_sub_monoEdges hprop; omega
              · rfl
          have hch := bin_chebyshev_ge (N' := N') hp_pos.le (by linarith only [hp_le14]) hthr_pos
          have hN'_le_N : (N' : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N (monoEdges σ).card
          have hle_bd : p n * (1 - p n) * (N' : ℝ) / thr ^ 2 ≤ p n * (1 - p n) * (N : ℝ) / thr ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN'_le_N (by positivity)) (sq_nonneg thr)
          exact le_trans hpart (le_trans hch (le_trans hle_bd hcheb_bd))
        have hle := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) =>
          mul_le_mul_of_nonneg_left (hper_sig σ) (hπ0 σ)
        rw [← Finset.sum_mul, hπ1, one_mul] at hle
        exact le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm)) hle
      have hsplit : ∑ G ∈ Finset.univ.filter E, plantedNaiveGnpWeight (p n) π G
          + ∑ G ∈ Finset.univ.filter (fun G => ¬ E G), plantedNaiveGnpWeight (p n) π G = 1 := by
        rw [← hsumP, Finset.sum_filter_add_sum_filter_not]
      linarith only [hsplit, hcompl]
    have hdiff := tvDist_ge_event_diff (plantedNaiveGnpWeight (p n) π) (gnpWeight n (p n)) hsumP hsumN E
    have hab := (abs_le.mp hdiff).2
    have h8σ : 8 / σ_e ^ 2 ≤ η := by
      rw [div_le_iff₀ (sq_pos_of_pos hσe_pos)]
      have := (div_le_iff₀ hη).mp hσ2; nlinarith only [this]
    linarith only [hab, hP_E_ge, hN_E_le, h8σ, show 4 / σ_e ^ 2 + 4 / σ_e ^ 2 = 8 / σ_e ^ 2 by ring]
  · -- PART (2): Edge-density-matched tame planting quietness `TV(G*_match, G(n, p)) → 0`!
    rw [Metric.tendsto_atTop]
    intro η hη
    set η₁ : ℝ := min (η / 16) (1 / 16)
    have hη₁_pos : 0 < η₁ := lt_min (by positivity) (by norm_num)
    have hqp_all := main_thm_1_5_2_quiet_planting_all_and_joint_gnm hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub η₁ hη₁_pos
    have hω₀_big : ∀ᶠ n : ℕ in atTop, max 4 (1 / Real.sqrt η₁) ≤ ω₀ n := hω₀_top.eventually_ge_atTop _
    have herr_sm : ∀ᶠ n : ℕ in atTop,
        30000 * ω₀ n / Real.log (n : ℝ) + 30000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) ≤ η₁ := by
      have hsum : Tendsto (fun n : ℕ => 30000 * (ω₀ n / Real.log (n : ℝ)) + 30000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ))) atTop (nhds 0) := by
        simpa using (hω₀_div_log.const_mul 30000).add (hω₀2_div_log.const_mul 30000)
      filter_upwards [hsum.eventually (Iic_mem_nhds hη₁_pos)] with n hn
      linarith only [hn, show 30000 * (ω₀ n / Real.log (n : ℝ)) = 30000 * ω₀ n / Real.log (n : ℝ) by ring,
        show 30000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) = 30000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) by ring]
    have hgap_sm : ∀ᶠ n : ℕ in atTop, 40 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)) ≤ η₁ := by
      have hpow : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ))) atTop (nhds 0) := by
        have h1 : Tendsto (fun x : ℝ => x ^ (-(ε / 96 : ℝ))) atTop (nhds 0) := tendsto_rpow_neg_atTop (by positivity)
        refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        simp only [Function.comp_def]; rw [← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring
      have h40 : Tendsto (fun n : ℕ => 40 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ))) atTop (nhds 0) := by
        simpa using hpow.const_mul 40
      exact h40.eventually (Iic_mem_nhds hη₁_pos)
    have hclt_sm : ∀ᶠ n : ℕ in atTop, 10000 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) ≤ η₁ := by
      have h1 : Tendsto (fun n : ℕ => 10000 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_log_pow_div_rpow_zero 3 (by norm_num : (0 : ℝ) < 1 / 3)).const_mul 10000
      filter_upwards [h1.eventually (Iic_mem_nhds hη₁_pos)] with n hn
      linarith only [hn, show 10000 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ)) = 10000 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) by ring]
    have hall : ∀ᶠ n : ℕ in atTop,
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
        let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
        let L2_m : ℝ := 2 * (k n : ℝ) / q_m
        dist (tvDist (plantedMatchGnpWeight (p n) m (tameColorings n (k n) t_m L2_m)) (gnpWeight n (p n))) 0 < η := by
      filter_upwards [hstruct, hp_lo, hp_hi, hlog_big, hn001_ev, hlog2_ev,
        hω_top.eventually_ge_atTop 4, hω_ub, hω₀_big, hk_lo, hk_hi, hqp_all, herr_sm, hgap_sm, hclt_sm] with
        n hs hplo hphi hlog hn001 hlog2r hω4 hωhi hω₀b hkl hkh hqp herr hgap hclt
      set N := n.choose 2
      set m := Nat.floor (p n * (N : ℝ))
      set q_m : ℝ := -Real.log (1 - (m : ℝ) / (N : ℝ))
      set t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
      set L2_m : ℝ := 2 * (k n : ℝ) / q_m
      set T_m := tameColorings n (k n) t_m L2_m
      set F_bal := equitableMonoPairs n (k n)
      set σ_bin := Real.sqrt (p n * (1 - p n) * (N : ℝ))
      have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hs.1; omega)
      have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs.1
        nlinarith only [hnR, show (n : ℝ) * ((n : ℝ) - 1) / 2 = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 by ring]
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
      have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
      have hp_le14 : p n ≤ 1 / 4 := by
        have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0]
        linarith only [hphi, h1]
      have h1p : (3 / 4 : ℝ) ≤ 1 - p n := by linarith only [hp_le14]
      have hω₀4 : 4 ≤ ω₀ n := le_trans (le_max_left _ _) hω₀b
      have hω₀_η : 1 / Real.sqrt η₁ ≤ ω₀ n := le_trans (le_max_right _ _) hω₀b
      have hω₀_le_log : ω₀ n ≤ Real.log (n : ℝ) := le_trans (hω₀_le_ω n) hωhi
      have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
      have hpN_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by
        have h1 := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
        have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
            = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 := by ring
        rw [hrw, hsp] at h1; exact h1
      have hσ_bin_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ) ≤ σ_bin := by
        dsimp only [σ_bin]; rw [Real.le_sqrt (by positivity) (by positivity)]
        have h1 := mul_le_mul hpN_ge h1p (by norm_num) (by positivity)
        have hsp : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
        have hrw1 : p n * (N : ℝ) * (1 - p n) = p n * (1 - p n) * (N : ℝ) := by ring
        have hrw2 : ((1 / 4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2
            = (1 / 16 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by rw [mul_pow, mul_pow, hsp]; ring
        rw [hrw1] at h1; rw [hrw2]
        nlinarith only [h1, show (0 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 by positivity]
      have hσ_bin_20 : 20 ≤ σ_bin := by
        have h23 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
        nlinarith only [hσ_bin_ge, h23, hlogn12]
      have hσ_bin_pos : 0 < σ_bin := by linarith only [hσ_bin_20]
      have hm1 : 1 ≤ m := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ p n * (N : ℝ) by
        have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
        norm_num; nlinarith only [hpN_ge, h43, hlogn12])
      have hm_le : m ≤ N := Nat.floor_le_of_le (by nlinarith only [hp_le14, hN_pos])
      have hm_lt : m < N := by
        have h1 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
        exact_mod_cast (show (m : ℝ) < (N : ℝ) by linarith only [h1, hN_pos])
      have hpm_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) / (N : ℝ) := by
        have h1 : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
        have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
        rw [le_div_iff₀ hN_pos]; nlinarith only [h1, hpN_ge, h43, hlogn12, hplo, hN_pos]
      have hpm_hi : (m : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
        have h1 : (m : ℝ) / (N : ℝ) ≤ p n := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
        exact le_trans h1 (le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le))
      have hqm_ge : (1 / 2 : ℝ) * p n ≤ q_m := by
        have h1 : (m : ℝ) / (N : ℝ) ≤ q_m := by dsimp only [q_m]; linarith only [log_one_sub_le (show (m : ℝ) / (N : ℝ) < 1 from (div_lt_one hN_pos).mpr (by exact_mod_cast hm_lt))]
        have h2 : (1 / 2 : ℝ) * p n ≤ (m : ℝ) / (N : ℝ) := by
          have ha : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
          have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
          rw [le_div_iff₀ hN_pos]; nlinarith only [ha, hpN_ge, h43, hlogn12]
        exact le_trans h2 h1
      have hqm_pos : 0 < q_m := lt_of_lt_of_le (by positivity) hqm_ge
      have hm_win : |(m : ℝ) - p n * (N : ℝ)| ≤ ω n * σ_bin := by
        have h1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))], by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
        nlinarith only [h1, hσ_bin_20, hω4]
      have hMlo_m : M_minus n (p n) (ω n) ≤ m := by
        unfold M_minus
        by_cases hneg : p n * (N : ℝ) - ω n * σ_bin ≤ 0
        · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
        · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [(abs_le.mp hm_win).1])
      have hMhi_m : m ≤ M_plus n (p n) (ω n) := by
        unfold M_plus
        exact le_min (by exact_mod_cast le_trans (show (m : ℝ) ≤ p n * (N : ℝ) + ω n * σ_bin by linarith only [(abs_le.mp hm_win).2]) (Nat.le_ceil _)) hm_le
      have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
      have hK1_m := K_gnm_monotone_m (by have := hs.1; omega) hMlo_m hm_le hη1
      have hK2_m := K_gnm_monotone_m (by have := hs.1; omega) hMhi_m (min_le_right _ _) hη1
      have hsm_m := near_threshold_second_moment_single (k := k n) hε0 hε2 hs.1 hm1 hm_lt hlog hn001 hlog2 hpm_lo hpm_hi hω4 hωhi
        (by omega) (le_trans (by exact_mod_cast (show k n - K_gnm n m (1 / ω n) ≤ k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
          (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1_m) (by positivity))))
      dsimp only at hsm_m
      have hfac_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hEm_Tm_pos : 0 < gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) := by
        have h1 := hsm_m.2.2.2.1
        have hZT : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
            = gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ) := by
          unfold Z_tame tameColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
        rw [hZT] at h1; exact (div_pos_iff_of_pos_right hfac_pos).mp h1
      have hgap_m : (gnmExp n m (fun H => Z_all H (k n)) - gnmExp n m (fun H => Z_tame H (k n) t_m L2_m))
          / gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) ≤ 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) := hsm_m.2.2.2.2.1
      -- Bound `F(σ)` for every `σ ∈ T_m`: `F_bal ≤ F(σ) ≤ F_bal + k / q_m` and `F(σ) ≤ 2 n² / (k) ≤ N / 8`!
      have hF_Tm : ∀ σ ∈ T_m,
          F_bal ≤ (monoEdges σ).card ∧
          (((monoEdges σ).card - F_bal : ℕ) : ℝ) ≤ (k n : ℝ) / q_m ∧
          ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 8 ∧
          ((monoEdges σ).card : ℝ) / (N : ℝ) ≤ 8 / (k n : ℝ) ∧
          pPlant (p n) σ ≤ 1 / 3 := by
        intro σ hσ
        have hF_ge : F_bal ≤ (monoEdges σ).card := equitableMonoPairs_le_card_monoEdges hs.2.1 σ
        have hL2 := (Finset.mem_filter.mp hσ).2.2
        have hdiff_le : (((monoEdges σ).card - F_bal : ℕ) : ℝ) ≤ (k n : ℝ) / q_m := by
          have h1 := monoEdges_card_sub_equitable_le_half_L2 hs.2.1 σ
          dsimp only [L2_m] at hL2
          linarith only [h1, hL2, show (1 / 2 : ℝ) * (2 * (k n : ℝ) / q_m) = (k n : ℝ) / q_m by ring]
        have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
        have hFbal_le : (F_bal : ℝ) ≤ (n : ℝ) ^ 2 / (k n : ℝ) := by
          have h1 := equitableMonoPairs_le_ns_half (n := n) hs.2.1
          have h2 : (1 : ℝ) ≤ (n : ℝ) / (k n : ℝ) := (one_le_div hk_pos).mpr (by exact_mod_cast hs.2.2.1)
          nlinarith only [h1, h2, hn_pos, show (n : ℝ) * ((n : ℝ) / (k n : ℝ)) = (n : ℝ) ^ 2 / (k n : ℝ) by ring]
        have hk_qm_le : (k n : ℝ) / q_m ≤ (n : ℝ) ^ 2 / (k n : ℝ) := by
          -- `k² / q_m ≤ n²` iff `q_m * (n / k)² ≥ 1`, and `q_m * (n / k) ≥ (1/2) log n ≥ 1` while `n / k ≥ 1`!
          have h1 : (n : ℝ) / (k n : ℝ) ≤ 3 * Real.log (n : ℝ) / p n := hs.2.2.2.2.2.2.1
          have h2 : (1 / 2 : ℝ) * Real.log (n : ℝ) / (2 * p n) ≤ (n : ℝ) / (k n : ℝ) := hs.2.2.2.2.2.1
          have h3 : 1 ≤ q_m * ((n : ℝ) / (k n : ℝ)) ^ 2 := by
            have ha : (1 / 8 : ℝ) * Real.log (n : ℝ) ≤ q_m * ((n : ℝ) / (k n : ℝ)) := by
              have hb := mul_le_mul hqm_ge h2 (by positivity) (by positivity)
              have hrw : (1 / 2 : ℝ) * p n * ((1 / 2 : ℝ) * Real.log (n : ℝ) / (2 * p n)) = (1 / 8 : ℝ) * Real.log (n : ℝ) := by field_simp [hp_pos.ne']; ring
              linarith only [hb, hrw]
            have hb : (1 : ℝ) ≤ (n : ℝ) / (k n : ℝ) := (one_le_div hk_pos).mpr (by exact_mod_cast hs.2.2.1)
            nlinarith only [ha, hb, hlogn12]
          rw [div_le_div_iff₀ hqm_pos hk_pos]
          have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (k n : ℝ))
          have hrw : (k n : ℝ) ^ 2 * (q_m * ((n : ℝ) / (k n : ℝ)) ^ 2) = q_m * (n : ℝ) ^ 2 := by field_simp [hk_pos.ne']
          nlinarith only [h4, hrw]
        have hF_ub : ((monoEdges σ).card : ℝ) ≤ 2 * (n : ℝ) ^ 2 / (k n : ℝ) := by
          have hcast : ((monoEdges σ).card : ℝ) = (F_bal : ℝ) + (((monoEdges σ).card - F_bal : ℕ) : ℝ) := by
            rw [Nat.cast_sub hF_ge]; ring
          linarith only [hcast, hFbal_le, hk_qm_le, hdiff_le,
            show (n : ℝ) ^ 2 / (k n : ℝ) + (n : ℝ) ^ 2 / (k n : ℝ) = 2 * (n : ℝ) ^ 2 / (k n : ℝ) by ring]
        have hF_div_N : ((monoEdges σ).card : ℝ) / (N : ℝ) ≤ 8 / (k n : ℝ) := by
          have h1 := div_le_div₀ (by positivity) hF_ub (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
          have hrw : 2 * (n : ℝ) ^ 2 / (k n : ℝ) / ((n : ℝ) ^ 2 / 4) = 8 / (k n : ℝ) := by field_simp [hn_pos.ne', hk_pos.ne']; ring
          linarith only [h1, hrw]
        have hF_N8 : ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 8 := by
          have hk64 : (64 : ℝ) ≤ (k n : ℝ) := by
            have h1 : (64 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
              le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num))
            linarith only [h1, hs.2.2.2.1]
          have h1 : 8 / (k n : ℝ) ≤ 1 / 8 := by rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith only [hk64]
          have h2 := (div_le_iff₀ hN_pos).mp (le_trans hF_div_N h1)
          linarith only [h2]
        have hpPl_le : pPlant (p n) σ ≤ 1 / 3 := by
          unfold pPlant
          have hF_le_N : (monoEdges σ).card ≤ N := by exact_mod_cast (show ((monoEdges σ).card : ℝ) ≤ (N : ℝ) by linarith only [hF_N8, hN_pos])
          have hNF_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - (monoEdges σ).card : ℕ) : ℝ) := by
            rw [Nat.cast_sub hF_le_N]; linarith only [hF_N8]
          rw [div_le_iff₀ (by linarith only [hNF_ge, hN_pos])]
          nlinarith only [hNF_ge, hp_le14, hN_pos]
        exact ⟨hF_ge, hdiff_le, hF_N8, hF_div_N, hpPl_le⟩
      -- Split `tvDist` across edge counts `M ∈ Finset.range (N + 1)`:
      have htv_nonneg : 0 ≤ tvDist (plantedMatchGnpWeight (p n) m T_m) (gnpWeight n (p n)) := tvDist_nonneg _ _
      dsimp only
      rw [Real.dist_eq, sub_zero, abs_of_nonneg htv_nonneg]
      set W₀ : ℕ → Prop := fun M => |(M : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin
      have hpart_tv : tvDist (plantedMatchGnpWeight (p n) m T_m) (gnpWeight n (p n))
          = (1 / 2 : ℝ) * ∑ M ∈ Finset.range (N + 1),
              ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G| := by
        unfold tvDist; congr 1
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext G; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, graphsWithEdges,
            Finset.mem_filter, true_and, true_iff]
          exact ⟨G.edgeFinset.card, Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G), rfl⟩
        · intro M₁ _ M₂ _ hne
          change Disjoint (graphsWithEdges n M₁) (graphsWithEdges n M₂)
          rw [Finset.disjoint_left]; intro G h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      -- Split sum over `M` into `W₀ M` and `¬ W₀ M`:
      have hsplit_W : ∑ M ∈ Finset.range (N + 1),
            ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|
          = (∑ M ∈ (Finset.range (N + 1)).filter W₀,
              ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|)
            + (∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|) :=
        (Finset.sum_filter_add_sum_filter_not _ W₀ _).symm
      -- Outside `W₀`: bounded by `2 / (ω₀ n)² ≤ 2 * η₁`!
      have hout_le : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
            ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|
          ≤ 2 * η₁ := by
        have hprior_nn : ∀ σ, 0 ≤ plantedPriorWeight m T_m σ := fun σ => by
          unfold plantedPriorWeight; split_ifs <;> positivity
        have hprior_sum : ∑ σ : Fin n → Fin (k n), plantedPriorWeight m T_m σ = 1 := by
          unfold plantedPriorWeight
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
            sum_choose_sub_monoEdges_eq hm_le T_m]
          have hpos : (0 : ℝ) < (((N.choose m : ℕ) : ℝ) * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ))) :=
            mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hm_le)) hEm_Tm_pos
          exact div_self hpos.ne'
        have hμ_nn : ∀ G, 0 ≤ plantedMatchGnpWeight (p n) m T_m G := fun G =>
          Finset.sum_nonneg fun σ _ => by
            by_cases hσ : σ ∈ T_m
            · refine mul_nonneg (hprior_nn σ) ?_
              unfold plantedKernelGnp; split_ifs
              · have hpPl := (hF_Tm σ hσ).2.2.2.2
                have hpPl0 : 0 ≤ pPlant (p n) σ := by unfold pPlant; positivity
                have h1m : 0 ≤ 1 - pPlant (p n) σ := by linarith only [hpPl]
                positivity
              · exact le_rfl
            · have h0 : plantedPriorWeight m T_m σ = 0 := by unfold plantedPriorWeight; simp [hσ]
              rw [h0, zero_mul]
        have htri_sum : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|
            ≤ (∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, plantedMatchGnpWeight (p n) m T_m G)
              + (∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun M _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun G _ => ?_
          have h1 := abs_sub (plantedMatchGnpWeight (p n) m T_m G) (gnpWeight n (p n) G)
          rw [abs_of_nonneg (hμ_nn G), abs_of_nonneg (gnpWeight_nonneg hp_pos.le (by linarith only [hp_le14]) G)] at h1
          exact h1
        have h1ω2 : 1 / (ω₀ n) ^ 2 ≤ η₁ := by
          rw [div_le_iff₀ (sq_pos_of_pos (by linarith only [hω₀4]))]
          have h1 := pow_le_pow_left₀ (by positivity) hω₀_η 2
          rw [div_pow, one_pow, Real.sq_sqrt hη₁_pos.le, div_le_iff₀ hη₁_pos] at h1
          linarith only [h1]
        have hout_N : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G ≤ 1 / (ω₀ n) ^ 2 := by
          have h1 : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G
              ≤ ∑ M ∈ Finset.range (N + 1),
                  (if ω₀ n * σ_bin ≤ |(M : ℝ) - p n * (N : ℝ)| then
                    ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)
                  else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun M hM => ?_
            have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
            have heq : ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G
                = ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M) := by
              have := gnpProb_edgeCard_eq (n := n) (p := p n) M; unfold gnpProb at this; dsimp only [N]
              convert this using 1; congr 1; ext G; simp [graphsWithEdges]
            rw [heq]
            by_cases hW : W₀ M
            · simp only [hW, not_true_eq_false, ite_false]
              split_ifs
              · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos.le _)) (pow_nonneg (by linarith only [hp_le14]) _)
              · exact le_rfl
            · have hge : ω₀ n * σ_bin ≤ |(M : ℝ) - p n * (N : ℝ)| := le_of_lt (not_le.mp hW)
              simp only [hW, not_false_eq_true, ite_true, hge, le_rfl]
          have hch := bin_chebyshev_ge (N' := N) hp_pos.le (by linarith only [hp_le14]) (mul_pos (by linarith only [hω₀4]) hσ_bin_pos)
          have hrw : p n * (1 - p n) * (N : ℝ) / (ω₀ n * σ_bin) ^ 2 = 1 / (ω₀ n) ^ 2 := by
            rw [mul_pow, show σ_bin ^ 2 = p n * (1 - p n) * (N : ℝ) from Real.sq_sqrt (by positivity)]
            field_simp [(show p n * (1 - p n) * (N : ℝ) ≠ 0 by positivity), (show ω₀ n ≠ 0 by linarith only [hω₀4])]
          linarith only [h1, hch, hrw]
        have hout_P : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, plantedMatchGnpWeight (p n) m T_m G ≤ 1 / (ω₀ n) ^ 2 := by
          -- Swap sums over `M, G` with `σ`, and apply `bin_chebyshev_ge` to `(N - F(σ), pPlant p σ)`!
          have hswap : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, plantedMatchGnpWeight (p n) m T_m G
              = ∑ σ ∈ T_m, plantedPriorWeight m T_m σ *
                  ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                    ∑ G ∈ graphsWithEdges n M, plantedKernelGnp (pPlant (p n) σ) σ G := by
            have h1 : ∀ M, ∑ G ∈ graphsWithEdges n M, plantedMatchGnpWeight (p n) m T_m G
                = ∑ σ ∈ T_m, plantedPriorWeight m T_m σ * ∑ G ∈ graphsWithEdges n M, plantedKernelGnp (pPlant (p n) σ) σ G := by
              intro M
              unfold plantedMatchGnpWeight
              rw [Finset.sum_comm]
              have hsub_Tm : ∑ σ : Fin n → Fin (k n), ∑ G ∈ graphsWithEdges n M, plantedPriorWeight m T_m σ * plantedKernelGnp (pPlant (p n) σ) σ G
                  = ∑ σ ∈ T_m, ∑ G ∈ graphsWithEdges n M, plantedPriorWeight m T_m σ * plantedKernelGnp (pPlant (p n) σ) σ G := by
                symm; refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
                refine Finset.sum_eq_zero fun G _ => ?_; unfold plantedPriorWeight; simp [hnot]
              rw [hsub_Tm]
              exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
            simp_rw [h1]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
          rw [hswap]
          have hper : ∀ σ ∈ T_m,
              ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, plantedKernelGnp (pPlant (p n) σ) σ G ≤ 1 / (ω₀ n) ^ 2 := by
            intro σ hσ
            set N' := N - (monoEdges σ).card
            set p' := pPlant (p n) σ
            have hF_info := hF_Tm σ hσ
            have hF_le_N : (monoEdges σ).card ≤ N := by
              exact_mod_cast (show ((monoEdges σ).card : ℝ) ≤ (N : ℝ) by linarith only [hF_info.2.2.1, hN_pos])
            have hN'_pos : (0 : ℝ) < (N' : ℝ) := by
              rw [Nat.cast_sub hF_le_N]; linarith only [hF_info.2.2.1, hN_pos]
            have hp'_pos : 0 < p' := by unfold p' pPlant; exact div_pos (mul_pos hp_pos hN_pos) hN'_pos
            have hp'_le1 : p' ≤ 1 := by linarith only [hF_info.2.2.2.2]
            have hp'_eq : p' * (N' : ℝ) = p n * (N : ℝ) := div_mul_cancel₀ _ hN'_pos.ne'
            have hp'_ge_p : p n ≤ p' := by
              dsimp only [p', pPlant]; rw [le_div_iff₀ hN'_pos]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N (monoEdges σ).card) hp_pos.le
            have h1 : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                  ∑ G ∈ graphsWithEdges n M, plantedKernelGnp p' σ G
                ≤ ∑ M ∈ Finset.range (N' + 1),
                    (if ω₀ n * σ_bin ≤ |(M : ℝ) - p' * (N' : ℝ)| then
                      ((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M)
                    else 0) := by
              rw [Finset.sum_filter]
              have hsub_rng : Finset.range (N' + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
              rw [← Finset.sum_subset hsub_rng]
              · refine Finset.sum_le_sum fun M hM => ?_
                have hM_le : M ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)) (Nat.sub_le _ _)
                rw [sum_plantedKernelGnp_edgeCard hM_le p' σ, hp'_eq]
                by_cases hW : W₀ M
                · simp only [hW, not_true_eq_false, ite_false]
                  split_ifs
                  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp'_pos.le _)) (pow_nonneg (by linarith only [hp'_le1]) _)
                  · exact le_rfl
                · have hge : ω₀ n * σ_bin ≤ |(M : ℝ) - p n * (N : ℝ)| := le_of_lt (not_le.mp hW)
                  simp only [hW, not_false_eq_true, ite_true, hge]; exact le_rfl
              · intro M hM hnot
                have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
                have hM_gt : N' < M := by rw [Finset.mem_range] at hnot; omega
                by_cases hW : W₀ M
                · simp only [hW, not_true_eq_false, ite_false]
                · simp only [hW, not_false_eq_true, ite_true, sum_plantedKernelGnp_edgeCard hM_le p' σ,
                    show n.choose 2 - (monoEdges σ).card = N' from rfl, Nat.choose_eq_zero_of_lt hM_gt, Nat.cast_zero, zero_mul]
            have hch := bin_chebyshev_ge (N' := N') hp'_pos.le hp'_le1 (mul_pos (by linarith only [hω₀4]) hσ_bin_pos)
            have hvar_le : p' * (1 - p') * (N' : ℝ) ≤ p n * (1 - p n) * (N : ℝ) := by
              have hl : p' * (1 - p') * (N' : ℝ) = (p n * (N : ℝ)) * (1 - p') := by
                rw [show p' * (1 - p') * (N' : ℝ) = (p' * (N' : ℝ)) * (1 - p') by ring, hp'_eq]
              have hr : p n * (1 - p n) * (N : ℝ) = (p n * (N : ℝ)) * (1 - p n) := by ring
              rw [hl, hr]; exact mul_le_mul_of_nonneg_left (by linarith only [hp'_ge_p]) (by positivity)
            have hrw : p n * (1 - p n) * (N : ℝ) / (ω₀ n * σ_bin) ^ 2 = 1 / (ω₀ n) ^ 2 := by
              rw [mul_pow, show σ_bin ^ 2 = p n * (1 - p n) * (N : ℝ) from Real.sq_sqrt (by positivity)]
              field_simp [(show p n * (1 - p n) * (N : ℝ) ≠ 0 by positivity), (show ω₀ n ≠ 0 by linarith only [hω₀4])]
            exact le_trans h1 (le_trans hch (le_trans (div_le_div_of_nonneg_right hvar_le (sq_nonneg _)) (le_of_eq hrw)))
          have hsum_Tm : ∑ σ ∈ T_m, plantedPriorWeight m T_m σ = 1 := by
            rw [← hprior_sum]; refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
            unfold plantedPriorWeight; simp [hnot]
          have hle := Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hper σ hσ) (hprior_nn σ)
          rw [← Finset.sum_mul, hsum_Tm, one_mul] at hle; exact hle
        linarith only [htri_sum, hout_P, hout_N, h1ω2]
      -- Inside `W₀`: for EVERY `M` with `W₀ M`, bound `∑_{G ∈ graphsWithEdges n M} |plantedMatch G - gnpWeight G|`!
      have hR_sm : ω₀ n * σ_bin ≤ (1 / 8 : ℝ) * (p n * (N : ℝ)) := by
        have h1 : (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := hpN_ge
        have hsq : σ_bin ≤ Real.sqrt (p n * (N : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
        have hroot : 8 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          have h43 : (256 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
            le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num))
          nlinarith only [h1, h43, sq_nonneg (Real.log (n : ℝ))]
        have ha := mul_le_mul hω₀_le_log hsq hσ_bin_pos.le hlogn_pos.le
        have hb := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 8 : ℝ) * Real.sqrt (p n * (N : ℝ)) by linarith only [hroot]) (Real.sqrt_nonneg (p n * (N : ℝ)))
        rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hb
        linarith only [ha, hb]
      have hin_per_M : ∀ M ∈ (Finset.range (N + 1)).filter W₀,
          ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|
            ≤ (12 * η₁) * (((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)) := by
        intro M hM_mem
        have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hM_mem).1)
        have hMW₀ : |(M : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin := (Finset.mem_filter.mp hM_mem).2
        have hMW : |(M : ℝ) - p n * (N : ℝ)| ≤ ω n * σ_bin :=
          le_trans hMW₀ (mul_le_mul_of_nonneg_right (hω₀_le_ω n) hσ_bin_pos.le)
        set BinN : ℝ := ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)
        have hBinN_nn : 0 ≤ BinN := by dsimp only [BinN]; positivity
        have hM_ab := abs_le.mp hMW
        have hMlo_M : M_minus n (p n) (ω n) ≤ M := by
          unfold M_minus
          by_cases hneg : p n * (N : ℝ) - ω n * σ_bin ≤ 0
          · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
          · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
        have hMhi_M : M ≤ M_plus n (p n) (ω n) := by
          unfold M_plus
          exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (N : ℝ) + ω n * σ_bin by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
        have hK1_M := K_gnm_monotone_m (by have := hs.1; omega) hMlo_M hM_le hη1
        have hK2_M := K_gnm_monotone_m (by have := hs.1; omega) hMhi_M (min_le_right _ _) hη1
        have htv_all_M : tvDist (plantedAllGnmWeight n M (k n)) (gnmUnifWeight n M) ≤ η₁ :=
          ((hqp M hM_le hMW).1 (k n) (by omega)
            (le_trans (by exact_mod_cast (show k n - K_gnm n M (1 / ω n) ≤ k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
              (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1_M) (by positivity))))).2.1
        -- Uniform `log_hypergeom_linearization` for EVERY `σ ∈ T_m` at `M` vs `m`:
        set L_shift : ℝ := ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))
        set δ_lin : ℝ := 6000 * ω₀ n / Real.log (n : ℝ) + 6000 * (ω₀ n) ^ 2 / Real.log (n : ℝ)
        have hδ_lin_le : δ_lin ≤ η₁ / 5 := by
          dsimp only [δ_lin]
          linarith only [herr,
            show 6000 * ω₀ n / Real.log (n : ℝ) = (1 / 5 : ℝ) * (30000 * ω₀ n / Real.log (n : ℝ)) by ring,
            show 6000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = (1 / 5 : ℝ) * (30000 * (ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring]
        have hM_N2 : (M : ℝ) ≤ (N : ℝ) / 2 := by
          have h1 : (M : ℝ) ≤ (9 / 8 : ℝ) * (p n * (N : ℝ)) := by linarith only [(abs_le.mp hMW₀).2, hR_sm]
          nlinarith only [h1, hp_le14, hN_pos]
        have hm_N2 : (m : ℝ) ≤ (N : ℝ) / 2 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
        have hm_dev0 : |(m : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin := by
          have h1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))], by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
          nlinarith only [h1, hω₀4, hσ_bin_20]
        have hN_100 : 100 ≤ N := by
          have : (100 : ℝ) ≤ (N : ℝ) := by
            have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs.1
            nlinarith only [hN_ge, hnR]
          exact_mod_cast this
        have hN_200 : 200 ≤ N := by
          have : (200 : ℝ) ≤ (N : ℝ) := by
            have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs.1
            nlinarith only [hN_ge, hnR]
          exact_mod_cast this
        have hΔM_N8 : ω₀ n * σ_bin ≤ (N : ℝ) / 8 := by nlinarith only [hR_sm, hp_le14, hN_pos]
        have hlin_sig : ∀ σ ∈ T_m,
            0 < ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ)) ∧
            0 < ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) ∧
            |Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
              - Real.log ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
              + L_shift| ≤ δ_lin := by
          intro σ hσ
          have hFi := hF_Tm σ hσ
          have hM_feas : M ≤ N - (monoEdges σ).card := by
            have h1 : (M : ℝ) + ((monoEdges σ).card : ℝ) ≤ (N : ℝ) := by linarith only [hM_N2, hFi.2.2.1, hN_pos]
            have h2 : M + (monoEdges σ).card ≤ N := by exact_mod_cast h1
            omega
          have hm_feas : m ≤ N - (monoEdges σ).card := by
            have h1 : (m : ℝ) + ((monoEdges σ).card : ℝ) ≤ (N : ℝ) := by linarith only [hm_N2, hFi.2.2.1, hN_pos]
            have h2 : m + (monoEdges σ).card ≤ N := by exact_mod_cast h1
            omega
          refine ⟨div_pos (Nat.cast_pos.mpr (Nat.choose_pos hM_feas)) (Nat.cast_pos.mpr (Nat.choose_pos hM_le)),
            div_pos (Nat.cast_pos.mpr (Nat.choose_pos hm_feas)) (Nat.cast_pos.mpr (Nat.choose_pos hm_le)), ?_⟩
          have hl := log_hypergeom_linearization (N := N) (F := (monoEdges σ).card) (F_bal := F_bal) (m := m) (M := M)
            (p := p n) (ΔM := ω₀ n * σ_bin) hN_100 hp_pos hp_le14 hFi.1 hFi.2.2.1 hm_N2 hM_N2 hm_dev0 hMW₀ hΔM_N8
          -- Bound RHS of `hl` by `δ_lin`:
          have hMm_le : |(M : ℝ) - (m : ℝ)| ≤ 2 * ω₀ n * σ_bin := by
            have h1 := abs_sub_le (M : ℝ) (p n * (N : ℝ)) (m : ℝ)
            rw [abs_sub_comm (p n * (N : ℝ)) (m : ℝ)] at h1
            linarith only [h1, hMW₀, hm_dev0]
          have hσ_le_N : σ_bin ≤ Real.sqrt (p n) * (n : ℝ) := by
            dsimp only [σ_bin]
            have h1 : p n * (1 - p n) * (N : ℝ) ≤ p n * (n : ℝ) ^ 2 := by
              have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hn_pos]
              have h1p_le : 1 - p n ≤ 1 := by linarith only [hp_pos]
              have ha : p n * (1 - p n) ≤ p n := by nlinarith only [hp_pos, h1p_le]
              exact mul_le_mul ha hN_le hN_pos.le hp_pos.le
            have h2 := Real.sqrt_le_sqrt h1
            rwa [Real.sqrt_mul hp_pos.le, Real.sqrt_sq hn_pos.le] at h2
          -- Term 1: `2 * ω₀ * σ_bin * (2 * (k / q_m) / N) ≤ 200 * ω₀ / log n`:
          have ht1 : (2 * ω₀ n * σ_bin) * (2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ)) ≤ 200 * ω₀ n / Real.log (n : ℝ) := by
            have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
            have hk_le : (k n : ℝ) ≤ 4 * p n * (n : ℝ) / Real.log (n : ℝ) := by
              have h1 : (1 / 2 : ℝ) * Real.log (n : ℝ) / (2 * p n) ≤ (n : ℝ) / (k n : ℝ) := hs.2.2.2.2.2.1
              have h2 : (1 / 4 : ℝ) * Real.log (n : ℝ) * (k n : ℝ) ≤ p n * (n : ℝ) := by
                have ha := (div_le_div_iff₀ (show 0 < 2 * p n by positivity) hk_pos).mp h1
                nlinarith only [ha]
              rw [le_div_iff₀ hlogn_pos]; nlinarith only [h2]
            have hdiff_N : 2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ) ≤ 64 / ((n : ℝ) * Real.log (n : ℝ)) := by
              have h1 : (((monoEdges σ).card - F_bal : ℕ) : ℝ) ≤ 8 * (n : ℝ) / Real.log (n : ℝ) := by
                have ha := div_le_div₀ (by positivity) hk_le (by positivity : 0 < (1 / 2 : ℝ) * p n) hqm_ge
                have hrw : 4 * p n * (n : ℝ) / Real.log (n : ℝ) / ((1 / 2 : ℝ) * p n) = 8 * (n : ℝ) / Real.log (n : ℝ) := by
                  field_simp [hp_pos.ne', hlogn_pos.ne']; ring
                linarith only [hFi.2.1, ha, hrw]
              have h2 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
                (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
              have hrw : 2 * (8 * (n : ℝ) / Real.log (n : ℝ)) / ((n : ℝ) ^ 2 / 4) = 64 / ((n : ℝ) * Real.log (n : ℝ)) := by
                field_simp [hn_pos.ne', hlogn_pos.ne']; ring
              linarith only [h2, hrw]
            have hsqrt_p : Real.sqrt (p n) ≤ 1 := by
              rw [Real.sqrt_le_one]; linarith only [hp_le14]
            have hσ_le_n : σ_bin ≤ (n : ℝ) := by nlinarith only [hσ_le_N, hsqrt_p, hn_pos]
            have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hσ_le_n (show 0 ≤ 2 * ω₀ n by linarith only [hω₀4]))
              hdiff_N (by positivity) (by positivity)
            have hrw : 2 * ω₀ n * (n : ℝ) * (64 / ((n : ℝ) * Real.log (n : ℝ))) = 128 * ω₀ n / Real.log (n : ℝ) := by
              field_simp [hn_pos.ne', hlogn_pos.ne']; ring
            have hnn_w : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
            linarith only [hprod, hrw, hnn_w,
              show 128 * ω₀ n / Real.log (n : ℝ) = 128 * (ω₀ n / Real.log (n : ℝ)) by ring,
              show 200 * ω₀ n / Real.log (n : ℝ) = 200 * (ω₀ n / Real.log (n : ℝ)) by ring]
          -- Term 2: `(2 * ω₀ * σ_bin) * (4 * (F / N)²) ≤ 5000 * ω₀ / log n`:
          have ht2 : (2 * ω₀ n * σ_bin) * (4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2) ≤ 5000 * ω₀ n / Real.log (n : ℝ) := by
            have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
            have hFN2 : 4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2 ≤ 256 / (k n : ℝ) ^ 2 := by
              have h1 := pow_le_pow_left₀ (by positivity) hFi.2.2.2.1 2
              have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)
              linarith only [h2, show 4 * (8 / (k n : ℝ)) ^ 2 = 256 / (k n : ℝ) ^ 2 by ring]
            have hσ_k2 : σ_bin / (k n : ℝ) ^ 2 ≤ 9 / Real.log (n : ℝ) := by
              have hk_lo_p : (1 / 3 : ℝ) * (n : ℝ) * p n / Real.log (n : ℝ) ≤ (k n : ℝ) := by
                have h1 := hs.2.2.2.2.2.2.1
                rw [div_le_iff₀ hlogn_pos]
                have ha := (div_le_iff₀ hk_pos).mp h1
                have hb := mul_le_mul_of_nonneg_right ha hp_pos.le
                have hrw : 3 * Real.log (n : ℝ) / p n * (k n : ℝ) * p n = 3 * Real.log (n : ℝ) * (k n : ℝ) := by
                  field_simp [hp_pos.ne']
                linarith only [hb, hrw]
              have hnp32 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) * (p n) ^ (3 / 2 : ℝ) := by
                have h1 := Real.rpow_le_rpow (by positivity) hplo (by norm_num : (0 : ℝ) ≤ 3 / 2)
                rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
                  show -(2 / 3 : ℝ) * (3 / 2 : ℝ) = -1 by norm_num,
                  ← Real.rpow_natCast (Real.log (n : ℝ)) 2, ← Real.rpow_mul hlogn_pos.le,
                  show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h1
                have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
                have hinv : (n : ℝ) * (n : ℝ) ^ (-1 : ℝ) = 1 := by
                  rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hn_pos.ne'
                rw [← mul_assoc, hinv, one_mul] at h2; exact h2
              have hp32_eq : (p n) ^ (3 / 2 : ℝ) = Real.sqrt (p n) * p n := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hp_pos.ne']; congr 1; norm_num
              have hsq_k : (1 / 9 : ℝ) * (n : ℝ) ^ 2 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2 ≤ (k n : ℝ) ^ 2 := by
                have h1 := pow_le_pow_left₀ (by positivity) hk_lo_p 2
                rw [div_pow, mul_pow, mul_pow] at h1; linarith only [h1, show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
              have hdiv_le : σ_bin / (k n : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (p n) ^ (3 / 2 : ℝ)) := by
                have h1 := div_le_div₀ (by positivity) hσ_le_N (by positivity : 0 < (1 / 9 : ℝ) * (n : ℝ) ^ 2 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2) hsq_k
                have hrw : Real.sqrt (p n) * (n : ℝ) / ((1 / 9 : ℝ) * (n : ℝ) ^ 2 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2)
                    = 9 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (p n) ^ (3 / 2 : ℝ)) := by
                  rw [hp32_eq]
                  have hsqp : Real.sqrt (p n) * Real.sqrt (p n) = p n := Real.mul_self_sqrt hp_pos.le
                  field_simp [hn_pos.ne', hp_pos.ne', hlogn_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']
                  nlinarith only [hsqp]
                linarith only [h1, hrw]
              have h2 := div_le_div_of_nonneg_left (show 0 ≤ 9 * (Real.log (n : ℝ)) ^ 2 by positivity) (by positivity) hnp32
              have hrw2 : 9 * (Real.log (n : ℝ)) ^ 2 / (Real.log (n : ℝ)) ^ 3 = 9 / Real.log (n : ℝ) := by
                field_simp [hlogn_pos.ne']
              linarith only [hdiv_le, h2, hrw2]
            have hprod := mul_le_mul_of_nonneg_left hFN2 (show 0 ≤ 2 * ω₀ n * σ_bin by positivity)
            have hprod2 := mul_le_mul_of_nonneg_left hσ_k2 (show 0 ≤ 512 * ω₀ n by linarith only [hω₀4])
            have hrw1 : (2 * ω₀ n * σ_bin) * (256 / (k n : ℝ) ^ 2) = 512 * ω₀ n * (σ_bin / (k n : ℝ) ^ 2) := by ring
            have hrw2 : 512 * ω₀ n * (9 / Real.log (n : ℝ)) = 4608 * (ω₀ n / Real.log (n : ℝ)) := by ring
            have hnn_w : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
            linarith only [hprod, hprod2, hrw1, hrw2, hnn_w,
              show 5000 * ω₀ n / Real.log (n : ℝ) = 5000 * (ω₀ n / Real.log (n : ℝ)) by ring]
          -- Term 3: `(2 * ω₀ * σ_bin) * (4 * F * (ω₀ * σ_bin) / N²) ≤ 200 * ω₀² / log n`:
          have ht3 : (2 * ω₀ n * σ_bin) * (4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2)
              ≤ 200 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by
            -- `8 * ω₀² * (F / N) * (σ_bin² / N) = 8 * ω₀² * (F / N) * p * (1 - p) ≤ 8 * ω₀² * (8 / k) * (2 / log n) ≤ 128 * ω₀² / log n`!
            have hσ2 : σ_bin ^ 2 / (N : ℝ) = p n * (1 - p n) := by
              rw [show σ_bin ^ 2 = p n * (1 - p n) * (N : ℝ) from Real.sq_sqrt (by positivity)]
              field_simp [hN_pos.ne']
            have hid : (2 * ω₀ n * σ_bin) * (4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2)
                = 8 * (ω₀ n) ^ 2 * (((monoEdges σ).card : ℝ) / (N : ℝ)) * (σ_bin ^ 2 / (N : ℝ)) := by ring
            rw [hid, hσ2]
            have hFN : ((monoEdges σ).card : ℝ) / (N : ℝ) ≤ 1 := le_trans hFi.2.2.2.1 (by
              rw [div_le_one (Nat.cast_pos.mpr hs.2.1)]
              have h1 : (8 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
                le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num))
              linarith only [h1, hs.2.2.2.1])
            have hp_2 : p n * (1 - p n) ≤ 2 / Real.log (n : ℝ) := by
              have h1 : p n ≤ 2 / Real.log (n : ℝ) := le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
              nlinarith only [h1, hp_pos]
            have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hFN (show 0 ≤ 8 * (ω₀ n) ^ 2 by positivity)) hp_2 (by positivity) (by positivity)
            have hnn_w2 : 0 ≤ (ω₀ n) ^ 2 / Real.log (n : ℝ) := by positivity
            linarith only [hprod, hnn_w2,
              show 8 * (ω₀ n) ^ 2 * 1 * (2 / Real.log (n : ℝ)) = 16 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring,
              show 200 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 200 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring]
          have hmul_rhs : |(M : ℝ) - (m : ℝ)| * (2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ)
                + 4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2
                + 4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2)
              ≤ (2 * ω₀ n * σ_bin) * (2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ))
                + (2 * ω₀ n * σ_bin) * (4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2)
                + (2 * ω₀ n * σ_bin) * (4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2) := by
            have := mul_le_mul_of_nonneg_right hMm_le (by positivity : 0 ≤ 2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ)
              + 4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2
              + 4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2)
            linarith only [this, show (2 * ω₀ n * σ_bin) * (2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ)
                + 4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2
                + 4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2)
              = (2 * ω₀ n * σ_bin) * (2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ))
                + (2 * ω₀ n * σ_bin) * (4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2)
                + (2 * ω₀ n * σ_bin) * (4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2) by ring]
          dsimp only [L_shift, δ_lin]
          have hnn_w : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
          have hnn_w2 : 0 ≤ (ω₀ n) ^ 2 / Real.log (n : ℝ) := by positivity
          linarith only [hl, hmul_rhs, ht1, ht2, ht3, hnn_w, hnn_w2,
            show 200 * ω₀ n / Real.log (n : ℝ) = 200 * (ω₀ n / Real.log (n : ℝ)) by ring,
            show 5000 * ω₀ n / Real.log (n : ℝ) = 5000 * (ω₀ n / Real.log (n : ℝ)) by ring,
            show 6000 * ω₀ n / Real.log (n : ℝ) = 6000 * (ω₀ n / Real.log (n : ℝ)) by ring,
            show 200 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 200 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring,
            show 6000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 6000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring]
        -- Consequence 1: `exp(-L_shift - δ_lin) * E_m[Y_{T_m}] ≤ E_M[Y_{T_m}] ≤ exp(-L_shift + δ_lin) * E_m[Y_{T_m}]`!
        have hEM_Tm_bounds : Real.exp (-L_shift - δ_lin) * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ))
              ≤ gnmExp n M (fun H => (coloringSubsetCount T_m H : ℝ)) ∧
            gnmExp n M (fun H => (coloringSubsetCount T_m H : ℝ))
              ≤ Real.exp (-L_shift + δ_lin) * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) := by
          rw [gnmExp_coloringSubsetCount, gnmExp_coloringSubsetCount, Finset.mul_sum, Finset.mul_sum]
          constructor <;> refine Finset.sum_le_sum fun σ hσ => ?_
          · rw [← card_monoEdges σ]
            obtain ⟨hP_M, hP_m, hlin⟩ := hlin_sig σ hσ
            have h1 := (abs_le.mp hlin).1
            have h2 : Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                ≥ (-L_shift - δ_lin) + Real.log ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by linarith only [h1]
            have h3 := Real.exp_le_exp.mpr h2
            rwa [Real.exp_log hP_M, Real.exp_add, Real.exp_log hP_m] at h3
          · rw [← card_monoEdges σ]
            obtain ⟨hP_M, hP_m, hlin⟩ := hlin_sig σ hσ
            have h1 := (abs_le.mp hlin).2
            have h2 : Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                ≤ (-L_shift + δ_lin) + Real.log ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by linarith only [h1]
            have h3 := Real.exp_le_exp.mpr h2
            rwa [Real.exp_log hP_M, Real.exp_add, Real.exp_log hP_m] at h3
        have hEM_Tm_pos : 0 < gnmExp n M (fun H => (coloringSubsetCount T_m H : ℝ)) :=
          lt_of_lt_of_le (mul_pos (Real.exp_pos _) hEm_Tm_pos) hEM_Tm_bounds.1
        -- Consequence 2: For every `σ ∈ T_m`, `plantedPriorWeight m T_m σ` is within `exp(± 2 δ_lin)` of `plantedPriorWeight M T_m σ`,
        -- and `Bin(N - F(σ), pPlant p σ, M)` is within `exp(± η₁)` of `BinN`!
        have hweight_ratio : ∀ σ ∈ T_m,
            Real.exp (-(2 * η₁)) * (plantedPriorWeight M T_m σ * BinN)
              ≤ plantedPriorWeight m T_m σ * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ)
                  * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M)) ∧
            plantedPriorWeight m T_m σ * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ)
                  * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M))
              ≤ Real.exp (2 * η₁) * (plantedPriorWeight M T_m σ * BinN) := by
          intro σ hσ
          obtain ⟨hP_M, hP_m, hlin⟩ := hlin_sig σ hσ
          have hFi := hF_Tm σ hσ
          have hclt_r := binomial_ratio_local_clt_close (N := N) (F := (monoEdges σ).card) (M := M)
            (p := p n) (R := ω₀ n) hN_200 hp_pos hp_le14 hFi.2.2.1 (by linarith only [hω₀4]) hσ_bin_20 hMW₀ hR_sm
          dsimp only at hclt_r
          have hclt_le : 400 * (ω₀ n) ^ 3 / σ_bin
              + 4 * (ω₀ n) ^ 2 * p n * (((monoEdges σ).card : ℝ) / (N : ℝ))
              + 4 * p n * (((monoEdges σ).card : ℝ) / (N : ℝ)) ≤ η₁ := by
            have h1 : 400 * (ω₀ n) ^ 3 / σ_bin ≤ η₁ / 3 := by
              have hσ_lo : (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ σ_bin := by
                have h23 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
                have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn12]
                have hm1 := mul_le_mul h23 hlog1 zero_le_one (Real.rpow_pos_of_pos hn_pos _).le
                rw [mul_one] at hm1
                linarith only [hσ_bin_ge, mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
              have ha := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hω₀4]) hω₀_le_log 3) (by norm_num : (0 : ℝ) ≤ 400))
                (by positivity : 0 < (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) hσ_lo
              have hrw : 400 * (Real.log (n : ℝ)) ^ 3 / ((1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))
                  = 1600 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
              have hfrac_nn : 0 ≤ (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
              linarith only [ha, hrw, hclt, hfrac_nn,
                show 10000 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) = 10000 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ)) by ring]
            have hnn_w : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
            have hnn_w2 : 0 ≤ (ω₀ n) ^ 2 / Real.log (n : ℝ) := by positivity
            have h2 : 4 * (ω₀ n) ^ 2 * p n * (((monoEdges σ).card : ℝ) / (N : ℝ)) ≤ η₁ / 3 := by
              have hp2 : p n ≤ 2 / Real.log (n : ℝ) := le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
              have hFN1 : ((monoEdges σ).card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith only [hFi.2.2.1, hN_pos])
              have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hp2 (show 0 ≤ 4 * (ω₀ n) ^ 2 by positivity)) hFN1 (by positivity) (by positivity)
              rw [mul_one, show 4 * (ω₀ n) ^ 2 * (2 / Real.log (n : ℝ)) = 8 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring] at hprod
              linarith only [hprod, herr, hnn_w, hnn_w2,
                show 30000 * ω₀ n / Real.log (n : ℝ) = 30000 * (ω₀ n / Real.log (n : ℝ)) by ring,
                show 30000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 30000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring]
            have h3 : 4 * p n * (((monoEdges σ).card : ℝ) / (N : ℝ)) ≤ η₁ / 3 := by
              have hp2 : p n ≤ 2 / Real.log (n : ℝ) := le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
              have hFN1 : ((monoEdges σ).card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith only [hFi.2.2.1, hN_pos])
              have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 4)) hFN1 (by positivity) (by positivity)
              rw [mul_one, show 4 * (2 / Real.log (n : ℝ)) = 8 / Real.log (n : ℝ) by ring] at hprod
              have h4 : 8 / Real.log (n : ℝ) ≤ 8 * (ω₀ n / Real.log (n : ℝ)) := by
                have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ω₀ n by linarith only [hω₀4]) (show 0 ≤ 8 / Real.log (n : ℝ) by positivity)
                linarith only [this, show ω₀ n * (8 / Real.log (n : ℝ)) = 8 * (ω₀ n / Real.log (n : ℝ)) by ring]
              linarith only [hprod, h4, herr, hnn_w, hnn_w2,
                show 30000 * ω₀ n / Real.log (n : ℝ) = 30000 * (ω₀ n / Real.log (n : ℝ)) by ring,
                show 30000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 30000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring]
            linarith only [h1, h2, h3]
          -- Express `plantedPriorWeight m T_m σ / plantedPriorWeight M T_m σ`:
          have hpr_m_eq : plantedPriorWeight m T_m σ
              = ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
                / gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) := by
            unfold plantedPriorWeight; simp only [hσ, ite_true, sum_choose_sub_monoEdges_eq hm_le T_m]
            have hch : (((N.choose m : ℕ) : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hm_le)).ne'
            dsimp only [N] at hch ⊢; field_simp [hch, hEm_Tm_pos.ne']
          have hpr_M_eq : plantedPriorWeight M T_m σ
              = ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                / gnmExp n M (fun H => (coloringSubsetCount T_m H : ℝ)) := by
            unfold plantedPriorWeight; simp only [hσ, ite_true, sum_choose_sub_monoEdges_eq hM_le T_m]
            have hch : (((N.choose M : ℕ) : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hM_le)).ne'
            dsimp only [N] at hch ⊢; field_simp [hch, hEM_Tm_pos.ne']
          have hpr_M_pos : 0 < plantedPriorWeight M T_m σ := by rw [hpr_M_eq]; exact div_pos hP_M hEM_Tm_pos
          have hpr_ratio : Real.exp (-(2 * δ_lin)) * plantedPriorWeight M T_m σ ≤ plantedPriorWeight m T_m σ ∧
              plantedPriorWeight m T_m σ ≤ Real.exp (2 * δ_lin) * plantedPriorWeight M T_m σ := by
            have hP_lo : Real.exp (L_shift - δ_lin) * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                ≤ ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
              have h1 := Real.exp_le_exp.mpr (show L_shift - δ_lin + Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                ≤ Real.log ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) by linarith only [(abs_le.mp hlin).2])
              rwa [Real.exp_add, Real.exp_log hP_M, Real.exp_log hP_m] at h1
            have hP_hi : ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
                ≤ Real.exp (L_shift + δ_lin) * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ)) := by
              have h1 := Real.exp_le_exp.mpr (show Real.log ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
                ≤ L_shift + δ_lin + Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ)) by linarith only [(abs_le.mp hlin).1])
              rwa [Real.exp_add, Real.exp_log hP_M, Real.exp_log hP_m] at h1
            rw [hpr_m_eq, hpr_M_eq]
            constructor
            · rw [mul_div_assoc', div_le_div_iff₀ hEM_Tm_pos hEm_Tm_pos]
              have hmul := mul_le_mul hP_lo hEM_Tm_bounds.1 (by positivity) (by positivity)
              have hexp : Real.exp (L_shift - δ_lin) * Real.exp (-L_shift - δ_lin) = Real.exp (-(2 * δ_lin)) := by
                rw [← Real.exp_add]; congr 1; ring
              have hrw : Real.exp (L_shift - δ_lin) * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                    * (Real.exp (-L_shift - δ_lin) * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)))
                  = Real.exp (-(2 * δ_lin)) * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                    * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) := by rw [← hexp]; ring
              linarith only [hmul, hrw]
            · rw [mul_div_assoc', div_le_div_iff₀ hEm_Tm_pos hEM_Tm_pos]
              have hmul := mul_le_mul hP_hi hEM_Tm_bounds.2 (by positivity) (by positivity)
              have hexp : Real.exp (L_shift + δ_lin) * Real.exp (-L_shift + δ_lin) = Real.exp (2 * δ_lin) := by
                rw [← Real.exp_add]; congr 1; ring
              have hrw : Real.exp (L_shift + δ_lin) * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                    * (Real.exp (-L_shift + δ_lin) * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)))
                  = Real.exp (2 * δ_lin) * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                    * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) := by rw [← hexp]; ring
              linarith only [hmul, hrw]
          have hpPl_def : pPlant (p n) σ = p n * (N : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ) := rfl
          have hbin_lo : Real.exp (-η₁) * BinN
              ≤ (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M) := by
            rw [hpPl_def]
            have h1 := Real.exp_le_exp.mpr (show -η₁ ≤ Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ)
                * (p n * (N : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ)) ^ M
                * (1 - p n * (N : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ)) ^ (N - (monoEdges σ).card - M) / BinN) by
              linarith only [(abs_le.mp hclt_r.2.2).1, hclt_le])
            rw [Real.exp_log (div_pos hclt_r.2.1 hclt_r.1)] at h1
            exact (le_div_iff₀ hclt_r.1).mp h1
          have hbin_hi : (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M)
              ≤ Real.exp η₁ * BinN := by
            rw [hpPl_def]
            have h1 := Real.exp_le_exp.mpr (show Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ)
                * (p n * (N : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ)) ^ M
                * (1 - p n * (N : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ)) ^ (N - (monoEdges σ).card - M) / BinN) ≤ η₁ by
              linarith only [(abs_le.mp hclt_r.2.2).2, hclt_le])
            rw [Real.exp_log (div_pos hclt_r.2.1 hclt_r.1)] at h1
            exact (div_le_iff₀ hclt_r.1).mp h1
          have hpr_m_nn : 0 ≤ plantedPriorWeight m T_m σ := by unfold plantedPriorWeight; split_ifs; positivity
          have hbin_nn : 0 ≤ (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M) := by
            rw [hpPl_def]; exact hclt_r.2.1.le
          constructor
          · have hm := mul_le_mul hpr_ratio.1 hbin_lo (mul_nonneg (Real.exp_pos _).le hBinN_nn) hpr_m_nn
            have hexp : Real.exp (-(2 * η₁)) ≤ Real.exp (-(2 * δ_lin)) * Real.exp (-η₁) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hδ_lin_le, hη₁_pos])
            have h2 := mul_le_mul_of_nonneg_right hexp (mul_nonneg hpr_M_pos.le hBinN_nn)
            linarith only [hm, h2, show Real.exp (-(2 * δ_lin)) * plantedPriorWeight M T_m σ * (Real.exp (-η₁) * BinN)
              = Real.exp (-(2 * δ_lin)) * Real.exp (-η₁) * (plantedPriorWeight M T_m σ * BinN) by ring]
          · have hm := mul_le_mul hpr_ratio.2 hbin_hi hbin_nn (mul_nonneg (Real.exp_pos _).le hpr_M_pos.le)
            have hexp : Real.exp (2 * δ_lin) * Real.exp η₁ ≤ Real.exp (2 * η₁) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hδ_lin_le, hη₁_pos])
            have h2 := mul_le_mul_of_nonneg_right hexp (mul_nonneg hpr_M_pos.le hBinN_nn)
            linarith only [hm, h2, show Real.exp (2 * δ_lin) * plantedPriorWeight M T_m σ * (Real.exp η₁ * BinN)
              = Real.exp (2 * δ_lin) * Real.exp η₁ * (plantedPriorWeight M T_m σ * BinN) by ring]
        -- Consequence 3: Pointwise on `G ∈ graphsWithEdges n M`:
        -- `plantedMatchGnpWeight G ∈ [exp(-2 η₁), exp(2 η₁)] * (BinN * plantedGnmWeight M T_m G)`!
        have hpt_G : ∀ G ∈ graphsWithEdges n M,
            |plantedMatchGnpWeight (p n) m T_m G - BinN * plantedGnmWeight M T_m G|
              ≤ (4 * η₁) * (BinN * plantedGnmWeight M T_m G) := by
          intro G hG
          have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
          have hterm_eq : ∀ σ ∈ T_m,
              plantedKernelGnp (pPlant (p n) σ) σ G
                = ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ)
                    * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M))
                  * plantedKernelGnm M σ G := by
            intro σ _
            unfold plantedKernelGnp plantedKernelGnm
            simp only [hc, true_and]
            split_ifs with hprop
            · have hfeas : M ≤ N - (monoEdges σ).card := by rw [← hc]; exact edgeCard_le_choose_two_sub_monoEdges hprop
              have hch : (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hfeas)).ne'
              dsimp only [N] at hch ⊢; field_simp [hch]
            · simp
          have hsum_match : plantedMatchGnpWeight (p n) m T_m G
              = ∑ σ ∈ T_m, plantedPriorWeight m T_m σ
                  * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ)
                      * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M))
                  * plantedKernelGnm M σ G := by
            unfold plantedMatchGnpWeight
            rw [← Finset.sum_subset (Finset.subset_univ T_m) (fun σ _ hnot => by unfold plantedPriorWeight; simp [hnot])]
            exact Finset.sum_congr rfl fun σ hσ => by rw [hterm_eq σ hσ]; ring
          have hsum_gnm : BinN * plantedGnmWeight M T_m G
              = ∑ σ ∈ T_m, (plantedPriorWeight M T_m σ * BinN) * plantedKernelGnm M σ G := by
            unfold plantedGnmWeight
            rw [← Finset.sum_subset (Finset.subset_univ T_m) (fun σ _ hnot => by unfold plantedPriorWeight; simp [hnot]),
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun σ _ => by ring
          have hk_nn : ∀ σ : Fin n → Fin (k n), 0 ≤ plantedKernelGnm M σ G := fun σ => by
            unfold plantedKernelGnm; split_ifs <;> positivity
          have hlo : Real.exp (-(2 * η₁)) * (BinN * plantedGnmWeight M T_m G) ≤ plantedMatchGnpWeight (p n) m T_m G := by
            rw [hsum_match, hsum_gnm, Finset.mul_sum]
            refine Finset.sum_le_sum fun σ hσ => ?_
            have h1 := mul_le_mul_of_nonneg_right (hweight_ratio σ hσ).1 (hk_nn σ)
            linarith only [h1, mul_assoc (Real.exp (-(2 * η₁))) (plantedPriorWeight M T_m σ * BinN) (plantedKernelGnm M σ G)]
          have hhi : plantedMatchGnpWeight (p n) m T_m G ≤ Real.exp (2 * η₁) * (BinN * plantedGnmWeight M T_m G) := by
            rw [hsum_match, hsum_gnm, Finset.mul_sum]
            refine Finset.sum_le_sum fun σ hσ => ?_
            have h1 := mul_le_mul_of_nonneg_right (hweight_ratio σ hσ).2 (hk_nn σ)
            linarith only [h1, mul_assoc (Real.exp (2 * η₁)) (plantedPriorWeight M T_m σ * BinN) (plantedKernelGnm M σ G)]
          have hη₁_sm : 2 * η₁ ≤ 1 / 4 := by have : η₁ ≤ 1 / 16 := min_le_right _ _; linarith only [this]
          have hexp_lo : 1 - 4 * η₁ ≤ Real.exp (-(2 * η₁)) := by linarith [Real.add_one_le_exp (-(2 * η₁)), hη₁_pos]
          have hexp_hi : Real.exp (2 * η₁) ≤ 1 + 4 * η₁ := by
            have h1 := Real.add_one_le_exp (-(2 * η₁))
            have h2 : 1 - 2 * η₁ ≤ (Real.exp (2 * η₁))⁻¹ := by rw [← Real.exp_neg]; linarith only [h1]
            have h3 : Real.exp (2 * η₁) ≤ 1 / (1 - 2 * η₁) := by
              rw [le_div_iff₀ (by linarith only [hη₁_sm])]
              have ha := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (2 * η₁)).le
              rwa [mul_inv_cancel₀ (Real.exp_pos (2 * η₁)).ne'] at ha
            have h4 : 1 / (1 - 2 * η₁) ≤ 1 + 4 * η₁ := by
              rw [div_le_iff₀ (by linarith only [hη₁_sm])]; nlinarith only [hη₁_sm, hη₁_pos]
            exact le_trans h3 h4
          have hgnm_nn : 0 ≤ BinN * plantedGnmWeight M T_m G := by
            rw [hsum_gnm]; refine Finset.sum_nonneg fun σ _ => mul_nonneg (mul_nonneg (by unfold plantedPriorWeight; split_ifs; positivity) hBinN_nn) (hk_nn σ)
          rw [abs_le]; constructor
          · nlinarith only [hlo, hexp_lo, hgnm_nn]
          · nlinarith only [hhi, hexp_hi, hgnm_nn]
        -- Consequence 4: Bound `TV(G*_{T_m}(n, M), G*_all(n, M)) ≤ η₁` using `hstruct` (`log_Z_all_unit_edge_linearization`) + `hEM_Tm_bounds` + `hgap_m`!
        have htv_Tm_all_M : tvDist (plantedGnmWeight M T_m) (plantedAllGnmWeight n M (k n)) ≤ η₁ := by
          have hsym : tvDist (plantedGnmWeight M T_m) (plantedAllGnmWeight n M (k n))
              = tvDist (plantedAllGnmWeight n M (k n)) (plantedGnmWeight M T_m) := by
            unfold tvDist; congr 1; exact Finset.sum_congr rfl fun G _ => abs_sub_comm _ _
          rw [hsym]
          refine le_trans (tvDist_plantedGnm_subset_le hM_le (Finset.subset_univ T_m) hEM_Tm_pos) ?_
          -- Compare `E_M[Y_all] / E_M[Y_{T_m}]`:
          have hE_all_eq : ∀ M' : ℕ, gnmExp n M' (fun H => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin (k n))) H : ℝ))
              = ((k n).factorial : ℝ) * gnmExp n M' (fun H => Z_all H (k n)) := fun M' => by
            unfold Z_all Y_all gnmExp
            have hpt : ∀ H : SimpleGraph (Fin n),
                (coloringSubsetCount Finset.univ H : ℝ) = (Fintype.card (H.Coloring (Fin (k n))) : ℝ) := fun H => by
              rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
            simp_rw [hpt]; rw [← Finset.sum_div, div_right_comm, mul_div_cancel₀ _ hfac_pos.ne']
          have hlin_all := hs.2.2.2.2.2.2.2.2.2 M hM_le hMW₀
          have hEm_all_pos : 0 < gnmExp n m (fun H => Z_all H (k n)) := by
            have h1 : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) ≤ gnmExp n m (fun H => Z_all H (k n)) := by
              unfold Z_tame Z_all Y_all tameColoringCount gnmExp
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => div_le_div_of_nonneg_right ?_ hfac_pos.le) (Nat.cast_nonneg _)
              rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
            exact lt_of_lt_of_le hsm_m.2.2.2.1 h1
          have hEM_all_pos : 0 < gnmExp n M (fun H => Z_all H (k n)) := by
            have h1 : gnmExp n M (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ)
                ≤ gnmExp n M (fun H => Z_all H (k n)) := by
              rw [div_le_iff₀ hfac_pos, mul_comm, ← hE_all_eq M]
              unfold gnmExp; refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => ?_) (Nat.cast_nonneg _)
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T_m))
            exact lt_of_lt_of_le (div_pos hEM_Tm_pos hfac_pos) h1
          have hEM_all_ub : gnmExp n M (fun H => Z_all H (k n))
              ≤ Real.exp (-L_shift + (δ_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ)))) * gnmExp n m (fun H => Z_all H (k n)) := by
            have h1 := Real.exp_le_exp.mpr (show Real.log (gnmExp n M (fun H => Z_all H (k n)))
                ≤ (-L_shift + (δ_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ)))) + Real.log (gnmExp n m (fun H => Z_all H (k n))) by
              dsimp only [L_shift, δ_lin]
              have hnn_w : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
              have hnn_w2 : 0 ≤ (ω₀ n) ^ 2 / Real.log (n : ℝ) := by positivity
              linarith only [(abs_le.mp hlin_all).2, hnn_w, hnn_w2,
                show 1000 * ω₀ n / Real.log (n : ℝ) = 1000 * (ω₀ n / Real.log (n : ℝ)) by ring,
                show 6000 * ω₀ n / Real.log (n : ℝ) = 6000 * (ω₀ n / Real.log (n : ℝ)) by ring,
                show 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 1000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring,
                show 6000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 6000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring])
            rwa [Real.exp_add, Real.exp_log hEM_all_pos, Real.exp_log hEm_all_pos] at h1
          have hEm_all_le_Tm : gnmExp n m (fun H => Z_all H (k n))
              ≤ (1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) * (gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ)) := by
            have hZT : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
                = gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ) := by
              unfold Z_tame tameColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
            rw [← hZT]
            have h1 := (div_le_iff₀ hsm_m.2.2.2.1).mp hgap_m
            have h2 : (1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) * gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
                = gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
                  + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) * gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) := by ring
            dsimp only [t_m, L2_m, q_m, N] at h1 h2 ⊢
            linarith only [h1, h2]
          have hkp_le : 40 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) ≤ η₁ := by
            have hmono := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hs.2.2.2.1 (by linarith only [hε0] : -(ε / 32 : ℝ) ≤ 0)
            linarith only [hgap, mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 40)]
          have hrat_ub : gnmExp n M (fun H => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin (k n))) H : ℝ))
              ≤ Real.exp (2 * δ_lin + 20 * (k n : ℝ) ^ (-(ε / 32 : ℝ)))
                * gnmExp n M (fun H => (coloringSubsetCount T_m H : ℝ)) := by
            rw [hE_all_eq M]
            have h1 := mul_le_mul_of_nonneg_left (le_trans hEM_all_ub (mul_le_mul_of_nonneg_left hEm_all_le_Tm (Real.exp_pos _).le)) hfac_pos.le
            have h1p : 1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) ≤ Real.exp (4 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) := by
              linarith [Real.add_one_le_exp (4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)))]
            have h2 : Real.exp (-L_shift + (δ_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ))))
                  * (1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)))
                ≤ Real.exp (2 * δ_lin + 20 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) * Real.exp (-L_shift - δ_lin) := by
              have ha := mul_le_mul_of_nonneg_left h1p (Real.exp_pos (-L_shift + (δ_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ))))).le
              rw [← Real.exp_add] at ha
              rw [← Real.exp_add]
              exact le_trans ha (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl))
            have h3 := mul_le_mul_of_nonneg_right h2 hEm_Tm_pos.le
            have h4 := mul_le_mul_of_nonneg_left hEM_Tm_bounds.1 (Real.exp_pos (2 * δ_lin + 20 * (k n : ℝ) ^ (-(ε / 32 : ℝ)))).le
            have hsimp : ((k n).factorial : ℝ) * (Real.exp (-L_shift + (δ_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ))))
                  * ((1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) * (gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ))))
                = Real.exp (-L_shift + (δ_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ))))
                  * (1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) := by
              field_simp [hfac_pos.ne']
            rw [hsimp] at h1
            linarith only [h1, h3, h4, mul_assoc (Real.exp (2 * δ_lin + 20 * (k n : ℝ) ^ (-(ε / 32 : ℝ))))
              (Real.exp (-L_shift - δ_lin)) (gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)))]
          have hexp_le : Real.exp (2 * δ_lin + 20 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) ≤ 1 + η₁ := by
            have harg : 2 * δ_lin + 20 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) ≤ (9 / 10 : ℝ) * η₁ := by
              linarith only [hδ_lin_le, hkp_le]
            have h1 := Real.exp_le_exp.mpr harg
            have hη_sm : (9 / 10 : ℝ) * η₁ ≤ 1 / 4 := by have : η₁ ≤ 1 / 16 := min_le_right _ _; linarith only [this]
            have h2 : Real.exp ((9 / 10 : ℝ) * η₁) ≤ 1 / (1 - (9 / 10 : ℝ) * η₁) := by
              rw [le_div_iff₀ (by linarith only [hη_sm])]
              have ha := mul_le_mul_of_nonneg_left (show 1 - (9 / 10 : ℝ) * η₁ ≤ (Real.exp ((9 / 10 : ℝ) * η₁))⁻¹ by
                rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-((9 / 10 : ℝ) * η₁))]) (Real.exp_pos ((9 / 10 : ℝ) * η₁)).le
              rwa [mul_inv_cancel₀ (Real.exp_pos ((9 / 10 : ℝ) * η₁)).ne'] at ha
            have h3 : 1 / (1 - (9 / 10 : ℝ) * η₁) ≤ 1 + η₁ := by
              have hη16 : η₁ ≤ 1 / 16 := min_le_right _ _
              rw [div_le_iff₀ (by linarith only [hη_sm])]; nlinarith only [hη16, hη₁_pos]
            exact le_trans h1 (le_trans h2 h3)
          rw [div_le_iff₀ hEM_Tm_pos]
          nlinarith only [hrat_ub, hexp_le, hEM_Tm_pos]
        -- Consequence 5: Combine `hpt_G` + `htv_Tm_all_M` + `htv_all_M` on `graphsWithEdges n M`!
        have hgnp_eq_Bin : ∀ G ∈ graphsWithEdges n M, gnpWeight n (p n) G = BinN * gnmUnifWeight n M G := by
          intro G hG
          have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
          unfold gnpWeight gnmUnifWeight
          simp only [hc, ite_true]
          have hch : (((N.choose M : ℕ) : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hM_le)).ne'
          dsimp only [BinN, N] at hch ⊢; field_simp [hch]
        have htri_M : ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|
            ≤ (∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - BinN * plantedGnmWeight M T_m G|)
              + (∑ G ∈ graphsWithEdges n M, |BinN * plantedGnmWeight M T_m G - BinN * gnmUnifWeight n M G|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun G hG => ?_
          rw [hgnp_eq_Bin G hG]
          exact abs_sub_le _ _ _
        have hterm1 : ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - BinN * plantedGnmWeight M T_m G|
            ≤ (4 * η₁) * BinN := by
          refine le_trans (Finset.sum_le_sum hpt_G) ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have hsum_eq1 : ∑ G ∈ graphsWithEdges n M, plantedGnmWeight M T_m G = 1 := by
            rw [← sum_plantedGnmWeight hM_le T_m hEM_Tm_pos]
            refine Finset.sum_subset (Finset.subset_univ _) fun G _ hnot => ?_
            have hne : G.edgeFinset.card ≠ M := fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
            rw [plantedGnmWeight_eq_radon_nikodym hM_le T_m hEM_Tm_pos G]; unfold gnmUnifWeight; simp [hne]
          rw [hsum_eq1, mul_one]
        have hterm2 : ∑ G ∈ graphsWithEdges n M, |BinN * plantedGnmWeight M T_m G - BinN * gnmUnifWeight n M G|
            ≤ (4 * η₁) * BinN := by
          have hpt : ∀ G ∈ graphsWithEdges n M,
              |BinN * plantedGnmWeight M T_m G - BinN * gnmUnifWeight n M G|
                = BinN * |plantedGnmWeight M T_m G - gnmUnifWeight n M G| := fun G _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg hBinN_nn]
          rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
          have hsub_all : ∑ G ∈ graphsWithEdges n M, |plantedGnmWeight M T_m G - gnmUnifWeight n M G|
              ≤ 2 * tvDist (plantedGnmWeight M T_m) (gnmUnifWeight n M) := by
            unfold tvDist
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (graphsWithEdges n M))
              (fun G _ _ => abs_nonneg (plantedGnmWeight M T_m G - gnmUnifWeight n M G))
            linarith only [h1]
          have htv_tot := tvDist_triangle (plantedGnmWeight M T_m) (plantedAllGnmWeight n M (k n)) (gnmUnifWeight n M)
          have h1 : 2 * tvDist (plantedGnmWeight M T_m) (gnmUnifWeight n M) ≤ 4 * η₁ := by
            linarith only [htv_tot, htv_Tm_all_M, htv_all_M]
          have h2 := mul_le_mul_of_nonneg_left (le_trans hsub_all h1) hBinN_nn
          linarith only [h2, mul_comm BinN (4 * η₁)]
        linarith only [htri_M, hterm1, hterm2, show (0 : ℝ) ≤ η₁ * BinN by positivity]
      -- Sum `hin_per_M` over `M ∈ W₀` (total Binomial mass ≤ 1) and combine with `hout_le`:
      have hin_le : ∑ M ∈ (Finset.range (N + 1)).filter W₀,
            ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|
          ≤ 12 * η₁ := by
        refine le_trans (Finset.sum_le_sum hin_per_M) ?_
        rw [← Finset.mul_sum]
        have hbin_sum1 : ∑ M ∈ (Finset.range (N + 1)).filter W₀,
              ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M) ≤ 1 := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M _ _ => by positivity) ?_
          have h := add_pow (p n) (1 - p n) N; rw [add_sub_cancel, one_pow] at h
          exact le_of_eq ((Finset.sum_congr rfl fun M _ => by ring).trans h.symm)
        nlinarith only [hbin_sum1, hη₁_pos]
      have hη₁_le : η₁ ≤ η / 16 := min_le_left _ _
      rw [hpart_tv, hsplit_W]
      linarith only [hin_le, hout_le, hη₁_le, hη]
    exact Filter.eventually_atTop.mp hall
  · -- PART (3): Edge-density-matched equitable planting quietness `TV(G*_eq,match, G(n, p)) → 0`!
    rw [Metric.tendsto_atTop]
    intro η hη
    set η₁ : ℝ := min (η / 16) (1 / 16)
    have hη₁_pos : 0 < η₁ := lt_min (by positivity) (by norm_num)
    have hqp_eq := main_thm_1_5_2_quiet_planting_equitable_gnm hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub η₁ hη₁_pos
    have hω₀_big : ∀ᶠ n : ℕ in atTop, max 4 (1 / Real.sqrt η₁) ≤ ω₀ n := hω₀_top.eventually_ge_atTop _
    have herr_sm : ∀ᶠ n : ℕ in atTop,
        100 * ω₀ n / Real.log (n : ℝ) + 100 * (ω₀ n) ^ 2 / Real.log (n : ℝ) ≤ η₁ := by
      have hsum : Tendsto (fun n : ℕ => 100 * (ω₀ n / Real.log (n : ℝ)) + 100 * ((ω₀ n) ^ 2 / Real.log (n : ℝ))) atTop (nhds 0) := by
        simpa using (hω₀_div_log.const_mul 100).add (hω₀2_div_log.const_mul 100)
      filter_upwards [hsum.eventually (Iic_mem_nhds hη₁_pos)] with n hn
      linarith only [hn, show 100 * (ω₀ n / Real.log (n : ℝ)) = 100 * ω₀ n / Real.log (n : ℝ) by ring,
        show 100 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) = 100 * (ω₀ n) ^ 2 / Real.log (n : ℝ) by ring]
    have hclt_sm : ∀ᶠ n : ℕ in atTop, 10000 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) ≤ η₁ := by
      have h1 : Tendsto (fun n : ℕ => 10000 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_log_pow_div_rpow_zero 3 (by norm_num : (0 : ℝ) < 1 / 3)).const_mul 10000
      filter_upwards [h1.eventually (Iic_mem_nhds hη₁_pos)] with n hn
      linarith only [hn, show 10000 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ)) = 10000 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) by ring]
    have hall : ∀ᶠ n : ℕ in atTop,
        dist (tvDist (plantedEqMatchGnpWeight n (k_eq n) (p n)) (gnpWeight n (p n))) 0 < η := by
      filter_upwards [eventually_ge_atTop 10000, hp_lo, hp_hi, hlog_big, hn001_ev, hlog2_ev,
        hω_top.eventually_ge_atTop 4, hω_ub, hω₀_big, hkeq_lo, hkeq_hi, hqp_eq, herr_sm, hclt_sm] with
        n hn hplo hphi hlog hn001 hlog2r hω4 hωhi hω₀b hkl hkh hqp herr hclt
      set N := n.choose 2
      set m := Nat.floor (p n * (N : ℝ))
      set F_bal := equitableMonoPairs n (k_eq n)
      set σ_bin := Real.sqrt (p n * (1 - p n) * (N : ℝ))
      have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hnR, show (n : ℝ) * ((n : ℝ) - 1) / 2 = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 by ring]
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
      have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
      have hp_le14 : p n ≤ 1 / 4 := by
        have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12, hε0]
        linarith only [hphi, h1]
      have h1p : (3 / 4 : ℝ) ≤ 1 - p n := by linarith only [hp_le14]
      have hω₀4 : 4 ≤ ω₀ n := le_trans (le_max_left _ _) hω₀b
      have hω₀_η : 1 / Real.sqrt η₁ ≤ ω₀ n := le_trans (le_max_right _ _) hω₀b
      have hω₀_le_log : ω₀ n ≤ Real.log (n : ℝ) := le_trans (hω₀_le_ω n) hωhi
      have hpN_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by
        have h1 := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
        have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
            = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 := by ring
        rw [hrw, hsp] at h1; exact h1
      have hσ_bin_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ) ≤ σ_bin := by
        dsimp only [σ_bin]; rw [Real.le_sqrt (by positivity) (by positivity)]
        have h1 := mul_le_mul hpN_ge h1p (by norm_num) (by positivity)
        have hsp : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
        have hrw1 : p n * (N : ℝ) * (1 - p n) = p n * (1 - p n) * (N : ℝ) := by ring
        have hrw2 : ((1 / 4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2
            = (1 / 16 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by rw [mul_pow, mul_pow, hsp]; ring
        rw [hrw1] at h1; rw [hrw2]
        nlinarith only [h1, show (0 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 by positivity]
      have hσ_bin_20 : 20 ≤ σ_bin := by
        have h23 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        nlinarith only [hσ_bin_ge, h23, hlogn12]
      have hσ_bin_pos : 0 < σ_bin := by linarith only [hσ_bin_20]
      have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
      -- Locate `k_eq n ≥ n^{1/3}` so `F_bal ≤ N / 8`!
      have hm1 : 1 ≤ m := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ p n * (N : ℝ) by
        have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        norm_num; nlinarith only [hpN_ge, h43, hlogn12])
      have hm_le : m ≤ N := Nat.floor_le_of_le (by nlinarith only [hp_le14, hN_pos])
      have hm_lt : m < N := by
        have h1 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
        exact_mod_cast (show (m : ℝ) < (N : ℝ) by linarith only [h1, hN_pos])
      have hm_win : |(m : ℝ) - p n * (N : ℝ)| ≤ ω n * σ_bin := by
        have h1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))], by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
        nlinarith only [h1, hσ_bin_20, hω4]
      have hMhi_m : m ≤ M_plus n (p n) (ω n) := by
        unfold M_plus
        exact le_min (by exact_mod_cast le_trans (show (m : ℝ) ≤ p n * (N : ℝ) + ω n * σ_bin by linarith only [(abs_le.mp hm_win).2]) (Nat.le_ceil _)) hm_le
      have hKeq_m_le := K_eq_gnm_monotone_m (by omega) hMhi_m (min_le_right _ _) hη1
      have hpm_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) / (N : ℝ) := by
        have h1 : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
        have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        rw [le_div_iff₀ hN_pos]; nlinarith only [h1, hpN_ge, h43, hlogn12, hplo, hN_pos]
      have hpm_hi3 : (m : ℝ) / (N : ℝ) ≤ 3 / Real.log (n : ℝ) := by
        have h1 : (m : ℝ) / (N : ℝ) ≤ p n := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
        exact le_trans h1 (le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le))
      have hloc_m := threshold_qs_sharp_location hn hm1 hm_lt hlogn12 hn001 hpm_lo hpm_hi3
        (one_div_le_one_div_of_le (by linarith only [hω4]) hωhi) hη1
      dsimp only at hloc_m
      have hkeq_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k_eq n : ℝ) :=
        le_trans hloc_m.1 (by exact_mod_cast (show K_gnm n m (1 / ω n) ≤ k_eq n by have := hloc_m.2.2.1; omega))
      have hkeq1 : 1 ≤ k_eq n := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        exact_mod_cast le_trans h1 hkeq_n13
      have hkeq_pos : (0 : ℝ) < (k_eq n : ℝ) := Nat.cast_pos.mpr hkeq1
      have hFbal_N8 : (F_bal : ℝ) ≤ (N : ℝ) / 8 := by
        have h1 := equitableMonoPairs_le_ns_half (n := n) hkeq1
        have hkeq64 : (64 : ℝ) ≤ (k_eq n : ℝ) := by
          have ha : (64 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
            le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
          linarith only [ha, hkeq_n13]
        have h2 : (n : ℝ) / (k_eq n : ℝ) ≤ (n : ℝ) / 64 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hkeq64
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [h1, h2, hN_ge, hnR]
      have hFbal_le_N : F_bal ≤ N := by exact_mod_cast (show (F_bal : ℝ) ≤ (N : ℝ) by linarith only [hFbal_N8, hN_pos])
      set N_eq := N - F_bal
      have hNeq_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ (N_eq : ℝ) := by
        dsimp only [N_eq]; rw [Nat.cast_sub hFbal_le_N]; linarith only [hFbal_N8]
      have hNeq_pos : (0 : ℝ) < (N_eq : ℝ) := lt_of_lt_of_le (by positivity) hNeq_ge
      set p_eq : ℝ := p n * (N : ℝ) / (N_eq : ℝ)
      have hpeq_pos : 0 < p_eq := div_pos (mul_pos hp_pos hN_pos) hNeq_pos
      have hpeq_eq : p_eq * (N_eq : ℝ) = p n * (N : ℝ) := div_mul_cancel₀ _ hNeq_pos.ne'
      have hpeq_ge_p : p n ≤ p_eq := by
        dsimp only [p_eq]; rw [le_div_iff₀ hNeq_pos]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N F_bal) hp_pos.le
      have hpeq_13 : p_eq ≤ 1 / 3 := by
        dsimp only [p_eq]; rw [div_le_iff₀ hNeq_pos]; nlinarith only [hNeq_ge, hp_le14, hN_pos]
      have hcard_eq_pos : 0 < (equitableColorings n (k_eq n)).card := by
        have hmul := card_equitableColorings_mul_factorial (n := n) (k := k_eq n) hkeq1
        by_contra h0; push Not at h0
        rw [Nat.le_zero.mp h0, zero_mul, zero_mul, zero_mul, zero_mul] at hmul
        exact (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos n)).ne' hmul.symm
      have hcard_eq_posR : (0 : ℝ) < ((equitableColorings n (k_eq n)).card : ℝ) := Nat.cast_pos.mpr hcard_eq_pos
      -- Note that for EVERY `σ ∈ equitableColorings n (k_eq n)`, `(monoEdges σ).card = F_bal` and `pPlant (p n) σ = p_eq`!
      have hF_const : ∀ σ ∈ equitableColorings n (k_eq n), (monoEdges σ).card = F_bal ∧ pPlant (p n) σ = p_eq := by
        intro σ hσ
        have hF : (monoEdges σ).card = F_bal := card_monoEdges_of_equitable hkeq1 hσ
        exact ⟨hF, by unfold pPlant; dsimp only [p_eq, N_eq, N]; rw [hF]⟩
      -- Split `tvDist` over `W₀` vs `¬ W₀`:
      have htv_nn : 0 ≤ tvDist (plantedEqMatchGnpWeight n (k_eq n) (p n)) (gnpWeight n (p n)) := tvDist_nonneg _ _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg htv_nn]
      set W₀ : ℕ → Prop := fun M => |(M : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin
      have hpart_tv : tvDist (plantedEqMatchGnpWeight n (k_eq n) (p n)) (gnpWeight n (p n))
          = (1 / 2 : ℝ) * ∑ M ∈ Finset.range (N + 1),
              ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G| := by
        unfold tvDist; congr 1
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext G; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, graphsWithEdges,
            Finset.mem_filter, true_and, true_iff]
          exact ⟨G.edgeFinset.card, Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G), rfl⟩
        · intro M₁ _ M₂ _ hne
          change Disjoint (graphsWithEdges n M₁) (graphsWithEdges n M₂)
          rw [Finset.disjoint_left]; intro G h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsplit_W := (Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) W₀
        (fun M => ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G|)).symm
      -- Outside `W₀`: ≤ 2 / (ω₀ n)² ≤ 2 * η₁!
      have hout_le : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
            ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G| ≤ 2 * η₁ := by
        have hμ_nn : ∀ G, 0 ≤ plantedEqMatchGnpWeight n (k_eq n) (p n) G := fun G => by
          unfold plantedEqMatchGnpWeight
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ hσ => ?_)
          unfold plantedKernelGnp; split_ifs
          · rw [(hF_const σ hσ).2]
            have h1m : 0 ≤ 1 - p_eq := by linarith only [hpeq_13]
            exact mul_nonneg (pow_nonneg hpeq_pos.le _) (pow_nonneg h1m _)
          · exact le_rfl
        have htri_sum : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G|
            ≤ (∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, plantedEqMatchGnpWeight n (k_eq n) (p n) G)
              + (∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun M _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun G _ => ?_
          have h1 := abs_sub (plantedEqMatchGnpWeight n (k_eq n) (p n) G) (gnpWeight n (p n) G)
          rw [abs_of_nonneg (hμ_nn G), abs_of_nonneg (gnpWeight_nonneg hp_pos.le (by linarith only [hp_le14]) G)] at h1
          exact h1
        have h1ω2 : 1 / (ω₀ n) ^ 2 ≤ η₁ := by
          rw [div_le_iff₀ (sq_pos_of_pos (by linarith only [hω₀4]))]
          have h1 := pow_le_pow_left₀ (by positivity) hω₀_η 2
          rw [div_pow, one_pow, Real.sq_sqrt hη₁_pos.le, div_le_iff₀ hη₁_pos] at h1; linarith only [h1]
        have hout_N : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G ≤ 1 / (ω₀ n) ^ 2 := by
          have h1 : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G
              ≤ ∑ M ∈ Finset.range (N + 1),
                  (if ω₀ n * σ_bin ≤ |(M : ℝ) - p n * (N : ℝ)| then
                    ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)
                  else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun M hM => ?_
            have heq : ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G
                = ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M) := by
              have := gnpProb_edgeCard_eq (n := n) (p := p n) M; unfold gnpProb at this; dsimp only [N]
              convert this using 1; congr 1; ext G; simp [graphsWithEdges]
            rw [heq]
            by_cases hW : W₀ M
            · simp only [hW, not_true_eq_false, ite_false]
              split_ifs
              · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos.le _)) (pow_nonneg (by linarith only [hp_le14]) _)
              · exact le_rfl
            · have hge : ω₀ n * σ_bin ≤ |(M : ℝ) - p n * (N : ℝ)| := le_of_lt (not_le.mp hW)
              simp only [hW, not_false_eq_true, ite_true, hge, le_rfl]
          have hch := bin_chebyshev_ge (N' := N) hp_pos.le (by linarith only [hp_le14]) (mul_pos (by linarith only [hω₀4]) hσ_bin_pos)
          have hrw : p n * (1 - p n) * (N : ℝ) / (ω₀ n * σ_bin) ^ 2 = 1 / (ω₀ n) ^ 2 := by
            rw [mul_pow, show σ_bin ^ 2 = p n * (1 - p n) * (N : ℝ) from Real.sq_sqrt (by positivity)]
            field_simp [(show p n * (1 - p n) * (N : ℝ) ≠ 0 by positivity), (show ω₀ n ≠ 0 by linarith only [hω₀4])]
          linarith only [h1, hch, hrw]
        have hout_P : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, plantedEqMatchGnpWeight n (k_eq n) (p n) G ≤ 1 / (ω₀ n) ^ 2 := by
          have hslice : ∀ M ≤ N, ∑ G ∈ graphsWithEdges n M, plantedEqMatchGnpWeight n (k_eq n) (p n) G
              = ((N_eq.choose M : ℕ) : ℝ) * p_eq ^ M * (1 - p_eq) ^ (N_eq - M) := by
            intro M hM_le
            unfold plantedEqMatchGnpWeight
            rw [← Finset.mul_sum, Finset.sum_comm]
            have hcongr : ∑ σ ∈ equitableColorings n (k_eq n), ∑ G ∈ graphsWithEdges n M, plantedKernelGnp (pPlant (p n) σ) σ G
                = ∑ _σ ∈ equitableColorings n (k_eq n), ((N_eq.choose M : ℕ) : ℝ) * p_eq ^ M * (1 - p_eq) ^ (N_eq - M) := by
              refine Finset.sum_congr rfl fun σ hσ => ?_
              rw [sum_plantedKernelGnp_edgeCard hM_le, (hF_const σ hσ).1, (hF_const σ hσ).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hcard_eq_posR.ne', one_mul]
          have h1 : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, plantedEqMatchGnpWeight n (k_eq n) (p n) G
              ≤ ∑ M ∈ Finset.range (N_eq + 1),
                  (if ω₀ n * σ_bin ≤ |(M : ℝ) - p_eq * (N_eq : ℝ)| then
                    ((N_eq.choose M : ℕ) : ℝ) * p_eq ^ M * (1 - p_eq) ^ (N_eq - M)
                  else 0) := by
            rw [Finset.sum_filter]
            have hsub_rng : Finset.range (N_eq + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
            rw [← Finset.sum_subset hsub_rng]
            · refine Finset.sum_le_sum fun M hM => ?_
              have hM_le : M ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)) (Nat.sub_le _ _)
              rw [hslice M hM_le, hpeq_eq]
              by_cases hW : W₀ M
              · simp only [hW, not_true_eq_false, ite_false]
                split_ifs
                · have h1m : 0 ≤ 1 - p_eq := by linarith only [hpeq_13]
                  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpeq_pos.le _)) (pow_nonneg h1m _)
                · exact le_rfl
              · have hge : ω₀ n * σ_bin ≤ |(M : ℝ) - p n * (N : ℝ)| := le_of_lt (not_le.mp hW)
                simp only [hW, not_false_eq_true, ite_true, hge, le_rfl]
            · intro M hM hnot
              have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
              have hM_gt : N_eq < M := by rw [Finset.mem_range] at hnot; omega
              by_cases hW : W₀ M
              · simp only [hW, not_true_eq_false, ite_false]
              · simp only [hW, not_false_eq_true, ite_true, hslice M hM_le, Nat.choose_eq_zero_of_lt hM_gt, Nat.cast_zero, zero_mul]
          have hch := bin_chebyshev_ge (N' := N_eq) hpeq_pos.le (by linarith only [hpeq_13]) (mul_pos (by linarith only [hω₀4]) hσ_bin_pos)
          have hvar_le : p_eq * (1 - p_eq) * (N_eq : ℝ) ≤ p n * (1 - p n) * (N : ℝ) := by
            have hl : p_eq * (1 - p_eq) * (N_eq : ℝ) = (p n * (N : ℝ)) * (1 - p_eq) := by
              rw [show p_eq * (1 - p_eq) * (N_eq : ℝ) = (p_eq * (N_eq : ℝ)) * (1 - p_eq) by ring, hpeq_eq]
            have hr : p n * (1 - p n) * (N : ℝ) = (p n * (N : ℝ)) * (1 - p n) := by ring
            rw [hl, hr]; exact mul_le_mul_of_nonneg_left (by linarith only [hpeq_ge_p]) (by positivity)
          have hrw : p n * (1 - p n) * (N : ℝ) / (ω₀ n * σ_bin) ^ 2 = 1 / (ω₀ n) ^ 2 := by
            rw [mul_pow, show σ_bin ^ 2 = p n * (1 - p n) * (N : ℝ) from Real.sq_sqrt (by positivity)]
            field_simp [(show p n * (1 - p n) * (N : ℝ) ≠ 0 by positivity), (show ω₀ n ≠ 0 by linarith only [hω₀4])]
          exact le_trans h1 (le_trans hch (le_trans (div_le_div_of_nonneg_right hvar_le (sq_nonneg _)) (le_of_eq hrw)))
        linarith only [htri_sum, hout_P, hout_N, h1ω2]
      -- Inside `W₀`: exact factorization `plantedEqMatchGnpWeight G = Bin(N_eq, p_eq, M) * plantedEqGnmWeight n M (k_eq n) G`!
      have hR_sm : ω₀ n * σ_bin ≤ (1 / 8 : ℝ) * (p n * (N : ℝ)) := by
        have hsq : σ_bin ≤ Real.sqrt (p n * (N : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
        have hroot : 8 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          have h43 : (256 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
            le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
          nlinarith only [hpN_ge, h43, sq_nonneg (Real.log (n : ℝ))]
        have ha := mul_le_mul hω₀_le_log hsq hσ_bin_pos.le hlogn_pos.le
        have hb := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 8 : ℝ) * Real.sqrt (p n * (N : ℝ)) by linarith only [hroot]) (Real.sqrt_nonneg (p n * (N : ℝ)))
        rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hb
        linarith only [ha, hb]
      have hN_200 : 200 ≤ N := by
        have : (200 : ℝ) ≤ (N : ℝ) := by
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hN_ge, hnR]
        exact_mod_cast this
      have hin_per_M : ∀ M ∈ (Finset.range (N + 1)).filter W₀,
          ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G|
            ≤ (6 * η₁) * (((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)) := by
        intro M hM_mem
        have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hM_mem).1)
        have hMW₀ : |(M : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin := (Finset.mem_filter.mp hM_mem).2
        have hMW : |(M : ℝ) - p n * (N : ℝ)| ≤ ω n * σ_bin :=
          le_trans hMW₀ (mul_le_mul_of_nonneg_right (hω₀_le_ω n) hσ_bin_pos.le)
        set BinN : ℝ := ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)
        set BinEq : ℝ := ((N_eq.choose M : ℕ) : ℝ) * p_eq ^ M * (1 - p_eq) ^ (N_eq - M)
        have hclt_r := binomial_ratio_local_clt_close (N := N) (F := F_bal) (M := M)
          (p := p n) (R := ω₀ n) hN_200 hp_pos hp_le14 hFbal_N8 (by linarith only [hω₀4]) hσ_bin_20 hMW₀ hR_sm
        dsimp only at hclt_r
        have hclt_le : 400 * (ω₀ n) ^ 3 / σ_bin + 4 * (ω₀ n) ^ 2 * p n * ((F_bal : ℝ) / (N : ℝ))
            + 4 * p n * ((F_bal : ℝ) / (N : ℝ)) ≤ η₁ := by
          have h1 : 400 * (ω₀ n) ^ 3 / σ_bin ≤ η₁ / 3 := by
            have hσ_lo : (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ σ_bin := by
              have h23 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
              have hpos13 : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
              have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn12]
              have hm1 := mul_le_mul h23 hlog1 zero_le_one (Real.rpow_pos_of_pos hn_pos _).le
              rw [mul_one] at hm1
              linarith only [hσ_bin_ge, mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
            have ha := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hω₀4]) hω₀_le_log 3) (by norm_num : (0 : ℝ) ≤ 400))
              (by positivity : 0 < (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) hσ_lo
            have hrw : 400 * (Real.log (n : ℝ)) ^ 3 / ((1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))
                = 1600 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) := by ring
            have hfrac_nn : 0 ≤ (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
            linarith only [ha, hrw, hclt, hfrac_nn,
              show 1600 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) = 1600 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ)) by ring,
              show 10000 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) = 10000 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ)) by ring]
          have hFN1 : (F_bal : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith only [hFbal_N8, hN_pos])
          have hp2 : p n ≤ 2 / Real.log (n : ℝ) := le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
          have h2 : 4 * (ω₀ n) ^ 2 * p n * ((F_bal : ℝ) / (N : ℝ)) ≤ η₁ / 3 := by
            have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hp2 (show 0 ≤ 4 * (ω₀ n) ^ 2 by positivity)) hFN1 (by positivity) (by positivity)
            rw [mul_one, show 4 * (ω₀ n) ^ 2 * (2 / Real.log (n : ℝ)) = 8 * (ω₀ n) ^ 2 / Real.log (n : ℝ) by ring] at hprod
            have hnn1 : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
            have hnn2 : 0 ≤ (ω₀ n) ^ 2 / Real.log (n : ℝ) := by positivity
            linarith only [hprod, herr, hnn1, hnn2,
              show 100 * ω₀ n / Real.log (n : ℝ) = 100 * (ω₀ n / Real.log (n : ℝ)) by ring,
              show 100 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 100 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring,
              show 8 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 8 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring]
          have h3 : 4 * p n * ((F_bal : ℝ) / (N : ℝ)) ≤ η₁ / 3 := by
            have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 4)) hFN1 (by positivity) (by positivity)
            rw [mul_one, show 4 * (2 / Real.log (n : ℝ)) = 8 / Real.log (n : ℝ) by ring] at hprod
            have h4 : 8 / Real.log (n : ℝ) ≤ 8 * ω₀ n / Real.log (n : ℝ) := by
              have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ω₀ n by linarith only [hω₀4]) (show 0 ≤ 8 / Real.log (n : ℝ) by positivity)
              linarith only [this, show ω₀ n * (8 / Real.log (n : ℝ)) = 8 * ω₀ n / Real.log (n : ℝ) by ring]
            have hnn1 : 0 ≤ ω₀ n / Real.log (n : ℝ) := by positivity
            have hnn2 : 0 ≤ (ω₀ n) ^ 2 / Real.log (n : ℝ) := by positivity
            linarith only [hprod, h4, herr, hnn1, hnn2,
              show 100 * ω₀ n / Real.log (n : ℝ) = 100 * (ω₀ n / Real.log (n : ℝ)) by ring,
              show 100 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 100 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring,
              show 8 * ω₀ n / Real.log (n : ℝ) = 8 * (ω₀ n / Real.log (n : ℝ)) by ring]
          linarith only [h1, h2, h3]
        have hBin_diff : |BinEq - BinN| ≤ (2 * η₁) * BinN := by
          have hlo : Real.exp (-η₁) * BinN ≤ BinEq := by
            have h1 := Real.exp_le_exp.mpr (show -η₁ ≤ Real.log (BinEq / BinN) by linarith only [(abs_le.mp hclt_r.2.2).1, hclt_le])
            rw [Real.exp_log (div_pos hclt_r.2.1 hclt_r.1)] at h1
            exact (le_div_iff₀ hclt_r.1).mp h1
          have hhi : BinEq ≤ Real.exp η₁ * BinN := by
            have h1 := Real.exp_le_exp.mpr (show Real.log (BinEq / BinN) ≤ η₁ by linarith only [(abs_le.mp hclt_r.2.2).2, hclt_le])
            rw [Real.exp_log (div_pos hclt_r.2.1 hclt_r.1)] at h1
            exact (div_le_iff₀ hclt_r.1).mp h1
          have hη_sm : η₁ ≤ 1 / 4 := le_trans (min_le_right _ _) (by norm_num)
          have hexp_lo : 1 - 2 * η₁ ≤ Real.exp (-η₁) := by linarith [Real.add_one_le_exp (-η₁), hη₁_pos]
          have hexp_hi : Real.exp η₁ ≤ 1 + 2 * η₁ := by
            have h2 : Real.exp η₁ ≤ 1 / (1 - η₁) := by
              rw [le_div_iff₀ (by linarith only [hη_sm])]
              have ha := mul_le_mul_of_nonneg_left (show 1 - η₁ ≤ (Real.exp η₁)⁻¹ by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-η₁)]) (Real.exp_pos η₁).le
              rwa [mul_inv_cancel₀ (Real.exp_pos η₁).ne'] at ha
            have h3 : 1 / (1 - η₁) ≤ 1 + 2 * η₁ := by rw [div_le_iff₀ (by linarith only [hη_sm])]; nlinarith only [hη_sm, hη₁_pos]
            exact le_trans h2 h3
          rw [abs_le]; constructor <;> nlinarith only [hlo, hhi, hexp_lo, hexp_hi, hclt_r.1]
        -- Show `M ≤ N_eq` so `C(N_eq, M) > 0` and `plantedEqMatchGnpWeight G = BinEq * plantedEqGnmWeight n M (k_eq n) G`!
        have hM_le_Neq : M ≤ N_eq := by
          have h1 : (M : ℝ) ≤ (9 / 8 : ℝ) * (p n * (N : ℝ)) := by linarith only [(abs_le.mp hMW₀).2, hR_sm]
          have h2 : (M : ℝ) ≤ (N_eq : ℝ) := by nlinarith only [h1, hp_le14, hNeq_ge, hN_pos]
          exact_mod_cast h2
        have hch_eq_pos : (0 : ℝ) < ((N_eq.choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_le_Neq)
        have hEeq_M_pos : 0 < gnmExp n M (fun H => (coloringSubsetCount (equitableColorings n (k_eq n)) H : ℝ)) := by
          have h1 := (Z_eq_and_all_gnm_pos (n := n) (m := M) (k := k_eq n) hkeq1 (by omega)).1
          rw [Z_eq_gnm_eq_div_factorial] at h1
          exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp h1
        have hfac_G : ∀ G ∈ graphsWithEdges n M,
            plantedEqMatchGnpWeight n (k_eq n) (p n) G = BinEq * plantedEqGnmWeight n M (k_eq n) G := by
          intro G hG
          have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
          unfold plantedEqMatchGnpWeight plantedEqGnmWeight plantedGnmWeight
          have hsub_eq : ∑ σ : Fin n → Fin (k_eq n), plantedPriorWeight M (equitableColorings n (k_eq n)) σ * plantedKernelGnm M σ G
              = ∑ σ ∈ equitableColorings n (k_eq n), plantedPriorWeight M (equitableColorings n (k_eq n)) σ * plantedKernelGnm M σ G := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => by unfold plantedPriorWeight; simp [hnot]
          rw [hsub_eq, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          have hpr_const : plantedPriorWeight M (equitableColorings n (k_eq n)) σ = 1 / ((equitableColorings n (k_eq n)).card : ℝ) := by
            unfold plantedPriorWeight; simp only [hσ, ite_true]
            have hsum : ∑ τ ∈ equitableColorings n (k_eq n), (((N - (monoEdges τ).card).choose M : ℕ) : ℝ)
                = ((equitableColorings n (k_eq n)).card : ℝ) * ((N_eq.choose M : ℕ) : ℝ) := by
              have hc' : ∑ τ ∈ equitableColorings n (k_eq n), (((N - (monoEdges τ).card).choose M : ℕ) : ℝ)
                  = ∑ _τ ∈ equitableColorings n (k_eq n), ((N_eq.choose M : ℕ) : ℝ) :=
                Finset.sum_congr rfl fun τ hτ => by rw [(hF_const τ hτ).1]
              rw [hc', Finset.sum_const, nsmul_eq_mul]
            rw [hsum, (hF_const σ hσ).1]
            have hch_ne : (((N_eq.choose M : ℕ) : ℝ)) ≠ 0 := hch_eq_pos.ne'
            dsimp only [N_eq, N] at hch_ne ⊢; field_simp [hch_ne, hcard_eq_posR.ne']
          rw [hpr_const]
          unfold plantedKernelGnp plantedKernelGnm
          simp only [hc, true_and, (hF_const σ hσ).1, (hF_const σ hσ).2]
          split_ifs
          · have hch_ne : (((N_eq.choose M : ℕ) : ℝ)) ≠ 0 := hch_eq_pos.ne'
            dsimp only [BinEq, N_eq, N] at hch_ne ⊢; field_simp [hch_ne, hcard_eq_posR.ne']
          · simp
        have hgnp_eq_Bin : ∀ G ∈ graphsWithEdges n M, gnpWeight n (p n) G = BinN * gnmUnifWeight n M G := by
          intro G hG
          have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
          unfold gnpWeight gnmUnifWeight; simp only [hc, ite_true]
          have hch : (((N.choose M : ℕ) : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hM_le)).ne'
          dsimp only [BinN, N] at hch ⊢; field_simp [hch]
        have hM_ab := abs_le.mp hMW
        have hMlo_M : M_minus n (p n) (ω n) ≤ M := by
          unfold M_minus
          by_cases hneg : p n * (N : ℝ) - ω n * σ_bin ≤ 0
          · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
          · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
        have hMhi_M : M ≤ M_plus n (p n) (ω n) := by
          unfold M_plus
          exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (N : ℝ) + ω n * σ_bin by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
        have hK1_M := K_eq_gnm_monotone_m (by omega) hMlo_M hM_le hη1
        have hK2_M := K_eq_gnm_monotone_m (by omega) hMhi_M (min_le_right _ _) hη1
        have htv_eq_M : tvDist (plantedEqGnmWeight n M (k_eq n)) (gnmUnifWeight n M) ≤ η₁ :=
          (hqp M hM_le hMW).1 (k_eq n) (by omega)
            (le_trans (by exact_mod_cast (show k_eq n - K_eq_gnm n M (1 / ω n) ≤ k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
              (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1_M) (by positivity))))
        have htri_M : ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G|
            ≤ (∑ G ∈ graphsWithEdges n M, |BinEq - BinN| * plantedEqGnmWeight n M (k_eq n) G)
              + (∑ G ∈ graphsWithEdges n M, BinN * |plantedEqGnmWeight n M (k_eq n) G - gnmUnifWeight n M G|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun G hG => ?_
          rw [hfac_G G hG, hgnp_eq_Bin G hG]
          have hpeq_nn : 0 ≤ plantedEqGnmWeight n M (k_eq n) G := by
            unfold plantedEqGnmWeight plantedGnmWeight
            refine Finset.sum_nonneg fun σ _ => mul_nonneg (by unfold plantedPriorWeight; split_ifs <;> positivity)
              (by unfold plantedKernelGnm; split_ifs <;> positivity)
          have h1 := abs_sub_le (BinEq * plantedEqGnmWeight n M (k_eq n) G) (BinN * plantedEqGnmWeight n M (k_eq n) G) (BinN * gnmUnifWeight n M G)
          rw [← sub_mul, abs_mul, abs_of_nonneg hpeq_nn, ← mul_sub, abs_mul, abs_of_nonneg hclt_r.1.le] at h1
          exact h1
        have hsum_eq1 : ∑ G ∈ graphsWithEdges n M, plantedEqGnmWeight n M (k_eq n) G = 1 := by
          unfold plantedEqGnmWeight
          rw [← sum_plantedGnmWeight hM_le (equitableColorings n (k_eq n)) hEeq_M_pos]
          refine Finset.sum_subset (Finset.subset_univ _) fun G _ hnot => ?_
          have hne : G.edgeFinset.card ≠ M := fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          rw [plantedGnmWeight_eq_radon_nikodym hM_le _ hEeq_M_pos G]; unfold gnmUnifWeight; simp [hne]
        have hterm1 : ∑ G ∈ graphsWithEdges n M, |BinEq - BinN| * plantedEqGnmWeight n M (k_eq n) G ≤ (2 * η₁) * BinN := by
          rw [← Finset.mul_sum, hsum_eq1, mul_one]; exact hBin_diff
        have hterm2 : ∑ G ∈ graphsWithEdges n M, BinN * |plantedEqGnmWeight n M (k_eq n) G - gnmUnifWeight n M G| ≤ (2 * η₁) * BinN := by
          rw [← Finset.mul_sum]
          have hsub_all : ∑ G ∈ graphsWithEdges n M, |plantedEqGnmWeight n M (k_eq n) G - gnmUnifWeight n M G|
              ≤ 2 * tvDist (plantedEqGnmWeight n M (k_eq n)) (gnmUnifWeight n M) := by
            unfold tvDist
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (graphsWithEdges n M))
              (fun G _ _ => abs_nonneg (plantedEqGnmWeight n M (k_eq n) G - gnmUnifWeight n M G))
            linarith only [h1]
          have h2 := mul_le_mul_of_nonneg_left (le_trans hsub_all (show 2 * tvDist (plantedEqGnmWeight n M (k_eq n)) (gnmUnifWeight n M) ≤ 2 * η₁ by linarith only [htv_eq_M])) hclt_r.1.le
          linarith only [h2, mul_comm BinN (2 * η₁)]
        linarith only [htri_M, hterm1, hterm2, show (0 : ℝ) ≤ η₁ * BinN by positivity]
      have hin_le : ∑ M ∈ (Finset.range (N + 1)).filter W₀,
            ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G| ≤ 6 * η₁ := by
        refine le_trans (Finset.sum_le_sum hin_per_M) ?_
        rw [← Finset.mul_sum]
        have hbin_sum1 : ∑ M ∈ (Finset.range (N + 1)).filter W₀,
              ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M) ≤ 1 := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M _ _ => by positivity) ?_
          have h := add_pow (p n) (1 - p n) N; rw [add_sub_cancel, one_pow] at h
          exact le_of_eq ((Finset.sum_congr rfl fun M _ => by ring).trans h.symm)
        nlinarith only [hbin_sum1, hη₁_pos]
      have hη₁_le : η₁ ≤ η / 16 := min_le_left _ _
      rw [hpart_tv, hsplit_W]
      linarith only [hin_le, hout_le, hη₁_le, hη]
    exact Filter.eventually_atTop.mp hall

end ChiGnpE2E
