module

public import ChiGnpE2E.Theorem13EndToEnd
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

/-!
# Equitable & Tame Coloring Second-Moment Identities, First-Moment Lower Bounds, and Engine 1

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Milestone 4A of the end-to-end Lean 4.37.0 formalization of Paper 13
(*Sharp Concentration of the Chromatic Number of Random Graphs up to the Lottery Onset
`p = 2 / ln n`*):

1. **Exact Equitable & Tame Colorings, Overlap Matrix, and Bad-Edge Overlap Count:**
   - `equitableColorings n k`, `equitableColoringCount`, `tameColorings`, `tameColoringCount`.
   - Exact equitable monochromatic-pair formula `card_monoEdges_of_equitable`, exact cardinality
     identity `card_equitableColorings_mul_factorial`, and inclusion
     `equitableColorings_subset_tameColorings`.
   - `overlapMatrix σ τ` (exact row/column sums, equitable bounds `⌊n/k⌋` / `⌈n/k⌉`) and
     `overlapBadEdges σ τ` with exact edge-intersection identity
     `card_monoEdges_inter_eq_overlapBadEdges`.
2. **Exact Finite First- and Second-Moment Identities in `G(n, p)` and `G(n, m)`:**
   - Exact joint properness probabilities `gnpProb_isProperMap_and` & `gnmProb_isProperMap_and`.
   - Exact second-moment identities for `coloringSubsetCount` and `equitableColoringCount` in
     both `G(n, p)` and `G(n, m)`, plus exact `G(n, m)` second-moment ratio decompositions via
     `hypergeomOverlapRatio`.
   - Direct Paley–Zygmund bridges to `G.Colorable k` and `G.chromaticNumber ≤ (k : ℕ∞)`.
3. **Exact Finite & Asymptotic First-Moment Lower Bound (`χ(G) ≥ K(n, m)` w.h.p.):**
   - Exact threshold `K_gnm n m η := min {k ≥ 1 : Z_all_gnm n m k ≥ η}` and exact monotonicity
     `K_gnm_monotone_m` in `m`.
   - Exact finite lower bounds `gnmProb_chromaticNumber_ge_K_gnm` (`≥ 1 - η`) and
     `gnpProb_chromaticNumber_ge_K_gnm_window`, exact `G(n, m)` Jensen bound `Z_all_gnm_le_jensen`,
     and full `Filter.Tendsto ... Filter.atTop (nhds 1)` theorems `main_first_moment_lower_gnm`
     and `main_first_moment_lower_gnp` for ALL `0 < p n ≤ (2 - ε) / Real.log n`.
4. **Exact Hypergeometric Log-Concave Tangent Envelope & Poisson MGF Cancellation:**
   - Strict discrete log-concavity of `hypergeomOverlapRatio` and global tangent upper envelope
     `gnm_pair_ratio_le_tangent_envelope` directly on `(σ, τ) : (Fin n → Fin k)²`.
   - Exact telescopic Poisson MGF cancellation bound `hypergeom_poisson_mgf_cancellation_bound`.
5. **Engine 1 (Krawtchouk–Walsh Exact Cumulants, 1D Conditioned-Sum Identity, Discrete
   Log-Concavity, and Unimodal Fourier Concentration):**
   - Exact Krawtchouk–Walsh square completion and all zero-`C(b, 3)` joint cumulants of `(Z, Q)`.
   - Exact multivariate-hypergeometric 1D conditioned-sum tilt identity `cond_sum_tilt_identity`.
   - Capped quadratic potential `psi2Cap` identities and over-cap linear-tilt MGF bound.
   - Discrete log-concavity, skewness-free Gaussian tail, and `L²`-budget cluster-average bound
     (pairing directly with `unimodal_charFn_norm_le` from `ChiGnpE2E.TiltedLocalCLT`).
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical

/-! ### Part 1: Equitable & Tame Colorings, Overlap Matrix, and Bad-Edge Overlap Count -/

/-- A vertex assignment `σ : Fin n → Fin k` is *equitable* if every color class has size
`⌊n / k⌋` or `⌊n / k⌋ + 1`. -/
def isEquitableProfile {n k : ℕ} (σ : Fin n → Fin k) : Prop :=
  ∀ c : Fin k, (colorClassFinset σ c).card = n / k ∨ (colorClassFinset σ c).card = n / k + 1

/-- All equitable vertex assignments `σ : Fin n → Fin k` (color classes of size `⌊n/k⌋` or `⌈n/k⌉`). -/
noncomputable def equitableColorings (n k : ℕ) : Finset (Fin n → Fin k) :=
  (Finset.univ : Finset (Fin n → Fin k)).filter isEquitableProfile

/-- Number of ordered proper equitable `k`-colorings of `G : SimpleGraph (Fin n)`. -/
noncomputable def equitableColoringCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  coloringSubsetCount (equitableColorings n k) G

/-- Paper 13 Definition 2.2: unified tame + `L²` coloring class `T(n, k, t_cap, L2_cap)`. -/
noncomputable def tameColorings (n k : ℕ) (t_cap L2_cap : ℝ) : Finset (Fin n → Fin k) :=
  (Finset.univ : Finset (Fin n → Fin k)).filter (fun σ =>
    (∀ c : Fin k, |((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap) ∧
    (∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2) ≤ L2_cap)

/-- Number of ordered proper tame `k`-colorings of `G : SimpleGraph (Fin n)`. -/
noncomputable def tameColoringCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (t_cap L2_cap : ℝ) : ℕ :=
  coloringSubsetCount (tameColorings n k t_cap L2_cap) G

/-- Exact monochromatic unordered pair count of every equitable `k`-coloring of `n` vertices:
`(k - n % k) * C(n / k, 2) + (n % k) * C(n / k + 1, 2)`. -/
def equitableMonoPairs (n k : ℕ) : ℕ :=
  (k - n % k) * (n / k).choose 2 + (n % k) * (n / k + 1).choose 2

/-- For every equitable `k`-coloring `σ` (`k ≥ 1`), exactly `n % k` color classes have size
`n / k + 1` and `k - n % k` color classes have size `n / k`. -/
theorem equitable_class_counts {n k : ℕ} (hk : 0 < k) {σ : Fin n → Fin k}
    (hσ : σ ∈ equitableColorings n k) :
    ((Finset.univ : Finset (Fin k)).filter
        (fun c => (colorClassFinset σ c).card = n / k + 1)).card = n % k
    ∧ ((Finset.univ : Finset (Fin k)).filter
        (fun c => (colorClassFinset σ c).card = n / k)).card = k - n % k := by
  have heq : isEquitableProfile σ := (Finset.mem_filter.mp hσ).2
  set S_hi := (Finset.univ : Finset (Fin k)).filter (fun c => (colorClassFinset σ c).card = n / k + 1)
  set S_lo := (Finset.univ : Finset (Fin k)).filter (fun c => (colorClassFinset σ c).card = n / k)
  have hdisj : Disjoint S_hi S_lo := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hunion : S_hi ∪ S_lo = Finset.univ := by
    ext c
    simp only [S_hi, S_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (heq c).symm
  have hcard_sum : S_hi.card + S_lo.card = k := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have htot : ∑ c : Fin k, (colorClassFinset σ c).card = n := sum_card_colorClassFinset σ
  have hsplit : ∑ c : Fin k, (colorClassFinset σ c).card
      = S_hi.card * (n / k + 1) + S_lo.card * (n / k) := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2), Finset.sum_const, smul_eq_mul]
    · rw [Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2), Finset.sum_const, smul_eq_mul]
  have hdiv : n = k * (n / k) + n % k := by
    have := Nat.div_add_mod n k
    omega
  have hmod_lt : n % k < k := Nat.mod_lt n hk
  have hcalc : S_hi.card * (n / k + 1) + S_lo.card * (n / k) = k * (n / k) + S_hi.card := by
    calc
      S_hi.card * (n / k + 1) + S_lo.card * (n / k)
          = (S_hi.card + S_lo.card) * (n / k) + S_hi.card := by ring
      _ = k * (n / k) + S_hi.card := by rw [hcard_sum]
  have hhi : S_hi.card = n % k := by omega
  have hlo : S_lo.card = k - n % k := by omega
  exact ⟨hhi, hlo⟩

/-- Every equitable `k`-coloring has the exact same monochromatic pair count `equitableMonoPairs n k`. -/
theorem card_monoEdges_of_equitable {n k : ℕ} (hk : 0 < k) {σ : Fin n → Fin k}
    (hσ : σ ∈ equitableColorings n k) :
    (monoEdges σ).card = equitableMonoPairs n k := by
  have heq : isEquitableProfile σ := (Finset.mem_filter.mp hσ).2
  obtain ⟨hhi, hlo⟩ := equitable_class_counts hk hσ
  set S_hi := (Finset.univ : Finset (Fin k)).filter (fun c => (colorClassFinset σ c).card = n / k + 1)
  set S_lo := (Finset.univ : Finset (Fin k)).filter (fun c => (colorClassFinset σ c).card = n / k)
  have hdisj : Disjoint S_hi S_lo := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hunion : S_hi ∪ S_lo = Finset.univ := by
    ext c
    simp only [S_hi, S_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (heq c).symm
  rw [card_monoEdges, ← hunion, Finset.sum_union hdisj]
  have h1 : ∑ c ∈ S_hi, (colorClassFinset σ c).card.choose 2 = S_hi.card * (n / k + 1).choose 2 := by
    rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2])]
    simp
  have h2 : ∑ c ∈ S_lo, (colorClassFinset σ c).card.choose 2 = S_lo.card * (n / k).choose 2 := by
    rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2])]
    simp
  rw [h1, h2, hhi, hlo]
  unfold equitableMonoPairs
  ring

/-- For every equitable `k`-coloring (`k ≥ 1`), the `L²` class-size deviation satisfies
`∑ c, (|C_c| - n / k)² ≤ k / 4` (in fact `= r * (k - r) / k ≤ k / 4`). -/
theorem equitable_sum_sq_dev_le {n k : ℕ} (hk : 0 < k) {σ : Fin n → Fin k}
    (hσ : σ ∈ equitableColorings n k) :
    (∀ c : Fin k, |((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ 1)
    ∧ (∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2)
        ≤ (k : ℝ) / 4 := by
  have heq : isEquitableProfile σ := (Finset.mem_filter.mp hσ).2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdivR : (n : ℝ) / (k : ℝ) = ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) / (k : ℝ) := by
    have hnat : n = k * (n / k) + n % k := by have := Nat.div_add_mod n k; omega
    have hR : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) := by exact_mod_cast hnat
    field_simp [ne_of_gt hk_pos]
    linarith
  have hmod_le : ((n % k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.mod_lt n hk).le
  have hfrac0 : 0 ≤ ((n % k : ℕ) : ℝ) / (k : ℝ) := by positivity
  have hfrac1 : ((n % k : ℕ) : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hmod_le
  constructor
  · intro c
    rcases heq c with h | h <;> rw [h, hdivR]
    · rw [abs_le]; constructor <;> linarith
    · push_cast; rw [abs_le]; constructor <;> linarith
  · obtain ⟨hhi, hlo⟩ := equitable_class_counts hk hσ
    set S_hi := (Finset.univ : Finset (Fin k)).filter (fun c => (colorClassFinset σ c).card = n / k + 1)
    set S_lo := (Finset.univ : Finset (Fin k)).filter (fun c => (colorClassFinset σ c).card = n / k)
    have hdisj : Disjoint S_hi S_lo := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
    have hunion : S_hi ∪ S_lo = Finset.univ := by
      ext c
      simp only [S_hi, S_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (heq c).symm
    set rR : ℝ := ((n % k : ℕ) : ℝ)
    have hsum_eq :
        ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
          = rR * (1 - rR / (k : ℝ)) ^ 2 + ((k : ℝ) - rR) * (rR / (k : ℝ)) ^ 2 := by
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : ∑ c ∈ S_hi, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
          = rR * (1 - rR / (k : ℝ)) ^ 2 := by
        have hcongr : ∀ c ∈ S_hi,
            (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 = (1 - rR / (k : ℝ)) ^ 2 := by
          intro c hc
          rw [(Finset.mem_filter.mp hc).2, hdivR]
          dsimp only [rR]; push_cast; ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hhi]
      have h2 : ∑ c ∈ S_lo, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
          = ((k : ℝ) - rR) * (rR / (k : ℝ)) ^ 2 := by
        have hcongr : ∀ c ∈ S_lo,
            (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 = (rR / (k : ℝ)) ^ 2 := by
          intro c hc
          rw [(Finset.mem_filter.mp hc).2, hdivR]
          dsimp only [rR]; ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hlo,
          Nat.cast_sub (Nat.mod_lt n hk).le]
      rw [h1, h2]
    rw [hsum_eq]
    have hsimp : rR * (1 - rR / (k : ℝ)) ^ 2 + ((k : ℝ) - rR) * (rR / (k : ℝ)) ^ 2
        = rR * ((k : ℝ) - rR) / (k : ℝ) := by
      field_simp [ne_of_gt hk_pos]; ring
    rw [hsimp, div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg ((k : ℝ) - 2 * rR)]

/-- Every equitable coloring lies inside `tameColorings n k t_cap L2_cap` whenever `1 ≤ t_cap`
and `k / 4 ≤ L2_cap`. -/
theorem equitableColorings_subset_tameColorings {n k : ℕ} (hk : 0 < k)
    {t_cap L2_cap : ℝ} (ht : 1 ≤ t_cap) (hL2 : (k : ℝ) / 4 ≤ L2_cap) :
    equitableColorings n k ⊆ tameColorings n k t_cap L2_cap := by
  intro σ hσ
  obtain ⟨hpt, hl2⟩ := equitable_sum_sq_dev_le hk hσ
  rw [tameColorings, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun c => le_trans (hpt c) ht, le_trans hl2 hL2⟩

/-- Exact closed-form cardinality of `equitableColorings n k` (for `k ≥ 1`):
`#(equitableColorings n k) * (n % k)! * (k - n % k)! * (n/k)!^(k - n%k) * (n/k + 1)!^(n%k) = k! * n!`. -/
theorem card_equitableColorings_mul_factorial {n k : ℕ} (hk : 0 < k) :
    (equitableColorings n k).card
        * (n % k).factorial * (k - n % k).factorial
        * ((n / k).factorial ^ (k - n % k)) * (((n / k + 1).factorial) ^ (n % k))
      = k.factorial * n.factorial := by
  set r := n % k
  set s₀ := n / k
  have hr_le : r ≤ k := (Nat.mod_lt n hk).le
  set bigSets := (Finset.univ : Finset (Fin k)).powersetCard r
  have hpart :
      equitableColorings n k
        = bigSets.biUnion (fun B =>
            (Finset.univ : Finset (Fin n → Fin k)).filter
              (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = if c ∈ B then s₀ + 1 else s₀)) := by
    ext σ
    simp only [Finset.mem_biUnion, bigSets, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter, Finset.mem_univ]
    constructor
    · intro hσ
      have hmem : σ ∈ equitableColorings n k := by simpa [equitableColorings] using hσ
      obtain ⟨hhi, _⟩ := equitable_class_counts hk hmem
      refine ⟨(Finset.univ : Finset (Fin k)).filter (fun c => (colorClassFinset σ c).card = s₀ + 1),
        hhi, fun c => ?_⟩
      by_cases hc : (colorClassFinset σ c).card = s₀ + 1
      · simp [hc]
      · have heq := (Finset.mem_filter.mp hσ).2 c
        have hlo : (colorClassFinset σ c).card = s₀ := by
          rcases heq with h | h
          · exact h
          · exact False.elim (hc h)
        simp [hlo]
    · rintro ⟨B, _, hB⟩
      rw [equitableColorings, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun c => ?_⟩
      have hc := hB c
      by_cases hcb : c ∈ B
      · right; simpa [hcb] using hc
      · left; simpa [hcb] using hc
  have hdisj : Set.PairwiseDisjoint (bigSets : Set (Finset (Fin k))) (fun B =>
      (Finset.univ : Finset (Fin n → Fin k)).filter
        (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = if c ∈ B then s₀ + 1 else s₀)) := by
    intro B₁ _ B₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    have f1 := (Finset.mem_filter.mp h1).2
    have f2 := (Finset.mem_filter.mp h2).2
    apply hne
    ext c
    have hc1 := f1 c
    have hc2 := f2 c
    by_cases h1c : c ∈ B₁ <;> by_cases h2c : c ∈ B₂ <;> simp [h1c, h2c] at hc1 hc2 ⊢
    · omega
    · omega
  have hcard_eq :
      (equitableColorings n k).card
        = ∑ B ∈ bigSets,
            ((Finset.univ : Finset (Fin n → Fin k)).filter
              (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = if c ∈ B then s₀ + 1 else s₀)).card := by
    rw [hpart, Finset.card_biUnion hdisj]
  have hfiber : ∀ B ∈ bigSets,
      ((Finset.univ : Finset (Fin n → Fin k)).filter
          (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = if c ∈ B then s₀ + 1 else s₀)).card
        * (s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ r) = n.factorial := by
    intro B hB
    have hBcard : B.card = r := (Finset.mem_powersetCard.mp hB).2
    let α : Fin k → ℕ := fun c => if c ∈ B then s₀ + 1 else s₀
    have hsum : ∑ c : Fin k, α c = n := by
      have h1 : ∑ c : Fin k, α c = B.card * (s₀ + 1) + (Finset.univ \ B).card * s₀ := by
        have hu : B ∪ (Finset.univ \ B) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ B)
        have hA : ∑ c ∈ B, α c = B.card * (s₀ + 1) := by
          have hcongr : ∀ c ∈ B, α c = s₀ + 1 := fun c hc => by simp [α, hc]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
        have hC : ∑ c ∈ Finset.univ \ B, α c = (Finset.univ \ B).card * s₀ := by
          have hcongr : ∀ c ∈ Finset.univ \ B, α c = s₀ := fun c hc => by
            simp [α, (Finset.mem_sdiff.mp hc).2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
        conv_lhs => rw [← hu]
        rw [Finset.sum_union (Finset.disjoint_sdiff (s := B) (t := Finset.univ)), hA, hC]
      have hcompl : (Finset.univ \ B).card = k - r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hBcard]
      have hnat : n = k * s₀ + r := by have := Nat.div_add_mod n k; dsimp only [s₀, r]; omega
      rw [h1, hBcard, hcompl]
      zify [hr_le]
      nlinarith
    have hprod : ∏ c : Fin k, (α c).factorial = s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ r := by
      have hu : B ∪ (Finset.univ \ B) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ B)
      rw [← hu, Finset.prod_union (Finset.disjoint_sdiff (s := B) (t := Finset.univ))]
      have hA : ∏ c ∈ B, (α c).factorial = (s₀ + 1).factorial ^ r := by
        have hcongr : ∀ c ∈ B, (α c).factorial = (s₀ + 1).factorial := fun c hc => by simp [α, hc]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hBcard]
      have hC : ∏ c ∈ Finset.univ \ B, (α c).factorial = s₀.factorial ^ (k - r) := by
        have hcongr : ∀ c ∈ Finset.univ \ B, (α c).factorial = s₀.factorial := fun c hc => by
          simp [α, (Finset.mem_sdiff.mp hc).2]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
          Fintype.card_fin, hBcard]
      rw [hA, hC, mul_comm]
    have hm := card_maps_with_profile_mul_prod_factorial α hsum
    rw [hprod] at hm
    exact hm
  have hsum_mul :
      (equitableColorings n k).card * (s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ r)
        = k.choose r * n.factorial := by
    rw [hcard_eq, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun B hB => hfiber B hB)]
    rw [Finset.sum_const, nsmul_eq_mul]
    simp [bigSets]
  have hch := Nat.choose_mul_factorial_mul_factorial hr_le
  calc
    (equitableColorings n k).card
        * r.factorial * (k - r).factorial * (s₀.factorial ^ (k - r)) * ((s₀ + 1).factorial ^ r)
      = ((equitableColorings n k).card * (s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ r))
          * (r.factorial * (k - r).factorial) := by ring
    _ = (k.choose r * n.factorial) * (r.factorial * (k - r).factorial) := by rw [hsum_mul]
    _ = (k.choose r * r.factorial * (k - r).factorial) * n.factorial := by ring
    _ = k.factorial * n.factorial := by rw [hch]

/-- Overlap contingency matrix `M(σ, τ)_{i, j} = |{v : Fin n | σ v = i ∧ τ v = j}|`. -/
noncomputable def overlapMatrix {n k : ℕ} (σ τ : Fin n → Fin k) (i j : Fin k) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => σ v = i ∧ τ v = j)).card

/-- Exact bad-edge overlap count `C(σ, τ) = ∑_{i, j} C(M(σ, τ)_{i, j}, 2)` of unordered pairs
that are monochromatic in both `σ` and `τ`. -/
noncomputable def overlapBadEdges {n k : ℕ} (σ τ : Fin n → Fin k) : ℕ :=
  ∑ i : Fin k, ∑ j : Fin k, (overlapMatrix σ τ i j).choose 2

theorem sum_overlapMatrix_col {n k : ℕ} (σ τ : Fin n → Fin k) (i : Fin k) :
    ∑ j : Fin k, overlapMatrix σ τ i j = (colorClassFinset σ i).card := by
  unfold overlapMatrix colorClassFinset
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun v : Fin n => σ v = i))
    (t := (Finset.univ : Finset (Fin k))) (f := τ) (fun _ _ => Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; ext v; simp

theorem sum_overlapMatrix_row {n k : ℕ} (σ τ : Fin n → Fin k) (j : Fin k) :
    ∑ i : Fin k, overlapMatrix σ τ i j = (colorClassFinset τ j).card := by
  unfold overlapMatrix colorClassFinset
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun v : Fin n => τ v = j))
    (t := (Finset.univ : Finset (Fin k))) (f := σ) (fun _ _ => Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; ext v; simp [and_comm]

theorem sum_overlapMatrix_total {n k : ℕ} (σ τ : Fin n → Fin k) :
    ∑ i : Fin k, ∑ j : Fin k, overlapMatrix σ τ i j = n := by
  simp_rw [sum_overlapMatrix_col]
  exact sum_card_colorClassFinset σ

/-- For any two equitable colorings `σ, τ ∈ equitableColorings n k`, every row sum and column
sum of `overlapMatrix σ τ` equals `n / k` or `n / k + 1`. -/
theorem overlapMatrix_row_col_of_equitable {n k : ℕ} {σ τ : Fin n → Fin k}
    (hσ : σ ∈ equitableColorings n k) (hτ : τ ∈ equitableColorings n k) :
    (∀ i : Fin k, ∑ j : Fin k, overlapMatrix σ τ i j = n / k ∨
        ∑ j : Fin k, overlapMatrix σ τ i j = n / k + 1)
    ∧ (∀ j : Fin k, ∑ i : Fin k, overlapMatrix σ τ i j = n / k ∨
        ∑ i : Fin k, overlapMatrix σ τ i j = n / k + 1) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [sum_overlapMatrix_col]; exact (Finset.mem_filter.mp hσ).2 i
  · rw [sum_overlapMatrix_row]; exact (Finset.mem_filter.mp hτ).2 j

/-- Exact graph-edge intersection theorem: the number of non-diagonal unordered pairs that are
monochromatic under BOTH `σ` and `τ` equals `overlapBadEdges σ τ`. -/
theorem card_monoEdges_inter_eq_overlapBadEdges {n k : ℕ} (σ τ : Fin n → Fin k) :
    (monoEdges σ ∩ monoEdges τ).card = overlapBadEdges σ τ := by
  have hbi :
      monoEdges σ ∩ monoEdges τ
        = (Finset.univ : Finset (Fin k × Fin k)).biUnion
            (fun p => indepEdges (Finset.univ.filter (fun v : Fin n => σ v = p.1 ∧ τ v = p.2))) := by
    ext e
    simp only [Finset.mem_inter, monoEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_indepEdges_iff, colorClassFinset, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hnd, hi⟩, ⟨j, _, hj⟩⟩
      exact ⟨(i, j), hnd, fun v hv => ⟨hi v hv, hj v hv⟩⟩
    · rintro ⟨⟨i, j⟩, hnd, hij⟩
      exact ⟨⟨i, hnd, fun v hv => (hij v hv).1⟩, ⟨j, hnd, fun v hv => (hij v hv).2⟩⟩
  rw [hbi, Finset.card_biUnion]
  · rw [Fintype.sum_prod_type]
    unfold overlapBadEdges overlapMatrix
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact card_indepEdges _
  · intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    rw [mem_indepEdges_iff] at h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      have hu1 := (Finset.mem_filter.mp (h1.2 u (Sym2.mem_mk_left u v))).2
      have hu2 := (Finset.mem_filter.mp (h2.2 u (Sym2.mem_mk_left u v))).2
      exact hne (Prod.ext (hu1.1.symm.trans hu2.1) (hu1.2.symm.trans hu2.2))

/-- Exact union cardinality of monochromatic pairs of `σ` and `τ`. -/
theorem card_monoEdges_union {n k : ℕ} (σ τ : Fin n → Fin k) :
    (monoEdges σ ∪ monoEdges τ).card
      = (monoEdges σ).card + (monoEdges τ).card - overlapBadEdges σ τ := by
  have h := Finset.card_union_add_card_inter (monoEdges σ) (monoEdges τ)
  rw [card_monoEdges_inter_eq_overlapBadEdges] at h
  omega

theorem overlapBadEdges_le_monoEdges {n k : ℕ} (σ τ : Fin n → Fin k) :
    overlapBadEdges σ τ ≤ (monoEdges σ).card ∧ overlapBadEdges σ τ ≤ (monoEdges τ).card := by
  rw [← card_monoEdges_inter_eq_overlapBadEdges]
  exact ⟨Finset.card_le_card Finset.inter_subset_left, Finset.card_le_card Finset.inter_subset_right⟩

/-! ### Part 2: Exact Finite First- and Second-Moment Identities in `G(n, p)` and `G(n, m)` -/

/-- Exact joint properness probability of two colorings `(σ, τ)` in `G(n, p)`. -/
theorem gnpProb_isProperMap_and {n k : ℕ} (p : ℝ) (σ τ : Fin n → Fin k) :
    gnpProb n p (fun G => isProperMap G σ ∧ isProperMap G τ)
      = (1 - p) ^ ((monoEdges σ).card + (monoEdges τ).card - overlapBadEdges σ τ) := by
  have h := gnpProb_sub_edges p (∅ : Finset (Sym2 (Fin n))) (monoEdges σ ∪ monoEdges τ)
    (Finset.empty_subset _)
    (Finset.union_subset (monoEdges_subset_edgePairs σ) (monoEdges_subset_edgePairs τ))
    (Finset.disjoint_empty_left _)
  rw [Finset.card_empty, pow_zero, one_mul, card_monoEdges_union] at h
  convert h using 1
  unfold gnpProb
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext G
  simp [isProperMap_iff_disjoint_monoEdges]

/-- Exact joint properness probability of two colorings `(σ, τ)` in `G(n, m)`. -/
theorem gnmProb_isProperMap_and {n m k : ℕ} (σ τ : Fin n → Fin k) :
    gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
      = ((n.choose 2 - ((monoEdges σ).card + (monoEdges τ).card - overlapBadEdges σ τ)).choose m : ℝ)
          / ((n.choose 2).choose m : ℝ) := by
  have h := gnmProb_sub_edges (n := n) (m := m) (∅ : Finset (Sym2 (Fin n)))
    (monoEdges σ ∪ monoEdges τ)
    (Finset.empty_subset _)
    (Finset.union_subset (monoEdges_subset_edgePairs σ) (monoEdges_subset_edgePairs τ))
    (Finset.disjoint_empty_left _) (Nat.zero_le m)
  rw [Finset.card_empty, Nat.sub_zero, Nat.sub_zero, card_monoEdges_union] at h
  convert h using 1
  unfold gnmProb
  congr 1
  exact congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ))
    (by ext G; simp [isProperMap_iff_disjoint_monoEdges])

/-- Exact second moment of `coloringSubsetCount A` in `G(n, p)`. -/
theorem gnpExp_coloringSubsetCount_sq {n k : ℕ} (p : ℝ) (A : Finset (Fin n → Fin k)) :
    gnpExp n p (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
      = ∑ σ ∈ A, ∑ τ ∈ A,
          (1 - p) ^ ((monoEdges σ).card + (monoEdges τ).card - overlapBadEdges σ τ) := by
  have hsq : ∀ G : SimpleGraph (Fin n),
      (coloringSubsetCount A G : ℝ) ^ 2
        = ∑ σ ∈ A, ∑ τ ∈ A, if isProperMap G σ ∧ isProperMap G τ then (1 : ℝ) else 0 := by
    intro G
    rw [sq, coloringSubsetCount_eq_sum_indicator, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by
      by_cases h1 : isProperMap G σ <;> by_cases h2 : isProperMap G τ <;> simp [h1, h2]
  unfold gnpExp
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← gnpProb_isProperMap_and p σ τ, gnpProb_eq_exp_indicator]
  unfold gnpExp
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases h : isProperMap G σ ∧ isProperMap G τ <;> simp [h]

/-- Exact second moment of `coloringSubsetCount A` in `G(n, m)`. -/
theorem gnmExp_coloringSubsetCount_sq {n m k : ℕ} (A : Finset (Fin n → Fin k)) :
    gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
      = ∑ σ ∈ A, ∑ τ ∈ A,
          ((n.choose 2 - ((monoEdges σ).card + (monoEdges τ).card - overlapBadEdges σ τ)).choose m : ℝ)
            / ((n.choose 2).choose m : ℝ) := by
  have hsq : ∀ G : SimpleGraph (Fin n),
      (coloringSubsetCount A G : ℝ) ^ 2
        = ∑ σ ∈ A, ∑ τ ∈ A, if isProperMap G σ ∧ isProperMap G τ then (1 : ℝ) else 0 := by
    intro G
    rw [sq, coloringSubsetCount_eq_sum_indicator, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by
      by_cases h1 : isProperMap G σ <;> by_cases h2 : isProperMap G τ <;> simp [h1, h2]
  unfold gnmExp
  simp_rw [hsq]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← gnmProb_isProperMap_and (n := n) (m := m) σ τ, gnmProb_eq_exp_indicator]
  unfold gnmExp
  congr 1
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases h : isProperMap G σ ∧ isProperMap G τ <;> simp [h]

/-- Exact first moment of `equitableColoringCount` in `G(n, p)` (for `k ≥ 1`). -/
theorem gnpExp_equitableColoringCount {n k : ℕ} (hk : 0 < k) (p : ℝ) :
    gnpExp n p (fun G => (equitableColoringCount G k : ℝ))
      = ((equitableColorings n k).card : ℝ) * (1 - p) ^ (equitableMonoPairs n k) := by
  unfold equitableColoringCount
  rw [gnpExp_coloringSubsetCount]
  rw [Finset.sum_congr rfl (fun σ hσ => by
    rw [← card_monoEdges, card_monoEdges_of_equitable hk hσ])]
  simp

/-- Exact first moment of `equitableColoringCount` in `G(n, m)` (for `k ≥ 1`). -/
theorem gnmExp_equitableColoringCount {n m k : ℕ} (hk : 0 < k) :
    gnmExp n m (fun G => (equitableColoringCount G k : ℝ))
      = ((equitableColorings n k).card : ℝ)
          * ((n.choose 2 - equitableMonoPairs n k).choose m : ℝ)
          / ((n.choose 2).choose m : ℝ) := by
  unfold equitableColoringCount
  rw [gnmExp_coloringSubsetCount]
  rw [Finset.sum_congr rfl (fun σ hσ => by
    rw [← card_monoEdges, card_monoEdges_of_equitable hk hσ])]
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-- Exact fixed-edge-count hypergeometric overlap ratio
`R(C) = C(N - F₁ - F₂ + C, m) * C(N, m) / (C(N - F₁, m) * C(N - F₂, m))`. -/
noncomputable def hypergeomOverlapRatio (N m F₁ F₂ C : ℕ) : ℝ :=
  (((N - F₁ - F₂ + C).choose m : ℕ) : ℝ) * ((N.choose m : ℕ) : ℝ)
    / ((((N - F₁).choose m : ℕ) : ℝ) * (((N - F₂).choose m : ℕ) : ℝ))

/-- Exact `G(n, m)` joint-to-product ratio identity for any two colorings `(σ, τ)` whose
monochromatic pair counts satisfy `F₁ + F₂ ≤ C(n, 2)` and `m ≤ C(n, 2) - F₁`, `m ≤ C(n, 2) - F₂`. -/
theorem gnmProb_isProperMap_and_div_eq_hypergeomOverlapRatio {n m k : ℕ}
    (σ τ : Fin n → Fin k)
    (hF : (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2)
    (hm1 : m ≤ n.choose 2 - (monoEdges σ).card)
    (hm2 : m ≤ n.choose 2 - (monoEdges τ).card) :
    gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
        / (gnmProb n m (fun G => isProperMap G σ) * gnmProb n m (fun G => isProperMap G τ))
      = hypergeomOverlapRatio (n.choose 2) m (monoEdges σ).card (monoEdges τ).card
          (overlapBadEdges σ τ) := by
  rw [gnmProb_isProperMap_and, gnmProb_isProperMap, gnmProb_isProperMap,
    ← card_monoEdges σ, ← card_monoEdges τ]
  unfold hypergeomOverlapRatio
  have hle := overlapBadEdges_le_monoEdges σ τ
  have hidx : n.choose 2 - ((monoEdges σ).card + (monoEdges τ).card - overlapBadEdges σ τ)
      = n.choose 2 - (monoEdges σ).card - (monoEdges τ).card + overlapBadEdges σ τ := by omega
  rw [hidx]
  have hN_pos : ((n.choose 2).choose m : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have h1_pos : (((n.choose 2 - (monoEdges σ).card).choose m : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hm1))
  have h2_pos : (((n.choose 2 - (monoEdges τ).card).choose m : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hm2))
  field_simp [hN_pos, h1_pos, h2_pos]

/-- Exact `G(n, m)` second-moment ratio identity for ANY coloring subset `A ⊆ (Fin n → Fin k)`:
`E[Y_A²] / E[Y_A]² = ∑_{σ ∈ A} ∑_{τ ∈ A} w_A(σ) * w_A(τ) * hypergeomOverlapRatio N m F_σ F_τ C(σ, τ)`,
where `w_A(σ) = P_{G(n, m)}(σ proper) / E[Y_A]` is the exact first-moment Gibbs weight. -/
theorem gnm_coloringSubset_second_moment_ratio_eq {n m k : ℕ} (A : Finset (Fin n → Fin k))
    (hF : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2)
    (hm : ∀ σ ∈ A, m ≤ n.choose 2 - (monoEdges σ).card)
    (hEpos : 0 < gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) :
    let E := gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))
    let w : (Fin n → Fin k) → ℝ := fun σ => gnmProb n m (fun G => isProperMap G σ) / E
    gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2) / E ^ 2
      = ∑ σ ∈ A, ∑ τ ∈ A,
          w σ * w τ * hypergeomOverlapRatio (n.choose 2) m (monoEdges σ).card (monoEdges τ).card
            (overlapBadEdges σ τ) := by
  intro E w
  have hEne : E ≠ 0 := ne_of_gt hEpos
  rw [gnmExp_coloringSubsetCount_sq, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hr := gnmProb_isProperMap_and_div_eq_hypergeomOverlapRatio (n := n) (m := m) σ τ
    (hF σ hσ τ hτ) (hm σ hσ) (hm τ hτ)
  have h1_pos : 0 < gnmProb n m (fun G => isProperMap G σ) := by
    rw [gnmProb_isProperMap, ← card_monoEdges σ]
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (hm σ hσ)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by have := hm σ hσ; omega)))
  have h2_pos : 0 < gnmProb n m (fun G => isProperMap G τ) := by
    rw [gnmProb_isProperMap, ← card_monoEdges τ]
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (hm τ hτ)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by have := hm τ hτ; omega)))
  rw [← hr, ← gnmProb_isProperMap_and]
  dsimp only [w]
  field_simp [hEne, ne_of_gt h1_pos, ne_of_gt h2_pos]

/-- Exact `G(n, m)` second-moment ratio identity for `equitableColoringCount` (uniform average
over all pairs `(σ, τ) ∈ equitableColorings n k × equitableColorings n k`). -/
theorem gnm_equitable_second_moment_ratio_eq {n m k : ℕ} (hk : 0 < k)
    (hF : 2 * equitableMonoPairs n k ≤ n.choose 2)
    (hm : m ≤ n.choose 2 - equitableMonoPairs n k)
    (hne : (equitableColorings n k).Nonempty) :
    gnmExp n m (fun G => (equitableColoringCount G k : ℝ) ^ 2)
        / (gnmExp n m (fun G => (equitableColoringCount G k : ℝ))) ^ 2
      = (1 / ((equitableColorings n k).card : ℝ) ^ 2)
          * ∑ σ ∈ equitableColorings n k, ∑ τ ∈ equitableColorings n k,
              hypergeomOverlapRatio (n.choose 2) m (equitableMonoPairs n k) (equitableMonoPairs n k)
                (overlapBadEdges σ τ) := by
  set A := equitableColorings n k
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hch_pos : (0 : ℝ) < ((n.choose 2 - equitableMonoPairs n k).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hN_pos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hEeq : gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))
      = (A.card : ℝ) * ((n.choose 2 - equitableMonoPairs n k).choose m : ℝ) / ((n.choose 2).choose m : ℝ) :=
    gnmExp_equitableColoringCount hk
  have hEpos : 0 < gnmExp n m (fun G => (coloringSubsetCount A G : ℝ)) := by
    rw [hEeq]; positivity
  have hmain := gnm_coloringSubset_second_moment_ratio_eq (n := n) (m := m) A
    (fun σ hσ τ hτ => by rw [card_monoEdges_of_equitable hk hσ, card_monoEdges_of_equitable hk hτ]; omega)
    (fun σ hσ => by rw [card_monoEdges_of_equitable hk hσ]; exact hm)
    hEpos
  change gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
      / (gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 = _
  rw [hmain, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hw : ∀ ρ ∈ A,
      gnmProb n m (fun G => isProperMap G ρ) / gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))
        = 1 / (A.card : ℝ) := by
    intro ρ hρ
    rw [gnmProb_isProperMap, ← card_monoEdges ρ, card_monoEdges_of_equitable hk hρ, hEeq]
    field_simp [ne_of_gt hcard_pos, ne_of_gt hch_pos, ne_of_gt hN_pos]
  dsimp only
  rw [hw σ hσ, hw τ hτ, card_monoEdges_of_equitable hk hσ, card_monoEdges_of_equitable hk hτ]
  ring

/-- Paley–Zygmund bridge to `G.chromaticNumber ≤ k` in `G(n, p)` for ANY coloring subset `A`. -/
theorem gnpProb_chromaticNumber_le_of_second_moment {n k : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin n → Fin k))
    (hEX2 : 0 < gnpExp n p (fun G => (coloringSubsetCount A G : ℝ) ^ 2)) :
    (gnpExp n p (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
        / gnpExp n p (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
      ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞)) := by
  have hpz := gnpExp_paley_zygmund (n := n) hp0 hp1
    (fun G => (coloringSubsetCount A G : ℝ)) (fun _ => Nat.cast_nonneg _) hEX2
  refine le_trans hpz (gnpProb_mono hp0 hp1 fun G hpos => ?_)
  have hposN : 0 < coloringSubsetCount A G := by exact_mod_cast hpos
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hposN
  have hprop : isProperMap G σ := (Finset.mem_filter.mp hσ).2
  rw [chromaticNumber_le_iff_colorable_bridge]
  exact ⟨SimpleGraph.Coloring.mk σ (fun hadj => hprop _ _ hadj)⟩

/-- Paley–Zygmund bridge to `G.chromaticNumber ≤ k` in `G(n, m)` for ANY coloring subset `A`. -/
theorem gnmProb_chromaticNumber_le_of_second_moment {n m k : ℕ}
    (A : Finset (Fin n → Fin k))
    (hEX2 : 0 < gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2)) :
    (gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
        / gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
      ≤ gnmProb n m (fun G => G.chromaticNumber ≤ (k : ℕ∞)) := by
  have hpz := gnmExp_paley_zygmund (n := n) (m := m)
    (fun G => (coloringSubsetCount A G : ℝ)) (fun _ => Nat.cast_nonneg _) hEX2
  refine le_trans hpz (gnmProb_mono n m fun G hpos => ?_)
  have hposN : 0 < coloringSubsetCount A G := by exact_mod_cast hpos
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hposN
  have hprop : isProperMap G σ := (Finset.mem_filter.mp hσ).2
  rw [chromaticNumber_le_iff_colorable_bridge]
  exact ⟨SimpleGraph.Coloring.mk σ (fun hadj => hprop _ _ hadj)⟩

/-- Paley–Zygmund bridge for `equitableColoringCount` in `G(n, m)`. -/
theorem gnmProb_equitable_chromaticNumber_le_of_second_moment {n m k : ℕ}
    (hEX2 : 0 < gnmExp n m (fun G => (equitableColoringCount G k : ℝ) ^ 2)) :
    (gnmExp n m (fun G => (equitableColoringCount G k : ℝ))) ^ 2
        / gnmExp n m (fun G => (equitableColoringCount G k : ℝ) ^ 2)
      ≤ gnmProb n m (fun G => G.chromaticNumber ≤ (k : ℕ∞)) :=
  gnmProb_chromaticNumber_le_of_second_moment (equitableColorings n k) hEX2

/-! ### Part 3: Exact Finite & Asymptotic First-Moment Lower Bound (`χ(G) ≥ K(n, m)`) -/

/-- Expected unordered equitable `k`-coloring count `Z_eq(k) = Y_eq(k) / k!` in `G(n, m)`. -/
noncomputable def Z_eq_gnm (n m k : ℕ) : ℝ :=
  gnmExp n m (fun G => (equitableColoringCount G k : ℝ) / (k.factorial : ℝ))

theorem gnmExp_div_const {n m : ℕ} (C : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    gnmExp n m (fun G => f G / C) = gnmExp n m f / C := by
  unfold gnmExp
  rw [← Finset.sum_div, div_right_comm]

theorem Z_all_gnm_eq_div_factorial (n m k : ℕ) :
    Z_all_gnm n m k
      = gnmExp n m (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ) :=
  gnmExp_div_const (k.factorial : ℝ) _

/-- Every graph `G` on `n` vertices has at least `n!` proper `n`-colorings, so `Z_all_gnm n m n ≥ 1`
for every `m ≤ C(n, 2)`. -/
theorem one_le_Z_all_gnm_self {n m : ℕ} (hm : m ≤ n.choose 2) :
    1 ≤ Z_all_gnm n m n := by
  have hden_pos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold Z_all_gnm gnmExp
  rw [one_le_div hden_pos]
  have hcard : (((graphsWithEdges n m).card : ℕ) : ℝ) = ((n.choose 2).choose m : ℝ) := by
    exact_mod_cast card_graphsWithEdges n m
  rw [← hcard]
  calc
    ((graphsWithEdges n m).card : ℝ)
        = ∑ _G ∈ graphsWithEdges n m, (1 : ℝ) := by simp
    _ ≤ ∑ G ∈ graphsWithEdges n m, (Fintype.card (G.Coloring (Fin n)) : ℝ) / (n.factorial : ℝ) := by
          refine Finset.sum_le_sum fun G _ => ?_
          rw [one_le_div hfac_pos]
          have hcol : G.Colorable n := by
            refine ⟨SimpleGraph.Coloring.mk id (fun hadj => G.ne_of_adj hadj)⟩
          exact_mod_cast factorial_le_card_coloring_of_colorable le_rfl hcol

/-- Exact Paper 13 Equation (1.1) first-moment threshold in `G(n, m)`:
`K_gnm n m η := min {k ≥ 1 : E_{G(n, m)}[Z_all(k)] ≥ η}`. -/
noncomputable def K_gnm (n m : ℕ) (η : ℝ) : ℕ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ η ≤ Z_all_gnm n m k then Nat.find h else n

/-- Exact specification of `K_gnm n m η` for every `n ≥ 1`, `m ≤ C(n, 2)`, and `η ≤ 1`. -/
theorem K_gnm_spec {n m : ℕ} {η : ℝ} (hn : 1 ≤ n) (hm : m ≤ n.choose 2) (hη : η ≤ 1) :
    1 ≤ K_gnm n m η
      ∧ K_gnm n m η ≤ n
      ∧ η ≤ Z_all_gnm n m (K_gnm n m η)
      ∧ (∀ k : ℕ, 1 ≤ k → k < K_gnm n m η → Z_all_gnm n m k < η) := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ η ≤ Z_all_gnm n m k :=
    ⟨n, hn, le_trans hη (one_le_Z_all_gnm_self hm)⟩
  have hdef : K_gnm n m η = Nat.find hex := by simp only [K_gnm, hex, ↓reduceDIte]
  rw [hdef]
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, Nat.find_min' hex ⟨hn, le_trans hη (one_le_Z_all_gnm_self hm)⟩, hspec.2,
    fun k hk1 hlt => ?_⟩
  have hmin := Nat.find_min hex hlt
  by_contra hge
  push Not at hge
  exact hmin ⟨hk1, hge⟩

/-- Exact monotonicity of `choose (N - F) m / choose N m` in `m`: adding edges reduces the
probability that a fixed coloring is proper in `G(n, m)`. -/
private lemma choose_sub_div_choose_antitone_m {N F : ℕ} {m₁ m₂ : ℕ}
    (hm12 : m₁ ≤ m₂) (hm2 : m₂ ≤ N) :
    (((N - F).choose m₂ : ℕ) : ℝ) / (N.choose m₂ : ℝ)
      ≤ (((N - F).choose m₁ : ℕ) : ℝ) / (N.choose m₁ : ℝ) := by
  induction m₂, hm12 using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm_ge ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hm2
    have hm_le : m ≤ N := Nat.le_of_lt hm_lt
    refine le_trans ?_ (ih hm_le)
    have hN_pos : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le)
    have hN1_pos : (0 : ℝ) < (N.choose (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm2)
    rw [div_le_div_iff₀ hN1_pos hN_pos]
    by_cases hFm : m + 1 ≤ N - F
    · have h1 : (N - F).choose (m + 1) * (m + 1) = (N - F - m) * (N - F).choose m := by
        have h := Nat.choose_succ_right_eq (N - F) m
        linarith
      have h2 : N.choose (m + 1) * (m + 1) = (N - m) * N.choose m := by
        have h := Nat.choose_succ_right_eq N m
        linarith
      have hstep : (N - F).choose (m + 1) * N.choose m * (m + 1)
          ≤ (N - F).choose m * N.choose (m + 1) * (m + 1) := by
        calc
          (N - F).choose (m + 1) * N.choose m * (m + 1)
              = ((N - F).choose (m + 1) * (m + 1)) * N.choose m := by ring
          _ = (N - F - m) * (N - F).choose m * N.choose m := by rw [h1]
          _ ≤ (N - m) * (N - F).choose m * N.choose m := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          _ = (N - F).choose m * ((N - m) * N.choose m) := by ring
          _ = (N - F).choose m * (N.choose (m + 1) * (m + 1)) := by rw [h2]
          _ = (N - F).choose m * N.choose (m + 1) * (m + 1) := by ring
      have hnat : (N - F).choose (m + 1) * N.choose m ≤ (N - F).choose m * N.choose (m + 1) :=
        Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos m)
      exact_mod_cast hnat
    · have h0 : (N - F).choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0]; simp; positivity

/-- `Z_all_gnm n m k` is antitone in the edge count `m` (`0 ≤ m ≤ C(n, 2)`). -/
theorem Z_all_gnm_antitone_m {n k m₁ m₂ : ℕ} (hm12 : m₁ ≤ m₂) (hm2 : m₂ ≤ n.choose 2) :
    Z_all_gnm n m₂ k ≤ Z_all_gnm n m₁ k := by
  rw [Z_all_gnm_eq_div_factorial, Z_all_gnm_eq_div_factorial, gnmExp_card_coloring, gnmExp_card_coloring]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) (Nat.cast_nonneg _)
  exact choose_sub_div_choose_antitone_m hm12 hm2

/-- `K_gnm n m η` is monotone non-decreasing in the edge count `m` (`0 ≤ m ≤ C(n, 2)`). -/
theorem K_gnm_monotone_m {n m₁ m₂ : ℕ} {η : ℝ} (hn : 1 ≤ n)
    (hm12 : m₁ ≤ m₂) (hm2 : m₂ ≤ n.choose 2) (hη : η ≤ 1) :
    K_gnm n m₁ η ≤ K_gnm n m₂ η := by
  have h1 := K_gnm_spec hn (le_trans hm12 hm2) hη
  have h2 := K_gnm_spec hn hm2 hη
  by_contra hgt
  push Not at hgt
  have hlt := h1.2.2.2 (K_gnm n m₂ η) h2.1 hgt
  have hanti := Z_all_gnm_antitone_m (n := n) (k := K_gnm n m₂ η) hm12 hm2
  linarith

/-- **Exact Finite First-Moment Lower Bound in `G(n, m)`:**
For EVERY `n ≥ 1`, EVERY `m ≤ C(n, 2)`, and EVERY `0 ≤ η ≤ 1`,
`1 - η ≤ gnmProb n m (fun G => (K_gnm n m η : ℕ∞) ≤ G.chromaticNumber)`. -/
theorem gnmProb_chromaticNumber_ge_K_gnm {n m : ℕ} {η : ℝ}
    (hn : 1 ≤ n) (hm : m ≤ n.choose 2) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    1 - η ≤ gnmProb n m (fun G => (K_gnm n m η : ℕ∞) ≤ G.chromaticNumber) := by
  obtain ⟨hK1, hKn, _, hKmin⟩ := K_gnm_spec hn hm hη1
  by_cases hKeq1 : K_gnm n m η = 1
  · rw [hKeq1]
    have hprob1 : gnmProb n m (fun G => ((1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) = 1 := by
      rw [← gnmProb_univ hm]
      unfold gnmProb
      congr 1
      refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
      ext G
      simp only [Finset.mem_filter, and_true]
      refine and_iff_left_of_imp fun _ => ?_
      by_contra hlt
      have h0 : G.chromaticNumber = 0 := by
        cases h : G.chromaticNumber with
        | top => rw [h] at hlt; exact (hlt le_top).elim
        | coe a =>
          rw [h] at hlt
          have ha : a = 0 := by
            have : ¬ 1 ≤ a := by exact_mod_cast hlt
            omega
          simp [ha]
      have hcol0 : G.Colorable 0 := (chromaticNumber_le_iff_colorable_bridge G).mp (by rw [h0]; rfl)
      rcases hcol0 with ⟨C⟩
      exact Fin.elim0 (C ⟨0, hn⟩)
    rw [hprob1]
    linarith
  · set k' := K_gnm n m η - 1
    have hk'1 : 1 ≤ k' := by omega
    have hk'lt : k' < K_gnm n m η := by omega
    have hk'n : k' ≤ n := by omega
    have hlt_eta : Z_all_gnm n m k' < η := hKmin k' hk'1 hk'lt
    have hle_Z : gnmProb n m (fun G => G.chromaticNumber ≤ (k' : ℕ∞)) ≤ Z_all_gnm n m k' :=
      gnmProb_chromaticNumber_le_exp_unordered hk'n
    have hcompl := gnmProb_compl hm (fun G => G.chromaticNumber ≤ (k' : ℕ∞))
    have hmono : gnmProb n m (fun G => ¬ G.chromaticNumber ≤ (k' : ℕ∞))
        ≤ gnmProb n m (fun G => (K_gnm n m η : ℕ∞) ≤ G.chromaticNumber) := by
      refine gnmProb_mono n m fun G hnot => ?_
      cases h : G.chromaticNumber with
      | top => exact le_top
      | coe a =>
        rw [h] at hnot
        have ha : k' < a := by
          have : ¬ a ≤ k' := by exact_mod_cast hnot
          omega
        exact_mod_cast (show K_gnm n m η ≤ a by omega)
    linarith

/-- **Exact Finite First-Moment Lower Bound in `G(n, p)` via Edge-Window Conditioning:**
For EVERY `n ≥ 1`, `p ∈ [0, 1]`, `M_lo ≤ C(n, 2)`, and `0 ≤ η ≤ 1`,
`(1 - η) * P_{G(n, p)}(M_lo ≤ e(G)) ≤ P_{G(n, p)}(K_gnm n M_lo η ≤ χ(G))`. -/
theorem gnpProb_chromaticNumber_ge_K_gnm_window {n M_lo : ℕ} {p η : ℝ}
    (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (_hM : M_lo ≤ n.choose 2)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (1 - η) * gnpProb n p (fun G => M_lo ≤ G.edgeFinset.card)
      ≤ gnpProb n p (fun G => (K_gnm n M_lo η : ℕ∞) ≤ G.chromaticNumber) := by
  rw [gnpProb_eq_sum_gnmProb n p (fun G => (K_gnm n M_lo η : ℕ∞) ≤ G.chromaticNumber),
      gnpProb_eq_sum_gnmProb n p (fun G => M_lo ≤ G.edgeFinset.card),
      Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm_le : m ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hwt_nn : 0 ≤ gnpProb n p (fun G => G.edgeFinset.card = m) := gnpProb_nonneg hp0 hp1 _
  by_cases hmlo : M_lo ≤ m
  · have hind : gnmProb n m (fun G => M_lo ≤ G.edgeFinset.card) = 1 := by
      rw [← gnmProb_univ hm_le]
      unfold gnmProb
      congr 1
      refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
      ext G
      simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact and_iff_left_of_imp fun hcard => by omega
    rw [hind, mul_one]
    have hKmono : K_gnm n M_lo η ≤ K_gnm n m η := K_gnm_monotone_m hn hmlo hm_le hη1
    have hstep := gnmProb_chromaticNumber_ge_K_gnm hn hm_le hη0 hη1
    have hmono : gnmProb n m (fun G => (K_gnm n m η : ℕ∞) ≤ G.chromaticNumber)
        ≤ gnmProb n m (fun G => (K_gnm n M_lo η : ℕ∞) ≤ G.chromaticNumber) :=
      gnmProb_mono n m fun G hG => le_trans (by exact_mod_cast hKmono) hG
    have h1 := mul_le_mul_of_nonneg_left (le_trans hstep hmono) hwt_nn
    linarith
  · have hind : gnmProb n m (fun G => M_lo ≤ G.edgeFinset.card) = 0 := by
      rw [gnmProb_eq_exp_indicator]
      unfold gnmExp
      rw [div_eq_zero_iff]
      left
      refine Finset.sum_eq_zero fun G hG => ?_
      have hcard : G.edgeFinset.card = m := (Finset.mem_filter.mp hG).2
      have hnot : ¬ M_lo ≤ G.edgeFinset.card := by omega
      simp [hnot]
    rw [hind, mul_zero, mul_zero]
    exact mul_nonneg hwt_nn (gnmProb_nonneg n m _)

/-- **Exact Global Jensen Upper Bound on `Z_all_gnm` (Paper 13 Lemma A(1)):**
For EVERY `n`, `1 ≤ k`, and `m ≤ C(n, 2)` with `1 ≤ C(n, 2)`, writing `p_m = m / C(n, 2)`:
`Z_all_gnm n m k ≤ ((k : ℝ)^n / k!) * (1 - p_m)^(n * (n / k - 1) / 2)`
and for `m < C(n, 2)`, `Real.log (Z_all_gnm n m k) ≤ n * (log k - (-log (1 - p_m)) * (n/k - 1)/2) - k * log k + k`. -/
theorem Z_all_gnm_le_jensen {n m k : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ n.choose 2)
    (hm : m < n.choose 2) :
    let p_m : ℝ := (m : ℝ) / (n.choose 2 : ℝ)
    let q_m : ℝ := -Real.log (1 - p_m)
    Z_all_gnm n m k ≤ Real.exp ((n : ℝ) * (Real.log (k : ℝ) - q_m * ((n : ℝ) / (k : ℝ) - 1) / 2)) := by
  intro p_m q_m
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr hN
  have hp0 : 0 ≤ p_m := by dsimp only [p_m]; positivity
  have hp1 : p_m < 1 := by
    dsimp only [p_m]
    rw [div_lt_one hN_pos]
    exact_mod_cast hm
  have hle_gnp : Z_all_gnm n m k ≤ Z_all_gnp n k p_m := by
    rw [Z_all_gnm_eq_div_factorial, Z_all_gnp_eq_div_factorial,
        gnmExp_card_coloring, gnpExp_card_coloring]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) (Nat.cast_nonneg _)
    exact choose_sub_div_choose_le_pow (Nat.le_of_lt hm) hN _
  exact le_trans hle_gnp (Z_all_gnp_le_jensen hk hp0 hp1)

/-- Lower edge-count window endpoint `M_minus n p ω := ⌊max 0 (p * C(n, 2) - ω * √(p(1-p) C(n, 2)))⌋₊`. -/
noncomputable def M_minus (n : ℕ) (p ω : ℝ) : ℕ :=
  Nat.floor (max 0 (p * (n.choose 2 : ℝ) - ω * Real.sqrt (p * (1 - p) * (n.choose 2 : ℝ))))

/-- **End-to-End Asymptotic First-Moment Lower Bound in `G(n, m)` for ALL `p ≤ (2 - ε) / log n`:**
For any `ε ∈ (0, 2)`, any edge-density sequence `p : ℕ → ℝ` eventually satisfying
`0 < p n ≤ (2 - ε) / Real.log n`, `m n := ⌊p n * C(n, 2)⌋₊`, and any `ω : ℕ → ℝ` with
`ω n → ∞`, w.h.p. `G.chromaticNumber ≥ K_gnm n (m n) (1 / ω n)` in `G(n, m n)`. -/
theorem main_first_moment_lower_gnm {ε : ℝ} (hε0 : 0 < ε) (_hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hp_upper : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnmProb n m (fun G => (K_gnm n m (1 / ω n) : ℕ∞) ≤ G.chromaticNumber))
      atTop (nhds 1) := by
  have h1_sub : Tendsto (fun n : ℕ => 1 - 1 / ω n) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ω n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hω
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_sub tendsto_const_nhds ?_ ?_
  · filter_upwards [hp0, hp_upper, Filter.eventually_ge_atTop 10,
      tendsto_log_nat_atTop.eventually (Filter.eventually_ge_atTop (4 : ℝ)),
      hω.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hp_pos hp_hi hn10 hlog4 hω1
    have hp_lt1 : p n ≤ 1 := by
      refine le_trans hp_hi ?_
      rw [div_le_one (by linarith)]
      linarith
    have hm_le : Nat.floor (p n * (n.choose 2 : ℝ)) ≤ n.choose 2 := by
      refine Nat.floor_le_of_le ?_
      have hN_nn : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hη0 : 0 ≤ 1 / ω n := by positivity
    have hη1 : 1 / ω n ≤ 1 := (div_le_one (by linarith)).mpr hω1
    exact gnmProb_chromaticNumber_ge_K_gnm (by omega) hm_le hη0 hη1
  · filter_upwards [hp0, hp_upper, Filter.eventually_ge_atTop 10,
      tendsto_log_nat_atTop.eventually (Filter.eventually_ge_atTop (4 : ℝ))] with n hp_pos hp_hi hn10 hlog4
    have hp_lt1 : p n ≤ 1 := by
      refine le_trans hp_hi ?_
      rw [div_le_one (by linarith)]
      linarith
    have hm_le : Nat.floor (p n * (n.choose 2 : ℝ)) ≤ n.choose 2 := by
      refine Nat.floor_le_of_le ?_
      have hN_nn : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact gnmProb_le_one hm_le _

/-- **End-to-End Asymptotic First-Moment Lower Bound in `G(n, p)` for ALL `p ≤ (2 - ε) / log n`:**
For any `ε ∈ (0, 2)`, any `p : ℕ → ℝ` eventually in `(0, (2 - ε) / Real.log n]`, and any
`ω : ℕ → ℝ` with `ω n → ∞`, w.h.p.
`G.chromaticNumber ≥ K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)` in `G(n, p n)`. -/
theorem main_first_moment_lower_gnp {ε : ℝ} (hε0 : 0 < ε) (_hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hp_upper : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n : ℕ =>
        let Mlo := M_minus n (p n) (ω n)
        gnpProb n (p n) (fun G => (K_gnm n Mlo (1 / ω n) : ℕ∞) ≤ G.chromaticNumber))
      atTop (nhds 1) := by
  have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
    filter_upwards [hp_upper, tendsto_log_nat_atTop.eventually (Filter.eventually_ge_atTop (4 : ℝ))]
      with n hp_hi hlog4
    exact lt_of_le_of_lt hp_hi ((div_lt_one (by linarith)).mpr (by linarith))
  have hwin := tendsto_gnpProb_edgeCard_window p ω hp0 hp1 hω
  have h1_sub : Tendsto (fun n : ℕ => 1 - 1 / ω n) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ω n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hω
    simpa using tendsto_const_nhds.sub hinv
  have hprod : Tendsto
      (fun n : ℕ => (1 - 1 / ω n) * gnpProb n (p n) (fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
          ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))))
      atTop (nhds 1) := by
    simpa using h1_sub.mul hwin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod tendsto_const_nhds ?_ ?_
  · filter_upwards [hp0, hp1, Filter.eventually_ge_atTop 10,
      hω.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hp_pos hp_lt1 hn10 hω1
    have hM_le : M_minus n (p n) (ω n) ≤ n.choose 2 := by
      unfold M_minus
      refine Nat.floor_le_of_le ?_
      have hN_nn : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
      have hsq_nn : 0 ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by positivity
      exact max_le hN_nn (by nlinarith)
    have hη0 : 0 ≤ 1 / ω n := by positivity
    have hη1 : 1 / ω n ≤ 1 := (div_le_one (by linarith)).mpr hω1
    have h1 := gnpProb_chromaticNumber_ge_K_gnm_window (M_lo := M_minus n (p n) (ω n))
      (by omega) hp_pos.le hp_lt1.le hM_le hη0 hη1
    have h2 : gnpProb n (p n) (fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
          ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)))
      ≤ gnpProb n (p n) (fun G => M_minus n (p n) (ω n) ≤ G.edgeFinset.card) := by
      refine gnpProb_mono hp_pos.le hp_lt1.le fun G hG => ?_
      unfold M_minus
      by_cases hneg : p n * (n.choose 2 : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ 0
      · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
      · push Not at hneg
        rw [max_eq_right hneg.le]
        have hlo : p n * (n.choose 2 : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
            ≤ (G.edgeFinset.card : ℝ) := by
          linarith [(abs_le.mp hG).1]
        exact Nat.floor_le_of_le hlo
    exact le_trans (mul_le_mul_of_nonneg_left h2 (by linarith)) h1
  · filter_upwards [hp0, hp1] with n hp_pos hp_lt1
    exact gnpProb_le_one hp_pos.le hp_lt1.le _

/-! ### Part 4: Exact Hypergeometric Tangent Envelope & Poisson MGF Cancellation -/

private lemma choose_succ_mul_sub_e2e (A m : ℕ) (hm : m ≤ A) :
    (A + 1 - m) * (A + 1).choose m = (A + 1) * A.choose m := by
  have hle1 : m ≤ A + 1 := Nat.le_succ_of_le hm
  have hsym1 : (A + 1).choose m = (A + 1).choose (A + 1 - m) := (Nat.choose_symm hle1).symm
  have hsym2 : A.choose m = A.choose (A - m) := (Nat.choose_symm hm).symm
  have hsucc : A + 1 - m = (A - m) + 1 := by omega
  rw [hsym1, hsym2, hsucc]
  have habs := Nat.add_one_mul_choose_eq A (A - m)
  linarith

private lemma choose_pred_mul_succ_identity_e2e {A m : ℕ} (hA : 1 ≤ A) (hm : m ≤ A) :
    A * (A + 1 - m) * ((A - 1).choose m * (A + 1).choose m)
      = (A + 1) * (A - m) * (A.choose m) ^ 2 := by
  have hup : (A + 1 - m) * (A + 1).choose m = (A + 1) * A.choose m :=
    choose_succ_mul_sub_e2e A m hm
  by_cases hlt : m ≤ A - 1
  · have hdn : ((A - 1) + 1 - m) * ((A - 1) + 1).choose m = ((A - 1) + 1) * (A - 1).choose m :=
      choose_succ_mul_sub_e2e (A - 1) m hlt
    have hAeq : (A - 1) + 1 = A := by omega
    rw [hAeq] at hdn
    calc
      A * (A + 1 - m) * ((A - 1).choose m * (A + 1).choose m)
          = (A * (A - 1).choose m) * ((A + 1 - m) * (A + 1).choose m) := by ring
      _ = ((A - m) * A.choose m) * ((A + 1) * A.choose m) := by rw [← hdn, hup]
      _ = (A + 1) * (A - m) * (A.choose m) ^ 2 := by ring
  · have hmeq : m = A := by omega
    subst hmeq
    have hzero : (m - 1).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]

theorem choose_sq_ge_choose_pred_mul_succ {A : ℕ} (hA : 1 ≤ A) (m : ℕ) :
    (A - 1).choose m * (A + 1).choose m ≤ (A.choose m) ^ 2 := by
  by_cases hm : m ≤ A
  · have hid := choose_pred_mul_succ_identity_e2e hA hm
    have hcoef : (A + 1) * (A - m) ≤ A * (A + 1 - m) := by
      zify [hm, Nat.le_succ_of_le hm]; nlinarith
    have hpos : 0 < A * (A + 1 - m) := Nat.mul_pos (by omega) (by omega)
    have hmul : A * (A + 1 - m) * ((A - 1).choose m * (A + 1).choose m)
        ≤ A * (A + 1 - m) * (A.choose m) ^ 2 := by
      rw [hid]; exact Nat.mul_le_mul_right _ hcoef
    exact Nat.le_of_mul_le_mul_left hmul hpos
  · have h0 : (A - 1).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

theorem choose_sq_gt_choose_pred_mul_succ {A m : ℕ} (hA : 1 ≤ A) (hm1 : 1 ≤ m) (hmA : m ≤ A) :
    (A - 1).choose m * (A + 1).choose m < (A.choose m) ^ 2 := by
  have hid := choose_pred_mul_succ_identity_e2e hA hmA
  have hcoef : (A + 1) * (A - m) < A * (A + 1 - m) := by
    zify [hmA, Nat.le_succ_of_le hmA]; nlinarith
  have hch_pos : 0 < (A.choose m) ^ 2 := pow_pos (Nat.choose_pos hmA) 2
  have hmul : A * (A + 1 - m) * ((A - 1).choose m * (A + 1).choose m)
      < A * (A + 1 - m) * (A.choose m) ^ 2 := by
    rw [hid]; exact Nat.mul_lt_mul_of_pos_right hcoef hch_pos
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Strict log-concavity of `C ↦ C(N - F₁ - F₂ + C, m)`. -/
theorem hypergeom_choose_log_concave {N m F₁ F₂ C : ℕ}
    (hm1 : 1 ≤ m) (hmA : m < N - F₁ - F₂ + C) :
    (N - F₁ - F₂ + C - 1).choose m * (N - F₁ - F₂ + C + 1).choose m
        < ((N - F₁ - F₂ + C).choose m) ^ 2
    ∧ Real.log (((N - F₁ - F₂ + C + 1).choose m : ℕ) : ℝ)
        - 2 * Real.log (((N - F₁ - F₂ + C).choose m : ℕ) : ℝ)
        + Real.log (((N - F₁ - F₂ + C - 1).choose m : ℕ) : ℝ) < 0 := by
  set A := N - F₁ - F₂ + C
  have hA1 : 1 ≤ A := by omega
  have hstrict := choose_sq_gt_choose_pred_mul_succ hA1 hm1 (Nat.le_of_lt hmA)
  refine ⟨hstrict, ?_⟩
  have hpos_m : (0 : ℝ) < (((A - 1).choose m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ A - 1)
  have hpos_0 : (0 : ℝ) < ((A.choose m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt hmA)
  have hpos_p : (0 : ℝ) < (((A + 1).choose m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ A + 1)
  have hstrictR : (((A - 1).choose m : ℕ) : ℝ) * (((A + 1).choose m : ℕ) : ℝ)
      < ((A.choose m : ℕ) : ℝ) ^ 2 := by exact_mod_cast hstrict
  have hlog := Real.log_lt_log (mul_pos hpos_m hpos_p) hstrictR
  rw [Real.log_mul (ne_of_gt hpos_m) (ne_of_gt hpos_p), Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- General discrete-concave global tangent upper envelope on `ℕ`. -/
theorem discrete_concave_tangent_envelope (f : ℕ → ℝ)
    (hconc : ∀ c : ℕ, f (c + 2) - f (c + 1) ≤ f (c + 1) - f c)
    (c₀ C : ℕ) :
    f C ≤ f c₀ + ((C : ℝ) - (c₀ : ℝ)) * (f (c₀ + 1) - f c₀) := by
  have hanti : ∀ a b : ℕ, a ≤ b → f (b + 1) - f b ≤ f (a + 1) - f a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact le_trans (hconc k) ih
  rcases le_total c₀ C with hle | hle
  · induction C, hle using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hstep := hanti c₀ k hk
      push_cast; linarith
  · have hdown : ∀ d : ℕ, d ≤ c₀ →
        ((d : ℝ)) * (f (c₀ + 1) - f c₀) ≤ f c₀ - f (c₀ - d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hprev := ih (Nat.le_of_succ_le hd)
        have hdiff := hanti (c₀ - (d + 1)) c₀ (Nat.sub_le c₀ (d + 1))
        have hidx : c₀ - (d + 1) + 1 = c₀ - d := by omega
        rw [hidx] at hdiff
        push_cast; linarith
    have hC := hdown (c₀ - C) (Nat.sub_le c₀ C)
    rw [Nat.sub_sub_self hle, Nat.cast_sub hle] at hC
    linarith

/-- **Global Tangent Upper Envelope of `hypergeomOverlapRatio` (Paper 13 Proposition 2.1(1)):**
For every `F₁ + F₂ ≤ N`, `m ≤ N - F₁ - F₂`, anchor `c₀ : ℕ`, and `C : ℕ`,
`R(C) ≤ R(c₀) * exp((C - c₀) * θ(c₀))`. -/
theorem hypergeom_overlap_global_tangent_envelope {N m F₁ F₂ : ℕ}
    (hF : F₁ + F₂ ≤ N) (hm : m ≤ N - F₁ - F₂) (c₀ C : ℕ) :
    let θ := Real.log (((N - F₁ - F₂ + c₀ + 1 : ℕ) : ℝ)
      / ((N - F₁ - F₂ + c₀ + 1 - m : ℕ) : ℝ))
    Real.log (hypergeomOverlapRatio N m F₁ F₂ C)
      ≤ Real.log (hypergeomOverlapRatio N m F₁ F₂ c₀) + ((C : ℝ) - (c₀ : ℝ)) * θ
    ∧ hypergeomOverlapRatio N m F₁ F₂ C
      ≤ hypergeomOverlapRatio N m F₁ F₂ c₀ * Real.exp (((C : ℝ) - (c₀ : ℝ)) * θ) := by
  intro θ
  set M := N - F₁ - F₂
  have hN_pos : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ N)
  have hF1_pos : (0 : ℝ) < (((N - F₁).choose m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ N - F₁)
  have hF2_pos : (0 : ℝ) < (((N - F₂).choose m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ N - F₂)
  have hR_pos : ∀ c : ℕ, 0 < hypergeomOverlapRatio N m F₁ F₂ c := by
    intro c; unfold hypergeomOverlapRatio
    have hc_pos : (0 : ℝ) < (((M + c).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c)
    exact div_pos (mul_pos hc_pos hN_pos) (mul_pos hF1_pos hF2_pos)
  have hlogR : ∀ c : ℕ,
      Real.log (hypergeomOverlapRatio N m F₁ F₂ c)
        = Real.log (((M + c).choose m : ℕ) : ℝ) + Real.log ((N.choose m : ℕ) : ℝ)
          - Real.log (((N - F₁).choose m : ℕ) : ℝ) - Real.log (((N - F₂).choose m : ℕ) : ℝ) := by
    intro c; unfold hypergeomOverlapRatio
    have hc_pos : (0 : ℝ) < (((M + c).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c)
    rw [Real.log_div (ne_of_gt (mul_pos hc_pos hN_pos)) (ne_of_gt (mul_pos hF1_pos hF2_pos)),
        Real.log_mul (ne_of_gt hc_pos) (ne_of_gt hN_pos),
        Real.log_mul (ne_of_gt hF1_pos) (ne_of_gt hF2_pos)]
    ring
  have hconc : ∀ c : ℕ,
      Real.log (hypergeomOverlapRatio N m F₁ F₂ (c + 2))
        - Real.log (hypergeomOverlapRatio N m F₁ F₂ (c + 1))
      ≤ Real.log (hypergeomOverlapRatio N m F₁ F₂ (c + 1))
        - Real.log (hypergeomOverlapRatio N m F₁ F₂ c) := by
    intro c
    rw [hlogR (c + 2), hlogR (c + 1), hlogR c]
    have hlc : ((M + c).choose m) * ((M + c + 2).choose m) ≤ ((M + c + 1).choose m) ^ 2 := by
      have h := choose_sq_ge_choose_pred_mul_succ (A := M + c + 1) (by omega) m
      have h1 : M + c + 1 - 1 = M + c := by omega
      have h2 : M + c + 1 + 1 = M + c + 2 := by omega
      rwa [h1, h2] at h
    have hpos0 : (0 : ℝ) < (((M + c).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c)
    have hpos2 : (0 : ℝ) < (((M + c + 2).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c + 2)
    have hlcR : (((M + c).choose m : ℕ) : ℝ) * (((M + c + 2).choose m : ℕ) : ℝ)
        ≤ (((M + c + 1).choose m : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlc
    have hlog := Real.log_le_log (mul_pos hpos0 hpos2) hlcR
    rw [Real.log_mul (ne_of_gt hpos0) (ne_of_gt hpos2), Real.log_pow] at hlog
    have heq1 : M + (c + 1) = M + c + 1 := by omega
    have heq2 : M + (c + 2) = M + c + 2 := by omega
    rw [heq1, heq2]; push_cast at hlog; linarith
  have hslope : Real.log (hypergeomOverlapRatio N m F₁ F₂ (c₀ + 1))
      - Real.log (hypergeomOverlapRatio N m F₁ F₂ c₀) = θ := by
    rw [hlogR (c₀ + 1), hlogR c₀]
    have heq : M + (c₀ + 1) = M + c₀ + 1 := by omega
    rw [heq]
    have hpos0 : (0 : ℝ) < (((M + c₀).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c₀)
    have hpos1 : (0 : ℝ) < (((M + c₀ + 1).choose m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ M + c₀ + 1)
    have hden_pos : (0 : ℝ) < ((M + c₀ + 1 - m : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < M + c₀ + 1 - m by omega)
    have habs : ((M + c₀ + 1 - m : ℕ) : ℝ) * (((M + c₀ + 1).choose m : ℕ) : ℝ)
        = ((M + c₀ + 1 : ℕ) : ℝ) * (((M + c₀).choose m : ℕ) : ℝ) := by
      exact_mod_cast choose_succ_mul_sub_e2e (M + c₀) m (by omega)
    have hdiv : (((M + c₀ + 1).choose m : ℕ) : ℝ) / (((M + c₀).choose m : ℕ) : ℝ)
        = ((M + c₀ + 1 : ℕ) : ℝ) / ((M + c₀ + 1 - m : ℕ) : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt hpos0) (ne_of_gt hden_pos)]; linarith
    have hlog_sub : Real.log (((M + c₀ + 1).choose m : ℕ) : ℝ)
        - Real.log (((M + c₀).choose m : ℕ) : ℝ) = θ := by
      rw [← Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos0), hdiv]
    linarith
  have hlog_bound := discrete_concave_tangent_envelope
    (fun c => Real.log (hypergeomOverlapRatio N m F₁ F₂ c)) hconc c₀ C
  rw [hslope] at hlog_bound
  refine ⟨hlog_bound, ?_⟩
  have hexp := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log (hR_pos C), Real.exp_add, Real.exp_log (hR_pos c₀)] at hexp
  exact hexp

/-- Direct graph-theoretic bridge: global tangent upper envelope for ANY pair of colorings
`(σ, τ)` in `G(n, m)` over `SimpleGraph (Fin n)`. -/
theorem gnm_pair_ratio_le_tangent_envelope {n m k : ℕ} (σ τ : Fin n → Fin k)
    (hF : (monoEdges σ).card + (monoEdges τ).card ≤ n.choose 2)
    (hm : m ≤ n.choose 2 - (monoEdges σ).card - (monoEdges τ).card) (c₀ : ℕ) :
    let F₁ := (monoEdges σ).card
    let F₂ := (monoEdges τ).card
    let θ := Real.log (((n.choose 2 - F₁ - F₂ + c₀ + 1 : ℕ) : ℝ)
      / ((n.choose 2 - F₁ - F₂ + c₀ + 1 - m : ℕ) : ℝ))
    gnmProb n m (fun G => isProperMap G σ ∧ isProperMap G τ)
        / (gnmProb n m (fun G => isProperMap G σ) * gnmProb n m (fun G => isProperMap G τ))
      ≤ hypergeomOverlapRatio (n.choose 2) m F₁ F₂ c₀
          * Real.exp (((overlapBadEdges σ τ : ℝ) - (c₀ : ℝ)) * θ) := by
  intro F₁ F₂ θ
  rw [gnmProb_isProperMap_and_div_eq_hypergeomOverlapRatio σ τ hF (by omega) (by omega)]
  exact (hypergeom_overlap_global_tangent_envelope hF hm c₀ (overlapBadEdges σ τ)).2

/-- Exact telescopic identity for `log(choose (N - x) m / choose N m)`. -/
private lemma log_choose_sub_div_choose_eq_sum {N m x : ℕ} (hx : m + x ≤ N) :
    Real.log (((N - x).choose m : ℕ) : ℝ) - Real.log ((N.choose m : ℕ) : ℝ)
      = ∑ t ∈ Finset.range x, Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    have hA : m ≤ N - (x + 1) := by omega
    have hpos0 : (0 : ℝ) < (((N - (x + 1)).choose m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hA)
    have hpos1 : (0 : ℝ) < (((N - x).choose m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have habs : ((N - x - m : ℕ) : ℝ) * (((N - x).choose m : ℕ) : ℝ)
        = ((N - x : ℕ) : ℝ) * (((N - (x + 1)).choose m : ℕ) : ℝ) := by
      have h := choose_succ_mul_sub_e2e (N - (x + 1)) m hA
      have heq : N - (x + 1) + 1 = N - x := by omega
      rw [heq] at h
      exact_mod_cast h
    have hNx_pos : (0 : ℝ) < ((N - x : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - x by omega)
    have hfrac : (((N - (x + 1)).choose m : ℕ) : ℝ) / (((N - x).choose m : ℕ) : ℝ)
        = 1 - (m : ℝ) / ((N - x : ℕ) : ℝ) := by
      have hcast : ((N - x - m : ℕ) : ℝ) = ((N - x : ℕ) : ℝ) - (m : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [div_eq_iff (ne_of_gt hpos1)]
      have h1 : (1 - (m : ℝ) / ((N - x : ℕ) : ℝ)) * (((N - x).choose m : ℕ) : ℝ)
          = (((N - x : ℕ) : ℝ) - (m : ℝ)) * (((N - x).choose m : ℕ) : ℝ) / ((N - x : ℕ) : ℝ) := by
        field_simp [ne_of_gt hNx_pos]
      rw [h1, ← hcast, habs, mul_div_cancel_left₀ _ (ne_of_gt hNx_pos)]
    have hlog := Real.log_div (ne_of_gt hpos0) (ne_of_gt hpos1)
    rw [hfrac] at hlog
    linarith

/-- **Exact Finite Poisson MGF Cancellation Bound (Paper 13 Proposition 2.1(2)):**
For any `N, m, F₁, F₂, c₀ : ℕ` with `F₁ + F₂ + m ≤ N`, `c₀ ≤ F₁`, `c₀ ≤ F₂`, and `1 ≤ N - m`,
writing `λ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)` and
`θ := log ((N - F₁ - F₂ + c₀ + 1) / (N - F₁ - F₂ + c₀ + 1 - m))`:
`log R(c₀) - θ * c₀ + λ * (exp θ - 1)`
`≤ λ * (m * (F₁ + F₂) / ((N - F₁ - F₂ + c₀ + 1 - m) * (N - m))) + (m / (N - m)) * (F₁ * c₀ / N)`.
(The leading `λ * (q_p - p / (1 - p))` cancels IDENTICALLY to all orders in `p = m / N`!) -/
theorem hypergeom_poisson_mgf_cancellation_bound {N m F₁ F₂ c₀ : ℕ}
    (hsum : F₁ + F₂ + m ≤ N) (hc1 : c₀ ≤ F₁) (hc2 : c₀ ≤ F₂) (hNm : m < N) :
    let lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
    let M0 : ℕ := N - F₁ - F₂ + c₀ + 1
    let θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - m : ℕ) : ℝ))
    Real.log (hypergeomOverlapRatio N m F₁ F₂ c₀) - θ * (c₀ : ℝ) + lam * (Real.exp θ - 1)
      ≤ lam * ((m : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - m : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)))
        + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ)) := by
  intro lam M0 θ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - m by omega)
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast (show 0 < M0 by omega)
  have hM0m_pos : (0 : ℝ) < ((M0 - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < M0 - m by omega)
  have hlogR : Real.log (hypergeomOverlapRatio N m F₁ F₂ c₀)
      = (Real.log (((N - (F₁ + F₂ - c₀)).choose m : ℕ) : ℝ) - Real.log ((N.choose m : ℕ) : ℝ))
        - (Real.log (((N - F₁).choose m : ℕ) : ℝ) - Real.log ((N.choose m : ℕ) : ℝ))
        - (Real.log (((N - F₂).choose m : ℕ) : ℝ) - Real.log ((N.choose m : ℕ) : ℝ)) := by
    unfold hypergeomOverlapRatio
    have hidx : N - F₁ - F₂ + c₀ = N - (F₁ + F₂ - c₀) := by omega
    rw [hidx]
    have h1 : (0 : ℝ) < (((N - (F₁ + F₂ - c₀)).choose m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : (0 : ℝ) < ((N.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : (0 : ℝ) < (((N - F₁).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4 : (0 : ℝ) < (((N - F₂).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [Real.log_div (ne_of_gt (mul_pos h1 h2)) (ne_of_gt (mul_pos h3 h4)),
        Real.log_mul (ne_of_gt h1) (ne_of_gt h2),
        Real.log_mul (ne_of_gt h3) (ne_of_gt h4)]
    ring
  rw [hlogR,
      log_choose_sub_div_choose_eq_sum (x := F₁ + F₂ - c₀) (by omega),
      log_choose_sub_div_choose_eq_sum (x := F₁) (by omega),
      log_choose_sub_div_choose_eq_sum (x := F₂) (by omega)]
  -- Split `∑_{t < F₁ + (F₂ - c₀)}` into `∑_{t < F₁}` + `∑_{t < F₂ - c₀}` shifted by `F₁`.
  have hsplit1 :
      ∑ t ∈ Finset.range (F₁ + F₂ - c₀), Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ))
        = (∑ t ∈ Finset.range F₁, Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ)))
          + (∑ t ∈ Finset.range (F₂ - c₀), Real.log (1 - (m : ℝ) / ((N - (F₁ + t) : ℕ) : ℝ))) := by
    have heq : F₁ + F₂ - c₀ = F₁ + (F₂ - c₀) := by omega
    rw [heq, Finset.sum_range_add]
  have hsplit2 :
      ∑ t ∈ Finset.range F₂, Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ))
        = (∑ t ∈ Finset.range (F₂ - c₀), Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ)))
          + (∑ t ∈ Finset.range c₀, Real.log (1 - (m : ℝ) / ((N - ((F₂ - c₀) + t) : ℕ) : ℝ))) := by
    have heq : F₂ = (F₂ - c₀) + c₀ := by omega
    conv_lhs => rw [heq]
    exact Finset.sum_range_add _ (F₂ - c₀) c₀
  rw [hsplit1, hsplit2]
  -- Bound the `c₀` tail terms by `θ * c₀`:
  have htail_le :
      -(∑ t ∈ Finset.range c₀, Real.log (1 - (m : ℝ) / ((N - ((F₂ - c₀) + t) : ℕ) : ℝ)))
        ≤ θ * (c₀ : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    calc
      ∑ t ∈ Finset.range c₀, -Real.log (1 - (m : ℝ) / ((N - ((F₂ - c₀) + t) : ℕ) : ℝ))
          ≤ ∑ _t ∈ Finset.range c₀, θ := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht_lt : t < c₀ := Finset.mem_range.mp ht
            set A := N - ((F₂ - c₀) + t)
            have hA_ge : M0 ≤ A := by dsimp only [M0, A]; omega
            have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
            have hAm_pos : (0 : ℝ) < (A : ℝ) - (m : ℝ) := by
              have : m < A := by dsimp only [A]; omega
              have : (m : ℝ) < (A : ℝ) := by exact_mod_cast this
              linarith
            have h1sub : 1 - (m : ℝ) / (A : ℝ) = ((A : ℝ) - (m : ℝ)) / (A : ℝ) := by
              field_simp [ne_of_gt hA_pos]
            have hM0m_cast : ((M0 - m : ℕ) : ℝ) = (M0 : ℝ) - (m : ℝ) :=
              Nat.cast_sub (by dsimp only [M0]; omega)
            have hinv_le : (A : ℝ) / ((A : ℝ) - (m : ℝ)) ≤ (M0 : ℝ) / ((M0 - m : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ hAm_pos hM0m_pos, hM0m_cast]
              have hM0_le_A : (M0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge
              nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
            have hlog_neg : -Real.log (1 - (m : ℝ) / (A : ℝ))
                = Real.log ((A : ℝ) / ((A : ℝ) - (m : ℝ))) := by
              rw [h1sub, ← Real.log_inv, inv_div]
            rw [hlog_neg]
            exact Real.log_le_log (div_pos hA_pos hAm_pos) hinv_le
      _ = (c₀ : ℝ) * θ := by simp
      _ = θ * (c₀ : ℝ) := by ring
  -- Bound the `F₂ - c₀` difference terms by `-(m / (N - m)) * (F₁ * (F₂ - c₀) / N)`:
  have hdiff_le :
      (∑ t ∈ Finset.range (F₂ - c₀), Real.log (1 - (m : ℝ) / ((N - (F₁ + t) : ℕ) : ℝ)))
        - (∑ t ∈ Finset.range (F₂ - c₀), Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ)))
      ≤ -((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) * ((F₂ - c₀ : ℕ) : ℝ) / (N : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ t ∈ Finset.range (F₂ - c₀),
          (Real.log (1 - (m : ℝ) / ((N - (F₁ + t) : ℕ) : ℝ))
            - Real.log (1 - (m : ℝ) / ((N - t : ℕ) : ℝ)))
          ≤ ∑ _t ∈ Finset.range (F₂ - c₀),
              -((m : ℝ) * (F₁ : ℝ) / ((N : ℝ) * ((N - m : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht_lt : t < F₂ - c₀ := Finset.mem_range.mp ht
            set B := N - (F₁ + t)
            set A := N - t
            have hA_eq : A = B + F₁ := by dsimp only [A, B]; omega
            have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
            have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
            have hAm_pos : (0 : ℝ) < (A : ℝ) - (m : ℝ) := by
              have : m < A := by dsimp only [A]; omega
              have : (m : ℝ) < (A : ℝ) := by exact_mod_cast this
              linarith
            have hBm_pos : (0 : ℝ) < (B : ℝ) - (m : ℝ) := by
              have : m < B := by dsimp only [B]; omega
              have : (m : ℝ) < (B : ℝ) := by exact_mod_cast this
              linarith
            have h1A_pos : 0 < 1 - (m : ℝ) / (A : ℝ) := by
              rw [sub_pos, div_lt_one hA_pos]; linarith
            have h1B_pos : 0 < 1 - (m : ℝ) / (B : ℝ) := by
              rw [sub_pos, div_lt_one hB_pos]; linarith
            rw [← Real.log_div (ne_of_gt h1B_pos) (ne_of_gt h1A_pos)]
            have hrat : (1 - (m : ℝ) / (B : ℝ)) / (1 - (m : ℝ) / (A : ℝ))
                = 1 - (m : ℝ) * (F₁ : ℝ) / ((B : ℝ) * ((A : ℝ) - (m : ℝ))) := by
              have hAR : (A : ℝ) = (B : ℝ) + (F₁ : ℝ) := by exact_mod_cast hA_eq
              field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos, ne_of_gt hAm_pos]
              rw [hAR]; ring
            rw [hrat]
            have hlt1 : (m : ℝ) * (F₁ : ℝ) / ((B : ℝ) * ((A : ℝ) - (m : ℝ))) < 1 := by
              rw [div_lt_one (mul_pos hB_pos hAm_pos)]
              have hAR : (A : ℝ) = (B : ℝ) + (F₁ : ℝ) := by exact_mod_cast hA_eq
              nlinarith
            have hlog_step := log_one_sub_le hlt1
            have hden_le : (B : ℝ) * ((A : ℝ) - (m : ℝ)) ≤ (N : ℝ) * ((N - m : ℕ) : ℝ) := by
              have hBN : (B : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show B ≤ N by omega)
              have hNm_cast : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
              have hAN : (A : ℝ) - (m : ℝ) ≤ ((N - m : ℕ) : ℝ) := by
                rw [hNm_cast]
                have : (A : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show A ≤ N by omega)
                linarith
              exact mul_le_mul hBN hAN hAm_pos.le hN_pos.le
            have hfrac_ge : (m : ℝ) * (F₁ : ℝ) / ((N : ℝ) * ((N - m : ℕ) : ℝ))
                ≤ (m : ℝ) * (F₁ : ℝ) / ((B : ℝ) * ((A : ℝ) - (m : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hB_pos hAm_pos) hden_le
            linarith
      _ = ((F₂ - c₀ : ℕ) : ℝ) * (-((m : ℝ) * (F₁ : ℝ) / ((N : ℝ) * ((N - m : ℕ) : ℝ)))) := by simp
      _ = -((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) * ((F₂ - c₀ : ℕ) : ℝ) / (N : ℝ)) := by ring
  -- Evaluate `exp θ - 1 = m / (M0 - m)` and subtract `m / (N - m)`:
  have hexp_sub : Real.exp θ - 1 = (m : ℝ) / ((M0 - m : ℕ) : ℝ) := by
    have hM0m_cast : ((M0 - m : ℕ) : ℝ) = (M0 : ℝ) - (m : ℝ) :=
      Nat.cast_sub (by dsimp only [M0]; omega)
    dsimp only [θ]
    rw [Real.exp_log (div_pos hM0_pos hM0m_pos)]
    field_simp [ne_of_gt hM0m_pos]
    linarith
  have hdiff_exp :
      Real.exp θ - 1 - (m : ℝ) / ((N - m : ℕ) : ℝ)
        ≤ (m : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - m : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)) := by
    rw [hexp_sub]
    have hsub_eq : (m : ℝ) / ((M0 - m : ℕ) : ℝ) - (m : ℝ) / ((N - m : ℕ) : ℝ)
        = (m : ℝ) * (((N - m : ℕ) : ℝ) - ((M0 - m : ℕ) : ℝ))
            / (((M0 - m : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hM0m_pos, ne_of_gt hNm_pos]
    rw [hsub_eq]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hM0m_pos hNm_pos).le
    have hgap : ((N - m : ℕ) : ℝ) - ((M0 - m : ℕ) : ℝ) ≤ (F₁ : ℝ) + (F₂ : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by dsimp only [M0]; omega)]
      have hM0_cast : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
        have hnat : M0 + F₁ + F₂ = N + c₀ + 1 := by dsimp only [M0]; omega
        have hR : (M0 : ℝ) + (F₁ : ℝ) + (F₂ : ℝ) = (N : ℝ) + (c₀ : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      linarith [show (0 : ℝ) ≤ (c₀ : ℝ) from Nat.cast_nonneg c₀]
    exact mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg m)
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  have hcast_F2 : ((F₂ - c₀ : ℕ) : ℝ) = (F₂ : ℝ) - (c₀ : ℝ) := Nat.cast_sub hc2
  rw [hcast_F2] at hdiff_le
  have halg : -((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) * ((F₂ : ℝ) - (c₀ : ℝ)) / (N : ℝ))
      = -lam * ((m : ℝ) / ((N - m : ℕ) : ℝ))
        + ((m : ℝ) / ((N - m : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ)) := by
    dsimp only [lam]; ring
  have hlam_mul := mul_le_mul_of_nonneg_left hdiff_exp hlam_nn
  linarith

/-! ### Part 5: Engine 1 — Krawtchouk–Walsh Cumulants, 1D Conditioned-Sum Identity, and Fourier Bounds -/

/-- Binomial probability mass function `C(b, m) * x^m * (1 - x)^(b - m)` on `ℝ`. -/
def binomPMF (b : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  (b.choose m : ℝ) * x ^ m * (1 - x) ^ (b - m)

/-- Exact zero-drift second orthogonal Krawtchouk polynomial
`kwQ(b, x, m) = (m - x * b)² - (1 - 2 * x) * m - x² * b`. -/
def kwQ (b : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) - x * (b : ℝ)) ^ 2 - (1 - 2 * x) * (m : ℝ) - x ^ 2 * (b : ℝ)

/-- Real falling factorial `z * (z - 1) * ... * (z - r + 1)`. -/
def fallingReal (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => z * fallingReal (z - 1) r

/-- General Krawtchouk–Walsh square-completion identity (Paper 13 Eq. (3.5)). -/
theorem doob_square_completion_general (t γ' x : ℝ) (b m : ℕ) :
    t * ((m : ℝ) * ((m : ℝ) - 1) / 2)
      + γ' * (((b : ℝ) - (m : ℝ)) * ((b : ℝ) - (m : ℝ) - 1) / 2)
    = ((t + γ') / 2) * kwQ b x m
      + (t * x - γ' * (1 - x)) * ((b : ℝ) - 1) * ((m : ℝ) - x * (b : ℝ))
      + (t * x ^ 2 + γ' * (1 - x) ^ 2) * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  unfold kwQ; ring

theorem doob_square_completion_exact (t γ' γ x : ℝ) (hx : x ≠ 1) (b m : ℕ) :
    t * ((m : ℝ) * ((m : ℝ) - 1) / 2)
      + γ' * (((b : ℝ) - (m : ℝ)) * ((b : ℝ) - (m : ℝ) - 1) / 2)
      - γ * ((b : ℝ) * ((b : ℝ) - 1) / 2)
    = (t / (2 * (1 - x))) * kwQ b x m
      + (γ' - t * x / (1 - x)) * (((b : ℝ) - (m : ℝ)) * ((b : ℝ) - (m : ℝ) - 1) / 2)
      - (γ - t * x) * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  have h1 : (1 - x : ℝ) ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold kwQ; field_simp [h1]; ring

theorem doob_square_completion_canonical (t x : ℝ) (hx : x ≠ 1) (b m : ℕ) :
    t * ((m : ℝ) * ((m : ℝ) - 1) / 2)
      + (t * x / (1 - x)) * (((b : ℝ) - (m : ℝ)) * ((b : ℝ) - (m : ℝ) - 1) / 2)
      - (t * x) * ((b : ℝ) * ((b : ℝ) - 1) / 2)
    = (t / (2 * (1 - x))) * kwQ b x m := by
  rw [doob_square_completion_exact t (t * x / (1 - x)) (t * x) x hx b m]; ring

theorem binomPMF_sum_eq_one (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m = 1 := by
  have h := add_pow x (1 - x) b
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => by unfold binomPMF; ring

private lemma binomPMF_succ_mul_e2e (b m : ℕ) (x : ℝ) :
    binomPMF (b + 1) x (m + 1) * ((m + 1 : ℕ) : ℝ)
      = ((b + 1 : ℕ) : ℝ) * x * binomPMF b x m := by
  unfold binomPMF
  have hch : (((b + 1).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      = ((b + 1 : ℕ) : ℝ) * (b.choose m : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq b m).symm
  rw [Nat.succ_sub_succ, pow_succ]
  calc
    (((b + 1).choose (m + 1) : ℕ) : ℝ) * (x ^ m * x) * (1 - x) ^ (b - m) * ((m + 1 : ℕ) : ℝ)
        = ((((b + 1).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))
            * (x ^ m * x * (1 - x) ^ (b - m)) := by ring
    _ = (((b + 1 : ℕ) : ℝ) * (b.choose m : ℝ)) * (x ^ m * x * (1 - x) ^ (b - m)) := by rw [hch]
    _ = ((b + 1 : ℕ) : ℝ) * x * ((b.choose m : ℝ) * x ^ m * (1 - x) ^ (b - m)) := by ring

theorem binom_falling_moment (r : ℕ) :
    ∀ (b : ℕ) (x : ℝ),
      ∑ m ∈ range (b + 1), binomPMF b x m * fallingReal (m : ℝ) r
        = fallingReal (b : ℝ) r * x ^ r := by
  induction r with
  | zero =>
    intro b x; simp only [fallingReal, mul_one, pow_zero]; exact binomPMF_sum_eq_one b x
  | succ r ih =>
    intro b x
    cases b with
    | zero => simp [fallingReal]
    | succ b =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, fallingReal, zero_mul, mul_zero, add_zero]
      have hterm : ∀ m : ℕ,
          binomPMF (b + 1) x (m + 1) * (((m + 1 : ℕ) : ℝ) * fallingReal ((m + 1 : ℕ) - 1) r)
            = ((b + 1 : ℕ) : ℝ) * x * (binomPMF b x m * fallingReal (m : ℝ) r) := by
        intro m
        have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
        rw [hsub, ← mul_assoc, binomPMF_succ_mul_e2e]; ring
      simp_rw [hterm, ← Finset.mul_sum, ih b x]
      have hsub_b : ((b + 1 : ℕ) : ℝ) - 1 = (b : ℝ) := by push_cast; ring
      rw [hsub_b, pow_succ]; ring

private lemma fallE_1 (z : ℝ) : fallingReal z 1 = z := by simp [fallingReal]
private lemma fallE_2 (z : ℝ) : fallingReal z 2 = z * (z - 1) := by simp [fallingReal]
private lemma fallE_3 (z : ℝ) : fallingReal z 3 = z * (z - 1) * (z - 2) := by
  simp [fallingReal]; ring
private lemma fallE_4 (z : ℝ) : fallingReal z 4 = z * (z - 1) * (z - 2) * (z - 3) := by
  simp [fallingReal]; ring
private lemma fallE_5 (z : ℝ) :
    fallingReal z 5 = z * (z - 1) * (z - 2) * (z - 3) * (z - 4) := by
  simp [fallingReal]; ring
private lemma fallE_6 (z : ℝ) :
    fallingReal z 6 = z * (z - 1) * (z - 2) * (z - 3) * (z - 4) * (z - 5) := by
  simp [fallingReal]; ring

private lemma bpow_1 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) = (b : ℝ) * x := by
  simpa [fallE_1] using binom_falling_moment 1 b x

private lemma bpow_2 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 2
      = (b : ℝ) * ((b : ℝ) - 1) * x ^ 2 + (b : ℝ) * x := by
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallE_2, fallE_1, pow_one] at h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 2
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)) + binomPMF b x m * (m : ℝ) := by intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, h2, h1]

private lemma bpow_3 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 3
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3
        + 3 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x := by
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallE_3, fallE_2, fallE_1, pow_one] at h3 h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 3
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2))
          + 3 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)))
          + binomPMF b x m * (m : ℝ) := by intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, h3, h2, h1]

private lemma bpow_4 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 4
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4
        + 6 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 7 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x := by
  have h4 := binom_falling_moment 4 b x
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallE_4, fallE_3, fallE_2, fallE_1, pow_one] at h4 h3 h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 4
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))
          + 6 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)))
          + 7 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)))
          + binomPMF b x m * (m : ℝ) := by intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, h4, h3, h2, h1]

private lemma bpow_5 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 5
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5
        + 10 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4)
        + 25 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 15 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x := by
  have h5 := binom_falling_moment 5 b x
  have h4 := binom_falling_moment 4 b x
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallE_5, fallE_4, fallE_3, fallE_2, fallE_1, pow_one] at h5 h4 h3 h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 5
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4))
          + 10 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)))
          + 25 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)))
          + 15 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)))
          + binomPMF b x m * (m : ℝ) := by intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, h5, h4, h3, h2, h1]

private lemma bpow_6 (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (m : ℝ) ^ 6
      = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * ((b : ℝ) - 5) * x ^ 6
        + 15 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * ((b : ℝ) - 4) * x ^ 5)
        + 65 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) * x ^ 4)
        + 90 * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ 3)
        + 31 * ((b : ℝ) * ((b : ℝ) - 1) * x ^ 2) + (b : ℝ) * x := by
  have h6 := binom_falling_moment 6 b x
  have h5 := binom_falling_moment 5 b x
  have h4 := binom_falling_moment 4 b x
  have h3 := binom_falling_moment 3 b x
  have h2 := binom_falling_moment 2 b x
  have h1 := binom_falling_moment 1 b x
  simp only [fallE_6, fallE_5, fallE_4, fallE_3, fallE_2, fallE_1, pow_one] at h6 h5 h4 h3 h2 h1
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (m : ℝ) ^ 6
        = binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4) * ((m : ℝ) - 5))
          + 15 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4)))
          + 65 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)))
          + 90 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)))
          + 31 * (binomPMF b x m * ((m : ℝ) * ((m : ℝ) - 1)))
          + binomPMF b x m * (m : ℝ) := by intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, h6, h5, h4, h3, h2, h1]

theorem binom_expect_Q_eq_zero (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * kwQ b x m = 0 := by
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * kwQ b x m
        = binomPMF b x m * (m : ℝ) ^ 2
          + (-2 * x * (b : ℝ) - (1 - 2 * x)) * (binomPMF b x m * (m : ℝ))
          + (x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)) * binomPMF b x m := by
    intro m; unfold kwQ; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, bpow_2, bpow_1, binomPMF_sum_eq_one]
  ring

theorem binom_var_Q_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (kwQ b x m) ^ 2
      = 4 * x ^ 2 * (1 - x) ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (kwQ b x m) ^ 2
        = binomPMF b x m * (m : ℝ) ^ 4 + (2 * c1) * (binomPMF b x m * (m : ℝ) ^ 3)
          + (c1 ^ 2 + 2 * c0) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (2 * c1 * c0) * (binomPMF b x m * (m : ℝ)) + (c0 ^ 2) * binomPMF b x m := by
    intro m; unfold kwQ; dsimp only [c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    bpow_4, bpow_3, bpow_2, bpow_1, binomPMF_sum_eq_one]
  dsimp only [c1, c0]; ring

theorem binom_cov_Y_Q_eq_zero (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * kwQ b x m = 0 := by
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * kwQ b x m
        = binomPMF b x m * (m : ℝ) ^ 3 + (c1 - x * (b : ℝ)) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (c0 - x * (b : ℝ) * c1) * (binomPMF b x m * (m : ℝ))
          + (-x * (b : ℝ) * c0) * binomPMF b x m := by
    intro m; unfold kwQ; dsimp only [c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    bpow_3, bpow_2, bpow_1, binomPMF_sum_eq_one]
  dsimp only [c1, c0]; ring

theorem binom_cov_Ysq_Q_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * kwQ b x m
      = 4 * x ^ 2 * (1 - x) ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * kwQ b x m
        = binomPMF b x m * (m : ℝ) ^ 4 + (c1 - 2 * x * (b : ℝ)) * (binomPMF b x m * (m : ℝ) ^ 3)
          + (c0 - 2 * x * (b : ℝ) * c1 + x ^ 2 * (b : ℝ) ^ 2) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (-2 * x * (b : ℝ) * c0 + x ^ 2 * (b : ℝ) ^ 2 * c1) * (binomPMF b x m * (m : ℝ))
          + (x ^ 2 * (b : ℝ) ^ 2 * c0) * binomPMF b x m := by
    intro m; unfold kwQ; dsimp only [c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    bpow_4, bpow_3, bpow_2, bpow_1, binomPMF_sum_eq_one]
  dsimp only [c1, c0]; ring

theorem binom_third_moment_Q_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * (kwQ b x m) ^ 3
      = 8 * x ^ 2 * (1 - x) ^ 2 *
          (6 * x * (1 - x) * ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / 6)
            + (1 - 2 * x) ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2)) := by
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * (kwQ b x m) ^ 3
        = binomPMF b x m * (m : ℝ) ^ 6 + (3 * c1) * (binomPMF b x m * (m : ℝ) ^ 5)
          + (3 * c1 ^ 2 + 3 * c0) * (binomPMF b x m * (m : ℝ) ^ 4)
          + (c1 ^ 3 + 6 * c1 * c0) * (binomPMF b x m * (m : ℝ) ^ 3)
          + (3 * c1 ^ 2 * c0 + 3 * c0 ^ 2) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (3 * c1 * c0 ^ 2) * (binomPMF b x m * (m : ℝ))
          + (c0 ^ 3) * binomPMF b x m := by
    intro m; unfold kwQ; dsimp only [c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    bpow_6, bpow_5, bpow_4, bpow_3, bpow_2, bpow_1, binomPMF_sum_eq_one]
  dsimp only [c1, c0]; ring

private lemma bvar_Z (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2
      = (b : ℝ) * x * (1 - x) := by
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2
        = binomPMF b x m * (m : ℝ) ^ 2 + (-2 * x * (b : ℝ)) * (binomPMF b x m * (m : ℝ))
          + (x ^ 2 * (b : ℝ) ^ 2) * binomPMF b x m := by intro m; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, bpow_2, bpow_1, binomPMF_sum_eq_one]
  ring

theorem binom_expect_Z3_Q_exact (b : ℕ) (x : ℝ) :
    (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 3 * kwQ b x m)
      - 3 * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2)
          * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * kwQ b x m)
      - (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 3)
          * (∑ m ∈ range (b + 1), binomPMF b x m * kwQ b x m)
      = 12 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x) * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  rw [binom_cov_Y_Q_eq_zero, binom_expect_Q_eq_zero, mul_zero, mul_zero, sub_zero, sub_zero]
  set u : ℝ := -x * (b : ℝ)
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 3 * kwQ b x m
        = binomPMF b x m * (m : ℝ) ^ 5 + (c1 + 3 * u) * (binomPMF b x m * (m : ℝ) ^ 4)
          + (c0 + 3 * u * c1 + 3 * u ^ 2) * (binomPMF b x m * (m : ℝ) ^ 3)
          + (3 * u * c0 + 3 * u ^ 2 * c1 + u ^ 3) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (3 * u ^ 2 * c0 + u ^ 3 * c1) * (binomPMF b x m * (m : ℝ))
          + (u ^ 3 * c0) * binomPMF b x m := by
    intro m; unfold kwQ; dsimp only [u, c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    bpow_5, bpow_4, bpow_3, bpow_2, bpow_1, binomPMF_sum_eq_one]
  dsimp only [u, c1, c0]; ring

theorem binom_expect_Z4_Q_exact (b : ℕ) (x : ℝ) :
    (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 4 * kwQ b x m)
      - 6 * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2)
          * (∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 2 * kwQ b x m)
      = x ^ 2 * (1 - x) ^ 2 * (28 - 144 * x * (1 - x)) * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  rw [bvar_Z, binom_cov_Ysq_Q_exact]
  set u : ℝ := -x * (b : ℝ)
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) ^ 4 * kwQ b x m
        = binomPMF b x m * (m : ℝ) ^ 6 + (c1 + 4 * u) * (binomPMF b x m * (m : ℝ) ^ 5)
          + (c0 + 4 * u * c1 + 6 * u ^ 2) * (binomPMF b x m * (m : ℝ) ^ 4)
          + (4 * u * c0 + 6 * u ^ 2 * c1 + 4 * u ^ 3) * (binomPMF b x m * (m : ℝ) ^ 3)
          + (6 * u ^ 2 * c0 + 4 * u ^ 3 * c1 + u ^ 4) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (4 * u ^ 3 * c0 + u ^ 4 * c1) * (binomPMF b x m * (m : ℝ))
          + (u ^ 4 * c0) * binomPMF b x m := by
    intro m; unfold kwQ; dsimp only [u, c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    bpow_6, bpow_5, bpow_4, bpow_3, bpow_2, bpow_1, binomPMF_sum_eq_one]
  dsimp only [u, c1, c0]; ring

theorem binom_expect_Z_Q2_exact (b : ℕ) (x : ℝ) :
    ∑ m ∈ range (b + 1), binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * (kwQ b x m) ^ 2
      = 8 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x) * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by
  set u : ℝ := -x * (b : ℝ)
  set c1 : ℝ := -2 * x * (b : ℝ) - (1 - 2 * x)
  set c0 : ℝ := x ^ 2 * (b : ℝ) ^ 2 - x ^ 2 * (b : ℝ)
  have hsplit : ∀ m : ℕ,
      binomPMF b x m * ((m : ℝ) - x * (b : ℝ)) * (kwQ b x m) ^ 2
        = binomPMF b x m * (m : ℝ) ^ 5 + (2 * c1 + u) * (binomPMF b x m * (m : ℝ) ^ 4)
          + (c1 ^ 2 + 2 * c0 + 2 * u * c1) * (binomPMF b x m * (m : ℝ) ^ 3)
          + (2 * c1 * c0 + u * c1 ^ 2 + 2 * u * c0) * (binomPMF b x m * (m : ℝ) ^ 2)
          + (c0 ^ 2 + 2 * u * c1 * c0) * (binomPMF b x m * (m : ℝ))
          + (u * c0 ^ 2) * binomPMF b x m := by
    intro m; unfold kwQ; dsimp only [u, c1, c0]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    bpow_5, bpow_4, bpow_3, bpow_2, bpow_1, binomPMF_sum_eq_one]
  dsimp only [u, c1, c0]; ring

/-! #### Exact 1D Conditioned-Sum Tilt Identity (Paper 13 Eq. (3.11)) -/

/-- Exact multivariate hypergeometric PMF for drawing `m : Fin k → ℕ` with `∑ j, m j = a`
from column capacities `b : Fin k → ℕ` summing to `N_tot := ∑ j, b j`. -/
noncomputable def multivarHypergeomPMF {k : ℕ} (b : Fin k → ℕ) (a : ℕ) (m : Fin k → ℕ) : ℝ :=
  (∏ j : Fin k, ((b j).choose (m j) : ℝ)) / ((∑ j : Fin k, b j).choose a : ℝ)

/-- **Exact 1D Conditioned-Sum Tilt Identity (Paper 13 Eq. (3.11)):**
For any column capacities `b : Fin k → ℕ`, row sum `a ≤ ∑ j, b j`, `x ∈ (0, 1)`, column energy
functions `E : Fin k → ℕ → ℝ`, and arbitrary tilt `α : ℝ`:
letting `Z_j(α) := ∑_{r=0}^{b_j} binomPMF (b j) x r * exp (E j r - α * r)` and
`p̃_j(r) := binomPMF (b j) x r * exp (E j r - α * r) / Z_j(α)`,
the multivariate hypergeometric expectation of `exp (∑_j E_j(m_j))` equals IDENTICALLY:
`exp (α * a) * (∏_j Z_j(α)) * P(∑_j Ỹ_j = a) / P(∑_j Y_j = a)`! -/
theorem cond_sum_tilt_identity {k : ℕ} (b : Fin k → ℕ) {a : ℕ} (ha : a ≤ ∑ j : Fin k, b j)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (E : Fin k → ℕ → ℝ) (α : ℝ) :
    let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun j : Fin k => Finset.range (b j + 1))
    let slice : Finset (Fin k → ℕ) := box.filter (fun m => ∑ j : Fin k, m j = a)
    let Z : Fin k → ℝ := fun j => ∑ r ∈ Finset.range (b j + 1),
      binomPMF (b j) x r * Real.exp (E j r - α * (r : ℝ))
    let tildeP : Fin k → ℕ → ℝ := fun j r =>
      binomPMF (b j) x r * Real.exp (E j r - α * (r : ℝ)) / Z j
    ∑ m ∈ slice, multivarHypergeomPMF b a m * Real.exp (∑ j : Fin k, E j (m j))
      = Real.exp (α * (a : ℝ)) * (∏ j : Fin k, Z j)
          * (∑ m ∈ slice, ∏ j : Fin k, tildeP j (m j))
          / binomPMF (∑ j : Fin k, b j) x a := by
  intro box slice Z tildeP
  have h1x : 0 < 1 - x := by linarith
  have hZ_pos : ∀ j : Fin k, 0 < Z j := by
    intro j
    dsimp only [Z]
    refine Finset.sum_pos' (fun r _ => ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    · unfold binomPMF; positivity
    · unfold binomPMF; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
      positivity
  have hprodZ_pos : 0 < ∏ j : Fin k, Z j := Finset.prod_pos fun j _ => hZ_pos j
  have hden_pos : 0 < binomPMF (∑ j : Fin k, b j) x a := by
    unfold binomPMF
    have hch : (0 : ℝ) < ((∑ j : Fin k, b j).choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ha)
    positivity
  have hfactor : ∀ m ∈ slice,
      Real.exp (α * (a : ℝ)) * (∏ j : Fin k, Z j) * (∏ j : Fin k, tildeP j (m j))
        = (x ^ a * (1 - x) ^ ((∑ j : Fin k, b j) - a))
            * (∏ j : Fin k, ((b j).choose (m j) : ℝ))
            * Real.exp (∑ j : Fin k, E j (m j)) := by
    intro m hm
    have hbox : m ∈ box := (Finset.mem_filter.mp hm).1
    have hsum_m : ∑ j : Fin k, m j = a := (Finset.mem_filter.mp hm).2
    have hmj_le : ∀ j : Fin k, m j ≤ b j := fun j =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hbox j))
    have hcancel : (∏ j : Fin k, Z j) * (∏ j : Fin k, tildeP j (m j))
        = ∏ j : Fin k, (binomPMF (b j) x (m j) * Real.exp (E j (m j) - α * (m j : ℝ))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [tildeP]
      exact mul_div_cancel₀ _ (ne_of_gt (hZ_pos j))
    rw [mul_assoc, hcancel]
    have hprod_split :
        ∏ j : Fin k, (binomPMF (b j) x (m j) * Real.exp (E j (m j) - α * (m j : ℝ)))
          = (∏ j : Fin k, ((b j).choose (m j) : ℝ))
              * (∏ j : Fin k, x ^ (m j))
              * (∏ j : Fin k, (1 - x) ^ (b j - m j))
              * (∏ j : Fin k, Real.exp (E j (m j) - α * (m j : ℝ))) := by
      unfold binomPMF
      simp_rw [Finset.prod_mul_distrib]
    rw [hprod_split, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum]
    have hsub_sum : ∑ j : Fin k, (b j - m j) = (∑ j : Fin k, b j) - a := by
      have h1 : (∑ j : Fin k, (b j - m j)) + ∑ j : Fin k, m j = ∑ j : Fin k, b j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hmj_le j)
      omega
    have hexp_comb :
        Real.exp (α * (a : ℝ)) * Real.exp (∑ j : Fin k, (E j (m j) - α * (m j : ℝ)))
          = Real.exp (∑ j : Fin k, E j (m j)) := by
      rw [← Real.exp_add, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsumR : ∑ j : Fin k, (m j : ℝ) = (a : ℝ) := by exact_mod_cast hsum_m
      rw [hsumR]; congr 1; ring
    rw [hsum_m, hsub_sum]
    calc
      Real.exp (α * (a : ℝ)) *
          ((∏ j : Fin k, ((b j).choose (m j) : ℝ)) * x ^ a * (1 - x) ^ ((∑ j : Fin k, b j) - a) *
            Real.exp (∑ j : Fin k, (E j (m j) - α * (m j : ℝ))))
          = (x ^ a * (1 - x) ^ ((∑ j : Fin k, b j) - a))
              * (∏ j : Fin k, ((b j).choose (m j) : ℝ))
              * (Real.exp (α * (a : ℝ)) * Real.exp (∑ j : Fin k, (E j (m j) - α * (m j : ℝ)))) := by ring
      _ = (x ^ a * (1 - x) ^ ((∑ j : Fin k, b j) - a))
              * (∏ j : Fin k, ((b j).choose (m j) : ℝ))
              * Real.exp (∑ j : Fin k, E j (m j)) := by rw [hexp_comb]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hfactor m hm]
  unfold multivarHypergeomPMF binomPMF
  have hpow_ne : x ^ a * (1 - x) ^ ((∑ j : Fin k, b j) - a) ≠ 0 := ne_of_gt (by positivity)
  have hch_ne : ((∑ j : Fin k, b j).choose a : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos ha))
  field_simp [hpow_ne, hch_ne]

/-! #### Capped Quadratic Potential `psi2Cap` & Over-Cap Identities -/

/-- Paper 13 §3.2 capped quadratic potential `ψ_{2, B}(b)`. -/
def psi2Cap (B b : ℕ) : ℕ :=
  if b ≤ B then b.choose 2 else B.choose 2 + (B - 1) * (b - B)

/-- Exact over-cap decomposition `ψ_{2, B}(B + u) + C(u + 1, 2) = C(B + u, 2)` for `B ≥ 1`. -/
theorem psi2Cap_add_over_eq_choose {B u : ℕ} (hB : 1 ≤ B) :
    psi2Cap B (B + u) + (u + 1).choose 2 = (B + u).choose 2 := by
  unfold psi2Cap
  by_cases hu : u = 0
  · subst hu; simp
  · have hnot : ¬ B + u ≤ B := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    have h2 : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m => by
      rw [Nat.choose_two_right]; obtain ⟨t, ht⟩ := Nat.even_mul_pred_self m; omega
    have hB2 := h2 B
    have hu2 := h2 (u + 1)
    have hBu2 := h2 (B + u)
    have hu_sub : u + 1 - 1 = u := by omega
    have hBu_sub : B + u - 1 = (B - 1) + u := by omega
    rw [hu_sub] at hu2
    rw [hBu_sub] at hBu2
    zify [hB] at hB2 hu2 hBu2 ⊢
    nlinarith

/-- Over-cap linear-tilt absorption (Paper 13 Lemma 3.3 Step 1):
for `x ∈ (0, 4/5]` (`1 - x ≥ 1/5`) and `D ≥ 0`,
`Real.log (1 - x + x * Real.exp (-D)) + x * D ≤ D² * x * (1 - x)`. -/
theorem overcap_linear_tilt_mgf_le {x D : ℝ} (hx0 : 0 ≤ x) (hx45 : x ≤ 4 / 5) (hD : 0 ≤ D) :
    Real.log (1 - x + x * Real.exp (-D)) + x * D ≤ D ^ 2 * x * (1 - x) := by
  have h1x : 1 / 5 ≤ 1 - x := by linarith
  let h : ℝ → ℝ := fun t => t ^ 2 * x * (1 - x) - Real.log (1 - x + x * Real.exp (-t)) - x * t
  have hpos_arg : ∀ t : ℝ, 0 < 1 - x + x * Real.exp (-t) := fun t => by
    have := Real.exp_pos (-t); nlinarith
  have hderiv : ∀ t : ℝ,
      HasDerivAt h (2 * t * x * (1 - x) - x + x * Real.exp (-t) / (1 - x + x * Real.exp (-t))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 * x * (1 - x)) (2 * t * x * (1 - x)) t := by
      have hp := ((hasDerivAt_pow 2 t).mul_const x).mul_const (1 - x)
      convert hp using 1; ring
    have h2 : HasDerivAt (fun s : ℝ => 1 - x + x * Real.exp (-s)) (-x * Real.exp (-t)) t := by
      have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have hm := (he.const_mul x).const_add (1 - x)
      convert hm using 1; ring
    have hlog := h2.log (ne_of_gt (hpos_arg t))
    have h3 : HasDerivAt (fun s : ℝ => x * s) x t := by
      simpa using (hasDerivAt_id t).const_mul x
    convert (h1.fun_sub hlog).fun_sub h3 using 1; ring
  have hderiv_nn : ∀ t : ℝ, 0 ≤ t →
      0 ≤ 2 * t * x * (1 - x) - x + x * Real.exp (-t) / (1 - x + x * Real.exp (-t)) := by
    intro t ht
    let k : ℝ → ℝ := fun s => 2 * s * x * (1 - x) - x + x * Real.exp (-s) / (1 - x + x * Real.exp (-s))
    have hk_deriv : ∀ s : ℝ,
        HasDerivAt k (2 * x * (1 - x)
          - (x * Real.exp (-s) * (1 - x)) / (1 - x + x * Real.exp (-s)) ^ 2) s := by
      intro s
      have hA : HasDerivAt (fun u : ℝ => 2 * u * x * (1 - x) - x) (2 * x * (1 - x)) s := by
        have hp : HasDerivAt (fun u : ℝ => (2 * u * x * (1 - x))) (2 * 1 * x * (1 - x)) s :=
          (((hasDerivAt_id s).const_mul 2).mul_const x).mul_const (1 - x)
        convert hp.sub_const x using 1; ring
      have hnum : HasDerivAt (fun u : ℝ => x * Real.exp (-u)) (-x * Real.exp (-s)) s := by
        have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-s) * (-1)) s :=
          (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        convert he.const_mul x using 1; ring
      have hden : HasDerivAt (fun u : ℝ => 1 - x + x * Real.exp (-u)) (-x * Real.exp (-s)) s :=
        hnum.const_add (1 - x)
      have hq := hnum.div hden (ne_of_gt (hpos_arg s))
      convert hA.fun_add hq using 1
      field_simp [ne_of_gt (hpos_arg s)]; ring
    have hk_mono : MonotoneOn k (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun s =>
          (hk_deriv s).differentiableAt.continuousAt).continuousOn
      · exact fun s _ => (hk_deriv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hk_deriv s).deriv]
        set p_s := x * Real.exp (-s) / (1 - x + x * Real.exp (-s))
        have hps_prod : (x * Real.exp (-s) * (1 - x)) / (1 - x + x * Real.exp (-s)) ^ 2
            = p_s * (1 - p_s) := by
          dsimp only [p_s]; field_simp [ne_of_gt (hpos_arg s)]; ring
        rw [hps_prod]
        have he_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.le])
        have hps_le_x : p_s ≤ x := by
          dsimp only [p_s]
          rw [div_le_iff₀ (hpos_arg s)]
          have hfact : x * (1 - x + x * Real.exp (-s)) - x * Real.exp (-s)
              = x * (1 - x) * (1 - Real.exp (-s)) := by ring
          have hnn : 0 ≤ x * (1 - x) * (1 - Real.exp (-s)) :=
            mul_nonneg (mul_nonneg hx0 (by linarith)) (by linarith)
          linarith
        have hps_nn : 0 ≤ p_s := by dsimp only [p_s]; positivity
        rcases le_or_gt x (1 / 2) with hx_half | hx_half
        · nlinarith
        · have hmax : p_s * (1 - p_s) ≤ 1 / 4 := by nlinarith [sq_nonneg (p_s - 1 / 2)]
          have h2x : 8 / 25 ≤ 2 * x * (1 - x) := by nlinarith
          linarith
    have h0 := hk_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    have hk0 : k 0 = 0 := by
      dsimp only [k]; simp only [mul_zero, zero_mul, zero_sub, neg_zero, Real.exp_zero, mul_one,
        sub_add_cancel, div_one, neg_add_cancel]
    linarith
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun s =>
        (hderiv s).differentiableAt.continuousAt).continuousOn
    · exact fun s _ => (hderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hderiv s).deriv]
      exact hderiv_nn s hs.le
  have hh0 : h 0 ≤ h D := hh_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hD) hD
  have hval0 : h 0 = 0 := by
    dsimp only [h]; simp
  dsimp only [h] at hh0
  linarith

/-! #### Discrete Log-Concavity, Unimodal Fourier Bound, & `L²`-Budget Cluster Average -/

/-- Tilted Poisson-Gaussian profile weight `q(a) = (ν^a / a!) * exp(-p̃ * a * (a - 1) / 2)`. -/
noncomputable def profileWeight (ν p_tilde : ℝ) (a : ℕ) : ℝ :=
  (ν ^ a / (a.factorial : ℝ)) * Real.exp (-p_tilde * ((a : ℝ) * ((a : ℝ) - 1) / 2))

theorem profileWeight_pos {ν : ℝ} (hν : 0 < ν) (p_tilde : ℝ) (a : ℕ) :
    0 < profileWeight ν p_tilde a := by
  unfold profileWeight
  have hfac : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  positivity

private lemma log_profileWeight_eq_e2e {ν : ℝ} (hν : 0 < ν) (p_tilde : ℝ) (a : ℕ) :
    Real.log (profileWeight ν p_tilde a)
      = (a : ℝ) * Real.log ν - Real.log (a.factorial : ℝ)
        - p_tilde * ((a : ℝ) * ((a : ℝ) - 1) / 2) := by
  unfold profileWeight
  have hfac : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  have hpow : (0 : ℝ) < ν ^ a := pow_pos hν a
  rw [Real.log_mul (ne_of_gt (div_pos hpow hfac)) (ne_of_gt (Real.exp_pos _)),
      Real.log_div (ne_of_gt hpow) (ne_of_gt hfac), Real.log_pow, Real.log_exp]
  ring

/-- Exact discrete log-concavity of `profileWeight`:
`-Δ² ln q(a) = p̃ + ln(1 + 1/a) > p̃` for all `a ≥ 1`. -/
theorem discrete_log_concavity_profile {ν : ℝ} (hν : 0 < ν) (p_tilde : ℝ)
    {a : ℕ} (ha : 1 ≤ a) :
    -(Real.log (profileWeight ν p_tilde (a + 1))
        - 2 * Real.log (profileWeight ν p_tilde a)
        + Real.log (profileWeight ν p_tilde (a - 1)))
      = p_tilde + Real.log (1 + 1 / (a : ℝ))
    ∧ p_tilde < -(Real.log (profileWeight ν p_tilde (a + 1))
        - 2 * Real.log (profileWeight ν p_tilde a)
        + Real.log (profileWeight ν p_tilde (a - 1))) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  have hfac_a : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  have hfac_am1 : (0 : ℝ) < ((a - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (a - 1))
  have hfac_succ : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ a
  have hfac_pred : (a.factorial : ℝ) = (a : ℝ) * ((a - 1).factorial : ℝ) := by
    cases a with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; exact_mod_cast Nat.factorial_succ m
  have hlog_succ : Real.log ((a + 1).factorial : ℝ)
      = Real.log ((a + 1 : ℕ) : ℝ) + Real.log (a.factorial : ℝ) := by
    rw [hfac_succ, Real.log_mul (ne_of_gt ha1_pos) (ne_of_gt hfac_a)]
  have hlog_pred : Real.log (a.factorial : ℝ)
      = Real.log (a : ℝ) + Real.log ((a - 1).factorial : ℝ) := by
    rw [hfac_pred, Real.log_mul (ne_of_gt ha_pos) (ne_of_gt hfac_am1)]
  have ham1_cast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  have hlog_ratio : Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ)
      = Real.log (1 + 1 / (a : ℝ)) := by
    rw [← Real.log_div (ne_of_gt ha1_pos) (ne_of_gt ha_pos)]
    congr 1; push_cast; field_simp [ne_of_gt ha_pos]
  have heq : -(Real.log (profileWeight ν p_tilde (a + 1))
        - 2 * Real.log (profileWeight ν p_tilde a)
        + Real.log (profileWeight ν p_tilde (a - 1)))
      = p_tilde + Real.log (1 + 1 / (a : ℝ)) := by
    rw [log_profileWeight_eq_e2e hν p_tilde (a + 1),
        log_profileWeight_eq_e2e hν p_tilde a,
        log_profileWeight_eq_e2e hν p_tilde (a - 1),
        ham1_cast, hlog_succ, hlog_pred]
    have h1 := hlog_ratio; push_cast at h1 ⊢; linarith
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < Real.log (1 + 1 / (a : ℝ)) := Real.log_pos (by linarith [one_div_pos.mpr ha_pos])
  linarith

/-- Skewness-free exact Gaussian tail from discrete log-concavity. -/
theorem skewness_free_gaussian_tail {ν : ℝ} (hν : 0 < ν) (p_tilde : ℝ) (a₀ : ℕ) :
    (profileWeight ν p_tilde (a₀ + 1) ≤ profileWeight ν p_tilde a₀ →
      ∀ u : ℕ,
        profileWeight ν p_tilde (a₀ + u)
          ≤ profileWeight ν p_tilde a₀ * Real.exp (-p_tilde / 2 * (u : ℝ) * ((u : ℝ) - 1)))
    ∧ ((1 ≤ a₀ → profileWeight ν p_tilde (a₀ - 1) ≤ profileWeight ν p_tilde a₀) →
      ∀ u : ℕ, u ≤ a₀ →
        profileWeight ν p_tilde (a₀ - u)
          ≤ profileWeight ν p_tilde a₀ * Real.exp (-p_tilde / 2 * (u : ℝ) * ((u : ℝ) - 1))) := by
  constructor
  · intro hmode u
    have hstep_up : ∀ v : ℕ,
        Real.log (profileWeight ν p_tilde (a₀ + v + 1))
          - Real.log (profileWeight ν p_tilde (a₀ + v)) ≤ -(v : ℝ) * p_tilde := by
      intro v
      induction v with
      | zero =>
        simp only [Nat.add_zero, Nat.cast_zero, neg_zero, zero_mul]
        linarith [Real.log_le_log (profileWeight_pos hν p_tilde (a₀ + 1)) hmode]
      | succ v ih =>
        have hlc := (discrete_log_concavity_profile hν p_tilde (a := a₀ + v + 1) (by omega)).2
        have hsub : a₀ + v + 1 - 1 = a₀ + v := by omega
        rw [hsub] at hlc
        have hadd : a₀ + (v + 1) + 1 = a₀ + v + 1 + 1 := by omega
        have hadd2 : a₀ + (v + 1) = a₀ + v + 1 := by omega
        rw [hadd, hadd2]; push_cast; linarith
    have hlog : Real.log (profileWeight ν p_tilde (a₀ + u))
        ≤ Real.log (profileWeight ν p_tilde a₀) + (-p_tilde / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
      induction u with
      | zero => simp
      | succ u ih =>
        have hadd : a₀ + (u + 1) = a₀ + u + 1 := by omega
        rw [hadd]; push_cast; linarith [hstep_up u]
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (profileWeight_pos hν p_tilde (a₀ + u)),
        Real.exp_add, Real.exp_log (profileWeight_pos hν p_tilde a₀)] at hexp
  · intro hmode u hu
    have hstep_dn : ∀ v : ℕ, v + 1 ≤ a₀ →
        Real.log (profileWeight ν p_tilde (a₀ - (v + 1)))
          - Real.log (profileWeight ν p_tilde (a₀ - v)) ≤ -(v : ℝ) * p_tilde := by
      intro v
      induction v with
      | zero =>
        intro hv
        simp only [Nat.zero_add, Nat.sub_zero, Nat.cast_zero, neg_zero, zero_mul]
        linarith [Real.log_le_log (profileWeight_pos hν p_tilde (a₀ - 1)) (hmode hv)]
      | succ v ih =>
        intro hv
        have hlc := (discrete_log_concavity_profile hν p_tilde (a := a₀ - (v + 1)) (by omega)).2
        have h1 : a₀ - (v + 1) + 1 = a₀ - v := by omega
        have h2 : a₀ - (v + 1) - 1 = a₀ - (v + 1 + 1) := by omega
        rw [h1, h2] at hlc
        have ih' := ih (by omega); push_cast; linarith
    have hlog : Real.log (profileWeight ν p_tilde (a₀ - u))
        ≤ Real.log (profileWeight ν p_tilde a₀) + (-p_tilde / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
      induction u with
      | zero => simp
      | succ u ih =>
        have ih' := ih (by omega); push_cast; linarith [hstep_dn u hu]
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (profileWeight_pos hν p_tilde (a₀ - u)),
        Real.exp_add, Real.exp_log (profileWeight_pos hν p_tilde a₀)] at hexp

/-- Quadratic exponential upper bound `exp u ≤ 1 + u + 2 * u²` for all `u ≤ 2` (in particular
on `[-2, 2]`), powering the `L²`-budget cluster-average bound in Region II. -/
theorem exp_quad_upper_on_interval {u : ℝ} (hhi : u ≤ 2) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  rcases le_or_gt u 0 with hu | hu
  · let f : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 - Real.exp t
    have hderiv : ∀ t : ℝ, HasDerivAt f (1 + t - Real.exp t) t := fun t => by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        simpa [mul_comm] using (hasDerivAt_pow 2 t).div_const 2
      exact (h1.fun_add h2).fun_sub (Real.hasDerivAt_exp t)
    have hanti : Antitone f := antitone_of_deriv_nonpos
      (fun t => (hderiv t).differentiableAt)
      (fun t => by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp t])
    have h0 : f 0 ≤ f u := hanti hu
    dsimp only [f] at h0; norm_num at h0; nlinarith [sq_nonneg u]
  · have hlin : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → Real.exp t ≤ 1 + 4 * t := by
      intro t ht0 ht2
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 < 9 := by
        have h2 : (2 : ℝ) = 1 + 1 := by norm_num
        rw [h2, Real.exp_add]; nlinarith [Real.exp_pos 1]
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
        (by linarith : 0 ≤ 1 - t / 2) (by linarith : 0 ≤ t / 2) (by ring)
      have hcomb : (1 - t / 2) • (0 : ℝ) + (t / 2) • (2 : ℝ) = t := by simp [smul_eq_mul]
      rw [hcomb, Real.exp_zero] at hconv
      simp only [smul_eq_mul, mul_one] at hconv
      nlinarith
    let g : ℝ → ℝ := fun t => 1 + t + 2 * t ^ 2 - Real.exp t
    have hderiv : ∀ t : ℝ, HasDerivAt g (1 + 4 * t - Real.exp t) t := fun t => by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul 2 using 1; ring
      exact (h1.fun_add h2).fun_sub (Real.hasDerivAt_exp t)
    have hmono : MonotoneOn g (Set.Icc 0 2) := monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
      (continuous_iff_continuousAt.mpr fun t => (hderiv t).differentiableAt.continuousAt).continuousOn
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; rw [(hderiv t).deriv]; linarith [hlin t ht.1.le ht.2.le])
    have h0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu.le, hhi⟩ hu.le
    dsimp only [g] at h0; norm_num at h0; linarith

/-- Exact `L²`-budget cluster-average bound for any profile `b : Fin k → ℝ` (Paper 13 Eq. (5.5)). -/
theorem l2_budget_cluster_sum_bound {k : ℕ} (hk : 0 < k) (q s : ℝ) (b : Fin k → ℝ)
    (hsum : ∑ j : Fin k, (s - b j) = 0)
    (hcap : ∀ j : Fin k, |q * (s - b j)| ≤ 2) :
    (1 / (k : ℝ)) * ∑ j : Fin k, Real.exp (q * (s - b j))
      ≤ 1 + (2 * q ^ 2 / (k : ℝ)) * ∑ j : Fin k, (s - b j) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpoint : ∑ j : Fin k, Real.exp (q * (s - b j))
      ≤ ∑ j : Fin k, (1 + q * (s - b j) + 2 * (q * (s - b j)) ^ 2) :=
    Finset.sum_le_sum fun j _ => exp_quad_upper_on_interval (abs_le.mp (hcap j)).2
  have hlin : ∑ j : Fin k, (q * (s - b j)) = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]
  have hquad : ∑ j : Fin k, (2 * (q * (s - b j)) ^ 2)
      = 2 * q ^ 2 * ∑ j : Fin k, (s - b j) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hrhs : ∑ j : Fin k, (1 + q * (s - b j) + 2 * (q * (s - b j)) ^ 2)
      = (k : ℝ) + 2 * q ^ 2 * ∑ j : Fin k, (s - b j) ^ 2 := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hlin, hquad]; ring
  rw [hrhs] at hpoint
  have hmul := mul_le_mul_of_nonneg_left hpoint (one_div_nonneg.mpr hk_pos.le)
  have hsimp : (1 / (k : ℝ)) * ((k : ℝ) + 2 * q ^ 2 * ∑ j : Fin k, (s - b j) ^ 2)
      = 1 + (2 * q ^ 2 / (k : ℝ)) * ∑ j : Fin k, (s - b j) ^ 2 := by
    field_simp [ne_of_gt hk_pos]
  linarith

/-- Corollary: for every tame coloring `σ ∈ tameColorings n k t_cap (2 * k / q)` with
`q * t_cap ≤ 2`, the cluster average `(1 / k) ∑_j exp(q * (n / k - |C_j(σ)|)) ≤ 1 + 4 * q`. -/
theorem tameColoring_l2_cluster_avg_le {n k : ℕ} (hk : 0 < k) {q t_cap : ℝ}
    (hq : 0 < q) (hqt : q * t_cap ≤ 2) {σ : Fin n → Fin k}
    (hσ : σ ∈ tameColorings n k t_cap (2 * (k : ℝ) / q)) :
    (1 / (k : ℝ)) * ∑ j : Fin k, Real.exp (q * ((n : ℝ) / (k : ℝ) - ((colorClassFinset σ j).card : ℝ)))
      ≤ 1 + 4 * q := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmem := (Finset.mem_filter.mp hσ).2
  have hsum : ∑ j : Fin k, ((n : ℝ) / (k : ℝ) - ((colorClassFinset σ j).card : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard : ∑ j : Fin k, ((colorClassFinset σ j).card : ℝ) = (n : ℝ) := by
      exact_mod_cast sum_card_colorClassFinset σ
    rw [hcard, mul_div_cancel₀ _ (ne_of_gt hk_pos), sub_self]
  have hcap : ∀ j : Fin k, |q * ((n : ℝ) / (k : ℝ) - ((colorClassFinset σ j).card : ℝ))| ≤ 2 := by
    intro j
    rw [abs_mul, abs_of_pos hq, abs_sub_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (hmem.1 j) hq.le) hqt
  have hl2 : ∑ j : Fin k, ((n : ℝ) / (k : ℝ) - ((colorClassFinset σ j).card : ℝ)) ^ 2
      ≤ 2 * (k : ℝ) / q := by
    have hsq : ∀ j : Fin k,
        ((n : ℝ) / (k : ℝ) - ((colorClassFinset σ j).card : ℝ)) ^ 2
          = (((colorClassFinset σ j).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 := fun j => by ring
    simp_rw [hsq]
    exact hmem.2
  have h1 := l2_budget_cluster_sum_bound hk q ((n : ℝ) / (k : ℝ))
    (fun j => ((colorClassFinset σ j).card : ℝ)) hsum hcap
  have h2 := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ 2 * q ^ 2 / (k : ℝ) by positivity)
  have hsimp : (2 * q ^ 2 / (k : ℝ)) * (2 * (k : ℝ) / q) = 4 * q := by
    field_simp [ne_of_gt hk_pos, ne_of_gt hq]; ring
  linarith

end ChiGnpE2E

