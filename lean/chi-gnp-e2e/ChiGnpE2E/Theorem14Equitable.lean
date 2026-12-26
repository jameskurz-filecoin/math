module

public import ChiGnpE2E.GenericSecondMoment
import Mathlib.Tactic

/-!
# End-to-End Paper 13 — Theorem 1.4(a) & Theorem 1.4(c) (Equitable Chromatic Number & Separation)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Unconditional Lean 4.37.0 formalization of **Theorem 1.4(a)** (explicit two-point concentration of
the equitable chromatic number `χ_eq(G) ∈ {K_eq, K_eq + 1}` in both `G(n, m)` and `G(n, p)` across
`n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n`) and **Theorem 1.4(c)** (exact three-point separation
`χ_eq(G) - χ(G) ∈ {K_eq - K - 1, K_eq - K, K_eq - K + 1}` and two-sided asymptotic gap
`(1 + o(1)) * (log (2 π / p) / (2 * log (n * p))) * (K^2 / n) → ∞` whenever
`n^{-1/2} * log n ≪ p(n) ≤ (2 - ε) / log n`) directly over native Mathlib `SimpleGraph (Fin n)`.

Key components:
1. Native `isEquitablyColorable`, `equitableChromaticNumber`, and `K_eq_gnm` on `SimpleGraph (Fin n)`.
2. Exact hypergeometric tangent log-concavity (`choose_sub_div_choose_le_zpow_tangent`), convexity
   `equitableMonoPairs_le_card_monoEdges`, and exact tilted-PMF proof of **Lemma 2.3(5)**
   (`Z_all_div_Z_eq_gnm_bounds`: `log (Z_all / Z_eq) = (1 + o(1)) * (k / 2) * log (2 π / p)`).
3. Exact multi-step bounds for `Z_all_gnm` (**Lemma 2.3(4)** upper/lower).
4. Exact zero-Stirling equitable step bounds (`STEP_eq`, **Lemma 6.1**) across ALL `1 ≤ k' ≤ K_eq`,
   yielding the geometric union bound `∑_{k' < K_eq} Z_eq(k') < 2 * η` without monotonicity in `k`.
5. Two-sided asymptotics of `K_eq - K` (**Lemma 6.2**), uniform equitable second-moment ratio
   closure via `generic_subset_second_moment_unified_coarse`, and end-to-end Theorems 1.4(a) & 1.4(c).
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: Native Equitable Chromatic Number & Threshold `K_eq_gnm` -/

/-- A graph `G : SimpleGraph (Fin n)` is equitably `k`-colorable if it admits a proper `k`-coloring
whose color classes all have size `⌊n / k⌋` or `⌊n / k⌋ + 1`. -/
def isEquitablyColorable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ σ : Fin n → Fin k, isProperMap G σ ∧ isEquitableProfile σ

/-- The equitable chromatic number `χ_eq(G)` of `G : SimpleGraph (Fin n)`:
the infimum over `k ≥ 1` (in `ℕ∞`) such that `G` admits a proper equitable `k`-coloring. -/
noncomputable def equitableChromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : 1 ≤ k) (_ : isEquitablyColorable G k), (k : ℕ∞)

lemma isEquitablyColorable_iff_pos {n k : ℕ} (G : SimpleGraph (Fin n)) :
    isEquitablyColorable G k ↔ 0 < equitableColoringCount G k := by
  unfold isEquitablyColorable equitableColoringCount coloringSubsetCount equitableColorings
  rw [Finset.card_pos]
  constructor
  · rintro ⟨σ, hprop, heq⟩
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, hprop⟩⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨hmem, hprop⟩ := Finset.mem_filter.mp hσ
    exact ⟨σ, hprop, (Finset.mem_filter.mp hmem).2⟩

lemma equitableChromaticNumber_le_of_pos {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hk : 1 ≤ k) (hpos : 0 < equitableColoringCount G k) :
    equitableChromaticNumber G ≤ (k : ℕ∞) := by
  have heq : isEquitablyColorable G k := (isEquitablyColorable_iff_pos G).mpr hpos
  unfold equitableChromaticNumber
  exact iInf_le_of_le k (iInf_le_of_le hk (iInf_le_of_le heq le_rfl))

lemma le_equitableChromaticNumber_of_forall_zero {n K : ℕ} {G : SimpleGraph (Fin n)}
    (hzero : ∀ k : ℕ, 1 ≤ k → k < K → equitableColoringCount G k = 0) :
    (K : ℕ∞) ≤ equitableChromaticNumber G := by
  unfold equitableChromaticNumber
  refine le_iInf fun k => le_iInf fun hk => le_iInf fun heq => ?_
  by_contra hlt
  have hlt_nat : k < K := by
    have : (k : ℕ∞) < (K : ℕ∞) := lt_of_not_ge hlt
    exact Nat.cast_lt.mp this
  have hpos := (isEquitablyColorable_iff_pos G).mp heq
  have h0 := hzero k hk hlt_nat
  omega

/-- For every graph `G : SimpleGraph (Fin n)`, `χ(G) ≤ χ_eq(G)`. -/
theorem chromaticNumber_le_equitableChromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.chromaticNumber ≤ equitableChromaticNumber G := by
  unfold equitableChromaticNumber
  refine le_iInf fun k => le_iInf fun _ => le_iInf fun ⟨σ, hprop, _⟩ => ?_
  have hcol : G.Colorable k := ⟨SimpleGraph.Coloring.mk σ (fun {u v} hadj => hprop u v hadj)⟩
  exact hcol.chromaticNumber_le

theorem Z_eq_gnm_eq_div_factorial (n m k : ℕ) :
    Z_eq_gnm n m k
      = gnmExp n m (fun G => (equitableColoringCount G k : ℝ)) / (k.factorial : ℝ) :=
  gnmExp_div_const (k.factorial : ℝ) _

theorem Z_eq_gnm_le_Z_all_gnm (n m k : ℕ) :
    Z_eq_gnm n m k ≤ Z_all_gnm n m k := by
  rw [Z_eq_gnm_eq_div_factorial, Z_all_gnm_eq_div_factorial]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold gnmExp
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => ?_) (Nat.cast_nonneg _)
  rw [equitableColoringCount, coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity

theorem Z_eq_gnm_nonneg (n m k : ℕ) : 0 ≤ Z_eq_gnm n m k := by
  rw [Z_eq_gnm_eq_div_factorial]
  exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- Every graph `G` on `n ≥ 1` vertices has `n!` proper equitable `n`-colorings (all bijections),
so `Z_eq_gnm n m n = 1` for every `m ≤ C(n, 2)`. -/
theorem one_le_Z_eq_gnm_self {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n.choose 2) :
    1 ≤ Z_eq_gnm n m n := by
  rw [Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hn]
  have hFeq0 : equitableMonoPairs n n = 0 := by
    unfold equitableMonoPairs
    rw [Nat.mod_self, Nat.div_self hn, Nat.sub_zero]; simp
  rw [hFeq0, Nat.sub_zero, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')]
  have hcard := card_equitableColorings_mul_factorial (n := n) (k := n) hn
  rw [Nat.mod_self, Nat.div_self hn, Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one,
    one_pow, pow_zero, mul_one, mul_one, mul_one] at hcard
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  have hcard_eq : (equitableColorings n n).card = n.factorial :=
    Nat.eq_of_mul_eq_mul_right hfac_pos (by simpa [mul_comm] using hcard)
  rw [hcard_eq, div_self (Nat.cast_ne_zero.mpr hfac_pos.ne')]

/-- Exact `G(n, m)` equitable first-moment threshold (Paper 13 Eq. (1.2)):
`K_eq_gnm n m η := min {k ≥ 1 : E_{G(n, m)}[Z_eq(k)] ≥ η}`. -/
noncomputable def K_eq_gnm (n m : ℕ) (η : ℝ) : ℕ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ η ≤ Z_eq_gnm n m k then Nat.find h else n

theorem K_eq_gnm_spec {n m : ℕ} {η : ℝ} (hn : 1 ≤ n) (hm : m ≤ n.choose 2) (hη : η ≤ 1) :
    1 ≤ K_eq_gnm n m η
      ∧ K_eq_gnm n m η ≤ n
      ∧ η ≤ Z_eq_gnm n m (K_eq_gnm n m η)
      ∧ (∀ k : ℕ, 1 ≤ k → k < K_eq_gnm n m η → Z_eq_gnm n m k < η) := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ η ≤ Z_eq_gnm n m k :=
    ⟨n, hn, le_trans hη (one_le_Z_eq_gnm_self hn hm)⟩
  have hdef : K_eq_gnm n m η = Nat.find hex := by simp only [K_eq_gnm, hex, ↓reduceDIte]
  rw [hdef]
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, Nat.find_min' hex ⟨hn, le_trans hη (one_le_Z_eq_gnm_self hn hm)⟩, hspec.2,
    fun k hk1 hlt => ?_⟩
  have hmin := Nat.find_min hex hlt
  by_contra hge; push Not at hge
  exact hmin ⟨hk1, hge⟩

theorem K_gnm_le_K_eq_gnm {n m : ℕ} {η : ℝ} (hn : 1 ≤ n) (hm : m ≤ n.choose 2) (hη : η ≤ 1) :
    K_gnm n m η ≤ K_eq_gnm n m η := by
  have h1 := K_gnm_spec hn hm hη
  have h2 := K_eq_gnm_spec hn hm hη
  by_contra hgt; push Not at hgt
  have hlt := h1.2.2.2 (K_eq_gnm n m η) h2.1 hgt
  have hle := Z_eq_gnm_le_Z_all_gnm n m (K_eq_gnm n m η)
  linarith

theorem Z_eq_gnm_antitone_m {n k m₁ m₂ : ℕ} (hk : 1 ≤ k) (hm12 : m₁ ≤ m₂) (hm2 : m₂ ≤ n.choose 2) :
    Z_eq_gnm n m₂ k ≤ Z_eq_gnm n m₁ k := by
  rw [Z_eq_gnm_eq_div_factorial, Z_eq_gnm_eq_div_factorial,
    gnmExp_equitableColoringCount hk, gnmExp_equitableColoringCount hk]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) _)
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) _)
  -- Antitonicity of `choose (N - F) m / choose N m` in `m`:
  induction m₂, hm12 using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm_ge ih =>
    have hm_le : m ≤ n.choose 2 := Nat.le_of_lt (Nat.lt_of_succ_le hm2)
    refine le_trans ?_ (ih hm_le)
    set N := n.choose 2; set F := equitableMonoPairs n k
    have hN_pos : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le)
    have hN1_pos : (0 : ℝ) < (N.choose (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm2)
    rw [div_le_div_iff₀ hN1_pos hN_pos]
    by_cases hFm : m + 1 ≤ N - F
    · have h1 : (N - F).choose (m + 1) * (m + 1) = (N - F - m) * (N - F).choose m := by
        have := Nat.choose_succ_right_eq (N - F) m; linarith
      have h2 : N.choose (m + 1) * (m + 1) = (N - m) * N.choose m := by
        have := Nat.choose_succ_right_eq N m; linarith
      have hstep : (N - F).choose (m + 1) * N.choose m * (m + 1)
          ≤ (N - F).choose m * N.choose (m + 1) * (m + 1) := by
        calc (N - F).choose (m + 1) * N.choose m * (m + 1)
            = ((N - F).choose (m + 1) * (m + 1)) * N.choose m := by ring
          _ = (N - F - m) * (N - F).choose m * N.choose m := by rw [h1]
          _ ≤ (N - m) * (N - F).choose m * N.choose m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          _ = (N - F).choose m * ((N - m) * N.choose m) := by ring
          _ = (N - F).choose m * (N.choose (m + 1) * (m + 1)) := by rw [h2]
          _ = (N - F).choose m * N.choose (m + 1) * (m + 1) := by ring
      exact_mod_cast Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos m)
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp; positivity

theorem K_eq_gnm_monotone_m {n m₁ m₂ : ℕ} {η : ℝ} (hn : 1 ≤ n)
    (hm12 : m₁ ≤ m₂) (hm2 : m₂ ≤ n.choose 2) (hη : η ≤ 1) :
    K_eq_gnm n m₁ η ≤ K_eq_gnm n m₂ η := by
  have h1 := K_eq_gnm_spec hn (le_trans hm12 hm2) hη
  have h2 := K_eq_gnm_spec hn hm2 hη
  by_contra hgt; push Not at hgt
  have hlt := h1.2.2.2 (K_eq_gnm n m₂ η) h2.1 hgt
  have hanti := Z_eq_gnm_antitone_m h2.1 hm12 hm2
  linarith

/-- If a graph `G` has a proper equitable `k`-coloring, permuting the `k` color labels gives `k!`
distinct proper equitable `k`-colorings whenever `k ≤ n` (Wait: every color class is non-empty when
`k ≤ n`, since `n / k ≥ 1`!), so `k! ≤ equitableColoringCount G k`. -/
lemma factorial_le_equitableColoringCount_of_pos {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hpos : 0 < equitableColoringCount G k) :
    k.factorial ≤ equitableColoringCount G k := by
  obtain ⟨σ, hprop, heq⟩ := (isEquitablyColorable_iff_pos G).mpr hpos
  have hsurj : Function.Surjective σ := by
    intro c
    have hcard_pos : 0 < (colorClassFinset σ c).card := by
      have hdiv : 1 ≤ n / k := Nat.div_pos hkn hk1
      rcases heq c with h | h <;> omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  let f : Equiv.Perm (Fin k) → (Fin n → Fin k) := fun π v => π (σ v)
  have hinj : Function.Injective f := by
    intro π₁ π₂ h
    refine Equiv.ext fun c => ?_
    obtain ⟨v, rfl⟩ := hsurj c
    exact congrFun h v
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin k))).image f
      ⊆ (equitableColorings n k).filter (fun τ => isProperMap G τ) := by
    intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨π, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, fun u v hadj => fun h => hprop u v hadj (π.injective h)⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
    have hcard : (colorClassFinset (fun v => π (σ v)) c).card = (colorClassFinset σ (π.symm c)).card := by
      congr 1; ext v
      simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by rw [← h, π.symm_apply_apply], fun h => by rw [h, π.apply_symm_apply]⟩
    rw [hcard]; exact heq (π.symm c)
  have hcard_im : ((Finset.univ : Finset (Equiv.Perm (Fin k))).image f).card = k.factorial := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard_im]
  exact Finset.card_le_card hsub

/-- **Exact Finite Equitable Union Bound in `G(n, m)` (no monotonicity in `k` assumed!):**
For any `K ≤ n + 1` and `m ≤ C(n, 2)`:
`1 - ∑_{k' ∈ [1, K)} Z_eq_gnm n m k' ≤ gnmProb n m (fun G => (K : ℕ∞) ≤ equitableChromaticNumber G)`. -/
theorem gnmProb_equitableChromaticNumber_ge_of_sum {n m K : ℕ}
    (hK_le : K ≤ n + 1) (hm : m ≤ n.choose 2) :
    1 - ∑ k' ∈ Finset.Ico 1 K, Z_eq_gnm n m k'
      ≤ gnmProb n m (fun G => (K : ℕ∞) ≤ equitableChromaticNumber G) := by
  have hden_pos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hcard : (((graphsWithEdges n m).card : ℕ) : ℝ) = ((n.choose 2).choose m : ℝ) := by
    exact_mod_cast card_graphsWithEdges n m
  have hpt : ∀ G : SimpleGraph (Fin n),
      (1 : ℝ) - ∑ k' ∈ Finset.Ico 1 K, (equitableColoringCount G k' : ℝ) / (k'.factorial : ℝ)
        ≤ if (K : ℕ∞) ≤ equitableChromaticNumber G then (1 : ℝ) else 0 := by
    intro G
    by_cases hge : (K : ℕ∞) ≤ equitableChromaticNumber G
    · simp only [hge, ↓reduceIte]
      have hnn : 0 ≤ ∑ k' ∈ Finset.Ico 1 K, (equitableColoringCount G k' : ℝ) / (k'.factorial : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    · simp only [hge, ↓reduceIte]
      have hex : ∃ k' ∈ Finset.Ico 1 K, 0 < equitableColoringCount G k' := by
        by_contra hall; push Not at hall
        exact hge (le_equitableChromaticNumber_of_forall_zero fun k' hk1 hlt =>
          Nat.le_zero.mp (hall k' (Finset.mem_Ico.mpr ⟨hk1, hlt⟩)))
      rcases hex with ⟨k₀, hk₀_mem, hpos⟩
      have hk₀_bounds := Finset.mem_Ico.mp hk₀_mem
      have hfac := factorial_le_equitableColoringCount_of_pos hk₀_bounds.1 (by omega) hpos
      have h1 : (1 : ℝ) ≤ (equitableColoringCount G k₀ : ℝ) / (k₀.factorial : ℝ) := by
        rw [one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos k₀))]; exact_mod_cast hfac
      have hsum_ge := Finset.single_le_sum (f := fun k' => (equitableColoringCount G k' : ℝ) / (k'.factorial : ℝ))
        (fun _ _ => by positivity) hk₀_mem
      linarith
  have havg : gnmExp n m (fun G => (1 : ℝ) - ∑ k' ∈ Finset.Ico 1 K, (equitableColoringCount G k' : ℝ) / (k'.factorial : ℝ))
      ≤ gnmProb n m (fun G => (K : ℕ∞) ≤ equitableChromaticNumber G) := by
    unfold gnmExp gnmProb
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Finset.sum_boole]
    refine Finset.sum_le_sum fun G _ => ?_
    have hG := hpt G
    split_ifs at hG ⊢ <;> linarith
  have hlin : gnmExp n m (fun G => (1 : ℝ) - ∑ k' ∈ Finset.Ico 1 K, (equitableColoringCount G k' : ℝ) / (k'.factorial : ℝ))
      = 1 - ∑ k' ∈ Finset.Ico 1 K, Z_eq_gnm n m k' := by
    simp only [Z_eq_gnm, gnmExp]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, sub_div,
      div_self hden_pos.ne', Finset.sum_comm, Finset.sum_div]
  linarith

/-- **Paley–Zygmund Upper-Bound Bridge for `χ_eq(G)` in `G(n, m)`:**
For any `1 ≤ k`, if `0 < E[Y_eq(k)²]`, then `E[Y_eq(k)]² / E[Y_eq(k)²] ≤ P(χ_eq(G) ≤ k)`. -/
theorem gnmProb_equitableChromaticNumber_le_of_second_moment {n m k : ℕ}
    (hk1 : 1 ≤ k)
    (hEX2 : 0 < gnmExp n m (fun G => (equitableColoringCount G k : ℝ) ^ 2)) :
    (gnmExp n m (fun G => (equitableColoringCount G k : ℝ))) ^ 2
        / gnmExp n m (fun G => (equitableColoringCount G k : ℝ) ^ 2)
      ≤ gnmProb n m (fun G => equitableChromaticNumber G ≤ (k : ℕ∞)) := by
  have hpz := gnmExp_paley_zygmund (n := n) (m := m) (fun G => (equitableColoringCount G k : ℝ))
    (fun _ => Nat.cast_nonneg _) hEX2
  refine le_trans hpz (gnmProb_mono n m fun G hpos => ?_)
  have hnat : 0 < equitableColoringCount G k := by exact_mod_cast hpos
  exact equitableChromaticNumber_le_of_pos hk1 hnat

/-! ### Part 2: Hypergeometric Tangent Log-Concavity, Exact Equitable Convexity, & Lemma 2.3(5) -/

/-- **Exact Discrete Log-Concavity Tangent Bound for Hypergeometric Ratios (ALL `x : ℕ`):**
For any `m < N`, `x₀ + m < N`, and ANY `x : ℕ` (both `x ≥ x₀` and `x < x₀`!):
`C(N - x, m) / C(N - x₀, m) ≤ (1 - m / (N - x₀)) ^ ((x : ℤ) - (x₀ : ℤ))`. -/
theorem choose_sub_div_choose_le_zpow_tangent {N m x₀ : ℕ}
    (hx₀ : x₀ + m < N) (x : ℕ) :
    (((N - x).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ)
      ≤ (1 - (m : ℝ) / ((N - x₀ : ℕ) : ℝ)) ^ ((x : ℤ) - (x₀ : ℤ)) := by
  set p₀ : ℝ := (m : ℝ) / ((N - x₀ : ℕ) : ℝ)
  have hNx₀_pos : (0 : ℝ) < ((N - x₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp₀_lt1 : p₀ < 1 := by dsimp only [p₀]; rw [div_lt_one hNx₀_pos]; exact_mod_cast (by omega : m < N - x₀)
  have h1p_pos : 0 < 1 - p₀ := by linarith
  have hden_pos : (0 : ℝ) < (((N - x₀).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  by_cases hm0 : m = 0
  · subst hm0; simp [p₀]
  by_cases hxm : N - x < m
  · rw [Nat.choose_eq_zero_of_lt hxm, Nat.cast_zero, zero_div]
    exact zpow_nonneg h1p_pos.le _
  · push Not at hxm
    have hxm_sum : x + m ≤ N := by omega
    have hstep_nat : ∀ a : ℕ, m < a →
        (((a - 1).choose m : ℕ) : ℝ) / ((a.choose m : ℕ) : ℝ) = 1 - (m : ℝ) / (a : ℝ) := by
      intro a ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have hch_pos : (0 : ℝ) < (a.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hnat : a * (a - 1).choose m = (a - m) * a.choose m := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ a by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ a - 1 by omega)
        have hfac1 : a.factorial = a * (a - 1).factorial := by
          cases a with
          | zero => omega
          | succ b => exact Nat.factorial_succ b
        have hfac2 : (a - m).factorial = (a - m) * (a - 1 - m).factorial := by
          have heq : a - m = (a - 1 - m) + 1 := by omega
          rw [heq, Nat.factorial_succ]
        have hmul : a * ((a - 1).choose m * m.factorial * (a - 1 - m).factorial)
            = (a - m) * (a.choose m * m.factorial * (a - 1 - m).factorial) := by
          rw [h2, ← hfac1, ← h1]
          have : a.choose m * m.factorial * (a - m).factorial
              = (a - m) * (a.choose m * m.factorial * (a - 1 - m).factorial) := by rw [hfac2]; ring
          linarith
        have hpos : 0 < m.factorial * (a - 1 - m).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        have hrew : (a * (a - 1).choose m) * (m.factorial * (a - 1 - m).factorial)
            = ((a - m) * a.choose m) * (m.factorial * (a - 1 - m).factorial) := by linarith
        exact Nat.eq_of_mul_eq_mul_right hpos hrew
      have hR : (a : ℝ) * (((a - 1).choose m : ℕ) : ℝ) = ((a - m : ℕ) : ℝ) * (a.choose m : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : m ≤ a)] at hR
      rw [div_eq_iff hch_pos.ne']
      have hrew : (1 - (m : ℝ) / (a : ℝ)) * (a.choose m : ℝ) = ((a : ℝ) - (m : ℝ)) * (a.choose m : ℝ) / (a : ℝ) := by
        field_simp [ha_pos.ne']
      rw [hrew, eq_div_iff ha_pos.ne']; linarith
    rcases le_or_gt x₀ x with hle | hlt
    · -- `x ≥ x₀`: induct on `d = x - x₀`
      have hge : ∀ d : ℕ, x₀ + d + m ≤ N →
          (((N - (x₀ + d)).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ) ≤ (1 - p₀) ^ d := by
        intro d
        induction d with
        | zero => intro _; simp [div_self hden_pos.ne']
        | succ d ih =>
          intro hdm1
          have hdm : x₀ + d + m ≤ N := by omega
          have hd_lt : m < N - (x₀ + d) := by omega
          have hpos_d : (0 : ℝ) < (((N - (x₀ + d)).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          have hratio_eq : (((N - (x₀ + (d + 1))).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ)
              = ((((N - (x₀ + d) - 1).choose m : ℕ) : ℝ) / (((N - (x₀ + d)).choose m : ℕ) : ℝ))
                * ((((N - (x₀ + d)).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ)) := by
            have heq : N - (x₀ + (d + 1)) = N - (x₀ + d) - 1 := by omega
            rw [heq]; field_simp [hpos_d.ne', hden_pos.ne']
          rw [hratio_eq, hstep_nat (N - (x₀ + d)) hd_lt, pow_succ']
          have hfac_le : 1 - (m : ℝ) / ((N - (x₀ + d) : ℕ) : ℝ) ≤ 1 - p₀ := by
            dsimp only [p₀]
            have hle_den : ((N - (x₀ + d) : ℕ) : ℝ) ≤ ((N - x₀ : ℕ) : ℝ) := by
              exact_mod_cast (show N - (x₀ + d) ≤ N - x₀ by omega)
            have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) m)
              (Nat.cast_pos.mpr (by omega : 0 < N - (x₀ + d))) hle_den
            linarith
          exact mul_le_mul hfac_le (ih hdm) (by positivity) h1p_pos.le
      have hx_eq : x₀ + (x - x₀) = x := Nat.add_sub_cancel' hle
      have hsub_z : (x : ℤ) - (x₀ : ℤ) = ((x - x₀ : ℕ) : ℤ) := by omega
      rw [hsub_z, zpow_natCast]
      have hres := hge (x - x₀) (by omega)
      rwa [hx_eq] at hres
    · -- `x < x₀`: induct on `d = x₀ - x`
      have hlt_ind : ∀ d : ℕ, d ≤ x₀ →
          (((N - (x₀ - d)).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ) ≤ ((1 - p₀) ^ d)⁻¹ := by
        intro d
        induction d with
        | zero => intro _; simp [div_self hden_pos.ne']
        | succ d ih =>
          intro hd1_le
          have hd_le' : d ≤ x₀ := by omega
          have ha_gt : m < N - (x₀ - (d + 1)) := by omega
          have heq_sub : N - (x₀ - (d + 1)) - 1 = N - (x₀ - d) := by omega
          have hstep := hstep_nat (N - (x₀ - (d + 1))) ha_gt
          rw [heq_sub] at hstep
          have hpos_d : (0 : ℝ) < (((N - (x₀ - d)).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          have h1m_pos : 0 < 1 - (m : ℝ) / ((N - (x₀ - (d + 1)) : ℕ) : ℝ) := by
            rw [sub_pos, div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast ha_gt
          have hinv_eq : (((N - (x₀ - (d + 1))).choose m : ℕ) : ℝ) / (((N - (x₀ - d)).choose m : ℕ) : ℝ)
              = (1 - (m : ℝ) / ((N - (x₀ - (d + 1)) : ℕ) : ℝ))⁻¹ := by
            rw [← hstep, inv_div]
          have hratio_eq : (((N - (x₀ - (d + 1))).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ)
              = ((((N - (x₀ - (d + 1))).choose m : ℕ) : ℝ) / (((N - (x₀ - d)).choose m : ℕ) : ℝ))
                * ((((N - (x₀ - d)).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ)) := by
            field_simp [hpos_d.ne', hden_pos.ne']
          rw [hratio_eq, hinv_eq, pow_succ', mul_inv]
          have hfac_le : (1 - (m : ℝ) / ((N - (x₀ - (d + 1)) : ℕ) : ℝ))⁻¹ ≤ (1 - p₀)⁻¹ := by
            refine inv_anti₀ h1p_pos ?_
            dsimp only [p₀]
            have hle_den : ((N - x₀ : ℕ) : ℝ) ≤ ((N - (x₀ - (d + 1)) : ℕ) : ℝ) := by
              exact_mod_cast (show N - x₀ ≤ N - (x₀ - (d + 1)) by omega)
            have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) m) hNx₀_pos hle_den
            linarith
          exact mul_le_mul hfac_le (ih hd_le') (by positivity) (inv_nonneg.mpr h1p_pos.le)
      have hx_eq : x₀ - (x₀ - x) = x := Nat.sub_sub_self hlt.le
      have hsub_z : (x : ℤ) - (x₀ : ℤ) = -((x₀ - x : ℕ) : ℤ) := by omega
      rw [hsub_z, zpow_neg, zpow_natCast]
      have hres := hlt_ind (x₀ - x) (by omega)
      rwa [hx_eq] at hres

/-- **Exact Convexity Lower Bound:** Every `k`-coloring `σ : Fin n → Fin k` (`0 < k`) has at least
`equitableMonoPairs n k` monochromatic pairs! -/
theorem equitableMonoPairs_le_card_monoEdges {n k : ℕ} (hk : 0 < k) (σ : Fin n → Fin k) :
    equitableMonoPairs n k ≤ (monoEdges σ).card := by
  set s₀ := n / k
  set r := n % k
  have hdiv : k * s₀ + r = n := by have := Nat.div_add_mod n k; omega
  have hr_le : r ≤ k := (Nat.mod_lt n hk).le
  have h2ch : ∀ a : ℕ, 2 * (a.choose 2 : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := fun a => by
    have h : 2 * a.choose 2 = a * (a - 1) := by
      rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd
    cases a with
    | zero => simp
    | succ m =>
      have hZ : 2 * ((m + 1).choose 2 : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by exact_mod_cast h
      push_cast at hZ ⊢; linarith
  have hpt : ∀ c : Fin k,
      2 * (s₀ : ℤ) * ((colorClassFinset σ c).card : ℤ) - (s₀ : ℤ) * ((s₀ : ℤ) + 1)
        ≤ 2 * (((colorClassFinset σ c).card.choose 2 : ℕ) : ℤ) := by
    intro c
    rw [h2ch]
    set a := (colorClassFinset σ c).card
    have hprod : 0 ≤ ((a : ℤ) - (s₀ : ℤ)) * ((a : ℤ) - (s₀ : ℤ) - 1) := by
      rcases le_or_gt a s₀ with hle | hgt
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    linarith
  have hsum_Z := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hpt c
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_Z
  have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℤ) = (n : ℤ) := by
    exact_mod_cast sum_card_colorClassFinset σ
  rw [htot] at hsum_Z
  have hFeq_Z : 2 * (equitableMonoPairs n k : ℤ) = 2 * (s₀ : ℤ) * (n : ℤ) - (k : ℤ) * ((s₀ : ℤ) * ((s₀ : ℤ) + 1)) := by
    have hdef : equitableMonoPairs n k = (k - r) * s₀.choose 2 + r * (s₀ + 1).choose 2 := rfl
    rw [hdef]
    push_cast
    rw [mul_add, show (2 : ℤ) * (((k - r : ℕ) : ℤ) * (s₀.choose 2 : ℤ)) = ((k - r : ℕ) : ℤ) * (2 * (s₀.choose 2 : ℤ)) by ring,
      show (2 : ℤ) * ((r : ℤ) * ((s₀ + 1).choose 2 : ℤ)) = (r : ℤ) * (2 * ((s₀ + 1).choose 2 : ℤ)) by ring,
      h2ch s₀, h2ch (s₀ + 1)]
    have hdivZ : (n : ℤ) = (k : ℤ) * (s₀ : ℤ) + (r : ℤ) := by exact_mod_cast hdiv.symm
    have hsubZ : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := Nat.cast_sub hr_le
    rw [hdivZ, hsubZ]; push_cast; ring
  have hcard_Z : (monoEdges σ).card = ∑ c : Fin k, (colorClassFinset σ c).card.choose 2 := card_monoEdges σ
  have hmono_Z : ((monoEdges σ).card : ℤ) = ∑ c : Fin k, (((colorClassFinset σ c).card.choose 2 : ℕ) : ℤ) := by
    rw [hcard_Z]; push_cast; rfl
  rw [← hmono_Z, ← hFeq_Z] at hsum_Z
  omega

/-- Exact tilted-PMF formula for `E_{G(n, p)}[Y_eq(k)]` (for any `0 < k`, `p < 1`, `ν > 0`):
`E_{G(n, p)}[Y_eq(k)] = (n! / ν^n) * (tiltedZ n ν q)^k * C(k, n % k) * w(n/k)^(k - n%k) * w(n/k + 1)^(n%k)`. -/
theorem gnpExp_equitableColoringCount_eq_tilted {n k : ℕ} {p ν : ℝ}
    (hk : 0 < k) (_hkn : k ≤ n) (hp1 : p < 1) (hν : 0 < ν) :
    let q := -Real.log (1 - p)
    gnpExp n p (fun G => (equitableColoringCount G k : ℝ))
      = (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k
          * (k.choose (n % k) : ℝ)
          * (tiltedPMF n ν q (n / k)) ^ (k - n % k)
          * (tiltedPMF n ν q (n / k + 1)) ^ (n % k) := by
  intro q
  set s₀ := n / k
  set r := n % k
  have hr_le : r ≤ k := (Nat.mod_lt n hk).le
  have hdiv : k * s₀ + r = n := by have := Nat.div_add_mod n k; omega
  have hs₀_le : s₀ ≤ n := Nat.div_le_self n k
  have hs₀1_le : r = 0 ∨ s₀ + 1 ≤ n := by
    by_cases hr0 : r = 0
    · left; exact hr0
    · right
      have : k * s₀ + 1 ≤ n := by omega
      have : 1 * s₀ + 1 ≤ k * s₀ + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right s₀ hk) 1
      omega
  have hZ_pos : 0 < tiltedZ n ν q := tiltedZ_pos n hν q
  -- Expand LHS: `gnpExp_coloringSubsetCount` gives `#(equitableColorings n k) * (1 - p)^F_eq`!
  simp_rw [equitableColoringCount]
  rw [gnpExp_coloringSubsetCount p]
  have hsum_eq : ∑ σ ∈ equitableColorings n k, (1 - p) ^ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
      = ((equitableColorings n k).card : ℝ) * (1 - p) ^ (equitableMonoPairs n k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    congr 1; rw [← card_monoEdges σ]; exact card_monoEdges_of_equitable hk hσ
  rw [hsum_eq]
  -- Exact cardinality of `equitableColorings n k`:
  have hcard_eq : ((equitableColorings n k).card : ℝ)
      = (k.choose r : ℝ) * (n.factorial : ℝ)
          / (((s₀.factorial : ℝ) ^ (k - r)) * (((s₀ + 1).factorial : ℝ) ^ r)) := by
    have hnat := card_equitableColorings_mul_factorial (n := n) (k := k) hk
    have hch := Nat.choose_mul_factorial_mul_factorial hr_le
    have hden_pos : (0 : ℝ) < ((s₀.factorial : ℝ) ^ (k - r)) * (((s₀ + 1).factorial : ℝ) ^ r) := by positivity
    rw [eq_div_iff hden_pos.ne']
    have h1 : (equitableColorings n k).card * (s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ r) * (r.factorial * (k - r).factorial)
        = (k.choose r * n.factorial) * (r.factorial * (k - r).factorial) := by
      calc _ = (equitableColorings n k).card * r.factorial * (k - r).factorial * s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ r := by ring
        _ = k.factorial * n.factorial := hnat
        _ = (k.choose r * r.factorial * (k - r).factorial) * n.factorial := by rw [hch]
        _ = (k.choose r * n.factorial) * (r.factorial * (k - r).factorial) := by ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (k - r))) h1
  rw [hcard_eq]
  -- Expand `tiltedPMF` on RHS using `tiltedWeight_eq_one_sub_p`!
  have hpmf_s0 : tiltedPMF n ν q s₀ = ν ^ s₀ / (s₀.factorial : ℝ) * (1 - p) ^ (s₀.choose 2) / tiltedZ n ν q := by
    simp only [tiltedPMF, hs₀_le, ↓reduceIte]
    rw [tiltedWeight_eq_one_sub_p hp1 s₀]
  have hpow_s01 : (tiltedPMF n ν q (s₀ + 1)) ^ r
      = (ν ^ (s₀ + 1) / ((s₀ + 1).factorial : ℝ) * (1 - p) ^ ((s₀ + 1).choose 2) / tiltedZ n ν q) ^ r := by
    rcases hs₀1_le with hr0 | hle
    · simp [hr0]
    · simp only [tiltedPMF, hle, ↓reduceIte]; rw [tiltedWeight_eq_one_sub_p hp1 (s₀ + 1)]
  rw [hpmf_s0, hpow_s01]
  have hZ_split : (tiltedZ n ν q) ^ (k - r) * (tiltedZ n ν q) ^ r = (tiltedZ n ν q) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hr_le]
  have hν_split : (ν ^ s₀) ^ (k - r) * (ν ^ (s₀ + 1)) ^ r = ν ^ n := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have : s₀ * (k - r) + (s₀ + 1) * r = k * s₀ + r := by
      zify [hr_le]; ring
    omega
  have h1p_split : ((1 - p) ^ (s₀.choose 2)) ^ (k - r) * ((1 - p) ^ ((s₀ + 1).choose 2)) ^ r
      = (1 - p) ^ equitableMonoPairs n k := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    unfold equitableMonoPairs; congr 1; ring
  simp only [div_pow, mul_pow]
  have hfac1 : (s₀.factorial : ℝ) ^ (k - r) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have hfac2 : ((s₀ + 1).factorial : ℝ) ^ r ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have hνn : ν ^ n ≠ 0 := pow_ne_zero _ hν.ne'
  have hZk1 : (tiltedZ n ν q) ^ (k - r) ≠ 0 := pow_ne_zero _ hZ_pos.ne'
  have hZk2 : (tiltedZ n ν q) ^ r ≠ 0 := pow_ne_zero _ hZ_pos.ne'
  field_simp [hfac1, hfac2, hνn, hZk1, hZk2]
  rw [← hZ_split, ← hν_split, ← h1p_split]; ring

/-- Left-side counterpart of `tiltedWeight_add_ge`: if `2 * u ≤ a₀` and `q(a₀ + 1) ≤ q(a₀)`, then
`q(a₀) * exp (-(q + 2 / a₀) * u * (u + 1) / 2) ≤ q(a₀ - u)`. -/
private lemma tiltedWeight_sub_ge_eq {ν q : ℝ} (hν : 0 < ν) {a₀ u : ℕ} (ha₀ : 2 ≤ a₀) (hu : 2 * u ≤ a₀)
    (hmode : tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀) :
    tiltedWeight ν q a₀ * Real.exp (-(q + 2 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2)
      ≤ tiltedWeight ν q (a₀ - u) := by
  have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase : Real.log ν - Real.log ((a₀ + 1 : ℕ) : ℝ) - q * (a₀ : ℝ) ≤ 0 := by
    have h1 := log_tiltedWeight_step hν q a₀
    have hle := Real.log_le_log (tiltedWeight_pos hν q (a₀ + 1)) hmode
    linarith
  have hstep : ∀ j : ℕ, j < u →
      -(q + 2 / (a₀ : ℝ)) * ((j : ℝ) + 1)
        ≤ Real.log (tiltedWeight ν q (a₀ - (j + 1))) - Real.log (tiltedWeight ν q (a₀ - j)) := by
    intro j hj
    have hj_lt : a₀ - (j + 1) + 1 = a₀ - j := by omega
    have h1 := log_tiltedWeight_step hν q (a₀ - (j + 1))
    rw [hj_lt] at h1
    have hhalf : (a₀ : ℝ) / 2 ≤ ((a₀ - j : ℕ) : ℝ) := by
      have : a₀ ≤ 2 * (a₀ - j) := by omega
      have hR : (a₀ : ℝ) ≤ 2 * ((a₀ - j : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hpos_j : (0 : ℝ) < ((a₀ - j : ℕ) : ℝ) := by linarith
    have hlog_ratio : Real.log ((a₀ + 1 : ℕ) : ℝ) - Real.log ((a₀ - j : ℕ) : ℝ) ≤ (2 / (a₀ : ℝ)) * ((j : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) hpos_j.ne']
      have hrew : ((a₀ + 1 : ℕ) : ℝ) / ((a₀ - j : ℕ) : ℝ) = 1 + ((j : ℝ) + 1) / ((a₀ - j : ℕ) : ℝ) := by
        have hsub : ((a₀ - j : ℕ) : ℝ) + (j : ℝ) = (a₀ : ℝ) := by
          rw [Nat.cast_sub (by omega : j ≤ a₀)]; ring
        rw [Nat.cast_add, Nat.cast_one]
        field_simp [hpos_j.ne']; linarith
      rw [hrew]
      have hle1 : Real.log (1 + ((j : ℝ) + 1) / ((a₀ - j : ℕ) : ℝ)) ≤ ((j : ℝ) + 1) / ((a₀ - j : ℕ) : ℝ) :=
        log_one_add_le (by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) hpos_j.le])
      have hle2 : ((j : ℝ) + 1) / ((a₀ - j : ℕ) : ℝ) ≤ ((j : ℝ) + 1) / ((a₀ : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
      linarith [show ((j : ℝ) + 1) / ((a₀ : ℝ) / 2) = (2 / (a₀ : ℝ)) * ((j : ℝ) + 1) by ring]
    have hcast_j : ((a₀ - (j + 1) : ℕ) : ℝ) = (a₀ : ℝ) - ((j : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega : j + 1 ≤ a₀)]; push_cast; ring
    rw [hcast_j] at h1
    linarith [show (q + 2 / (a₀ : ℝ)) * ((j : ℝ) + 1) = q * ((j : ℝ) + 1) + (2 / (a₀ : ℝ)) * ((j : ℝ) + 1) by ring]
  have hlog : ∀ r : ℕ, r ≤ u →
      Real.log (tiltedWeight ν q a₀) + (-(q + 2 / (a₀ : ℝ)) * (r : ℝ) * ((r : ℝ) + 1) / 2)
        ≤ Real.log (tiltedWeight ν q (a₀ - r)) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hs := hstep r (by omega)
      have ih' := ih (by omega)
      push_cast; linarith
  have hexp := Real.exp_le_exp.mpr (hlog u le_rfl)
  rw [Real.exp_log (tiltedWeight_pos hν q (a₀ - u)), Real.exp_add,
    Real.exp_log (tiltedWeight_pos hν q a₀)] at hexp
  exact hexp

set_option maxHeartbeats 2000000 in
/-- **Lemma 2.3(5) (Exact Two-Sided Equitable Ratio in `G(n, m)`):**
At any single `(n, M, k)` in the full regime `(1/2) n^{-2/3} (log n)^2 ≤ p_M ≤ (2 - ε / 2) / log n`
with `|q_M * (n / k) - 2 * log k| ≤ 1 / 100`, letting `p_eff := M / (C(n, 2) - F_eq)` and
`q_eff := -log (1 - p_eff)`:
`(k / 2) * log (1 / q_eff) - 4 * k - log (10^12 * n) ≤ log (Z_all_gnm n M k / Z_eq_gnm n M k) ≤ (k / 2) * log (1 / q_eff) + 70000 * k`!
Since `q_eff = (1 + O(1 / log n)) * p_M`, this immediately yields
`log (Z_all_gnm / Z_eq_gnm) = (1 + O(1 / log (2 π / p_M))) * (k / 2) * log (2 π / p_M)`! -/
theorem Z_all_div_Z_eq_gnm_bounds {ε : ℝ} (hε0 : 0 < ε) (_hε2 : ε < 2)
    {n M k : ℕ}
    (hn : 10000 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (_hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hqs_close : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100) :
    let F_eq := equitableMonoPairs n k
    let p_eff : ℝ := (M : ℝ) / ((n.choose 2 - F_eq : ℕ) : ℝ)
    let q_eff : ℝ := -Real.log (1 - p_eff)
    0 < Z_eq_gnm n M k ∧ 0 < Z_all_gnm n M k ∧ 0 < q_eff ∧
    ((k : ℝ) / 2) * Real.log (1 / q_eff) - 4 * (k : ℝ) - Real.log ((10 : ℝ) ^ 6 * (n : ℝ))
      ≤ Real.log (Z_all_gnm n M k / Z_eq_gnm n M k) ∧
    Real.log (Z_all_gnm n M k / Z_eq_gnm n M k)
      ≤ ((k : ℝ) / 2) * Real.log (1 / q_eff) + 70000 * (k : ℝ) := by
  intro F_eq p_eff q_eff
  set N := n.choose 2
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hpM_2 : p_M ≤ 2 / Real.log (n : ℝ) :=
    le_trans hpM_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hpM_sm : p_M ≤ 2 / (10 : ℝ) ^ 12 :=
    le_trans hpM_2 (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn12)
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hqM_le_3log : q_M ≤ 3 / Real.log (n : ℝ) := by
    dsimp only [q_M]
    have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])
    have h2 : p_M ^ 2 ≤ p_M / 2 := by nlinarith only [hpM_pos, hpM_sm]
    linarith only [h1, h2, hpM_2, show (3 / 2 : ℝ) * (2 / Real.log (n : ℝ)) = 3 / Real.log (n : ℝ) by ring]
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
    have h1 : q_M * s ≤ 3 * Real.log (n : ℝ) := by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn12]
    have h2 := le_trans (mul_le_mul_of_nonneg_right (le_trans hpM_lo hqM_ge_p) hs_pos.le) h1
    have h3 := mul_le_mul_of_nonneg_right h2 hk_pos.le
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    have hrew : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) / (k : ℝ)) * (k : ℝ)
        = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
      field_simp [hk_pos.ne']
    rw [hrew, hsp] at h3
    have h4 : 6 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlogn12]) (Real.rpow_pos_of_pos hn_pos _).le
    nlinarith only [h3, h4, hlogn_pos]
  have hk94 : (10 : ℕ) ^ 94 + 1 ≤ k := by
    have h1 : ((10 : ℝ) ^ 94 + 1) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h2 := pow_le_pow_left₀ (by positivity) hn001 20
      have h3 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (20 : ℕ) = (n : ℝ) ^ (20 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have h4 : ((10 : ℝ) ^ 6) ^ (20 : ℕ) = (10 : ℝ) ^ 120 := by norm_num
      have h5 : (10 : ℝ) ^ 94 + 1 ≤ (10 : ℝ) ^ 120 := by norm_num
      linarith only [h2, h3, h4, h5, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (20 / 1000 : ℝ) ≤ 1 / 3 by norm_num)]
    exact_mod_cast le_trans h1 hk_lo
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at h
  have hs_lo : (1 / 5 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have hqs_ge : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
    have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hqM_le_3log hs_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hlogn_pos.le
    have hrew : Real.log (n : ℝ) * (3 / Real.log (n : ℝ) * s) = 3 * s := by field_simp [hlogn_pos.ne']
    nlinarith only [h2, hrew]
  -- Bound `F_eq ≤ n * (s + 1) / 2 ≤ N / 8` so `N - F_eq ≥ (7 / 8) * N` and `F_eq + M < N`!
  have hFeq_le : (F_eq : ℝ) ≤ (n : ℝ) * (s + 1) / 2 := by
    set s₀ := n / k; set r := n % k
    have hdiv : k * s₀ + r = n := by have := Nat.div_add_mod n k; omega
    have hnat : 2 * F_eq ≤ n * (s₀ + 1) := by
      dsimp only [F_eq, equitableMonoPairs]
      have hch1 : 2 * s₀.choose 2 = s₀ * (s₀ - 1) := by rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self s₀).two_dvd
      have hch2 : 2 * (s₀ + 1).choose 2 = (s₀ + 1) * s₀ := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
        exact Nat.div_mul_cancel (by rw [mul_comm]; exact (Nat.even_mul_succ_self s₀).two_dvd)
      have h1 : 2 * ((k - r) * s₀.choose 2 + r * (s₀ + 1).choose 2) = (k - r) * (s₀ * (s₀ - 1)) + r * ((s₀ + 1) * s₀) := by
        have ha : 2 * ((k - r) * s₀.choose 2) = (k - r) * (2 * s₀.choose 2) := by ring
        have hb : 2 * (r * (s₀ + 1).choose 2) = r * (2 * (s₀ + 1).choose 2) := by ring
        rw [mul_add, ha, hb, hch1, hch2]
      have hA : (k - r) * (s₀ * (s₀ - 1)) ≤ ((k - r) * s₀) * (s₀ + 1) := by
        rw [show (k - r) * (s₀ * (s₀ - 1)) = ((k - r) * s₀) * (s₀ - 1) by ring]
        exact Nat.mul_le_mul_left _ (le_trans (Nat.sub_le s₀ 1) (Nat.le_succ s₀))
      have hB : r * ((s₀ + 1) * s₀) ≤ (r * (s₀ + 1)) * (s₀ + 1) := by
        rw [show r * ((s₀ + 1) * s₀) = (r * (s₀ + 1)) * s₀ by ring]
        exact Nat.mul_le_mul_left _ (Nat.le_succ s₀)
      have hsum : (k - r) * s₀ + r * (s₀ + 1) = n := by
        have hkr : k - r + r = k := Nat.sub_add_cancel (Nat.mod_lt n hk1).le
        calc (k - r) * s₀ + r * (s₀ + 1) = (k - r + r) * s₀ + r := by ring
          _ = k * s₀ + r := by rw [hkr]
          _ = n := hdiv
      rw [h1, ← hsum, add_mul]; linarith
    have hs₀_le : (s₀ : ℝ) ≤ s := by dsimp only [s, s₀]; rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
    have hR : 2 * (F_eq : ℝ) ≤ (n : ℝ) * ((s₀ : ℝ) + 1) := by exact_mod_cast hnat
    nlinarith only [hR, hs₀_le, hn_pos]
  have hFeq_N8 : (F_eq : ℝ) ≤ (N : ℝ) / 8 := by
    have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1000 ≤ k by omega)
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hs_n : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
    nlinarith only [hFeq_le, hs_n, hN_ge, hn_pos, hnR]
  have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hFM_lt_N : F_eq + M < N := by
    have hR : ((F_eq + M : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith only [hFeq_N8, hM_N8, hN_pos]
    exact_mod_cast hR
  have hNF_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - F_eq : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : F_eq ≤ N)]; linarith only [hFeq_N8]
  have hNF_pos : (0 : ℝ) < ((N - F_eq : ℕ) : ℝ) := by linarith only [hNF_ge, hN_pos]
  have hp_eff_pos : 0 < p_eff := div_pos (Nat.cast_pos.mpr hM1) hNF_pos
  have hp_eff_ge : p_M ≤ p_eff :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg M) hNF_pos (by exact_mod_cast Nat.sub_le N F_eq)
  have hp_eff_le : p_eff ≤ (8 / 7 : ℝ) * p_M := by
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (7 / 8 : ℝ) * (N : ℝ)) hNF_ge
    linarith only [h1, show (M : ℝ) / ((7 / 8 : ℝ) * (N : ℝ)) = (8 / 7 : ℝ) * p_M by dsimp only [p_M]; ring]
  have hp_eff_sm : p_eff ≤ 1 / (10 : ℝ) ^ 10 := by linarith only [hp_eff_le, hpM_sm]
  have hq_eff_ge : p_eff ≤ q_eff := by dsimp only [q_eff]; linarith only [log_one_sub_le (show p_eff < 1 by linarith only [hp_eff_sm])]
  have hq_eff_pos : 0 < q_eff := lt_of_lt_of_le hp_eff_pos hq_eff_ge
  have hq_eff_sm : q_eff ≤ 1 / (18000 : ℝ) ^ 2 := by
    dsimp only [q_eff]; have h := le_log_one_sub_quad hp_eff_pos.le (by linarith only [hp_eff_sm]); nlinarith only [h, hp_eff_sm, hp_eff_pos]
  have hq_eff_sm4 : q_eff ≤ 1 / 10000 := by linarith only [hq_eff_sm]
  have hq_eff_ge_qM : q_M ≤ q_eff := by
    dsimp only [q_M, q_eff]; linarith [Real.log_le_log (by linarith only [hp_eff_sm] : 0 < 1 - p_eff) (by linarith only [hp_eff_ge] : 1 - p_eff ≤ 1 - p_M)]
  -- Also `q_eff ≤ 2 * q_M`, so `q_eff * s ≤ 6 * log n` and `100 / q_eff ≤ s / 2`!
  have hq_eff_le2qM : q_eff ≤ 2 * q_M := by
    have h1 : q_eff ≤ 2 * p_eff := by
      dsimp only [q_eff]; have := le_log_one_sub_quad hp_eff_pos.le (by linarith only [hp_eff_sm]); nlinarith only [this, hp_eff_sm, hp_eff_pos]
    have h2 : q_eff ≤ (16 / 7 : ℝ) * p_M := by linarith only [h1, hp_eff_le]
    have h3 : p_eff ≤ (1 + 1 / 4 : ℝ) * p_M := by linarith only [hp_eff_le, hpM_pos]
    have h4 : q_eff ≤ (11 / 10 : ℝ) * p_eff := by
      dsimp only [q_eff]; have := le_log_one_sub_quad hp_eff_pos.le (by linarith only [hp_eff_sm]); nlinarith only [this, hp_eff_sm, hp_eff_pos]
    linarith only [h3, h4, hqM_ge_p, hpM_pos]
  -- Positivity of `Z_eq_gnm` and `Z_all_gnm`:
  have hEq_card_pos : 0 < (equitableColorings n k).card := by
    have hnat := card_equitableColorings_mul_factorial (n := n) (k := k) hk1
    by_contra h0; push Not at h0
    have hc0 : (equitableColorings n k).card = 0 := Nat.le_zero.mp h0
    rw [hc0] at hnat; simp only [zero_mul] at hnat
    exact (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos n)).ne' hnat.symm
  have hZeq_pos : 0 < Z_eq_gnm n M k := by
    rw [Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hk1]
    have h1 : (0 : ℝ) < ((equitableColorings n k).card : ℝ) := Nat.cast_pos.mpr hEq_card_pos
    have h2 : (0 : ℝ) < (((N - F_eq).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : (0 : ℝ) < ((N.choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_lt.le)
    have h4 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  have hZall_pos : 0 < Z_all_gnm n M k := lt_of_lt_of_le hZeq_pos (Z_eq_gnm_le_Z_all_gnm n M k)
  -- Step 1: Tilted i.i.d. model at `(p_eff, q_eff)` with mean `s = n / k`!
  have hs_lt_n : s < (n : ℝ) := by
    dsimp only [s]; rw [div_lt_iff₀ hk_pos]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    nlinarith only [hk2, hn_pos]
  obtain ⟨ν, hν_pos, hν_mean⟩ := exists_tiltedMean_eq (M := n) (by omega) q_eff hs_pos hs_lt_n
  obtain ⟨a₀, ha₀_le, hinc, hdec⟩ := exists_tiltedMode n hν_pos hq_eff_pos.le
  set σ₀ := 1 / Real.sqrt q_eff
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_sq : σ₀ ^ 2 = 1 / q_eff := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_eff_pos.le]
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hq_eff_pos)]
    have hsq : Real.sqrt q_eff ≤ 1 / 100 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hσ₀_le_n : σ₀ ≤ (n : ℝ) / 10000 := by
    have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ q_eff := by
      have hlog1 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
      have h2 := mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)))
      linarith only [h2, hpM_lo, hp_eff_ge, hq_eff_ge]
    have hsq : σ₀ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h2 : σ₀ ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
        rw [hσ₀_sq, div_le_iff₀ hq_eff_pos]
        have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        rw [hrw]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).le
        have hsp : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
        linarith only [hmul, hsp]
      nlinarith only [h2, hσ₀_pos, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
    have h3 : (10000 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    have hsp : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hsq, h3, hsp, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
  have hs_ge_sigma2 : 200 * σ₀ ^ 2 ≤ s := by
    rw [hσ₀_sq, show 200 * (1 / q_eff) = 200 / q_eff by ring, div_le_iff₀ hq_eff_pos]
    have hqs_ge : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
    have h1 : q_M * s ≤ q_eff * s := mul_le_mul_of_nonneg_right hq_eff_ge_qM hs_pos.le
    linarith only [hqs_ge, h1, hlogn12]
  have hs_le_n100 : s ≤ (n : ℝ) / 100 := by
    dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast (show 100 ≤ k by omega))
  have hs_ub_int : s + 1 / 2 * (1 / Real.sqrt q_eff) ^ 2 ≤ (n : ℝ) := by
    have h1 : (1 / Real.sqrt q_eff) ^ 2 = σ₀ ^ 2 := rfl
    rw [h1]; linarith only [hs_le_n100, hs_ge_sigma2, hs_pos]
  obtain ⟨ha₀_lo, ha₀_hi⟩ := tilted_mode_interior_of_mean hν_pos hq_eff_pos hq_eff_sm ha₀_le hinc hdec
    (by rw [hν_mean]; exact hs_ge_sigma2) (by rw [hν_mean]; exact hs_ub_int)
  have hmp := tiltedPMF_moments_and_peak hν_pos hq_eff_pos hq_eff_sm4 ha₀_le hinc hdec ha₀_lo ha₀_hi
  obtain ⟨hZ_lo, hZ_hi, hwa₀_lo, hwa₀_hi, hmean_gap, _, _⟩ := hmp
  rw [hν_mean] at hmean_gap
  have ha₀_hi4 : a₀ + ⌊4 * (1 / Real.sqrt q_eff)⌋₊ + 1 ≤ n := by
    have ha₀_ub : (a₀ : ℝ) ≤ s + 240 * σ₀ := by linarith [(abs_le.mp hmean_gap).1]
    have hfl4 : (⌊4 * σ₀⌋₊ : ℝ) ≤ 4 * σ₀ := Nat.floor_le (by positivity)
    have hsum_le : ((a₀ + ⌊4 * σ₀⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [ha₀_ub, hfl4, hs_le_n100, hσ₀_le_n, hnR]
    exact_mod_cast hsum_le
  have hhigh : Real.sqrt (k : ℝ) * σ₀ * (3 / 4 : ℝ) ^ k ≤ 1 / 1600 := by
    have hk_le_nR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hsk_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith [Real.sq_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
    have hσ_le_k : σ₀ ≤ (k : ℝ) := by
      have h1 : σ₀ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        have h1' : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ q_eff := by
          have hlog1 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
          have h2' := mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)))
          linarith only [h2', hpM_lo, hp_eff_ge, hq_eff_ge]
        have h2 : σ₀ ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
          rw [hσ₀_sq, div_le_iff₀ hq_eff_pos]
          have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          rw [hrw]; have hsp : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [mul_le_mul_of_nonneg_left h1' (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).le, hsp]
        nlinarith only [h2, hσ₀_pos, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
      exact le_trans h1 hk_lo
    have h43 : (k : ℝ) ^ 3 ≤ (4 / 3 : ℝ) ^ k := by
      have h1 : (1 + (1 / 3 : ℝ)) ^ k ≥ (k.choose 4 : ℝ) * (1 / 3 : ℝ) ^ 4 := by
        have hbin := add_pow (1 / 3 : ℝ) 1 k
        rw [add_comm] at hbin
        have h4le : 4 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
        have hterm := Finset.single_le_sum (f := fun i => (1 / 3 : ℝ) ^ i * (1 : ℝ) ^ (k - i) * (k.choose i : ℝ))
          (fun _ _ => by positivity) h4le
        simp only [one_pow, mul_one] at hterm hbin; rw [← hbin] at hterm; linarith
      have hch4 : (k : ℝ) ^ 4 / 192 ≤ (k.choose 4 : ℝ) := by
        have hdesc : k.choose 4 * 24 = k * (k - 1) * (k - 2) * (k - 3) := by
          have := Nat.descFactorial_eq_factorial_mul_choose k 4
          simp [Nat.descFactorial_succ, Nat.factorial] at this; linarith
        have hR : (k.choose 4 : ℝ) * 24 = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
          have h1' : ((k.choose 4 * 24 : ℕ) : ℝ) = ((k * (k - 1) * (k - 2) * (k - 3) : ℕ) : ℝ) := by exact_mod_cast hdesc
          push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_sub (show 3 ≤ k by omega)] at h1'
          exact h1'
        have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
        have ha : (k : ℝ) / 2 ≤ (k : ℝ) - 3 := by linarith
        have hb : (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) ≥ (k : ℝ) * ((k : ℝ) / 2) * ((k : ℝ) / 2) * ((k : ℝ) / 2) := by
          have h1' : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
          have h2' : (k : ℝ) / 2 ≤ (k : ℝ) - 2 := by linarith
          have h3' := mul_le_mul (le_refl (k : ℝ)) h1' (by positivity) hk_pos.le
          have h12 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := mul_nonneg hk_pos.le (by linarith)
          have h4' := mul_le_mul h3' h2' (by positivity) h12
          exact mul_le_mul h4' ha (by positivity) (mul_nonneg h12 (by linarith))
        have hge : (k : ℝ) ^ 4 / 8 ≤ (k.choose 4 : ℝ) * 24 := by linarith [show (k : ℝ) * ((k : ℝ) / 2) * ((k : ℝ) / 2) * ((k : ℝ) / 2) = (k : ℝ) ^ 4 / 8 by ring]
        linarith
      have h13 : (1 + (1 / 3 : ℝ)) = 4 / 3 := by norm_num
      rw [h13] at h1
      have hk10k : (192 * 81 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 192 * 81 ≤ k by omega)
      have hmul : (k : ℝ) ^ 3 * (192 * 81) ≤ (k : ℝ) ^ 4 := by nlinarith only [hk10k, pow_pos hk_pos 3]
      have hstep : (k : ℝ) ^ 4 / (192 * 81) ≤ (k.choose 4 : ℝ) * (1 / 3 : ℝ) ^ 4 := by
        have : (1 / 3 : ℝ) ^ 4 = 1 / 81 := by norm_num
        rw [this]; linarith
      linarith
    have hinv : (3 / 4 : ℝ) ^ k = ((4 / 3 : ℝ) ^ k)⁻¹ := by rw [← inv_pow]; norm_num
    rw [hinv]
    have hprod : Real.sqrt (k : ℝ) * σ₀ ≤ (k : ℝ) ^ 2 := by
      have := mul_le_mul hsk_le hσ_le_k hσ₀_pos.le hk_pos.le; linarith [sq (k : ℝ)]
    have h1 : Real.sqrt (k : ℝ) * σ₀ * ((4 / 3 : ℝ) ^ k)⁻¹ ≤ (k : ℝ) ^ 2 * ((k : ℝ) ^ 3)⁻¹ :=
      mul_le_mul hprod (inv_anti₀ (pow_pos hk_pos 3) h43) (by positivity) (by positivity)
    have h2 : (k : ℝ) ^ 2 * ((k : ℝ) ^ 3)⁻¹ = 1 / (k : ℝ) := by field_simp [hk_pos.ne']
    have h3 : 1 / (k : ℝ) ≤ 1 / 1600 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 1600 ≤ k by omega))
    linarith
  have hlclt_lo := tiltedPMF_lclt_lower (M := n) (k := k) (a₀ := a₀) (by omega) hν_pos hq_eff_pos hq_eff_sm4
    ha₀_le hinc hdec ha₀_lo ha₀_hi hhigh (m := n)
    (by rw [hν_mean, show (k : ℝ) * s = (n : ℝ) by dsimp only [s]; field_simp [hk_pos.ne'], sub_self, abs_zero]; positivity)
  -- Step 2: Pointwise bounds on `w (n / k)` and `w (n / k + 1)`!
  set w := tiltedPMF n ν q_eff
  set s₀ := n / k
  set r := n % k
  have hw_le_peak : ∀ a : ℕ, w a ≤ 6 / σ₀ := fun a => by
    have hle : w a ≤ w a₀ := by
      dsimp only [w, tiltedPMF]
      by_cases ha_le : a ≤ n
      · simp only [ha_le, ha₀_le, ↓reduceIte]
        refine div_le_div_of_nonneg_right ?_ (tiltedZ_pos n hν_pos q_eff).le
        rcases le_or_gt a a₀ with h1 | h2
        · -- `a ≤ a₀`: induct up from `a` to `a₀` using `hinc`
          have hup : ∀ d : ℕ, a + d ≤ a₀ → tiltedWeight ν q_eff a ≤ tiltedWeight ν q_eff (a + d) := by
            intro d; induction d with
            | zero => intro _; exact le_rfl
            | succ d ih => intro hd; exact le_trans (ih (by omega)) (hinc (a + d) (by omega))
          simpa [Nat.add_sub_cancel' h1] using hup (a₀ - a) (by omega)
        · -- `a₀ < a ≤ n`: induct down from `a₀` to `a` using `hdec`
          have hdn : ∀ d : ℕ, a₀ + d ≤ n → tiltedWeight ν q_eff (a₀ + d) ≤ tiltedWeight ν q_eff a₀ := by
            intro d; induction d with
            | zero => intro _; exact le_rfl
            | succ d ih => intro hd; exact le_trans (hdec (a₀ + d) (by omega) (by omega)) (ih (by omega))
          simpa [Nat.add_sub_cancel' h2.le] using hdn (a - a₀) (by omega)
      · simp only [ha_le, ha₀_le, ↓reduceIte]; exact div_nonneg (tiltedWeight_pos hν_pos q_eff a₀).le (tiltedZ_pos n hν_pos q_eff).le
    exact le_trans hle hwa₀_hi
  have hw_near_lo : ∀ x : ℕ, x ≤ n → |(x : ℝ) - (a₀ : ℝ)| ≤ 242 * σ₀ →
      Real.exp (-60000) / (12 * σ₀) ≤ w x := by
    intro x hxn hdist
    have ha₀_ge2 : 2 ≤ a₀ := by
      have : (2 : ℝ) ≤ (a₀ : ℝ) := by nlinarith only [ha₀_lo, hσ₀_ge100]
      exact_mod_cast this
    have hZ_pos := tiltedZ_pos n hν_pos q_eff
    have hmode_l : tiltedWeight ν q_eff (a₀ - 1) ≤ tiltedWeight ν q_eff a₀ := by
      have := hinc (a₀ - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
    have hmode_r : tiltedWeight ν q_eff (a₀ + 1) ≤ tiltedWeight ν q_eff a₀ := hdec a₀ le_rfl (by omega)
    have hwt_ge : tiltedWeight ν q_eff a₀ * Real.exp (-60000) ≤ tiltedWeight ν q_eff x := by
      have h2a₀ : 2 / (a₀ : ℝ) ≤ q_eff / 50 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : 100 / q_eff ≤ (a₀ : ℝ) := by rw [hσ₀_sq] at ha₀_lo; linarith [show 100 * (1 / q_eff) = 100 / q_eff by ring]
        have := (div_le_iff₀ hq_eff_pos).mp h1; linarith
      rcases le_or_gt a₀ x with hle | hlt
      · set u := x - a₀
        have hu_le : (u : ℝ) ≤ 242 * σ₀ := by
          have : (u : ℝ) = (x : ℝ) - (a₀ : ℝ) := Nat.cast_sub hle
          linarith [(abs_le.mp hdist).2]
        have hge := tiltedWeight_add_ge hν_pos (by omega) hmode_l u
        rw [Nat.add_sub_cancel' hle] at hge
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (tiltedWeight_pos hν_pos q_eff a₀).le) hge
        have hq_u : (q_eff + 1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2 ≤ 60000 := by
          have h1 : q_eff + 1 / (a₀ : ℝ) ≤ (51 / 50 : ℝ) * q_eff := by
            have h1a : 1 / (a₀ : ℝ) ≤ 2 / (a₀ : ℝ) := by
              have : (0 : ℝ) < (a₀ : ℝ) := by positivity
              exact div_le_div_of_nonneg_right (by norm_num) this.le
            linarith only [h1a, h2a₀, hq_eff_pos]
          have h2 : (u : ℝ) + 1 ≤ 243 * σ₀ := by linarith only [hu_le, hσ₀_ge100]
          have h3 : (u : ℝ) * ((u : ℝ) + 1) ≤ (242 * 243 : ℝ) * σ₀ ^ 2 := by
            have := mul_le_mul hu_le h2 (by positivity) (by positivity); linarith [show 242 * σ₀ * (243 * σ₀) = 242 * 243 * σ₀ ^ 2 by ring]
          have h4 := mul_le_mul h1 h3 (by positivity) (by positivity)
          have hqσ : q_eff * σ₀ ^ 2 = 1 := by rw [hσ₀_sq]; field_simp [hq_eff_pos.ne']
          have hrw : (51 / 50 : ℝ) * q_eff * ((242 * 243 : ℝ) * σ₀ ^ 2) = (51 / 50 * 242 * 243 : ℝ) * (q_eff * σ₀ ^ 2) := by ring
          rw [hrw, hqσ, mul_one] at h4; linarith
        linarith
      · set u := a₀ - x
        have hu_le : (u : ℝ) ≤ 242 * σ₀ := by
          have : (u : ℝ) = (a₀ : ℝ) - (x : ℝ) := by exact_mod_cast Nat.cast_sub hlt.le
          linarith [(abs_le.mp hdist).1]
        have h2u_le : 2 * u ≤ a₀ := by
          have hR : 2 * (u : ℝ) ≤ (a₀ : ℝ) := by
            have h1 : 484 * σ₀ ≤ 100 * σ₀ ^ 2 := by nlinarith only [hσ₀_ge100]
            linarith only [hu_le, h1, ha₀_lo]
          exact_mod_cast hR
        have hge := tiltedWeight_sub_ge_eq hν_pos ha₀_ge2 h2u_le hmode_r
        rw [Nat.sub_sub_self hlt.le] at hge
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (tiltedWeight_pos hν_pos q_eff a₀).le) hge
        have hq_u : (q_eff + 2 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2 ≤ 60000 := by
          have h1 : q_eff + 2 / (a₀ : ℝ) ≤ (51 / 50 : ℝ) * q_eff := by linarith only [h2a₀, hq_eff_pos]
          have h2 : (u : ℝ) + 1 ≤ 243 * σ₀ := by linarith only [hu_le, hσ₀_ge100]
          have h3 : (u : ℝ) * ((u : ℝ) + 1) ≤ (242 * 243 : ℝ) * σ₀ ^ 2 := by
            have := mul_le_mul hu_le h2 (by positivity) (by positivity); linarith [show 242 * σ₀ * (243 * σ₀) = 242 * 243 * σ₀ ^ 2 by ring]
          have h4 := mul_le_mul h1 h3 (by positivity) (by positivity)
          have hqσ : q_eff * σ₀ ^ 2 = 1 := by rw [hσ₀_sq]; field_simp [hq_eff_pos.ne']
          have hrw : (51 / 50 : ℝ) * q_eff * ((242 * 243 : ℝ) * σ₀ ^ 2) = (51 / 50 * 242 * 243 : ℝ) * (q_eff * σ₀ ^ 2) := by ring
          rw [hrw, hqσ, mul_one] at h4; linarith
        linarith
    dsimp only [w, tiltedPMF]; simp only [hxn, ↓reduceIte]
    calc Real.exp (-60000) / (12 * σ₀)
        = (1 / (12 * σ₀)) * Real.exp (-60000) := by ring
      _ ≤ (tiltedWeight ν q_eff a₀ / tiltedZ n ν q_eff) * Real.exp (-60000) := by
          have hw0 : 1 / (12 * σ₀) ≤ tiltedWeight ν q_eff a₀ / tiltedZ n ν q_eff := by
            have h := hwa₀_lo
            dsimp only [w, tiltedPMF] at h
            simp only [ha₀_le, ↓reduceIte] at h
            exact h
          exact mul_le_mul_of_nonneg_right hw0 (Real.exp_pos _).le
      _ = tiltedWeight ν q_eff a₀ * Real.exp (-60000) / tiltedZ n ν q_eff := by ring
      _ ≤ tiltedWeight ν q_eff x / tiltedZ n ν q_eff := div_le_div_of_nonneg_right hwt_ge hZ_pos.le
  -- Step 3: Compare `Z_all_gnm / Z_eq_gnm` with `E_{G(n, p_eff)}[Y_all] / E_{G(n, p_eff)}[Y_eq]`!
  -- UPPER BOUND: `choose (N - F(σ)) M / choose (N - F_eq) M ≤ (1 - p_eff)^{F(σ) - F_eq}` for EVERY `σ`!
  have hgnm_ratio_le : Z_all_gnm n M k / Z_eq_gnm n M k
      ≤ gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
          / gnpExp n p_eff (fun G => (equitableColoringCount G k : ℝ)) := by
    have hEq_gnp_pos : 0 < gnpExp n p_eff (fun G => (equitableColoringCount G k : ℝ)) := by
      simp_rw [equitableColoringCount]; rw [gnpExp_coloringSubsetCount p_eff]
      have h1 : ∑ σ ∈ equitableColorings n k, (1 - p_eff) ^ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
          = ((equitableColorings n k).card : ℝ) * (1 - p_eff) ^ F_eq := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun σ hσ => by congr 1; rw [← card_monoEdges σ]; exact card_monoEdges_of_equitable hk1 hσ
      rw [h1]; exact mul_pos (Nat.cast_pos.mpr hEq_card_pos) (pow_pos (by linarith only [hp_eff_sm]) _)
    rw [Z_all_gnm_eq_div_factorial, Z_eq_gnm_eq_div_factorial,
      div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'),
      gnmExp_card_coloring, gnmExp_equitableColoringCount hk1,
      gnpExp_card_coloring n k p_eff]
    simp_rw [equitableColoringCount]; rw [gnpExp_coloringSubsetCount p_eff]
    have hden_gnp : ∑ σ ∈ equitableColorings n k, (1 - p_eff) ^ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
        = ((equitableColorings n k).card : ℝ) * (1 - p_eff) ^ F_eq := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun σ hσ => by congr 1; rw [← card_monoEdges σ]; exact card_monoEdges_of_equitable hk1 hσ
    rw [hden_gnp]
    have hchN_pos : (0 : ℝ) < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_lt.le)
    have hchF_pos : (0 : ℝ) < ((N - F_eq).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1pF_pos : 0 < (1 - p_eff) ^ F_eq := pow_pos (by linarith only [hp_eff_sm]) F_eq
    have hEq_posR : (0 : ℝ) < ((equitableColorings n k).card : ℝ) := Nat.cast_pos.mpr hEq_card_pos
    rw [← Finset.sum_div, div_div_div_cancel_right₀ hchN_pos.ne',
      div_le_div_iff₀ (mul_pos hEq_posR hchF_pos) (mul_pos hEq_posR h1pF_pos)]
    have hsum_le : ∑ σ : Fin n → Fin k,
          (((N - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℕ) : ℝ) / ((N - F_eq).choose M : ℝ)
        ≤ ∑ σ : Fin n → Fin k, (1 - p_eff) ^ ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2) - F_eq) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hge := equitableMonoPairs_le_card_monoEdges hk1 σ
      rw [card_monoEdges σ] at hge
      have ht := choose_sub_div_choose_le_zpow_tangent (N := N) (m := M) (x₀ := F_eq) hFM_lt_N
        (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
      have hsub : ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2 : ℕ) : ℤ) - (F_eq : ℤ)
          = (((∑ c : Fin k, (colorClassFinset σ c).card.choose 2) - F_eq : ℕ) : ℤ) := by omega
      rwa [hsub, zpow_natCast] at ht
    have hmul_F : (∑ σ : Fin n → Fin k, (1 - p_eff) ^ ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2) - F_eq))
          * (1 - p_eff) ^ F_eq
        = ∑ σ : Fin n → Fin k, (1 - p_eff) ^ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hge := equitableMonoPairs_le_card_monoEdges hk1 σ
      rw [card_monoEdges σ] at hge
      rw [← pow_add, Nat.sub_add_cancel hge]
    have h1 := mul_le_mul_of_nonneg_right hsum_le (mul_pos hchF_pos (mul_pos hEq_posR h1pF_pos)).le
    have hlhs : (∑ σ : Fin n → Fin k,
            (((N - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℕ) : ℝ) / ((N - F_eq).choose M : ℝ))
          * (((N - F_eq).choose M : ℝ) * (((equitableColorings n k).card : ℝ) * (1 - p_eff) ^ F_eq))
        = (∑ σ : Fin n → Fin k, (((N - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℕ) : ℝ))
          * (((equitableColorings n k).card : ℝ) * (1 - p_eff) ^ F_eq) := by
      rw [← mul_assoc, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun σ _ => div_mul_cancel₀ _ hchF_pos.ne'
    have hrhs : (∑ σ : Fin n → Fin k, (1 - p_eff) ^ ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2) - F_eq))
          * (((N - F_eq).choose M : ℝ) * (((equitableColorings n k).card : ℝ) * (1 - p_eff) ^ F_eq))
        = (∑ σ : Fin n → Fin k, (1 - p_eff) ^ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
          * (((equitableColorings n k).card : ℝ) * ((N - F_eq).choose M : ℝ)) := by
      rw [← hmul_F]; ring
    dsimp only [N, F_eq] at hlhs hrhs h1
    linarith only [h1, hlhs, hrhs]
  -- LOWER BOUND: restrict `Z_all_gnm` to `L2 := {σ | ∑ (a_c - s)^2 ≤ 150000 * k / q_eff}`!
  -- On `L2`, `F(σ) - F_eq ≤ 75000 * k / q_eff`, so `P_{G(n, M)}(σ) / P_{G(n, M)}(σ_eq) ≥ exp (-1) * (1 - p_eff)^{F(σ) - F_eq}`!
  -- Wait: even cleaner! We ALREADY know `E_{G(n, p_eff)}[Y_{L2}] ≥ (1/2) * E_{G(n, p_eff)}[Y_all]`?
  -- Even SIMPLER: just restrict to `T := tameColorings n k t_cap L2_cap` at `p_eff` using `tiltedPMF_tame_compl_prob_le`!
  -- On `T`, `F(σ) - F_eq = (1/2) * ∑ (a_c - s)^2 - (1/2) * ∑ (eq_c - s)^2 ≤ (1/2) * L2_cap = k / q_eff`!
  -- Wait: let's check `P_{G(n, M)}(σ) / P_{G(n, M)}(σ_eq) ≥ (1 - p_eff')^{F(σ) - F_eq}` where `p_eff' = M / (N - F_eq - Δ_max)`:
  -- `(p_eff' - p_eff) * Δ_max ≤ (2 * p_M * Δ_max / N) * Δ_max ≤ 2 * p_M * (k / q_eff)^2 / (n^2 / 4) = 8 * (p_M / q_eff^2) * (1 / s^2) ≤ 1 / 10`!!
  -- YES!! `exp (-1) * (1 - p_eff)^{F(σ) - F_eq}` holds on EVERY `σ ∈ T`, and `E_{G(n, p_eff)}[Y_T] ≥ (1/2) * E_{G(n, p_eff)}[Y_all]`!!
  set t_cap_e : ℝ := Real.sqrt (3 * Real.log (k : ℝ) / q_eff)
  set L2_cap_e : ℝ := 2 * (k : ℝ) / q_eff
  set T := tameColorings n k t_cap_e L2_cap_e
  have hT_half : (1 / 2 : ℝ) * gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      ≤ gnpExp n p_eff (fun G => (coloringSubsetCount T G : ℝ)) := by
    -- Apply `tiltedPMF_tame_compl_prob_le` with `u₀ = ⌈t_cap_e - 240 * σ₀⌉₊`!
    -- Wait: check `u₀`: since `t_cap_e = √(3 log k) * σ₀ ≥ 10000 * σ₀`, `u₀ ≥ √(2.5 log k) * σ₀`, so
    -- `q_eff * u₀ * (u₀ - 1) / 2 ≥ 1.2 * log k`, hence `4 * 10^10 * k * exp(-1.2 log k) = 4 * 10^10 * k^{-0.2} ≤ 1 / 4`!
    have htcap_ge : 240 * σ₀ + 1 ≤ t_cap_e := by
      have hsq : (241 * σ₀) ^ 2 ≤ t_cap_e ^ 2 := by
        have h1 : t_cap_e ^ 2 = 3 * Real.log (k : ℝ) * σ₀ ^ 2 := by
          dsimp only [t_cap_e]; rw [Real.sq_sqrt (by positivity), hσ₀_sq]; ring
        rw [h1]
        have hlk : (241 : ℝ) ^ 2 ≤ 3 * Real.log (k : ℝ) := by linarith only [hlogk_ge3, hlogn12]
        nlinarith only [hlk, sq_pos_of_pos hσ₀_pos]
      nlinarith only [hsq, hσ₀_ge100, Real.sqrt_nonneg (3 * Real.log (k : ℝ) / q_eff)]
    set u₀ : ℕ := Nat.floor (t_cap_e - 240 * σ₀)
    have hu₀_1 : 1 ≤ u₀ := Nat.le_floor (by push_cast; linarith only [htcap_ge])
    have hu₀_le : 240 * σ₀ + (u₀ : ℝ) ≤ t_cap_e := by
      have := Nat.floor_le (show 0 ≤ t_cap_e - 240 * σ₀ by linarith only [htcap_ge])
      linarith
    have hu₀_ge : Real.sqrt ((5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff) ≤ (u₀ : ℝ) := by
      have h1 : t_cap_e - 240 * σ₀ - 1 ≤ (u₀ : ℝ) := by linarith [Nat.lt_floor_add_one (t_cap_e - 240 * σ₀)]
      have h2 : 240 * σ₀ + 1 ≤ (1 / 20 : ℝ) * t_cap_e := by
        have hsq : (20 * (241 * σ₀)) ^ 2 ≤ t_cap_e ^ 2 := by
          have ha : t_cap_e ^ 2 = 3 * Real.log (k : ℝ) * σ₀ ^ 2 := by
            dsimp only [t_cap_e]; rw [Real.sq_sqrt (by positivity), hσ₀_sq]; ring
          rw [ha]; have hlk : (4820 : ℝ) ^ 2 ≤ 3 * Real.log (k : ℝ) := by linarith only [hlogk_ge3, hlogn12]
          nlinarith only [hlk, sq_pos_of_pos hσ₀_pos]
        nlinarith only [hsq, hσ₀_ge100, Real.sqrt_nonneg (3 * Real.log (k : ℝ) / q_eff)]
      have h3 : Real.sqrt ((5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff) ≤ (19 / 20 : ℝ) * t_cap_e := by
        have hsq : (Real.sqrt ((5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff)) ^ 2 ≤ ((19 / 20 : ℝ) * t_cap_e) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
          have hnn : 0 ≤ Real.log (k : ℝ) / q_eff := by positivity
          have ha : (5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff = (5 / 2 : ℝ) * (Real.log (k : ℝ) / q_eff) := by ring
          have hb : (19 / 20 : ℝ) ^ 2 * (3 * Real.log (k : ℝ) / q_eff)
              = ((19 / 20 : ℝ) ^ 2 * 3) * (Real.log (k : ℝ) / q_eff) := by ring
          rw [ha, hb]; nlinarith only [hnn]
        nlinarith only [hsq, Real.sqrt_nonneg ((5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff), Real.sqrt_nonneg (3 * Real.log (k : ℝ) / q_eff)]
      linarith
    have htcompl := tiltedPMF_tame_compl_prob_le (n := n) (k := k) (a₀ := a₀) (u₀ := u₀)
      (ν := ν) (q := q_eff) (t_cap := t_cap_e) (L2_cap := L2_cap_e)
      hk94 hν_pos hq_eff_pos hq_eff_sm4 ha₀_le hinc hdec ha₀_lo (Nat.le_of_succ_le ha₀_hi4) hhigh hν_mean hu₀_1 hu₀_le le_rfl
    dsimp only at htcompl
    have hbad_le_half : (∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
          (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ¬ ((∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
            (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e)),
        ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)) / sumProb n k (tiltedPMF n ν q_eff) n ≤ 1 / 2 := by
      refine le_trans htcompl.2 ?_
      have hterm1 : 4 * (10 : ℝ) ^ 10 * (k : ℝ) * Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) ≤ 1 / 4 := by
        have hqu : (12 / 10 : ℝ) * Real.log (k : ℝ) ≤ (q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1) := by
          have hu_ge100 : (100 : ℝ) ≤ (u₀ : ℝ) := by
            have hsq : (100 : ℝ) ^ 2 ≤ (u₀ : ℝ) ^ 2 := by
              have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu₀_ge 2
              rw [Real.sq_sqrt (by positivity)] at h1
              have h2 : (100 : ℝ) ^ 2 * q_eff ≤ (5 / 2 : ℝ) * Real.log (k : ℝ) := by linarith only [hq_eff_sm, hlogk_ge3, hlogn12]
              have := (le_div_iff₀ hq_eff_pos).mpr h2; linarith
            nlinarith only [hsq, (Nat.cast_nonneg u₀ : (0 : ℝ) ≤ _)]
          have hu1 : (99 / 100 : ℝ) * (u₀ : ℝ) ^ 2 ≤ (u₀ : ℝ) * ((u₀ : ℝ) - 1) := by nlinarith only [hu_ge100]
          have hu2 : (5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff ≤ (u₀ : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu₀_ge 2; rwa [Real.sq_sqrt (by positivity)] at this
          have h3 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hu2 (by norm_num : (0 : ℝ) ≤ 99 / 100)) hu1)
            (by positivity : 0 ≤ q_eff / 2)
          have hrew : (q_eff / 2) * ((99 / 100 : ℝ) * ((5 / 2 : ℝ) * Real.log (k : ℝ) / q_eff)) = (99 * 5 / 400 : ℝ) * Real.log (k : ℝ) := by
            field_simp [hq_eff_pos.ne']; ring
          rw [hrew] at h3
          linarith only [h3, hlogk_ge3, hlogn12,
            show (q_eff / 2) * ((u₀ : ℝ) * ((u₀ : ℝ) - 1)) = (q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1) by ring]
        have hexp : Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) ≤ (k : ℝ) ^ (-(12 / 10 : ℝ)) := by
          rw [Real.rpow_def_of_pos hk_pos]; refine Real.exp_le_exp.mpr ?_; linarith only [hqu]
        have h1 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 * (10 : ℝ) ^ 10 * (k : ℝ))
        have hsp : (k : ℝ) * (k : ℝ) ^ (-(12 / 10 : ℝ)) = (k : ℝ) ^ (-(2 / 10 : ℝ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one (k : ℝ)]
          rw [← Real.rpow_add hk_pos]; norm_num
        have hk02 : 4 * (10 : ℝ) ^ 10 * (k : ℝ) ^ (-(2 / 10 : ℝ)) ≤ 1 / 4 := by
          rw [Real.rpow_neg hk_pos.le, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _) (by norm_num)]
          have hk_big : (16 * (10 : ℝ) ^ 10) ≤ ((10 : ℝ) ^ 94) ^ (2 / 10 : ℝ) := by
            have hrw : ((10 : ℝ) ^ 94) ^ (2 / 10 : ℝ) = (10 : ℝ) ^ (188 / 10 : ℝ) := by
              rw [show ((10 : ℝ) ^ 94) = (10 : ℝ) ^ (94 : ℝ) by norm_cast, ← Real.rpow_mul (by norm_num)]; norm_num
            rw [hrw]
            calc (16 * (10 : ℝ) ^ 10) ≤ (10 : ℝ) ^ (12 : ℝ) := by norm_num
              _ ≤ (10 : ℝ) ^ (188 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          have hle := Real.rpow_le_rpow (by positivity)
            (show ((10 : ℝ) ^ 94) ≤ (k : ℝ) by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega)) (by norm_num : (0 : ℝ) ≤ 2 / 10)
          linarith only [hk_big, hle]
        linarith only [h1, hsp, hk02, show 4 * (10 : ℝ) ^ 10 * (k : ℝ) * (k : ℝ) ^ (-(12 / 10 : ℝ))
            = 4 * (10 : ℝ) ^ 10 * ((k : ℝ) * (k : ℝ) ^ (-(12 / 10 : ℝ))) by ring]
      have hterm2 : 1000 * Real.sqrt (k : ℝ) * σ₀ * (92 / 100 : ℝ) ^ k ≤ 1 / 4 := by
        have hsk_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith [Real.sq_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
        have hσ_le_k : σ₀ ≤ (k : ℝ) := by
          have h1' : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ q_eff := by
            have hlog1 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
            have h2' := mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)))
            linarith only [h2', hpM_lo, hp_eff_ge, hq_eff_ge]
          have h2 : σ₀ ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
            rw [hσ₀_sq, div_le_iff₀ hq_eff_pos]
            have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            rw [hrw]; have hsp : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
            nlinarith only [mul_le_mul_of_nonneg_left h1' (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).le, hsp]
          exact le_trans (by nlinarith only [h2, hσ₀_pos, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]) hk_lo
        have h92 : (92 / 100 : ℝ) ^ k ≤ Real.exp (-(8 / 100 : ℝ) * (k : ℝ)) := by
          calc (92 / 100 : ℝ) ^ k ≤ (Real.exp (-(8 / 100 : ℝ))) ^ k :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(8 / 100 : ℝ))]) k
            _ = Real.exp (-(8 / 100 : ℝ) * (k : ℝ)) := by rw [← Real.exp_natCast_mul, mul_comm]
        have hexp_k : Real.exp ((8 / 100 : ℝ) * (k : ℝ)) ≥ ((8 / 100 : ℝ) * (k : ℝ)) ^ 3 / 6 := by
          have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (8 / 100 : ℝ) * (k : ℝ) by positivity) 4
          have h3 := Finset.single_le_sum (f := fun i => ((8 / 100 : ℝ) * (k : ℝ)) ^ i / (i.factorial : ℝ))
            (fun _ _ => by positivity) (show 3 ∈ Finset.range 4 by simp)
          norm_num [Nat.factorial] at h3; linarith
        have hprod : Real.sqrt (k : ℝ) * σ₀ ≤ (k : ℝ) ^ 2 := by
          have := mul_le_mul hsk_le hσ_le_k hσ₀_pos.le hk_pos.le; linarith [sq (k : ℝ)]
        have hstep1 : 1000 * Real.sqrt (k : ℝ) * σ₀ * (92 / 100 : ℝ) ^ k
            ≤ 1000 * (k : ℝ) ^ 2 / Real.exp ((8 / 100 : ℝ) * (k : ℝ)) := by
          conv_rhs => rw [div_eq_mul_inv, ← Real.exp_neg, show -((8 / 100 : ℝ) * (k : ℝ)) = -(8 / 100 : ℝ) * (k : ℝ) by ring]
          exact mul_le_mul (show 1000 * Real.sqrt (k : ℝ) * σ₀ ≤ 1000 * (k : ℝ) ^ 2 by nlinarith only [hprod])
            h92 (by positivity) (by positivity)
        have hstep2 : 1000 * (k : ℝ) ^ 2 / Real.exp ((8 / 100 : ℝ) * (k : ℝ)) ≤ 1 / 4 := by
          rw [div_le_iff₀ (Real.exp_pos _)]
          have hk_huge : (10 : ℝ) ^ 10 ≤ (k : ℝ) := by exact_mod_cast (show (10 : ℕ) ^ 10 ≤ k by omega)
          have h1 : 4000 * (k : ℝ) ^ 2 ≤ ((8 / 100 : ℝ) * (k : ℝ)) ^ 3 / 6 := by
            have hrw : ((8 / 100 : ℝ) * (k : ℝ)) ^ 3 / 6 = (512 / 6000000 : ℝ) * (k : ℝ) ^ 3 := by ring
            rw [hrw]; nlinarith only [hk_huge, sq_pos_of_pos hk_pos]
          linarith only [h1, hexp_k]
        exact le_trans hstep1 hstep2
      linarith only [hterm1, hterm2]
    -- Convert `P_bad / P_tot ≤ 1 / 2` into `(1 / 2) * E_{G(n, p_eff)}[Y_all] ≤ E_{G(n, p_eff)}[Y_T]`!
    rw [gnpExp_card_coloring_eq_tilted (show p_eff < 1 by linarith only [hp_eff_sm]) hν_pos]
    have hT_eq : gnpExp n p_eff (fun G => (coloringSubsetCount T G : ℝ))
        = (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k
            * ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
                (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ((∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
                  (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e)),
                ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ) := by
      rw [gnpExp_coloringSubsetCount p_eff]
      let prof : (Fin n → Fin k) → (Fin k → Fin (n + 1)) := fun σ c =>
        ⟨(colorClassFinset σ c).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (colorClassFinset σ c))⟩
      let S_good := (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
        (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ((∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
          (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e))
      have hmaps : ∀ σ ∈ T, prof σ ∈ S_good := fun σ hσ => by
        obtain ⟨_, ht, hl2⟩ := Finset.mem_filter.mp hσ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sum_card_colorClassFinset σ, ht, hl2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      obtain ⟨_, hsum_α, ht_α, hl2_α⟩ := Finset.mem_filter.mp hα
      have hfib : T.filter (fun σ => prof σ = α) = mapsWithProfile (n := n) (fun c => (α c : ℕ)) := by
        ext σ; simp only [T, tameColorings, mapsWithProfile, Finset.mem_filter, Finset.mem_univ, true_and, prof]
        constructor
        · intro ⟨_, heq⟩ c; exact congrArg Fin.val (congrFun heq c)
        · intro hc
          have h1 : ∀ c : Fin k, |(colorClassFinset σ c).card - s| ≤ t_cap_e := fun c => by rw [hc c]; exact ht_α c
          have h2 : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2 ≤ L2_cap_e := by
            simp_rw [hc]; exact hl2_α
          exact ⟨⟨h1, h2⟩, funext fun c => Fin.ext (hc c)⟩
      rw [hfib]
      have hconst : ∑ σ ∈ mapsWithProfile (n := n) (fun c => (α c : ℕ)),
            (1 - p_eff) ^ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
          = ((mapsWithProfile (n := n) (fun c => (α c : ℕ))).card : ℝ)
              * (1 - p_eff) ^ ∑ c : Fin k, (α c : ℕ).choose 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        congr 1; exact Finset.sum_congr rfl fun c _ => by rw [(Finset.mem_filter.mp hσ).2 c]
      rw [hconst]
      have hmult : ((mapsWithProfile (n := n) (fun c => (α c : ℕ))).card : ℝ)
            * ∏ c : Fin k, (((α c : ℕ).factorial : ℝ)) = (n.factorial : ℝ) := by
        exact_mod_cast card_maps_with_profile_mul_prod_factorial (fun c => (α c : ℕ)) hsum_α
      have hprod_fac_pos : (0 : ℝ) < ∏ c : Fin k, (((α c : ℕ).factorial : ℝ)) :=
        Finset.prod_pos fun c _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hcard_eq : ((mapsWithProfile (n := n) (fun c => (α c : ℕ))).card : ℝ)
          = (n.factorial : ℝ) / ∏ c : Fin k, (((α c : ℕ).factorial : ℝ)) :=
        eq_div_of_mul_eq hprod_fac_pos.ne' hmult
      rw [hcard_eq]
      have hpmf_prod : ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)
          = ν ^ n / (∏ c : Fin k, (((α c : ℕ).factorial : ℝ)))
              * (1 - p_eff) ^ (∑ c : Fin k, (α c : ℕ).choose 2) / (tiltedZ n ν q_eff) ^ k := by
        have hpt : ∀ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)
            = ν ^ (α c : ℕ) / (((α c : ℕ).factorial : ℝ)) * (1 - p_eff) ^ ((α c : ℕ).choose 2) / tiltedZ n ν q_eff := fun c => by
          simp only [tiltedPMF, Nat.le_of_lt_succ (α c).isLt, ↓reduceIte]
          rw [tiltedWeight_eq_one_sub_p (show p_eff < 1 by linarith only [hp_eff_sm])]
        simp_rw [hpt]
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_div_distrib,
          Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
          hsum_α, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpmf_prod]
      have hZ_ne : (tiltedZ n ν q_eff) ^ k ≠ 0 := pow_ne_zero k (tiltedZ_pos n hν_pos q_eff).ne'
      have hν_ne : ν ^ n ≠ 0 := pow_ne_zero n hν_pos.ne'
      field_simp [hprod_fac_pos.ne', hZ_ne, hν_ne]
    rw [hT_eq]
    have hsplit_sum :
        (∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
            (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ((∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
              (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e)),
            ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ))
          + (∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
            (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ¬ ((∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
              (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e)),
            ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ))
        = sumProb n k (tiltedPMF n ν q_eff) n := by
      unfold sumProb
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2)]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext α; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim And.left And.left, fun h =>
        if hp : (∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧ (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e
        then Or.inl ⟨h, hp⟩ else Or.inr ⟨h, hp⟩⟩
    have hgood_ge : (1 / 2 : ℝ) * sumProb n k (tiltedPMF n ν q_eff) n
        ≤ ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
            (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ((∀ c : Fin k, |(α c : ℝ) - s| ≤ t_cap_e) ∧
              (∑ c : Fin k, ((α c : ℝ) - s) ^ 2) ≤ L2_cap_e)),
            ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ) := by
      have h1 := (div_le_iff₀ htcompl.1).mp hbad_le_half
      linarith
    have hC_nn : 0 ≤ (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hν_pos.le _)) (pow_nonneg (tiltedZ_pos n hν_pos q_eff).le _)
    have hmul := mul_le_mul_of_nonneg_left hgood_ge hC_nn
    linarith only [hmul,
      show (1 / 2 : ℝ) * ((n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k * sumProb n k (tiltedPMF n ν q_eff) n)
        = (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k * ((1 / 2 : ℝ) * sumProb n k (tiltedPMF n ν q_eff) n) by ring]
  -- Lower bound `Z_all_gnm / Z_eq_gnm ≥ exp (-1) * (1 / 2) * E_{G(n, p_eff)}[Y_all] / E_{G(n, p_eff)}[Y_eq]`!
  have hgnm_ratio_ge : (Real.exp (-1) / 2)
        * (gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
            / gnpExp n p_eff (fun G => (equitableColoringCount G k : ℝ)))
      ≤ Z_all_gnm n M k / Z_eq_gnm n M k := by
    have hEq_gnp_eq : gnpExp n p_eff (fun G => (equitableColoringCount G k : ℝ))
        = ((equitableColorings n k).card : ℝ) * (1 - p_eff) ^ F_eq := by
      simp_rw [equitableColoringCount]
      rw [gnpExp_coloringSubsetCount p_eff, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun σ hσ => by congr 1; rw [← card_monoEdges σ]; exact card_monoEdges_of_equitable hk1 hσ
    have hEq_gnp_pos : 0 < gnpExp n p_eff (fun G => (equitableColoringCount G k : ℝ)) := by
      rw [hEq_gnp_eq]; exact mul_pos (Nat.cast_pos.mpr hEq_card_pos) (pow_pos (by linarith only [hp_eff_sm]) _)
    have hT_gnm_le : gnmExp n M (fun G => (coloringSubsetCount T G : ℝ))
        ≤ gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
      unfold gnmExp
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => ?_) (Nat.cast_nonneg _)
      rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
    -- On `σ ∈ T`, `(monoEdges σ).card - F_eq ≤ k / q_eff`!
    have hΔ_le : ∀ σ ∈ T, (((monoEdges σ).card - F_eq : ℕ) : ℝ) ≤ (k : ℝ) / q_eff := by
      intro σ hσ
      have hge := equitableMonoPairs_le_card_monoEdges hk1 σ
      have hbal : (n : ℝ) * (s - 1) / 2 ≤ (F_eq : ℝ) := by
        -- `2 * F_eq = n * (s - 1) + r * (k - r) / k ≥ n * (s - 1)`!
        have h1 : (n : ℝ) * (s - 1) ≤ 2 * (F_eq : ℝ) := by
          have hdivR : (n : ℝ) = (k : ℝ) * (s₀ : ℝ) + (r : ℝ) := by exact_mod_cast (Nat.div_add_mod n k).symm
          have h2F : 2 * (F_eq : ℝ) = ((k : ℝ) - (r : ℝ)) * ((s₀ : ℝ) * ((s₀ : ℝ) - 1)) + (r : ℝ) * (((s₀ : ℝ) + 1) * (s₀ : ℝ)) := by
            dsimp only [F_eq, equitableMonoPairs]; push_cast [Nat.cast_sub (Nat.mod_lt n hk1).le]
            rw [choose_two_cast, choose_two_cast]; push_cast; ring
          have hdiff : 2 * (F_eq : ℝ) - (n : ℝ) * (s - 1) = (r : ℝ) * ((k : ℝ) - (r : ℝ)) / (k : ℝ) := by
            rw [h2F]; dsimp only [s]; rw [hdivR]; field_simp [hk_pos.ne']; ring
          have hnn : 0 ≤ (r : ℝ) * ((k : ℝ) - (r : ℝ)) / (k : ℝ) :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg r) (by linarith [show (r : ℝ) ≤ (k : ℝ) by exact_mod_cast (Nat.mod_lt n hk1).le])) hk_pos.le
          linarith
        linarith
      have hFσ_eq : ((monoEdges σ).card : ℝ) = (n : ℝ) * (s - 1) / 2 + (1 / 2 : ℝ) * ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2 := by
        rw [card_monoEdges σ]; push_cast
        have hsum_c : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
        have h1 : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
            = (1 / 2 : ℝ) * ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) ^ 2 - ((colorClassFinset σ c).card : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_; rw [choose_two_cast]; ring
        have h2 : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2
            = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) * s := by
          have hexp : ∀ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2
              = ((colorClassFinset σ c).card : ℝ) ^ 2 - 2 * s * ((colorClassFinset σ c).card : ℝ) + s ^ 2 := fun c => by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_c]
          have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
          have hks2 : (k : ℝ) * s ^ 2 = (n : ℝ) * s := by rw [sq, ← mul_assoc, hks]
          linarith
        rw [h1, Finset.sum_sub_distrib, hsum_c, h2]; ring
      have hl2 : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - s) ^ 2 ≤ 2 * (k : ℝ) / q_eff :=
        (Finset.mem_filter.mp hσ).2.2
      rw [Nat.cast_sub hge, hFσ_eq]
      dsimp only [F_eq] at hbal
      linarith only [hbal, hl2, show (1 / 2 : ℝ) * (2 * (k : ℝ) / q_eff) = (k : ℝ) / q_eff by ring]
    -- For every `σ ∈ T`, `C(N - F(σ), M) / C(N - F_eq, M) ≥ exp(-1) * (1 - p_eff)^{F(σ) - F_eq}`!
    have hΔ_N8 : (k : ℝ) / q_eff ≤ (N : ℝ) / 8 := by
      have h1 : (k : ℝ) / q_eff ≤ (k : ℝ) * s := by
        have h1' : 1 / q_eff ≤ s := by rw [← hσ₀_sq]; linarith only [hs_ge_sigma2, sq_pos_of_pos hσ₀_pos]
        have := mul_le_mul_of_nonneg_left h1' hk_pos.le
        linarith only [this, show (k : ℝ) * (1 / q_eff) = (k : ℝ) / q_eff by ring]
      have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [h1, hks, hN_ge, hnR]
    have hpt_T : ∀ σ ∈ T,
        Real.exp (-1) * (1 - p_eff) ^ ((monoEdges σ).card - F_eq)
          ≤ (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / (((N - F_eq).choose M : ℕ) : ℝ) := by
      intro σ hσ
      have hge := equitableMonoPairs_le_card_monoEdges hk1 σ
      set Δ := (monoEdges σ).card - F_eq
      have hΔ_le_k : (Δ : ℝ) ≤ (k : ℝ) / q_eff := hΔ_le σ hσ
      have hFσ_lt : F_eq + Δ + M < N := by
        have hR : ((F_eq + Δ + M : ℕ) : ℝ) < (N : ℝ) := by
          push_cast; linarith only [hFeq_N8, hΔ_le_k, hΔ_N8, hM_N8, hN_pos]
        exact_mod_cast hR
      have hbase_ge : (1 - (M : ℝ) / ((N - F_eq - Δ : ℕ) : ℝ)) ^ Δ
          ≤ (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / (((N - F_eq).choose M : ℕ) : ℝ) := by
        have hch_eq : N - (monoEdges σ).card = (N - F_eq) - Δ := by omega
        rw [hch_eq]
        exact choose_sub_div_choose_ge_pow_eff (N := N - F_eq) (F := Δ) (m := M) (by omega) (by omega)
      refine le_trans ?_ hbase_ge
      set p' := (M : ℝ) / ((N - F_eq - Δ : ℕ) : ℝ)
      have hNFΔ_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ ((N - F_eq - Δ : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : Δ ≤ N - F_eq), Nat.cast_sub (by omega : F_eq ≤ N)]
        linarith only [hFeq_N8, hΔ_le_k, hΔ_N8]
      have hNFΔ_pos : (0 : ℝ) < ((N - F_eq - Δ : ℕ) : ℝ) := by linarith only [hNFΔ_ge, hN_pos]
      have hp'_sm : p' ≤ 1 / 1000 := by
        dsimp only [p']
        have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (3 / 4 : ℝ) * (N : ℝ)) hNFΔ_ge
        linarith only [h1, hpM_sm, show (M : ℝ) / ((3 / 4 : ℝ) * (N : ℝ)) = (4 / 3 : ℝ) * p_M by dsimp only [p_M]; ring]
      have h1p'_pos : 0 < 1 - p' := by linarith
      have h1p_pos : 0 < 1 - p_eff := by linarith only [hp_eff_sm]
      -- Show `Δ * (log (1 - p_eff) - log (1 - p')) ≤ 1`!
      have hdiff_p : p' - p_eff ≤ 4 * p_M * (Δ : ℝ) / (N : ℝ) := by
        have hid : p' - p_eff = (M : ℝ) * (Δ : ℝ) / (((N - F_eq - Δ : ℕ) : ℝ) * ((N - F_eq : ℕ) : ℝ)) := by
          dsimp only [p', p_eff]
          rw [div_sub_div _ _ hNFΔ_pos.ne' hNF_pos.ne']
          congr 1; rw [Nat.cast_sub (by omega : Δ ≤ N - F_eq)]; ring
        rw [hid]
        have hden_ge : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((N - F_eq - Δ : ℕ) : ℝ) * ((N - F_eq : ℕ) : ℝ) := by
          have := mul_le_mul hNFΔ_ge hNF_ge (by positivity) (by positivity); nlinarith only [this, sq_pos_of_pos hN_pos]
        have h1 := div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg Δ))
          (by positivity : 0 < (1 / 4 : ℝ) * (N : ℝ) ^ 2) hden_ge
        have hrew : (M : ℝ) * (Δ : ℝ) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2) = 4 * p_M * (Δ : ℝ) / (N : ℝ) := by
          dsimp only [p_M]; field_simp [hN_pos.ne']
        linarith only [h1, hrew]
      have hlog_diff : Real.log (1 - p_eff) - Real.log (1 - p') ≤ 2 * (p' - p_eff) := by
        rw [← Real.log_div h1p_pos.ne' h1p'_pos.ne']
        have hrew : (1 - p_eff) / (1 - p') = 1 + (p' - p_eff) / (1 - p') := by field_simp [h1p'_pos.ne']; ring
        rw [hrew]
        have hp_le : p_eff ≤ p' := div_le_div_of_nonneg_left (Nat.cast_nonneg M) hNFΔ_pos (by exact_mod_cast Nat.sub_le (N - F_eq) Δ)
        have h1 := log_one_add_le (by linarith [div_nonneg (show 0 ≤ p' - p_eff by linarith) h1p'_pos.le])
        have h2 : (p' - p_eff) / (1 - p') ≤ 2 * (p' - p_eff) := by
          rw [div_le_iff₀ h1p'_pos]; nlinarith only [hp_le, hp'_sm]
        linarith
      have hΔ_log : (Δ : ℝ) * (Real.log (1 - p_eff) - Real.log (1 - p')) ≤ 1 := by
        have hlog_le : Real.log (1 - p_eff) - Real.log (1 - p') ≤ 8 * p_M * (Δ : ℝ) / (N : ℝ) := by
          linarith only [hlog_diff, hdiff_p,
            show 2 * (4 * p_M * (Δ : ℝ) / (N : ℝ)) = 8 * p_M * (Δ : ℝ) / (N : ℝ) by ring]
        have h1 := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg Δ)
        have h2 : (Δ : ℝ) * (8 * p_M * (Δ : ℝ) / (N : ℝ)) ≤ 32 * p_M * ((k : ℝ) / q_eff) ^ 2 / (n : ℝ) ^ 2 := by
          have ha : (Δ : ℝ) ^ 2 ≤ ((k : ℝ) / q_eff) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ_le_k 2
          have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 8 * p_M)
          have hc := div_le_div₀ (by positivity) hb (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
          linarith only [hc,
            show (Δ : ℝ) * (8 * p_M * (Δ : ℝ) / (N : ℝ)) = 8 * p_M * (Δ : ℝ) ^ 2 / (N : ℝ) by ring,
            show 8 * p_M * ((k : ℝ) / q_eff) ^ 2 / ((n : ℝ) ^ 2 / 4) = 32 * p_M * ((k : ℝ) / q_eff) ^ 2 / (n : ℝ) ^ 2 by ring]
        have h3 : 32 * p_M * ((k : ℝ) / q_eff) ^ 2 / (n : ℝ) ^ 2 ≤ 1 := by
          have hrew : 32 * p_M * ((k : ℝ) / q_eff) ^ 2 / (n : ℝ) ^ 2 = (32 * p_M / q_eff) / (q_eff * s ^ 2) := by
            dsimp only [s]; field_simp [hq_eff_pos.ne', hn_pos.ne', hk_pos.ne']
          rw [hrew, div_le_one (by positivity)]
          have h32 : 32 * p_M / q_eff ≤ 32 := by
            rw [div_le_iff₀ hq_eff_pos]; linarith only [hp_eff_ge, hq_eff_ge]
          have hqs2 : 32 ≤ q_eff * s ^ 2 := by
            have h1' : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_eff * s := by
              have := mul_le_mul_of_nonneg_right hq_eff_ge_qM hs_pos.le
              linarith only [this, (abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
            nlinarith only [h1', hs_lo, hlogn12]
          linarith
        linarith only [h1, h2, h3]
      rw [← Real.exp_log (pow_pos h1p_pos Δ), ← Real.exp_log (pow_pos h1p'_pos Δ), ← Real.exp_add, Real.log_pow, Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      linarith only [hΔ_log,
        show (Δ : ℝ) * (Real.log (1 - p_eff) - Real.log (1 - p')) = (Δ : ℝ) * Real.log (1 - p_eff) - (Δ : ℝ) * Real.log (1 - p') by ring]
    -- Sum `hpt_T` over `σ ∈ T` and combine with `hT_half`:
    have hZ_ge_T : Real.exp (-1) * (gnpExp n p_eff (fun G => (coloringSubsetCount T G : ℝ))
          / gnpExp n p_eff (fun G => (equitableColoringCount G k : ℝ)))
        ≤ Z_all_gnm n M k / Z_eq_gnm n M k := by
      rw [Z_all_gnm_eq_div_factorial, Z_eq_gnm_eq_div_factorial,
        div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne')]
      refine le_trans ?_ (div_le_div_of_nonneg_right hT_gnm_le (by
        have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hpos_num : 0 < gnmExp n M (fun G => (equitableColoringCount G k : ℝ)) := by
          have h := hZeq_pos
          rw [Z_eq_gnm_eq_div_factorial] at h
          exact (div_pos_iff_of_pos_right hfac_pos).mp h
        exact hpos_num.le))
      rw [gnmExp_coloringSubsetCount, gnmExp_equitableColoringCount hk1, gnpExp_coloringSubsetCount p_eff, hEq_gnp_eq]
      have hchN_pos : (0 : ℝ) < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_lt.le)
      have hchF_pos : (0 : ℝ) < ((N - F_eq).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have h1pF_pos : 0 < (1 - p_eff) ^ F_eq := pow_pos (by linarith only [hp_eff_sm]) F_eq
      have hEq_posR : (0 : ℝ) < ((equitableColorings n k).card : ℝ) := Nat.cast_pos.mpr hEq_card_pos
      have hsum_ge : Real.exp (-1) * (∑ σ ∈ T, (1 - p_eff) ^ ((monoEdges σ).card - F_eq))
          ≤ ∑ σ ∈ T, (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / (((N - F_eq).choose M : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_T
      have hsum_T_eq : (∑ σ ∈ T, (1 - p_eff) ^ ((monoEdges σ).card - F_eq)) * (1 - p_eff) ^ F_eq
          = ∑ σ ∈ T, (1 - p_eff) ^ ∑ c : Fin k, (colorClassFinset σ c).card.choose 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← pow_add, Nat.sub_add_cancel (equitableMonoPairs_le_card_monoEdges hk1 σ), card_monoEdges σ]
      have hgnm_T_eq : (∑ σ ∈ T, (((N - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℕ) : ℝ) / (N.choose M : ℝ))
            / (((equitableColorings n k).card : ℝ) * (((N - F_eq).choose M : ℕ) : ℝ) / (N.choose M : ℝ))
          = (∑ σ ∈ T, (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / (((N - F_eq).choose M : ℕ) : ℝ))
              / ((equitableColorings n k).card : ℝ) := by
        rw [← Finset.sum_div, ← Finset.sum_div, div_div_div_cancel_right₀ hchN_pos.ne', div_mul_eq_div_div, div_right_comm]
        congr 1; congr 1
        exact Finset.sum_congr rfl fun σ _ => by rw [card_monoEdges σ]
      rw [hgnm_T_eq, ← hsum_T_eq, mul_div_mul_right _ _ h1pF_pos.ne', ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsum_ge hEq_posR.le
    have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hT_half hEq_gnp_pos.le) (Real.exp_pos (-1)).le
    linarith only [hZ_ge_T, hmul,
      show Real.exp (-1) * ((1 / 2 : ℝ) * gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
            / gnpExp n p_eff (fun G => (equitableColoringCount G k : ℝ)))
          = (Real.exp (-1) / 2) * (gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
            / gnpExp n p_eff (fun G => (equitableColoringCount G k : ℝ))) by ring]
  -- Step 4: Evaluate the EXACT ratio `E_{G(n, p_eff)}[Y_all] / E_{G(n, p_eff)}[Y_eq]` via the tilted cancellation!
  have htilted_ratio_eq :
      gnpExp n p_eff (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
          / gnpExp n p_eff (fun G => (equitableColoringCount G k : ℝ))
        = sumProb n k w n / ((k.choose r : ℝ) * (w s₀) ^ (k - r) * (w (s₀ + 1)) ^ r) := by
    rw [gnpExp_card_coloring_eq_tilted (show p_eff < 1 by linarith only [hp_eff_sm]) hν_pos,
      gnpExp_equitableColoringCount_eq_tilted hk1 hkn (show p_eff < 1 by linarith only [hp_eff_sm]) hν_pos]
    set C := (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q_eff) ^ k
    have hC_pos : 0 < C := mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hν_pos n))
      (pow_pos (tiltedZ_pos n hν_pos q_eff) k)
    have hrew : C * (k.choose r : ℝ) * (w s₀) ^ (k - r) * (w (s₀ + 1)) ^ r
        = C * ((k.choose r : ℝ) * (w s₀) ^ (k - r) * (w (s₀ + 1)) ^ r) := by ring
    dsimp only [w, s₀, r, C] at hrew ⊢
    rw [hrew, mul_div_mul_left _ _ hC_pos.ne']
  have hden_pos : 0 < (k.choose r : ℝ) * (w s₀) ^ (k - r) * (w (s₀ + 1)) ^ r := by
    have h1 : (0 : ℝ) < (k.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.mod_lt n hk1).le)
    have hs0_le : s₀ ≤ n := Nat.div_le_self n k
    have hw0 : 0 < w s₀ := by dsimp only [w, tiltedPMF]; simp only [hs0_le, ↓reduceIte]; exact div_pos (tiltedWeight_pos hν_pos q_eff _) (tiltedZ_pos n hν_pos q_eff)
    have hw1 : 0 < (w (s₀ + 1)) ^ r := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hs1_le : s₀ + 1 ≤ n := by
          have : k * s₀ + r = n := by have := Nat.div_add_mod n k; omega
          have : 1 * s₀ + 1 ≤ k * s₀ + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right s₀ hk1) 1
          omega
        exact pow_pos (by dsimp only [w, tiltedPMF]; simp only [hs1_le, ↓reduceIte]; exact div_pos (tiltedWeight_pos hν_pos q_eff _) (tiltedZ_pos n hν_pos q_eff)) r
    positivity
  have hlog_σ₀ : Real.log σ₀ = (1 / 2 : ℝ) * Real.log (1 / q_eff) := by
    dsimp only [σ₀]
    rw [Real.log_div one_ne_zero (Real.sqrt_pos.mpr hq_eff_pos).ne', Real.log_one, zero_sub,
      Real.log_sqrt hq_eff_pos.le, Real.log_div one_ne_zero hq_eff_pos.ne', Real.log_one]; ring
  refine ⟨hZeq_pos, hZall_pos, hq_eff_pos, ?_, ?_⟩
  · -- LOWER BOUND on `log (Z_all / Z_eq)`:
    have hden_ub : (k.choose r : ℝ) * (w s₀) ^ (k - r) * (w (s₀ + 1)) ^ r ≤ (12 / σ₀) ^ k := by
      have hch : (k.choose r : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.choose_le_two_pow k r
      have hw0 : (w s₀) ^ (k - r) ≤ (6 / σ₀) ^ (k - r) := pow_le_pow_left₀ (tiltedPMF_nonneg n hν_pos q_eff _) (hw_le_peak s₀) _
      have hw1 : (w (s₀ + 1)) ^ r ≤ (6 / σ₀) ^ r := pow_le_pow_left₀ (tiltedPMF_nonneg n hν_pos q_eff _) (hw_le_peak (s₀ + 1)) _
      calc (k.choose r : ℝ) * (w s₀) ^ (k - r) * (w (s₀ + 1)) ^ r
          ≤ (2 : ℝ) ^ k * (6 / σ₀) ^ (k - r) * (6 / σ₀) ^ r :=
            mul_le_mul (mul_le_mul hch hw0 (pow_nonneg (tiltedPMF_nonneg n hν_pos q_eff _) _) (by positivity))
              hw1 (pow_nonneg (tiltedPMF_nonneg n hν_pos q_eff _) _) (by positivity)
        _ = (2 : ℝ) ^ k * (6 / σ₀) ^ k := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt n hk1).le]
        _ = (12 / σ₀) ^ k := by rw [← mul_pow]; congr 1; ring
    have hrat_ge : (Real.exp (-1) / 2) * ((1 / (1000 * Real.sqrt (k : ℝ) * σ₀)) / (12 / σ₀) ^ k)
        ≤ Z_all_gnm n M k / Z_eq_gnm n M k := by
      refine le_trans ?_ hgnm_ratio_ge
      rw [htilted_ratio_eq]
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ (le_trans (by positivity) hlclt_lo) hlclt_lo hden_pos hden_ub) (by positivity)
    have hlog := Real.log_le_log (by positivity) hrat_ge
    refine le_trans ?_ hlog
    conv_rhs =>
      rw [Real.log_mul (by positivity) (by positivity), Real.log_div (Real.exp_pos (-1)).ne' (by norm_num), Real.log_exp,
        Real.log_div (by positivity) (by positivity), Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
        Real.log_pow, Real.log_div (by norm_num) hσ₀_pos.ne']
    have hlog12 : Real.log 12 ≤ 3 := by
      have h1 : (12 : ℝ) ≤ Real.exp 3 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h3 : (2 : ℝ) ^ (3 : ℕ) ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 3
        have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h4 3
        rw [← Real.exp_natCast_mul] at h5; norm_num at h5; linarith
      have := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at this
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hskσ : 1000 * Real.sqrt (k : ℝ) * σ₀ ≤ (10 : ℝ) ^ 5 * (n : ℝ) := by
      have hsqk : Real.sqrt (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hkn) (by norm_num)
      have hσn13 : σ₀ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        have h1' : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ q_eff := by
          have hlog1 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
          have h2' := mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)))
          linarith only [h2', hpM_lo, hp_eff_ge, hq_eff_ge]
        have h2' : σ₀ ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
          rw [hσ₀_sq, div_le_iff₀ hq_eff_pos]
          have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          rw [hrw]; have hsp : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [mul_le_mul_of_nonneg_left h1' (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).le, hsp]
        nlinarith only [h2', hσ₀_pos, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
      have hmul := mul_le_mul hsqk hσn13 hσ₀_pos.le (by positivity)
      have hsp : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; calc (n : ℝ) ^ (1 / 2 + 1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      nlinarith only [hmul, hsp, hn_pos]
    have hlog_sk : Real.log (1000 * Real.sqrt (k : ℝ) * σ₀) + 2 ≤ Real.log ((10 : ℝ) ^ 6 * (n : ℝ)) := by
      have h1 : Real.log (1000 * Real.sqrt (k : ℝ) * σ₀) ≤ Real.log ((10 : ℝ) ^ 5 * (n : ℝ)) :=
        Real.log_le_log (by positivity) hskσ
      have h2 : Real.exp 2 * ((10 : ℝ) ^ 5 * (n : ℝ)) ≤ (10 : ℝ) ^ 6 * (n : ℝ) := by
        have he2 : Real.exp 2 ≤ 10 := by
          have := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 2
          rw [← Real.exp_natCast_mul] at this; norm_num at this; linarith
        nlinarith only [he2, hn_pos]
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_mul (Real.exp_pos 2).ne' (by positivity), Real.log_exp] at h3
      linarith
    rw [hlog_σ₀, mul_sub, show (k : ℝ) * (1 / 2 * Real.log (1 / q_eff)) = (k : ℝ) / 2 * Real.log (1 / q_eff) by ring]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk12 : (k : ℝ) * Real.log 12 ≤ 3 * (k : ℝ) := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hlog12 hk_nn
    have hlog_part : -Real.log ((10 : ℝ) ^ 6 * (n : ℝ)) ≤ -1 - Real.log 2 - Real.log (1000 * Real.sqrt (k : ℝ) * σ₀) := by
      linarith only [hlog2, hlog_sk]
    have hk_part : -(4 * (k : ℝ)) ≤ -((k : ℝ) * Real.log 12) := by
      linarith only [hk12, hk_nn]
    have hlhs_rew : (k : ℝ) / 2 * Real.log (1 / q_eff) - 4 * (k : ℝ) - Real.log ((10 : ℝ) ^ 6 * (n : ℝ))
        = (k : ℝ) / 2 * Real.log (1 / q_eff) + (-(4 * (k : ℝ))) + (-Real.log ((10 : ℝ) ^ 6 * (n : ℝ))) := by ring
    have hrhs_rew : -1 - Real.log 2 + (-Real.log (1000 * Real.sqrt (k : ℝ) * σ₀) - ((k : ℝ) * Real.log 12 - (k : ℝ) / 2 * Real.log (1 / q_eff)))
        = (k : ℝ) / 2 * Real.log (1 / q_eff) + (-((k : ℝ) * Real.log 12)) + (-1 - Real.log 2 - Real.log (1000 * Real.sqrt (k : ℝ) * σ₀)) := by ring
    rw [hlhs_rew, hrhs_rew]
    exact add_le_add (add_le_add le_rfl hk_part) hlog_part
  · -- UPPER BOUND on `log (Z_all / Z_eq)`:
    have hs0_dist : |(s₀ : ℝ) - (a₀ : ℝ)| ≤ 242 * σ₀ := by
      have hs0_gap : |(s₀ : ℝ) - s| ≤ 1 := by
        have h1 : (s₀ : ℝ) ≤ s := by dsimp only [s, s₀]; rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
        have h2 : s - 1 < (s₀ : ℝ) := by
          dsimp only [s, s₀]; rw [sub_lt_iff_lt_add, div_lt_iff₀ hk_pos]
          have : n < k * (n / k + 1) := by have := Nat.div_add_mod n k; have := Nat.mod_lt n hk1; nlinarith
          have hR : (n : ℝ) < (k : ℝ) * ((n / k : ℕ) : ℝ) + (k : ℝ) := by exact_mod_cast (by linarith : n < k * (n / k) + k)
          linarith
        rw [abs_le]; constructor <;> linarith
      calc |(s₀ : ℝ) - (a₀ : ℝ)| ≤ |(s₀ : ℝ) - s| + |s - (a₀ : ℝ)| := abs_sub_le _ _ _
        _ ≤ 1 + 240 * σ₀ := add_le_add hs0_gap hmean_gap
        _ ≤ 242 * σ₀ := by linarith only [hσ₀_ge100]
    have hs1_dist : |((s₀ + 1 : ℕ) : ℝ) - (a₀ : ℝ)| ≤ 242 * σ₀ := by
      have hs1_gap : |((s₀ + 1 : ℕ) : ℝ) - s| ≤ 1 := by
        have h1 : (s₀ : ℝ) ≤ s := by dsimp only [s, s₀]; rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
        have h2 : s - 1 < (s₀ : ℝ) := by
          dsimp only [s, s₀]; rw [sub_lt_iff_lt_add, div_lt_iff₀ hk_pos]
          have : n < k * (n / k) + k := by have := Nat.div_add_mod n k; have := Nat.mod_lt n hk1; omega
          have hR : (n : ℝ) < (k : ℝ) * ((n / k : ℕ) : ℝ) + (k : ℝ) := by exact_mod_cast this
          linarith
        push_cast; rw [abs_le]; constructor <;> linarith
      calc |((s₀ + 1 : ℕ) : ℝ) - (a₀ : ℝ)| ≤ |((s₀ + 1 : ℕ) : ℝ) - s| + |s - (a₀ : ℝ)| := abs_sub_le _ _ _
        _ ≤ 1 + 240 * σ₀ := add_le_add hs1_gap hmean_gap
        _ ≤ 242 * σ₀ := by linarith only [hσ₀_ge100]
    have hden_lb : (Real.exp (-60000) / (12 * σ₀)) ^ k ≤ (k.choose r : ℝ) * (w s₀) ^ (k - r) * (w (s₀ + 1)) ^ r := by
      have hch1 : (1 : ℝ) ≤ (k.choose r : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.mod_lt n hk1).le
      have hw0 : (Real.exp (-60000) / (12 * σ₀)) ^ (k - r) ≤ (w s₀) ^ (k - r) :=
        pow_le_pow_left₀ (by positivity) (hw_near_lo s₀ (Nat.div_le_self n k) hs0_dist) _
      have hw1 : (Real.exp (-60000) / (12 * σ₀)) ^ r ≤ (w (s₀ + 1)) ^ r := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · have hs1_le : s₀ + 1 ≤ n := by
            have : k * s₀ + r = n := by have := Nat.div_add_mod n k; omega
            have : 1 * s₀ + 1 ≤ k * s₀ + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right s₀ hk1) 1
            omega
          exact pow_le_pow_left₀ (by positivity) (hw_near_lo (s₀ + 1) hs1_le hs1_dist) r
      calc (Real.exp (-60000) / (12 * σ₀)) ^ k
          = 1 * (Real.exp (-60000) / (12 * σ₀)) ^ (k - r) * (Real.exp (-60000) / (12 * σ₀)) ^ r := by
            rw [one_mul, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt n hk1).le]
        _ ≤ (k.choose r : ℝ) * (w s₀) ^ (k - r) * (w (s₀ + 1)) ^ r :=
            mul_le_mul (mul_le_mul hch1 hw0 (by positivity) (by positivity))
              hw1 (by positivity) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (tiltedPMF_nonneg n hν_pos q_eff _) _))
    have hsum_le1 : sumProb n k w n ≤ 1 := by
      unfold sumProb
      calc ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter (fun α => ∑ c, (α c : ℕ) = n), ∏ c, w (α c : ℕ)
          ≤ ∑ α : Fin k → Fin (n + 1), ∏ c, w (α c : ℕ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν_pos q_eff _
        _ = ∏ _c : Fin k, ∑ a : Fin (n + 1), w (a : ℕ) :=
            (Fintype.prod_sum fun (_ : Fin k) (a : Fin (n + 1)) => w (a : ℕ)).symm
        _ = 1 := by
            have h1 : ∑ a : Fin (n + 1), w (a : ℕ) = 1 := by
              rw [Fin.sum_univ_eq_sum_range]; exact tiltedPMF_sum_eq_one n hν_pos q_eff
            simp [h1]
    have hrat_le : Z_all_gnm n M k / Z_eq_gnm n M k ≤ (12 * Real.exp 60000 * σ₀) ^ k := by
      refine le_trans hgnm_ratio_le ?_
      rw [htilted_ratio_eq]
      have h1 : sumProb n k w n / ((k.choose r : ℝ) * (w s₀) ^ (k - r) * (w (s₀ + 1)) ^ r)
          ≤ 1 / (Real.exp (-60000) / (12 * σ₀)) ^ k :=
        div_le_div₀ zero_le_one hsum_le1 (by positivity) hden_lb
      refine le_trans h1 (le_of_eq ?_)
      rw [one_div, ← inv_pow, inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]; congr 1; ring
    have hlog := Real.log_le_log (div_pos hZall_pos hZeq_pos) hrat_le
    refine le_trans hlog ?_
    rw [Real.log_pow, Real.log_mul (by positivity) hσ₀_pos.ne', Real.log_mul (by norm_num) (Real.exp_pos 60000).ne',
      Real.log_exp, hlog_σ₀]
    have hlog12 : Real.log 12 ≤ 3 := by
      have h1 : (12 : ℝ) ≤ Real.exp 3 := by
        have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h4 3
        rw [← Real.exp_natCast_mul] at h5; norm_num at h5; linarith
      have := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at this
    nlinarith only [hlog12, hk_pos]

end ChiGnpE2E
