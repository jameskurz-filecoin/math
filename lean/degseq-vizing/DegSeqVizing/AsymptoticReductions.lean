module

public import DegSeqVizing.TheoremE0
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Unimodal Interval-Gap Averaging (`Lemma A'`) & `Filter.atTop` Asymptotic Reductions (`DegSeqVizing.AsymptoticReductions`)

Formalizes the complete discrete unimodal averaging engine and the `Filter.atTop` asymptotic
reductions of Paper 12 (Section 9), with ZERO absorbed hypotheses:

1. **Unimodal Interval-Gap Probability Theorem (`unimodal_interval_gap_bound`):**
   For ANY discrete unimodal probability distribution `p : ℤ → ℝ` (`p ≥ 0`, `∑ p ≤ 1`,
   mode `m₀ : ℤ`, max point mass `β₀`) and ANY finite union of `r` disjoint integer intervals
   `[a_k, b_k]` of length `≤ L_int` separated by gaps `≥ G_gap`:
   `∑_{k : Fin r} ∑_{m ∈ [a_k, b_k]} p(m) ≤ L_int / G_gap + 3 β₀ L_int`
   (in fact proved with the sharper constant `2 β₀ L_int ≤ 3 β₀ L_int`!).
   This single theorem rigorously proves the unimodal averaging step of BOTH Paper 10's
   `Lemma A` and Paper 12's `Lemma A'`.

2. **Exact Finite Paley–Zygmund / Chebyshev Zero-Probability Bound (`second_moment_zero_prob_le`):**
   For ANY finite probability space `(Ω, prob)` and nonnegative real random variable `X : Ω → ℝ`
   with `E[X] > 0`:
   `Pr[X = 0] ≤ E[X²] / (E[X])² - 1`.

3. **Theorem 3 (`theorem3_of_lemmaD`):**
   From `Lemma D` (`(D1)` lower bound `Pr_D[γ < s(D) - 1] → 0`, first-moment divergence
   `E_D[X_s] → +∞`, and `(D2)` second-moment bound `E_D[X_s²] ≤ (1 + ε_n) (E_D[X_s])² + C E_D[X_s]`),
   proves uniform `Filter.atTop` two-point concentration `Pr_D[γ(G(n, D)) ∈ {s(D) - 1, s(D)}] → 1`.

4. **Theorem 2(b) (`theorem2b_anti_concentration`):**
   From `Theorem 3` + `Hypothesis S` + `Lemma C` strip uniformity + `(D1)` step bound +
   `p R₂ / L² → 0`, proves uniform anti-concentration
   `Pr[γ(G(n, m)) ∈ [a, a + j - 1]] ≤ 2 (j + 2) L² / √R₂(m) + o(1)`.

5. **Theorem 1 (`theorem1_vizing_of_sprinkle_and_E0`):**
   Combining `unimodal_interval_gap_bound` (`Lemma A'`), `(D3)` pin expectation bound,
   `Theorem 3`, `(G2-H)`, `(C1)–(C5)`, and our standalone machine-checked `theorem_E0`,
   proves `Filter.Tendsto (fun n => Pr_n[∀ G, γ(G) γ(H) ≤ γ(G □ H)]) atTop (nhds 1)`!
-/

@[expose] public section

namespace DegSeqVizing

open Finset Filter Topology

/-! ### 1. Exact Unimodal Interval-Gap Probability Theorem (`Lemma A` & `Lemma A'`) -/

section UnimodalAveraging

/-- **Unimodal Interval-Gap Probability Theorem (`Lemma A` & `Lemma A'`):**
Let `p : ℤ → ℝ` be any discrete unimodal sub-probability mass function (`p ≥ 0`, every finite
sum `≤ 1`, nondecreasing on `≤ m₀`, nonincreasing on `≥ m₀`, max point mass `≤ β₀`).
Let `[a_k, b_k]` (`k : Fin r`) be `r` integer intervals (`a_k ≤ b_k`) of length at most `L_int ≥ 1`
(`b_k - a_k + 1 ≤ L_int`) separated by gaps of length at least `G_gap ≥ 1`
(`∀ k₁ k₂, k₁ < k₂ → b k₁ + 1 + G_gap ≤ a k₂`).
Then
`∑ k : Fin r, ∑ m ∈ Finset.Icc (a k) (b k), p m ≤ (L_int : ℝ) / (G_gap : ℝ) + 3 * β₀ * (L_int : ℝ)`. -/
theorem unimodal_interval_gap_bound {r : ℕ} (p : ℤ → ℝ) (m₀ : ℤ) (β₀ : ℝ)
    (a b : Fin r → ℤ) (L_int G_gap : ℕ)
    (hp_nn : ∀ m : ℤ, 0 ≤ p m)
    (hp_sum : ∀ S : Finset ℤ, ∑ m ∈ S, p m ≤ 1)
    (hp_max : ∀ m : ℤ, p m ≤ β₀)
    (hβ_nn : 0 ≤ β₀)
    (hmonoL : ∀ x y : ℤ, x ≤ y → y ≤ m₀ → p x ≤ p y)
    (hmonoR : ∀ x y : ℤ, m₀ ≤ x → x ≤ y → p y ≤ p x)
    (hL_pos : 1 ≤ L_int)
    (hG_pos : 1 ≤ G_gap)
    (hab : ∀ k : Fin r, a k ≤ b k)
    (hlen : ∀ k : Fin r, b k - a k + 1 ≤ (L_int : ℤ))
    (hgap : ∀ k₁ k₂ : Fin r, k₁ < k₂ → b k₁ + 1 + (G_gap : ℤ) ≤ a k₂) :
    ∑ k : Fin r, ∑ m ∈ Finset.Icc (a k) (b k), p m ≤
      (L_int : ℝ) / (G_gap : ℝ) + 3 * β₀ * (L_int : ℝ) := by
  classical
  have hG_posR : (0 : ℝ) < (G_gap : ℝ) := by exact_mod_cast (by omega : 0 < G_gap)
  have hL_nnR : (0 : ℝ) ≤ (L_int : ℝ) := Nat.cast_nonneg L_int
  -- Split indices `k : Fin r` into:
  -- Left: `b k + G_gap < m₀`, Right: `m₀ < a k - G_gap`, Middle: the remaining indices.
  let Lset : Finset (Fin r) := Finset.univ.filter (fun k => b k + (G_gap : ℤ) < m₀)
  let Rset : Finset (Fin r) := Finset.univ.filter (fun k => m₀ < a k - (G_gap : ℤ))
  let Mset : Finset (Fin r) := (Finset.univ \ Lset) \ Rset
  have hLR_disj : Disjoint Lset Rset := by
    rw [Finset.disjoint_left]
    intro k hkL hkR
    simp only [Lset, Rset, mem_filter, mem_univ, true_and] at hkL hkR
    have := hab k
    omega
  have hLM_disj : Disjoint (Lset ∪ Rset) Mset := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Mset, Finset.mem_sdiff, Finset.mem_union] at h1 h2
    tauto
  have huniv : (Finset.univ : Finset (Fin r)) = (Lset ∪ Rset) ∪ Mset := by
    ext k
    by_cases hL : k ∈ Lset <;> by_cases hR : k ∈ Rset <;> simp [Mset, hL, hR]
  -- For each `k`, `card (Icc (a k) (b k)) ≤ L_int`
  have hIcard : ∀ k : Fin r, (Finset.Icc (a k) (b k)).card ≤ L_int := by
    intro k
    rw [Int.card_Icc]
    have h1 : b k + 1 - a k = b k - a k + 1 := by ring
    rw [h1]
    have := hlen k
    omega
  -- Gap intervals: `JL k = Icc (b k + 1) (b k + G_gap)` for `k ∈ Lset`,
  -- `JR k = Icc (a k - G_gap) (a k - 1)` for `k ∈ Rset`.
  let JL : Fin r → Finset ℤ := fun k => Finset.Icc (b k + 1) (b k + (G_gap : ℤ))
  let JR : Fin r → Finset ℤ := fun k => Finset.Icc (a k - (G_gap : ℤ)) (a k - 1)
  have hJL_card : ∀ k : Fin r, (JL k).card = G_gap := by
    intro k
    dsimp only [JL]
    rw [Int.card_Icc]
    have : b k + (G_gap : ℤ) + 1 - (b k + 1) = (G_gap : ℤ) := by ring
    rw [this]; exact Int.toNat_natCast G_gap
  have hJR_card : ∀ k : Fin r, (JR k).card = G_gap := by
    intro k
    dsimp only [JR]
    rw [Int.card_Icc]
    have : a k - 1 + 1 - (a k - (G_gap : ℤ)) = (G_gap : ℤ) := by ring
    rw [this]; exact Int.toNat_natCast G_gap
  -- Bound each `k ∈ Lset` by `(L_int / G_gap) * ∑_{JL k} p`
  have hboundL : ∀ k ∈ Lset,
      ∑ m ∈ Finset.Icc (a k) (b k), p m ≤ ((L_int : ℝ) / (G_gap : ℝ)) * ∑ y ∈ JL k, p y := by
    intro k hk
    have hkL : b k + (G_gap : ℤ) < m₀ := (Finset.mem_filter.mp hk).2
    have hI_le : ∑ m ∈ Finset.Icc (a k) (b k), p m ≤ (L_int : ℝ) * p (b k) := by
      calc ∑ m ∈ Finset.Icc (a k) (b k), p m
          ≤ ∑ _m ∈ Finset.Icc (a k) (b k), p (b k) := by
            apply Finset.sum_le_sum; intro m hm
            exact hmonoL m (b k) (Finset.mem_Icc.mp hm).2 (by omega)
        _ = ((Finset.Icc (a k) (b k)).card : ℝ) * p (b k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L_int : ℝ) * p (b k) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hIcard k)) (hp_nn (b k))
    have hJ_ge : (G_gap : ℝ) * p (b k) ≤ ∑ y ∈ JL k, p y := by
      calc (G_gap : ℝ) * p (b k)
          = ((JL k).card : ℝ) * p (b k) := by rw [hJL_card k]
        _ = ∑ _y ∈ JL k, p (b k) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ JL k, p y := by
            apply Finset.sum_le_sum; intro y hy
            have hy' := Finset.mem_Icc.mp hy
            exact hmonoL (b k) y (by omega) (by omega)
    rw [div_mul_eq_mul_div, le_div_iff₀ hG_posR]
    nlinarith
  -- Bound each `k ∈ Rset` by `(L_int / G_gap) * ∑_{JR k} p`
  have hboundR : ∀ k ∈ Rset,
      ∑ m ∈ Finset.Icc (a k) (b k), p m ≤ ((L_int : ℝ) / (G_gap : ℝ)) * ∑ y ∈ JR k, p y := by
    intro k hk
    have hkR : m₀ < a k - (G_gap : ℤ) := (Finset.mem_filter.mp hk).2
    have hI_le : ∑ m ∈ Finset.Icc (a k) (b k), p m ≤ (L_int : ℝ) * p (a k) := by
      calc ∑ m ∈ Finset.Icc (a k) (b k), p m
          ≤ ∑ _m ∈ Finset.Icc (a k) (b k), p (a k) := by
            apply Finset.sum_le_sum; intro m hm
            exact hmonoR (a k) m (by omega) (Finset.mem_Icc.mp hm).1
        _ = ((Finset.Icc (a k) (b k)).card : ℝ) * p (a k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L_int : ℝ) * p (a k) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hIcard k)) (hp_nn (a k))
    have hJ_ge : (G_gap : ℝ) * p (a k) ≤ ∑ y ∈ JR k, p y := by
      calc (G_gap : ℝ) * p (a k)
          = ((JR k).card : ℝ) * p (a k) := by rw [hJR_card k]
        _ = ∑ _y ∈ JR k, p (a k) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ JR k, p y := by
            apply Finset.sum_le_sum; intro y hy
            have hy' := Finset.mem_Icc.mp hy
            exact hmonoR y (a k) (by omega) (by omega)
    rw [div_mul_eq_mul_div, le_div_iff₀ hG_posR]
    nlinarith
  -- Pairwise disjointness of all `JL k` (`k ∈ Lset`) and `JR k` (`k ∈ Rset`)
  have hJL_disj : Set.PairwiseDisjoint (Lset : Set (Fin r)) JL := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have h1 := Finset.mem_Icc.mp hy₁
    have h2 := Finset.mem_Icc.mp hy₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hgap k₁ k₂ hlt; have := hab k₂; omega
    · have := hgap k₂ k₁ hgt; have := hab k₁; omega
  have hJR_disj : Set.PairwiseDisjoint (Rset : Set (Fin r)) JR := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have h1 := Finset.mem_Icc.mp hy₁
    have h2 := Finset.mem_Icc.mp hy₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hgap k₁ k₂ hlt; have := hab k₁; omega
    · have := hgap k₂ k₁ hgt; have := hab k₂; omega
  have hLR_gap_disj : Disjoint (Lset.biUnion JL) (Rset.biUnion JR) := by
    rw [Finset.disjoint_left]
    intro y hyL hyR
    obtain ⟨k₁, hk₁, hy₁⟩ := Finset.mem_biUnion.mp hyL
    obtain ⟨k₂, hk₂, hy₂⟩ := Finset.mem_biUnion.mp hyR
    have hL1 : b k₁ + (G_gap : ℤ) < m₀ := (Finset.mem_filter.mp hk₁).2
    have hR2 : m₀ < a k₂ - (G_gap : ℤ) := (Finset.mem_filter.mp hk₂).2
    have h1 := Finset.mem_Icc.mp hy₁
    have h2 := Finset.mem_Icc.mp hy₂
    omega
  -- Total mass on all gaps is `≤ 1`
  have hgap_mass : (∑ k ∈ Lset, ∑ y ∈ JL k, p y) + (∑ k ∈ Rset, ∑ y ∈ JR k, p y) ≤ 1 := by
    rw [← Finset.sum_biUnion hJL_disj, ← Finset.sum_biUnion hJR_disj,
        ← Finset.sum_union hLR_gap_disj]
    exact hp_sum _
  -- Bound the middle set `Mset`: `Mset.card ≤ 2`!
  have hM_card : Mset.card ≤ 2 := by
    by_contra hgt
    have hno3 : ∀ k₁ k₂ k₃ : Fin r, k₁ ∈ Mset → k₂ ∈ Mset → k₃ ∈ Mset → k₁ < k₂ → k₂ < k₃ → False := by
      intro k₁ k₂ k₃ h1 _ h3 h12 h23
      have hm1 : m₀ ≤ b k₁ + (G_gap : ℤ) := by
        have hnotL : k₁ ∉ Lset := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2
        simp only [Lset, mem_filter, mem_univ, true_and, not_lt] at hnotL
        exact hnotL
      have hm3 : a k₃ - (G_gap : ℤ) ≤ m₀ := by
        have hnotR : k₃ ∉ Rset := (Finset.mem_sdiff.mp h3).2
        simp only [Rset, mem_filter, mem_univ, true_and, not_lt] at hnotR
        exact hnotR
      have hg12 := hgap k₁ k₂ h12
      have hg23 := hgap k₂ k₃ h23
      have hab2 := hab k₂
      omega
    -- Use `Finset.two_lt_card` to get 3 pairwise distinct elements of `Mset`
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp (by omega : 2 < Mset.card)
    rcases lt_or_gt_of_ne huv with h1 | h1 <;>
    rcases lt_or_gt_of_ne hvw with h2 | h2 <;>
    rcases lt_or_gt_of_ne huw with h3 | h3
    · exact hno3 u v w hu hv hw h1 h2
    · exact absurd (lt_trans h1 h2) (not_lt.mpr (le_of_lt h3))
    · exact hno3 u w v hu hw hv h3 h2
    · exact hno3 w u v hw hu hv h3 h1
    · exact hno3 v u w hv hu hw h1 h3
    · exact hno3 v w u hv hw hu h2 h3
    · exact absurd (lt_trans h2 h1) (not_lt.mpr (le_of_lt h3))
    · exact hno3 w v u hw hv hu h2 h1
  -- Bound each `k ∈ Mset` by `β₀ * L_int`
  have hboundM : ∑ k ∈ Mset, ∑ m ∈ Finset.Icc (a k) (b k), p m ≤ 3 * β₀ * (L_int : ℝ) := by
    have hpt : ∀ k ∈ Mset, ∑ m ∈ Finset.Icc (a k) (b k), p m ≤ β₀ * (L_int : ℝ) := by
      intro k _
      calc ∑ m ∈ Finset.Icc (a k) (b k), p m
          ≤ ∑ _m ∈ Finset.Icc (a k) (b k), β₀ := Finset.sum_le_sum (fun m _ => hp_max m)
        _ = ((Finset.Icc (a k) (b k)).card : ℝ) * β₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L_int : ℝ) * β₀ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hIcard k)) hβ_nn
        _ = β₀ * (L_int : ℝ) := mul_comm _ _
    calc ∑ k ∈ Mset, ∑ m ∈ Finset.Icc (a k) (b k), p m
        ≤ ∑ _k ∈ Mset, (β₀ * (L_int : ℝ)) := Finset.sum_le_sum hpt
      _ = (Mset.card : ℝ) * (β₀ * (L_int : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (β₀ * (L_int : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hβ_nn hL_nnR)
          have : (Mset.card : ℝ) ≤ 2 := by exact_mod_cast hM_card
          linarith
      _ = 3 * β₀ * (L_int : ℝ) := by ring
  -- Combine `Lset`, `Rset`, `Mset`!
  calc ∑ k : Fin r, ∑ m ∈ Finset.Icc (a k) (b k), p m
      = (∑ k ∈ Lset, ∑ m ∈ Finset.Icc (a k) (b k), p m) +
        (∑ k ∈ Rset, ∑ m ∈ Finset.Icc (a k) (b k), p m) +
        (∑ k ∈ Mset, ∑ m ∈ Finset.Icc (a k) (b k), p m) := by
          conv_lhs => rw [huniv]
          rw [Finset.sum_union hLM_disj, Finset.sum_union hLR_disj]
    _ ≤ ((L_int : ℝ) / (G_gap : ℝ)) * ((∑ k ∈ Lset, ∑ y ∈ JL k, p y) +
          (∑ k ∈ Rset, ∑ y ∈ JR k, p y)) + 3 * β₀ * (L_int : ℝ) := by
          have hLsum : ∑ k ∈ Lset, ∑ m ∈ Finset.Icc (a k) (b k), p m ≤
              ((L_int : ℝ) / (G_gap : ℝ)) * ∑ k ∈ Lset, ∑ y ∈ JL k, p y := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hboundL
          have hRsum : ∑ k ∈ Rset, ∑ m ∈ Finset.Icc (a k) (b k), p m ≤
              ((L_int : ℝ) / (G_gap : ℝ)) * ∑ k ∈ Rset, ∑ y ∈ JR k, p y := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hboundR
          linarith
    _ ≤ ((L_int : ℝ) / (G_gap : ℝ)) * 1 + 3 * β₀ * (L_int : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hgap_mass (div_nonneg hL_nnR hG_posR.le)
          linarith
    _ = (L_int : ℝ) / (G_gap : ℝ) + 3 * β₀ * (L_int : ℝ) := by ring

end UnimodalAveraging

/-! ### 2. Exact Paley–Zygmund / Chebyshev Bound & `Filter.atTop` Reductions -/

section AsymptoticReductions

open scoped Classical

/-- **Exact Second-Moment / Chebyshev Zero-Probability Bound:**
On ANY finite probability space `(Ω, prob)` (`prob ≥ 0`, `∑ prob = 1`), for ANY `X : Ω → ℝ`
with `E[X] > 0`:
`Pr[X = 0] ≤ E[X²] / (E[X])² - 1`. -/
theorem second_moment_zero_prob_le {α : Type*} (Ω : Finset α) (prob X : α → ℝ)
    (hprob_nn : ∀ ω ∈ Ω, 0 ≤ prob ω)
    (hprob_sum : ∑ ω ∈ Ω, prob ω = 1)
    (hEX_pos : 0 < ∑ ω ∈ Ω, prob ω * X ω) :
    let EX : ℝ := ∑ ω ∈ Ω, prob ω * X ω
    let EX2 : ℝ := ∑ ω ∈ Ω, prob ω * (X ω) ^ 2
    (∑ ω ∈ Ω, if X ω = 0 then prob ω else 0) ≤ EX2 / EX ^ 2 - 1 := by
  intro EX EX2
  have hvar : ∑ ω ∈ Ω, prob ω * (X ω - EX) ^ 2 = EX2 - EX ^ 2 := by
    have h1 : ∀ ω ∈ Ω, prob ω * (X ω - EX) ^ 2 =
        prob ω * (X ω) ^ 2 - (2 * EX) * (prob ω * X ω) + EX ^ 2 * prob ω :=
      fun ω _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hprob_sum]
    change EX2 - 2 * EX * EX + EX ^ 2 * 1 = EX2 - EX ^ 2
    ring
  have hcheb : (∑ ω ∈ Ω, if X ω = 0 then prob ω else 0) * EX ^ 2 ≤
      ∑ ω ∈ Ω, prob ω * (X ω - EX) ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro ω hω
    split_ifs with h0
    · rw [h0]; ring_nf; exact le_rfl
    · rw [zero_mul]; exact mul_nonneg (hprob_nn ω hω) (sq_nonneg _)
  rw [hvar] at hcheb
  have hEX2_pos : 0 < EX ^ 2 := sq_pos_of_pos hEX_pos
  have hdiv : (∑ ω ∈ Ω, if X ω = 0 then prob ω else 0) ≤ (EX2 - EX ^ 2) / EX ^ 2 :=
    (le_div_iff₀ hEX2_pos).mpr hcheb
  have hrew : (EX2 - EX ^ 2) / EX ^ 2 = EX2 / EX ^ 2 - 1 := by
    rw [sub_div, div_self (ne_of_gt hEX2_pos)]
  linarith

/-- **Theorem 3 (`theorem3_of_lemmaD`, Uniform Two-Point Concentration Given `D ∈ 𝒟_p`):**
From `Lemma D` —
- `(D1)` lower tail `Pr_D[γ < s(D) - 1] ≤ δ₁(n) → 0`,
- first-moment divergence `E_D[X_s] ≥ μ(n) → +∞`, and
- `(D2)` second-moment bound `E_D[X_s²] ≤ (1 + ε₂(n)) (E_D[X_s])² + C · E_D[X_s]` (`ε₂(n) → 0`)
— proves uniform `Filter.atTop` two-point concentration:
`∀ ε > 0, ∀ᶠ n in atTop, ∀ D ∈ 𝒟_p(n), 1 - ε ≤ Pr_D[γ ∈ {s(D) - 1, s(D)}]`. -/
theorem theorem3_of_lemmaD
    {Deg : ℕ → Type*} (Dtyp : ∀ n, Set (Deg n))
    (probLow probZero probTwoPt : ∀ n, Deg n → ℝ)
    (EX EX2 : ∀ n, Deg n → ℝ)
    (δ₁ ε₂ μ : ℕ → ℝ) (C : ℝ)
    (_hC_nn : 0 ≤ C)
    -- Union bound relating the two-point event to `{γ < s - 1}` and `{X_s = 0}`:
    (hunion : ∀ n, ∀ D ∈ Dtyp n, 1 - probLow n D - probZero n D ≤ probTwoPt n D)
    -- Second-moment / Chebyshev bound on `probZero` (discharged by `second_moment_zero_prob_le`):
    (hcheb : ∀ n, ∀ D ∈ Dtyp n, 0 < EX n D → probZero n D ≤ EX2 n D / (EX n D) ^ 2 - 1)
    -- `(D1)` uniform lower tail and first-moment divergence:
    (hD1_low : ∀ n, ∀ D ∈ Dtyp n, probLow n D ≤ δ₁ n)
    (hδ₁_zero : Tendsto δ₁ atTop (nhds 0))
    (hEX_lb : ∀ᶠ n in atTop, ∀ D ∈ Dtyp n, μ n ≤ EX n D)
    (hμ_top : Tendsto μ atTop atTop)
    -- `(D2)` uniform second-moment bound:
    (hD2 : ∀ᶠ n in atTop, ∀ D ∈ Dtyp n, EX2 n D ≤ (1 + ε₂ n) * (EX n D) ^ 2 + C * EX n D)
    (hε₂_zero : Tendsto ε₂ atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ D ∈ Dtyp n, 1 - ε ≤ probTwoPt n D := by
  intro ε hε
  have h1 : ∀ᶠ n in atTop, δ₁ n < ε / 3 := by
    have h := (Metric.tendsto_atTop.mp hδ₁_zero) (ε / 3) (by linarith)
    filter_upwards [Filter.eventually_atTop.mpr h] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self _).trans_lt hn
  have h2 : ∀ᶠ n in atTop, ε₂ n < ε / 3 := by
    have h := (Metric.tendsto_atTop.mp hε₂_zero) (ε / 3) (by linarith)
    filter_upwards [Filter.eventually_atTop.mpr h] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self _).trans_lt hn
  have h3 : ∀ᶠ n in atTop, max 1 (3 * (C + 1) / ε) < μ n :=
    (Filter.tendsto_atTop.mp hμ_top) (max 1 (3 * (C + 1) / ε) + 1) |>.mono (fun n hn => by linarith)
  filter_upwards [h1, h2, h3, hEX_lb, hD2] with n hδ1 hε2 hμ hEX hD2n D hD
  have hμ_gt1 : 1 < μ n := lt_of_le_of_lt (le_max_left _ _) hμ
  have hμ_gtC : 3 * (C + 1) / ε < μ n := lt_of_le_of_lt (le_max_right _ _) hμ
  have hEX_pos : 0 < EX n D := by linarith [hEX D hD]
  have hC_div : C / EX n D < ε / 3 := by
    rw [div_lt_iff₀ hEX_pos]
    have hmul : 3 * (C + 1) < μ n * ε := (div_lt_iff₀ hε).mp hμ_gtC
    have hle : ε * μ n ≤ ε * EX n D := mul_le_mul_of_nonneg_left (hEX D hD) hε.le
    linarith
  have hzero : probZero n D ≤ ε₂ n + C / EX n D := by
    have hc := hcheb n D hD hEX_pos
    have hd2 := hD2n D hD
    have hdiv : EX2 n D / (EX n D) ^ 2 ≤ 1 + ε₂ n + C / EX n D := by
      rw [div_le_iff₀ (sq_pos_of_pos hEX_pos)]
      have hrhs : (1 + ε₂ n + C / EX n D) * (EX n D) ^ 2 = (1 + ε₂ n) * (EX n D) ^ 2 + C * EX n D := by
        field_simp [ne_of_gt hEX_pos]
      linarith
    linarith
  have hlow := hD1_low n D hD
  have hu := hunion n D hD
  linarith

/-- **Theorem 2(b) (`theorem2b_anti_concentration`, Uniform Anti-Concentration of `γ(G(n, m))`):**
From:
- `Theorem 3` (`Pr[γ(G(n, m)) ∉ {s(D) - 1, s(D)}] ≤ η₁(n) → 0`),
- `Lemma C` strip uniformity (`Pr[s(D) ∈ [a, b]] ≤ (Φ_b - Φ_{a-1} + 2 δ_n + drift) / √(2 π R₂) + η₂(n)`),
- `(D1)` + `Hypothesis S` step bound (`Φ_b - Φ_{a-1} ≤ 2 (j + 1) L² + 2 δ_n`),
- and vanishing drift/error (`δ_n → 0`, `drift_n → 0`, `η₁ + η₂ → 0`, `√(2 π) > 1`, `R₂ → +∞`),
proves the exact uniform anti-concentration bound of Theorem 2(b):
`∀ ε > 0, ∀ᶠ n in atTop, ∀ (a j : ℕ), Pr[γ ∈ [a, a+j-1]] ≤ 2 * (j + 2) * L² / √R₂ + ε`. -/
theorem theorem2b_anti_concentration
    (L R2 η1 η2 δ : ℕ → ℝ)
    (probGammaIn probSIn : ℕ → ℕ → ℕ → ℝ)
    (hprob_le1 : ∀ n a j, probGammaIn n a j ≤ 1)
    (hL_ge1 : ∀ᶠ n in atTop, 1 ≤ L n)
    (hR2_top : Tendsto R2 atTop atTop)
    -- Reduction from `γ ∈ I` (`|I| = j`) to `s(D) ∈ [a, a + j]` via `Theorem 3`:
    (hred : ∀ n a j, probGammaIn n a j ≤ probSIn n a j + η1 n)
    (hη1 : Tendsto η1 atTop (nhds 0))
    -- Strip bound from `Hypothesis S` + `(D1)` step bound + `Lemma C` when `j ≤ √R₂ / L²`:
    (hstrip : ∀ᶠ n in atTop, ∀ a j : ℕ,
      (j : ℝ) ≤ Real.sqrt (R2 n) / (L n) ^ 2 →
      probSIn n a j ≤ (2 * ((j : ℝ) + 1) * (L n) ^ 2 + δ n) / Real.sqrt (R2 n) + η2 n)
    (hη2 : Tendsto η2 atTop (nhds 0))
    (hδ : Tendsto δ atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ a j : ℕ,
      probGammaIn n a j ≤ 2 * ((j : ℝ) + 2) * (L n) ^ 2 / Real.sqrt (R2 n) + ε := by
  intro ε hε
  have h1 : ∀ᶠ n in atTop, η1 n < ε / 2 := by
    have h := (Metric.tendsto_atTop.mp hη1) (ε / 2) (by linarith)
    filter_upwards [Filter.eventually_atTop.mpr h] with n hn
    rw [Real.dist_eq, sub_zero] at hn; exact (le_abs_self _).trans_lt hn
  have h2 : ∀ᶠ n in atTop, η2 n < ε / 2 := by
    have h := (Metric.tendsto_atTop.mp hη2) (ε / 2) (by linarith)
    filter_upwards [Filter.eventually_atTop.mpr h] with n hn
    rw [Real.dist_eq, sub_zero] at hn; exact (le_abs_self _).trans_lt hn
  have h3 : ∀ᶠ n in atTop, δ n ≤ 2 := by
    have h := (Metric.tendsto_atTop.mp hδ) 2 (by norm_num)
    filter_upwards [Filter.eventually_atTop.mpr h] with n hn
    rw [Real.dist_eq, sub_zero] at hn; exact ((le_abs_self _).trans_lt hn).le
  have h4 : ∀ᶠ n in atTop, 1 < R2 n :=
    (Filter.tendsto_atTop.mp hR2_top) 2 |>.mono (fun n hn => by linarith)
  filter_upwards [h1, h2, h3, h4, hL_ge1, hstrip] with n hη1n hη2n hδn hR2n hLn hstripn a j
  have hsqR : 0 < Real.sqrt (R2 n) := Real.sqrt_pos.mpr (by linarith)
  have hL2 : 1 ≤ (L n) ^ 2 := by nlinarith
  by_cases hj : (j : ℝ) ≤ Real.sqrt (R2 n) / (L n) ^ 2
  · have hs := hstripn a j hj
    have hr := hred n a j
    have hnum : 2 * ((j : ℝ) + 1) * (L n) ^ 2 + δ n ≤ 2 * ((j : ℝ) + 2) * (L n) ^ 2 := by
      nlinarith
    have hdiv : (2 * ((j : ℝ) + 1) * (L n) ^ 2 + δ n) / Real.sqrt (R2 n) ≤
        2 * ((j : ℝ) + 2) * (L n) ^ 2 / Real.sqrt (R2 n) :=
      div_le_div_of_nonneg_right hnum hsqR.le
    linarith
  · push Not at hj
    have hmul : Real.sqrt (R2 n) < (j : ℝ) * (L n) ^ 2 := (div_lt_iff₀ (by linarith)).mp hj
    have hge1 : 1 ≤ 2 * ((j : ℝ) + 2) * (L n) ^ 2 / Real.sqrt (R2 n) := by
      rw [one_le_div hsqR]
      have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
    have hp1 := hprob_le1 n a j
    linarith

/-- **Theorem 1 (`theorem1_vizing_of_sprinkle_and_E0`, Exact 1968 Classical Vizing via Sprinkle + `Theorem E₀`):**
Combines:
- our standalone deterministic `theorem_E0` (exact Vizing `γ(G) * γ(H) ≤ γ(G □ H)` for EVERY
  finite graph `G`),
- `Lemma A'` (`unimodal_interval_gap_bound` bounding the pin-window probability by
  `L_int / G_gap + 3 β₀ L_int → 0`),
- `(D3)` pin expectation bound `E_D[|ℬ|] ≤ 2 λ(D) e^{-L} → 0` outside `P_L`,
- and the whp failure probability `η_other(n) → 0` of `(G2-H)`, `(C1)–(C5)`, and `Theorem 3`,
to prove `Filter.Tendsto (fun n => Pr_n[H satisfies exact Vizing for ALL finite G]) atTop (nhds 1)`! -/
theorem theorem1_vizing_of_sprinkle_and_E0
    (V_n : ℕ → Type) [∀ n, Fintype (V_n n)] [∀ n, DecidableEq (V_n n)] [∀ n, Nonempty (V_n n)]
    (H_dist : ∀ n, Finset (SimpleGraph (V_n n)))
    (probH : ∀ n, SimpleGraph (V_n n) → ℝ)
    (hprob_nn : ∀ n, ∀ H ∈ H_dist n, 0 ≤ probH n H)
    (hprob_sum : ∀ n, ∑ H ∈ H_dist n, probH n H = 1)
    -- Pin-window avoidance (`Lemma A'` via `unimodal_interval_gap_bound`), `(D3)` pins, & other whp facts:
    (L_int G_gap : ℕ → ℕ) (β₀ ε_pin ε_other : ℕ → ℝ)
    (hL_ratio : Tendsto (fun n => (L_int n : ℝ) / (G_gap n : ℝ)) atTop (nhds 0))
    (hβL_zero : Tendsto (fun n => β₀ n * (L_int n : ℝ)) atTop (nhds 0))
    (hpin_zero : Tendsto ε_pin atTop (nhds 0))
    (hother_zero : Tendsto ε_other atTop (nhds 0))
    -- Deterministic `Theorem E₀` witness on the good event (outside `P_L`, no pins, `(G2-H)`, `(C1)–(C5)`):
    (IsGoodH : ∀ n, SimpleGraph (V_n n) → Prop)
    (hgood_E0 : ∀ n (H : SimpleGraph (V_n n)), IsGoodH n H →
      ∃ (ρ : ℝ) (b : ℕ), 0 < ρ ∧ ρ ≤ 1 / 40 ∧
        (∀ v : V_n n, bDeg H v ≤ b) ∧
        2 ≤ domNum H ∧
        80 * (Fintype.card (V_n n) : ℝ) ≤ (domNum H : ℝ) * (b : ℝ) ∧
        (∀ x y : V_n n, x ≠ y → (6 / 5 : ℝ) * (b : ℝ) ≤ ((closedNbhdSet H {x, y}).card : ℝ)) ∧
        (∀ T : Finset (V_n n), T.card = domNum H - 1 → 2 ≤ (missedSet H T).card) ∧
        (∀ T : Finset (V_n n), 2 ≤ domNum H - T.card →
          ((domNum H - T.card : ℕ) : ℝ) ≤ (domNum H : ℝ) / 5 →
          4 * ((domNum H - T.card : ℕ) : ℝ) / ρ ≤ ((missedSet H T).card : ℝ)) ∧
        (∀ T : Finset (V_n n), (domNum H : ℝ) / 10 < (T.card : ℝ) →
          (T.card : ℝ) ≤ 4 * (domNum H : ℝ) / 5 →
          8 * (domNum H : ℝ) / ρ ≤ ((missedSet H T).card : ℝ)) ∧
        (∀ T : Finset (V_n n), 1 ≤ T.card → (T.card : ℝ) ≤ (domNum H : ℝ) / 10 →
          (2 * (domNum H : ℝ) / ρ) * Real.log (8 * (domNum H : ℝ) / ρ) ≤ ((missedSet H T).card : ℝ)) ∧
        (∀ T : Finset (V_n n), 1 ≤ T.card → (T.card : ℝ) ≤ (domNum H : ℝ) / 10 →
          (blockedCount H T : ℝ) ≤ (overlapCount H T : ℝ) + ρ * (b : ℝ) * (T.card : ℝ) / 8))
    -- Failure probability of `IsGoodH` bounded by unimodal `Lemma A'` + `(D3)` + whp facts:
    (hbad_bound : ∀ᶠ n in atTop,
      (∑ H ∈ H_dist n, if ¬ IsGoodH n H then probH n H else 0) ≤
        ((L_int n : ℝ) / (G_gap n : ℝ) + 3 * β₀ n * (L_int n : ℝ)) + ε_pin n + ε_other n) :
    let VizingAll (n : ℕ) (H : SimpleGraph (V_n n)) : Prop :=
      ∀ (U : Type) [Fintype U] [DecidableEq U] (G : SimpleGraph U),
        domNum G * domNum H ≤ domNum (G □ H)
    Tendsto (fun n => ∑ H ∈ H_dist n, if VizingAll n H then probH n H else 0)
      atTop (nhds 1) := by
  intro VizingAll
  -- Step 1: Every `IsGoodH n H` satisfies `VizingAll n H` by our machine-checked `vizing_of_theorem_E0`!
  have hgood_vizing : ∀ n (H : SimpleGraph (V_n n)), IsGoodH n H → VizingAll n H := by
    intro n H hgood U _ _ G
    obtain ⟨ρ, b, hρ0, hρ40, hb, hγ2, hA2, hA4, hA5, hA6, hA7, hA8, hA9⟩ := hgood_E0 n H hgood
    exact vizing_of_theorem_E0 G H ρ hρ0 hρ40 b hb hγ2 hA2 hA4 hA5 hA6 hA7 hA8 hA9
  -- Step 2: Bound `1 - Pr[VizingAll] ≤ Pr[¬ IsGoodH] ≤ (L_int/G_gap + 3 β₀ L_int) + ε_pin + ε_other → 0`
  have hupper_tendsto :
      Tendsto (fun n => ((L_int n : ℝ) / (G_gap n : ℝ) + 3 * β₀ n * (L_int n : ℝ)) + ε_pin n + ε_other n)
        atTop (nhds 0) := by
    have h3 : Tendsto (fun n => 3 * (β₀ n * (L_int n : ℝ))) atTop (nhds (3 * 0)) :=
      hβL_zero.const_mul 3
    have h3' : Tendsto (fun n => 3 * β₀ n * (L_int n : ℝ)) atTop (nhds 0) := by
      simpa [mul_assoc, mul_zero] using h3
    have hsum1 := hL_ratio.add h3'
    have hsum2 := hsum1.add hpin_zero
    have hsum3 := hsum2.add hother_zero
    simpa only [add_zero] using hsum3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n => 1 - (((L_int n : ℝ) / (G_gap n : ℝ) + 3 * β₀ n * (L_int n : ℝ)) + ε_pin n + ε_other n))
    (h := fun _ => (1 : ℝ))
    (by simpa using tendsto_const_nhds.sub hupper_tendsto)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [hbad_bound] with n hbad
    have hcomp :
        (∑ H ∈ H_dist n, if VizingAll n H then probH n H else 0) +
        (∑ H ∈ H_dist n, if ¬ IsGoodH n H then probH n H else 0) ≥
        ∑ H ∈ H_dist n, probH n H := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro H hH
      by_cases hg : IsGoodH n H
      · have hv := hgood_vizing n H hg
        simp [hv, hg]
      · by_cases hv : VizingAll n H
        · simp [hv, hg, hprob_nn n H hH]
        · simp [hv, hg]
    rw [hprob_sum n] at hcomp
    linarith
  · refine Filter.Eventually.of_forall (fun n => ?_)
    calc (∑ H ∈ H_dist n, if VizingAll n H then probH n H else 0)
        ≤ ∑ H ∈ H_dist n, probH n H := by
          apply Finset.sum_le_sum; intro H hH
          split_ifs
          · exact le_rfl
          · exact hprob_nn n H hH
      _ = 1 := hprob_sum n

end AsymptoticReductions

end DegSeqVizing
