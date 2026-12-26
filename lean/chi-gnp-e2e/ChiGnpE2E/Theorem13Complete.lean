module

public import ChiGnpE2E.MainTheorem11
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Paper 13 — Completion of Theorem 1.3 (`Theorem13Complete`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Completes the remaining two clauses of Theorem 1.3 (exact breakdown above the lottery onset
`p* = 2 / ln n`) directly on native Mathlib `SimpleGraph (Fin n)` and `SimpleGraph.chromaticNumber`,
building on `ChiGnpE2E.Theorem13EndToEnd`:
1. `main_thm_1_3_part2_gnm`: Universal super-polynomial second-moment explosion in the uniform
   fixed-edge model `G(n, m)` (`m = ⌊(c / ln n) C(n, 2)⌋₊`) for every `c > 2`, every `c₀ > 0`,
   every `k n = K_all_gnp c n + O(1)`, and every coloring subset `A n` retaining
   `E_{G(n, m)}[Z_{A n}] ≥ c₀ * E_{G(n, m)}[Z_all]`.
2. `main_thm_1_3_part4_density_gnp`: For fixed `c ∈ (2, 4]` and every `0 < δ < 2 - 4 / c`,
   existence of an integer set `S : ℕ → Prop` of lower natural density at least `2 - 4 / c - δ`
   along which `Var_{G(n, p)}(Z_{≤ α_+}) / E_{G(n, p)}[Z_{≤ α_+}]^2 ≥ n^(δ / 8)` diverges
   polynomially.
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: Theorem 1.3(2) in `G(n, m)` -/

/-- Exact monochromatic-pair identity `F(σ) = n * (n / k - 1) / 2 + (1 / 2) * ∑ (|C_c| - n / k)^2`. -/
private lemma monoEdges_card_eq_bal_add_l2 {n k : ℕ} (hk : 1 ≤ k) (σ : Fin n → Fin k) :
    ((monoEdges σ).card : ℝ)
      = (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2
        + (1 / 2 : ℝ) * ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega : 0 < k)
  have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_card_colorClassFinset σ
  rw [card_monoEdges, Nat.cast_sum]
  have h1 : ∑ c : Fin k, (((colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
      = (1 / 2 : ℝ) * ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2 - (n : ℝ) / 2 := by
    have hpt : ∀ c : Fin k, (((colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
        = (1 / 2 : ℝ) * ((colorClassFinset σ c).card : ℝ) ^ 2
          - (1 / 2 : ℝ) * ((colorClassFinset σ c).card : ℝ) := fun c => by
      rw [choose_two_cast]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]; ring
  have h2 : ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
      = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - (n : ℝ) ^ 2 / (k : ℝ) := by
    have hpt : ∀ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
        = ((colorClassFinset σ c).card : ℝ) ^ 2
          - 2 * ((n : ℝ) / (k : ℝ)) * ((colorClassFinset σ c).card : ℝ)
          + ((n : ℝ) / (k : ℝ)) ^ 2 := fun c => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hk_pos]; ring
  rw [h1, h2]; field_simp [ne_of_gt hk_pos]; ring

/-- Pointwise comparison between `G(n, m)` and `G(n, p)` properness probabilities on colorings. -/
private lemma gnmProb_vs_gnpProb_isProperMap {n m k F_hi : ℕ} {p : ℝ}
    (hk : 1 ≤ k) (_hp0 : 0 ≤ p) (hp1 : p < 1)
    (hx0_le_Fhi : Nat.floor ((n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2) ≤ F_hi)
    (hFhi_m : F_hi + m < n.choose 2)
    (hm_ge : p * ((n.choose 2 - Nat.floor ((n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2) : ℕ) : ℝ) ≤ (m : ℝ)) :
    let N := n.choose 2
    let x₀ := Nat.floor ((n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2)
    let C₀ : ℝ := ((((N - x₀).choose m : ℕ) : ℝ) / (N.choose m : ℝ)) / (1 - p) ^ x₀
    0 < C₀ ∧
    (∀ σ : Fin n → Fin k,
      gnmProb n m (fun G => isProperMap G σ) ≤ C₀ * gnpProb n p (fun G => isProperMap G σ)) ∧
    (∀ σ : Fin n → Fin k, (monoEdges σ).card ≤ F_hi →
      C₀ * ((1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) / (1 - p)) ^ (F_hi - x₀)
          * gnpProb n p (fun G => isProperMap G σ)
        ≤ gnmProb n m (fun G => isProperMap G σ)) := by
  intro N x₀ C₀
  have h1p : 0 < 1 - p := by linarith
  have hNx0_pos : (0 : ℝ) < ((N - x₀ : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - x₀ by omega)
  have hNFhi_pos : (0 : ℝ) < ((N - F_hi : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - F_hi by omega)
  have hP0_pos : 0 < (((N - x₀).choose m : ℕ) : ℝ) / (N.choose m : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hC₀_pos : 0 < C₀ := div_pos hP0_pos (pow_pos h1p _)
  have hF_ge_x0 : ∀ σ : Fin n → Fin k, x₀ ≤ (monoEdges σ).card := by
    intro σ
    have hid := monoEdges_card_eq_bal_add_l2 hk σ
    have hsq : 0 ≤ ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hge : (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2 ≤ ((monoEdges σ).card : ℝ) := by linarith
    dsimp only [x₀]
    by_cases hneg : (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2 ≤ 0
    · rw [Nat.floor_eq_zero.mpr (by linarith)]; exact Nat.zero_le _
    · exact Nat.floor_le_of_le hge
  refine ⟨hC₀_pos, ?_, ?_⟩
  · intro σ
    rw [gnmProb_isProperMap, gnpProb_isProperMap p, ← card_monoEdges σ]
    have hge := hF_ge_x0 σ
    set d := (monoEdges σ).card - x₀
    have hidx : N - (monoEdges σ).card = (N - x₀) - d := by omega
    have hch := choose_sub_div_choose_le_pow (N := N - x₀) (m := m) (by omega) (by omega) d
    have hpeff_ge : p ≤ (m : ℝ) / ((N - x₀ : ℕ) : ℝ) := (le_div_iff₀ hNx0_pos).mpr hm_ge
    have h1peff_nn : 0 ≤ 1 - (m : ℝ) / ((N - x₀ : ℕ) : ℝ) := by
      have : (m : ℝ) / ((N - x₀ : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hNx0_pos).mpr (by exact_mod_cast (show m ≤ N - x₀ by omega))
      linarith
    have hpow_le : (1 - (m : ℝ) / ((N - x₀ : ℕ) : ℝ)) ^ d ≤ (1 - p) ^ d :=
      pow_le_pow_left₀ h1peff_nn (by linarith) d
    have hNx0_ch_pos : (0 : ℝ) < (((N - x₀).choose m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hN_ch_pos : (0 : ℝ) < (N.choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1 : (((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / (N.choose m : ℝ)
        ≤ ((((N - x₀).choose m : ℕ) : ℝ) / (N.choose m : ℝ)) * (1 - p) ^ d := by
      have hmul := mul_le_mul_of_nonneg_left (le_trans hch hpow_le) hP0_pos.le
      rw [← hidx] at hmul
      have hcan : ((((N - x₀).choose m : ℕ) : ℝ) / (N.choose m : ℝ))
            * ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ))
          = (((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / (N.choose m : ℝ) := by
        field_simp [ne_of_gt hNx0_ch_pos, ne_of_gt hN_ch_pos]
      linarith
    have hpow_split : (1 - p) ^ (monoEdges σ).card = (1 - p) ^ x₀ * (1 - p) ^ d := by
      rw [← pow_add, Nat.add_sub_cancel' hge]
    rw [hpow_split]
    have hrew : C₀ * ((1 - p) ^ x₀ * (1 - p) ^ d)
        = ((((N - x₀).choose m : ℕ) : ℝ) / (N.choose m : ℝ)) * (1 - p) ^ d := by
      dsimp only [C₀]; field_simp [ne_of_gt (pow_pos h1p x₀)]
    linarith
  · intro σ hF_le
    rw [gnmProb_isProperMap, gnpProb_isProperMap p, ← card_monoEdges σ]
    have hge := hF_ge_x0 σ
    set d := (monoEdges σ).card - x₀
    have hd_le : d ≤ F_hi - x₀ := by omega
    have hidx : N - (monoEdges σ).card = (N - x₀) - d := by omega
    have hch_ge : (1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) ^ d
        ≤ (((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ) := by
      rw [hidx]
      have hind : ∀ r : ℕ, r ≤ F_hi - x₀ →
          (1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) ^ r
            ≤ (((N - x₀ - r).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ) := by
        intro r
        induction r with
        | zero =>
          intro _; simp [ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega : m ≤ N - x₀)))]
        | succ r ih =>
          intro hr
          have hstep_nat : (N - x₀ - r - m) * (N - x₀ - r).choose m
              = (N - x₀ - r) * (N - x₀ - (r + 1)).choose m := by
            have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ N - x₀ - r)
            have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ N - x₀ - (r + 1))
            have hsub1 : N - x₀ - r = (N - x₀ - (r + 1)) + 1 := by omega
            have hsub2 : N - x₀ - r - m = (N - x₀ - (r + 1) - m) + 1 := by omega
            have hfac1 : (N - x₀ - r).factorial = (N - x₀ - r) * (N - x₀ - (r + 1)).factorial := by
              conv_lhs => rw [hsub1, Nat.factorial_succ]
              rw [← hsub1]
            have hfac2 : (N - x₀ - r - m).factorial = (N - x₀ - r - m) * (N - x₀ - (r + 1) - m).factorial := by
              conv_lhs => rw [hsub2, Nat.factorial_succ]
              rw [← hsub2]
            have hpos_f : 0 < m.factorial * (N - x₀ - (r + 1) - m).factorial :=
              Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
            apply Nat.eq_of_mul_eq_mul_right hpos_f
            calc (N - x₀ - r - m) * (N - x₀ - r).choose m * (m.factorial * (N - x₀ - (r + 1) - m).factorial)
                = (N - x₀ - r).choose m * m.factorial * ((N - x₀ - r - m) * (N - x₀ - (r + 1) - m).factorial) := by ring
              _ = (N - x₀ - r).choose m * m.factorial * (N - x₀ - r - m).factorial := by rw [← hfac2]
              _ = (N - x₀ - r).factorial := h1
              _ = (N - x₀ - r) * (N - x₀ - (r + 1)).factorial := hfac1
              _ = (N - x₀ - r) * ((N - x₀ - (r + 1)).choose m * m.factorial * (N - x₀ - (r + 1) - m).factorial) := by rw [h2]
              _ = (N - x₀ - r) * (N - x₀ - (r + 1)).choose m * (m.factorial * (N - x₀ - (r + 1) - m).factorial) := by ring
          have hA_pos : (0 : ℝ) < ((N - x₀ - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - x₀ - r by omega)
          have hstep_R : (((N - x₀ - r - m : ℕ) : ℝ)) * (((N - x₀ - r).choose m : ℕ) : ℝ)
              = ((N - x₀ - r : ℕ) : ℝ) * (((N - x₀ - (r + 1)).choose m : ℕ) : ℝ) := by
            exact_mod_cast hstep_nat
          have hratio_eq : (((N - x₀ - (r + 1)).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ)
              = (1 - (m : ℝ) / ((N - x₀ - r : ℕ) : ℝ))
                  * ((((N - x₀ - r).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ)) := by
            have hsub_R : ((N - x₀ - r - m : ℕ) : ℝ) = ((N - x₀ - r : ℕ) : ℝ) - (m : ℝ) :=
              Nat.cast_sub (by omega)
            have hNx0_ch : (0 : ℝ) < (((N - x₀).choose m : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            rw [hsub_R] at hstep_R
            field_simp [ne_of_gt hA_pos, ne_of_gt hNx0_ch]
            linarith
          have hfac_ge : 1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ) ≤ 1 - (m : ℝ) / ((N - x₀ - r : ℕ) : ℝ) := by
            have hle : ((N - F_hi : ℕ) : ℝ) ≤ ((N - x₀ - r : ℕ) : ℝ) := by
              exact_mod_cast (show N - F_hi ≤ N - x₀ - r by omega)
            have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg m) hNFhi_pos hle
            linarith
          have h1m_nn : 0 ≤ 1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ) := by
            have : (m : ℝ) / ((N - F_hi : ℕ) : ℝ) ≤ 1 :=
              (div_le_one hNFhi_pos).mpr (by exact_mod_cast (show m ≤ N - F_hi by omega))
            linarith
          rw [pow_succ', hratio_eq]
          exact mul_le_mul hfac_ge (ih (by omega)) (pow_nonneg h1m_nn r) (le_trans h1m_nn hfac_ge)
      exact hind d hd_le
    have hrat_le1 : (1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) / (1 - p) ≤ 1 := by
      rw [div_le_one h1p]
      have hpeff_ge : p ≤ (m : ℝ) / ((N - F_hi : ℕ) : ℝ) := by
        have hle : ((N - F_hi : ℕ) : ℝ) ≤ ((N - x₀ : ℕ) : ℝ) := by
          exact_mod_cast (show N - F_hi ≤ N - x₀ by omega)
        exact le_trans ((le_div_iff₀ hNx0_pos).mpr hm_ge) (div_le_div_of_nonneg_left (Nat.cast_nonneg m) hNFhi_pos hle)
      linarith
    have hrat_nn : 0 ≤ (1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) / (1 - p) := by
      have : (m : ℝ) / ((N - F_hi : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hNFhi_pos).mpr (by exact_mod_cast (show m ≤ N - F_hi by omega))
      exact div_nonneg (by linarith) h1p.le
    have hpow_dec : ((1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) / (1 - p)) ^ (F_hi - x₀)
        ≤ ((1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) / (1 - p)) ^ d :=
      pow_le_pow_of_le_one hrat_nn hrat_le1 hd_le
    have hpow_split : (1 - p) ^ (monoEdges σ).card = (1 - p) ^ x₀ * (1 - p) ^ d := by
      rw [← pow_add, Nat.add_sub_cancel' hge]
    have hNx0_ch_pos : (0 : ℝ) < (((N - x₀).choose m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hN_ch_pos : (0 : ℝ) < (N.choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    calc C₀ * ((1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) / (1 - p)) ^ (F_hi - x₀)
            * (1 - p) ^ (monoEdges σ).card
        ≤ C₀ * ((1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) / (1 - p)) ^ d
            * (1 - p) ^ (monoEdges σ).card :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_dec hC₀_pos.le) (pow_nonneg h1p.le _)
      _ = ((((N - x₀).choose m : ℕ) : ℝ) / (N.choose m : ℝ))
            * (1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) ^ d := by
          rw [hpow_split, div_pow]
          dsimp only [C₀]
          field_simp [ne_of_gt (pow_pos h1p x₀), ne_of_gt (pow_pos h1p d)]
      _ ≤ ((((N - x₀).choose m : ℕ) : ℝ) / (N.choose m : ℝ))
            * ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / (((N - x₀).choose m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hch_ge hP0_pos.le
      _ = (((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / (N.choose m : ℝ) := by
          field_simp [ne_of_gt hNx0_ch_pos, ne_of_gt hN_ch_pos]

set_option maxHeartbeats 600000 in
/-- Under `G(n, p)` with `q = -log (1 - p)` and mean-matched `ν`, the wide `L²`-ball
`{σ : ∑ (|C_c| - n/k)^2 ≤ 150000 * k / q}` retains at least `1 / 2` of `E_{G(n, p)}[Y_all(k)]`. -/
private lemma gnpExp_l2Ball_ge_half_all {n k a₀ : ℕ} {p ν : ℝ}
    (hk : (10 : ℕ) ^ 94 ≤ k) (_hp0 : 0 ≤ p) (hp_lt1 : p < 1)
    (hq0 : 0 < -Real.log (1 - p)) (hq1 : -Real.log (1 - p) ≤ 1 / 10000)
    (hν : 0 < ν) (hν_mean : finMean n (tiltedPMF n ν (-Real.log (1 - p))) = (n : ℝ) / (k : ℝ))
    (ha₀_le : a₀ ≤ n)
    (hinc : ∀ a < a₀, tiltedWeight ν (-Real.log (1 - p)) a ≤ tiltedWeight ν (-Real.log (1 - p)) (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < n → tiltedWeight ν (-Real.log (1 - p)) (a + 1) ≤ tiltedWeight ν (-Real.log (1 - p)) a)
    (ha₀_lo : 100 * (1 / Real.sqrt (-Real.log (1 - p))) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊4 * (1 / Real.sqrt (-Real.log (1 - p)))⌋₊ + 1 ≤ n)
    (hgap : |(n : ℝ) / (k : ℝ) - (a₀ : ℝ)| ≤ 240 * (1 / Real.sqrt (-Real.log (1 - p))))
    (hhigh : Real.sqrt (k : ℝ) * (1 / Real.sqrt (-Real.log (1 - p))) * (3 / 4 : ℝ) ^ k ≤ 1 / 1600)
    (hl2_sm : 1000 * Real.sqrt (k : ℝ) * (1 / Real.sqrt (-Real.log (1 - p))) * (4 / 5 : ℝ) ^ k ≤ 1 / 2) :
    let q := -Real.log (1 - p)
    let L2 := (Finset.univ : Finset (Fin n → Fin k)).filter (fun σ =>
      (∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2) ≤ 150000 * (k : ℝ) / q)
    (1 / 2 : ℝ) * gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      ≤ gnpExp n p (fun G => (coloringSubsetCount L2 G : ℝ)) := by
  intro q L2
  set σ₀ := 1 / Real.sqrt q
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega : 0 < k)
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_sq : σ₀ ^ 2 = 1 / q := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq0.le]
  have hZ_pos : 0 < tiltedZ n ν q := tiltedZ_pos n hν q
  have ha₀_hi1 : a₀ + ⌊σ₀⌋₊ + 1 ≤ n := by
    have hfl : ⌊σ₀⌋₊ ≤ ⌊4 * σ₀⌋₊ := Nat.floor_mono (by linarith)
    omega
  have ha₀_hi4 : a₀ + ⌊4 * σ₀⌋₊ ≤ n := by omega
  have hshift0 : |(n : ℝ) - (k : ℝ) * finMean n (tiltedPMF n ν q)|
      ≤ (1 / (10 : ℝ) ^ 21) * Real.sqrt (k : ℝ) * σ₀ := by
    rw [hν_mean, mul_div_cancel₀ (n : ℝ) hk_pos.ne', sub_self, abs_zero]; positivity
  have hPtot_lo := tiltedPMF_lclt_lower hk hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi1 hhigh hshift0
  have hmgf := tiltedPMF_exp_quad_mgf_le hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi4
  have hgap_sq : ((n : ℝ) / (k : ℝ) - (a₀ : ℝ)) ^ 2 ≤ 57600 / q := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hgap 2
    rw [sq_abs, mul_pow, hσ₀_sq] at h1
    linarith [show (240 : ℝ) ^ 2 * (1 / q) = 57600 / q by ring]
  set w := tiltedPMF n ν q
  set badProf := (Finset.univ : Finset (Fin k → Fin (n + 1))).filter (fun α =>
    ∑ c : Fin k, (α c : ℕ) = n ∧
      ¬ (∑ c : Fin k, (((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 ≤ 150000 * (k : ℝ) / q))
  have hPbad_le : (∑ α ∈ badProf, ∏ c : Fin k, w (α c : ℕ)) ≤ (4 / 5 : ℝ) ^ k := by
    have hquad_ge : ∀ α ∈ badProf,
        (7 / 8 : ℝ) * (k : ℝ) ≤ (q / 4) * ∑ c : Fin k, (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2 := by
      intro α hα
      have hgt : 150000 * (k : ℝ) / q < ∑ c : Fin k, (((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 :=
        lt_of_not_ge (Finset.mem_filter.mp hα).2.2
      have htri : ∑ c : Fin k, (((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
          ≤ 2 * ∑ c : Fin k, (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2
            + 2 * (k : ℝ) * ((n : ℝ) / (k : ℝ) - (a₀ : ℝ)) ^ 2 := by
        calc ∑ c : Fin k, (((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
            ≤ ∑ c : Fin k, (2 * (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2 + 2 * ((n : ℝ) / (k : ℝ) - (a₀ : ℝ)) ^ 2) := by
              refine Finset.sum_le_sum fun c _ => ?_
              have := sq_nonneg ((((α c : ℕ) : ℝ) - (a₀ : ℝ)) + ((n : ℝ) / (k : ℝ) - (a₀ : ℝ)))
              nlinarith
          _ = 2 * ∑ c : Fin k, (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2
                + 2 * (k : ℝ) * ((n : ℝ) / (k : ℝ) - (a₀ : ℝ)) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]; ring
      have hgap_mul : 2 * (k : ℝ) * ((n : ℝ) / (k : ℝ) - (a₀ : ℝ)) ^ 2 ≤ 115200 * (k : ℝ) / q := by
        have h1 := mul_le_mul_of_nonneg_left hgap_sq (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
        have h2 : 2 * (k : ℝ) * (57600 / q) = 115200 * (k : ℝ) / q := by ring
        linarith
      have hsum_ge : (7 / 2 : ℝ) * (k : ℝ) / q ≤ ∑ c : Fin k, (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2 := by
        have hpos_kq : 0 ≤ (k : ℝ) / q := by positivity
        have hrew : (7 / 2 : ℝ) * (k : ℝ) / q ≤ (150000 * (k : ℝ) / q - 115200 * (k : ℝ) / q) / 2 := by
          have hr : (150000 * (k : ℝ) / q - 115200 * (k : ℝ) / q) / 2 - (7 / 2 : ℝ) * (k : ℝ) / q
              = (17396.5 : ℝ) * ((k : ℝ) / q) := by ring
          linarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (show (0 : ℝ) ≤ q / 4 by positivity)
      have hcan : (q / 4) * ((7 / 2 : ℝ) * (k : ℝ) / q) = (7 / 8 : ℝ) * (k : ℝ) := by
        have hq_ne : q ≠ 0 := ne_of_gt hq0
        field_simp [hq_ne]; ring
      linarith
    have hmarkov : Real.exp ((7 / 8 : ℝ) * (k : ℝ)) * (∑ α ∈ badProf, ∏ c : Fin k, w (α c : ℕ))
        ≤ ∑ α : Fin k → Fin (n + 1),
            (∏ c : Fin k, (w (α c : ℕ) * Real.exp ((q / 4) * (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2))) := by
      rw [Finset.mul_sum]
      calc ∑ α ∈ badProf, Real.exp ((7 / 8 : ℝ) * (k : ℝ)) * (∏ c : Fin k, w (α c : ℕ))
          ≤ ∑ α ∈ badProf,
              Real.exp ((q / 4) * ∑ c : Fin k, (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2) * (∏ c : Fin k, w (α c : ℕ)) := by
            refine Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (hquad_ge α hα))
              (Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν q _)
        _ = ∑ α ∈ badProf,
              (∏ c : Fin k, (w (α c : ℕ) * Real.exp ((q / 4) * (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2))) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, mul_comm]
        _ ≤ ∑ α : Fin k → Fin (n + 1),
              (∏ c : Fin k, (w (α c : ℕ) * Real.exp ((q / 4) * (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2))) :=
            Finset.sum_le_univ_sum_of_nonneg fun α =>
              Finset.prod_nonneg fun _ _ => mul_nonneg (tiltedPMF_nonneg n hν q _) (Real.exp_pos _).le
    have hprod_id :
        ∑ α : Fin k → Fin (n + 1),
            (∏ c : Fin k, (w (α c : ℕ) * Real.exp ((q / 4) * (((α c : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2)))
          = (∑ a ∈ Finset.range (n + 1), w a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2)) ^ k := by
      rw [← Fintype.prod_sum (fun (_ : Fin k) (a : Fin (n + 1)) =>
        w (a : ℕ) * Real.exp ((q / 4) * (((a : ℕ) : ℝ) - (a₀ : ℝ)) ^ 2))]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun a => w a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2)) (n + 1)
    rw [hprod_id] at hmarkov
    have hmgf_pow : (∑ a ∈ Finset.range (n + 1), w a * Real.exp ((q / 4) * ((a : ℝ) - (a₀ : ℝ)) ^ 2)) ^ k
        ≤ (3 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (tiltedPMF_nonneg n hν q _) (Real.exp_pos _).le) hmgf k
    have hexp_ge : (15 / 8 : ℝ) ^ k ≤ Real.exp ((7 / 8 : ℝ) * (k : ℝ)) := by
      have h1 : (15 / 8 : ℝ) ≤ Real.exp (7 / 8 : ℝ) := by linarith [Real.add_one_le_exp (7 / 8 : ℝ)]
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 8) h1 k
      rw [← Real.exp_natCast_mul] at h2
      rwa [mul_comm (k : ℝ)] at h2
    have hdiv := (le_div_iff₀' (Real.exp_pos ((7 / 8 : ℝ) * (k : ℝ)))).mpr (le_trans hmarkov hmgf_pow)
    refine le_trans hdiv ?_
    calc (3 / 2 : ℝ) ^ k / Real.exp ((7 / 8 : ℝ) * (k : ℝ))
        ≤ (3 / 2 : ℝ) ^ k / (15 / 8 : ℝ) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_ge
      _ = (4 / 5 : ℝ) ^ k := by rw [← div_pow]; norm_num
  have hdiff_eq :
      gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
        - gnpExp n p (fun G => (coloringSubsetCount L2 G : ℝ))
      = (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k * (∑ α ∈ badProf, ∏ c : Fin k, w (α c : ℕ)) := by
    have hcomp_eq : ∀ G : SimpleGraph (Fin n),
        (Fintype.card (G.Coloring (Fin k)) : ℝ) - (coloringSubsetCount L2 G : ℝ)
          = (coloringSubsetCount ((Finset.univ : Finset (Fin n → Fin k)).filter (fun σ => σ ∉ L2)) G : ℝ) := by
      intro G
      rw [card_coloring_eq_sum_proper, coloringSubsetCount_eq_sum_indicator, coloringSubsetCount_eq_sum_indicator]
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Fin k))
        (fun σ => σ ∈ L2) (fun σ => if isProperMap G σ then (1 : ℝ) else 0)).symm
      have hL2_eq : (Finset.univ : Finset (Fin n → Fin k)).filter (fun σ => σ ∈ L2) = L2 := by
        ext σ; simp
      rw [hL2_eq] at hpart
      linarith
    have hexp_sub :
        gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
          - gnpExp n p (fun G => (coloringSubsetCount L2 G : ℝ))
        = gnpExp n p (fun G =>
            (coloringSubsetCount ((Finset.univ : Finset (Fin n → Fin k)).filter (fun σ => σ ∉ L2)) G : ℝ)) := by
      unfold gnpExp
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [← mul_sub, hcomp_eq G]
    rw [hexp_sub, gnpExp_coloringSubsetCount p]
    simp_rw [← card_monoEdges]
    set A_bad := (Finset.univ : Finset (Fin n → Fin k)).filter (fun σ => σ ∉ L2)
    have hfib : ∑ σ ∈ A_bad, (1 - p) ^ (monoEdges σ).card
        = ∑ α ∈ badProf,
            ∑ σ ∈ A_bad.filter (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ)),
              (1 - p) ^ (monoEdges σ).card := by
      let g : (Fin n → Fin k) → (Fin k → Fin (n + 1)) := fun σ c =>
        ⟨(colorClassFinset σ c).card, Nat.lt_succ_of_le (by
          calc (colorClassFinset σ c).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := by rw [Finset.card_univ, Fintype.card_fin])⟩
      have hmaps : ∀ σ ∈ A_bad, g σ ∈ badProf := by
        intro σ hσ
        rw [Finset.mem_filter] at hσ; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, sum_card_colorClassFinset σ, ?_⟩
        intro hle; exact hσ.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have hfw := Finset.sum_fiberwise_of_maps_to (g := g) hmaps (fun σ => (1 - p) ^ (monoEdges σ).card)
      rw [← hfw]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr (by
        ext σ; simp only [Finset.mem_filter, g, funext_iff, Fin.ext_iff]) fun _ _ => rfl
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hα_spec := Finset.mem_filter.mp hα
    have hfilt_eq : A_bad.filter (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ))
        = (Finset.univ : Finset (Fin n → Fin k)).filter (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ)) := by
      ext σ; simp only [A_bad, L2, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hprof hmem
      apply hα_spec.2.2
      have heq : (∑ c : Fin k, (((α c : ℕ) : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2)
          = ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 :=
        Finset.sum_congr rfl fun c _ => by rw [hprof c]
      rwa [heq]
    rw [hfilt_eq]
    have hconst : ∀ σ ∈ (Finset.univ : Finset (Fin n → Fin k)).filter
        (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ)),
        (1 - p) ^ (monoEdges σ).card = ∏ c : Fin k, (1 - p) ^ ((α c : ℕ).choose 2) := by
      intro σ hσ
      have hprof := (Finset.mem_filter.mp hσ).2
      rw [card_monoEdges, Finset.prod_pow_eq_pow_sum]
      congr 1; exact Finset.sum_congr rfl fun c _ => by rw [hprof c]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_id := card_maps_with_profile_mul_prod_factorial (fun c => (α c : ℕ)) hα_spec.2.1
    have hcard_R : (((Finset.univ : Finset (Fin n → Fin k)).filter
        (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ))).card : ℝ)
        = (n.factorial : ℝ) / (∏ c : Fin k, ((α c : ℕ).factorial : ℝ)) := by
      have hprod_pos : (0 : ℝ) < ∏ c : Fin k, ((α c : ℕ).factorial : ℝ) :=
        Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [eq_div_iff (ne_of_gt hprod_pos)]
      exact_mod_cast hcard_id
    rw [hcard_R]
    have hprod_w : ∏ c : Fin k, w (α c : ℕ)
        = (ν ^ n / (tiltedZ n ν q) ^ k)
            * (∏ c : Fin k, (1 - p) ^ ((α c : ℕ).choose 2))
            / (∏ c : Fin k, ((α c : ℕ).factorial : ℝ)) := by
      have hpt : ∀ c : Fin k, w (α c : ℕ)
          = (ν ^ (α c : ℕ) * (1 - p) ^ ((α c : ℕ).choose 2))
              / (((α c : ℕ).factorial : ℝ) * tiltedZ n ν q) := by
        intro c
        have hle : (α c : ℕ) ≤ n := Nat.lt_succ_iff.mp (α c).isLt
        simp only [w, tiltedPMF, hle, ↓reduceIte, tiltedWeight]
        have h1p : Real.exp (-q * (((α c : ℕ).choose 2 : ℕ) : ℝ)) = (1 - p) ^ ((α c : ℕ).choose 2) := by
          rw [← Real.exp_log (pow_pos (by linarith : 0 < 1 - p) _), Real.log_pow]
          dsimp only [q]; congr 1; ring
        rw [h1p]; ring
      simp_rw [hpt, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        hα_spec.2.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hprod_pos : (0 : ℝ) < ∏ c : Fin k, ((α c : ℕ).factorial : ℝ) :=
        Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
      field_simp [ne_of_gt hprod_pos, ne_of_gt (pow_pos hZ_pos k)]
    rw [hprod_w]
    have hprod_pos : (0 : ℝ) < ∏ c : Fin k, ((α c : ℕ).factorial : ℝ) :=
      Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    field_simp [ne_of_gt hprod_pos, ne_of_gt (pow_pos hν n), ne_of_gt (pow_pos hZ_pos k)]
  have hYall_eq := gnpExp_card_coloring_eq_tilted (n := n) (k := k) hp_lt1 hν
  have hPbad_half : (∑ α ∈ badProf, ∏ c : Fin k, w (α c : ℕ)) ≤ (1 / 2 : ℝ) * sumProb n k w n := by
    have hmul := mul_le_mul_of_nonneg_right hl2_sm (by positivity : (0 : ℝ) ≤ 1 / (1000 * Real.sqrt (k : ℝ) * σ₀))
    have hcan : 1000 * Real.sqrt (k : ℝ) * σ₀ * (4 / 5 : ℝ) ^ k * (1 / (1000 * Real.sqrt (k : ℝ) * σ₀))
        = (4 / 5 : ℝ) ^ k := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hk_pos), ne_of_gt hσ₀_pos]
    have hstep : (4 / 5 : ℝ) ^ k ≤ (1 / 2 : ℝ) * (1 / (1000 * Real.sqrt (k : ℝ) * σ₀)) := by linarith
    have hstep2 : (1 / 2 : ℝ) * (1 / (1000 * Real.sqrt (k : ℝ) * σ₀)) ≤ (1 / 2 : ℝ) * sumProb n k w n :=
      mul_le_mul_of_nonneg_left hPtot_lo (by norm_num)
    exact le_trans hPbad_le (le_trans hstep hstep2)
  have hpre_nn : 0 ≤ (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k := by positivity
  have hdiff_le :
      gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
        - gnpExp n p (fun G => (coloringSubsetCount L2 G : ℝ))
      ≤ (1 / 2 : ℝ) * gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
    rw [hdiff_eq, hYall_eq]
    have := mul_le_mul_of_nonneg_left hPbad_half hpre_nn
    linarith
  linarith

set_option maxHeartbeats 1600000 in
/-- Self-contained lottery class-size existence helper for `main_thm_1_3_part2_gnm`. -/
private lemma exists_lottery_class_size_gnm {c B η : ℝ} {n k a₀ : ℕ} {ν : ℝ}
    (hc2 : 2 < c) (hB1 : 1 ≤ B) (hη0 : 0 < η) (hη1 : η ≤ 1 / 8)
    (hn1000 : 1000 ≤ n) (hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (hlog_c : (200 * c + 400) / η ≤ Real.log (n : ℝ))
    (hlog_sq : 100 * Real.log ((56 / c ^ 2) * B * (Real.log (n : ℝ)) ^ 3 + 10) ≤ η * Real.log (n : ℝ))
    (hlog_n : (10 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / 2)
    (hp_pos : 0 < c / Real.log (n : ℝ)) (hp_half : c / Real.log (n : ℝ) ≤ 1 / 2)
    (hq_pos : 0 < -Real.log (1 - c / Real.log (n : ℝ)))
    (hk_lo : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ (k : ℝ))
    (hk_le_n : k ≤ n) (hk_B : 20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) ≤ (k : ℝ))
    (hν : 0 < ν) (ha₀_le : a₀ ≤ n)
    (hinc : ∀ j < a₀, tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) j
      ≤ tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) (j + 1))
    (hdec : ∀ j, a₀ ≤ j → j < n → tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) (j + 1)
      ≤ tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) j)
    (ha₀_lo : 100 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))⌋₊ + 1 ≤ n)
    (hs_lo : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ))
    (hs_hi : (n : ℝ) / (k : ℝ) ≤ (2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2)
    (hwa₀_lo : 1 / (12 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))))
      ≤ tiltedPMF n ν (-Real.log (1 - c / Real.log (n : ℝ))) a₀)
    (hwa₀_hi : tiltedPMF n ν (-Real.log (1 - c / Real.log (n : ℝ))) a₀
      ≤ 6 / (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))))
    (hgap : |(n : ℝ) / (k : ℝ) - (a₀ : ℝ)|
      ≤ 240 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ))))) :
    let q := -Real.log (1 - c / Real.log (n : ℝ))
    let σ₀ := 1 / Real.sqrt q
    ∃ aStar : ℕ, a₀ + ⌊σ₀ / 20⌋₊ < aStar ∧ aStar ≤ n
      ∧ tiltedPMF n ν q aStar ≤ 1 / 20
      ∧ B ≤ (k : ℝ) * tiltedPMF n ν q aStar
      ∧ (k : ℝ) * tiltedPMF n ν q aStar ≤ B * Real.exp (2 * Real.sqrt (2 * c) + 2)
      ∧ (1 - η) * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (aStar : ℝ) - (a₀ : ℝ)
      ∧ (aStar : ℝ) - (a₀ : ℝ) ≤ (1 + η) * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
  intro q σ₀
  set p := c / Real.log (n : ℝ)
  set w := tiltedPMF n ν q
  have hc0 : 0 < c := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_half]
  have hq_le2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_half]
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_sq : σ₀ ^ 2 = 1 / q := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
  have hσ_le : σ₀ ≤ 2 * (Real.log (n : ℝ) / c) := by
    have h1 : σ₀ ^ 2 ≤ Real.log (n : ℝ) / c := by
      rw [hσ₀_sq]
      calc 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp_pos hq_lo
        _ = Real.log (n : ℝ) / c := by dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
    have h2 : σ₀ ≤ σ₀ ^ 2 + 1 := by nlinarith only [sq_nonneg (σ₀ - 1)]
    have h3 : 1 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
    linarith
  have hσ₀_ge6 : 6 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hq_pos)]
    have hsq : Real.sqrt q ≤ 1 / 6 := by
      rw [Real.sqrt_le_iff]; constructor; norm_num
      have hp_sm : p ≤ 1 / 100 := by dsimp only [p]; rw [div_le_iff₀ hlog_pos]; linarith
      linarith
    linarith
  have ha₀_pos : 1 ≤ a₀ := by
    have h1 : (1 : ℝ) ≤ σ₀ ^ 2 := by nlinarith only [hσ₀_ge6]
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by linarith
    exact_mod_cast this
  have hmode_l : tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀ := by
    have h1 := hinc (a₀ - 1) (by omega); rwa [Nat.sub_add_cancel ha₀_pos] at h1
  have hmode_r : tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀ := hdec a₀ le_rfl (by omega)
  have hwa₀_le1 : w a₀ ≤ 1 := by
    have h1 : 6 / σ₀ ≤ 1 := (div_le_one hσ₀_pos).mpr hσ₀_ge6
    have h2 : w a₀ ≤ 6 / σ₀ := hwa₀_hi
    linarith
  have hZ_pos : 0 < tiltedZ n ν q := tiltedZ_pos n hν q
  have hsqrt2c_pos : 0 < Real.sqrt (2 / c) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2c_le1 : Real.sqrt (2 / c) ≤ 1 := by
    rw [Real.sqrt_le_one]; rw [div_le_one hc0]; linarith
  have h240_le : 240 * σ₀ ≤ (0.3 / c) * (Real.log (n : ℝ)) ^ 2 := by
    have h2 : 240 * σ₀ ≤ 480 * (Real.log (n : ℝ) / c) := by linarith
    have hrew : (0.3 / c) * (Real.log (n : ℝ)) ^ 2 = 0.3 * Real.log (n : ℝ) * (Real.log (n : ℝ) / c) := by ring
    rw [hrew]
    have hnn : 0 ≤ Real.log (n : ℝ) / c := by positivity
    have hlog2000 : 1600 ≤ Real.log (n : ℝ) := by
      have h1 := (div_le_iff₀ hη0).mp hlog_c; linarith
    nlinarith only [h2, hlog2000, hnn]
  have ha₀_ge_log : (1 / c) * (Real.log (n : ℝ)) ^ 2 ≤ (a₀ : ℝ) := by
    have h1 : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 - (0.3 / c) * (Real.log (n : ℝ)) ^ 2
        = (1 / c) * (Real.log (n : ℝ)) ^ 2 := by ring
    linarith [(abs_le.mp hgap).2]
  have ha₀_ub : (a₀ : ℝ) ≤ (3 / c) * (Real.log (n : ℝ)) ^ 2 := by
    have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / c := by positivity
    have h1 : (2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 + (0.3 / c) * (Real.log (n : ℝ)) ^ 2
        ≤ (3 / c) * (Real.log (n : ℝ)) ^ 2 := by
      have hrew : (3 / c) * (Real.log (n : ℝ)) ^ 2
          - ((2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 + (0.3 / c) * (Real.log (n : ℝ)) ^ 2)
          = 0.4 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
      linarith
    linarith [(abs_le.mp hgap).1]
  set u_max := ⌊2 * Real.sqrt (2 / c) * Real.log (n : ℝ)⌋₊
  have ha₀_umax_le : a₀ + u_max ≤ n := by
    have hu_le : (u_max : ℝ) ≤ 2 * Real.sqrt (2 / c) * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have h2_le : 2 * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : Real.sqrt (2 / c) ≤ Real.log (n : ℝ) / c := by
        have hlc : 1 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1 hlog_pos.le
      have hrew : 2 * (Real.log (n : ℝ) / c * Real.log (n : ℝ)) = (2 / c) * (Real.log (n : ℝ)) ^ 2 := by ring
      nlinarith only [hmul, hrew]
    have hsum_r : ((a₀ + u_max : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / c := by positivity
      have h5 : (3 / c) * (Real.log (n : ℝ)) ^ 2 + (2 / c) * (Real.log (n : ℝ)) ^ 2
          ≤ (10 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by
        have hrew : (10 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
            - ((3 / c) * (Real.log (n : ℝ)) ^ 2 + (2 / c) * (Real.log (n : ℝ)) ^ 2)
            = 5 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
        linarith
      linarith
    exact_mod_cast hsum_r
  have h1_le_005 : (1 : ℝ) ≤ 0.05 * (Real.sqrt (2 / c) * Real.log (n : ℝ)) := by
    have h1 : 200 ≤ Real.sqrt (2 / c) * Real.log (n : ℝ) := by
      have hsq : (200 : ℝ) ^ 2 ≤ (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
        have hlc : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
        have hrew : (2 / c) * (Real.log (n : ℝ)) ^ 2 = 2 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
        rw [hrew]; nlinarith only [hlc, hlog_ge1, hc0]
      have hsr := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 200), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hlog_pos.le] at hsr
      exact hsr
    linarith
  have hex : ∃ u : ℕ, u ≤ u_max ∧ (k : ℝ) * w (a₀ + u) < B := by
    refine ⟨u_max, le_rfl, ?_⟩
    have humax_ge : 1.9 * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (u_max : ℝ) := by
      have hfl := Nat.lt_floor_add_one (2 * Real.sqrt (2 / c) * Real.log (n : ℝ))
      linarith
    have humax1_ge : 1.8 * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (u_max : ℝ) - 1 := by linarith
    have hw_ub : w (a₀ + u_max) ≤ Real.exp (-q / 2 * (u_max : ℝ) * ((u_max : ℝ) - 1)) := by
      have hle := tiltedWeight_add_le hν hq_pos.le a₀ hmode_r u_max
      have hrat : w (a₀ + u_max) = w a₀ * (tiltedWeight ν q (a₀ + u_max) / tiltedWeight ν q a₀) := by
        simp only [w, tiltedPMF, ha₀_umax_le, ha₀_le, ↓reduceIte]
        field_simp [ne_of_gt hZ_pos, ne_of_gt (tiltedWeight_pos hν q a₀)]
      rw [hrat]
      have hdiv : tiltedWeight ν q (a₀ + u_max) / tiltedWeight ν q a₀
          ≤ Real.exp (-q / 2 * (u_max : ℝ) * ((u_max : ℝ) - 1)) :=
        (div_le_iff₀ (tiltedWeight_pos hν q a₀)).mpr (by linarith)
      calc w a₀ * (tiltedWeight ν q (a₀ + u_max) / tiltedWeight ν q a₀)
          ≤ 1 * Real.exp (-q / 2 * (u_max : ℝ) * ((u_max : ℝ) - 1)) :=
            mul_le_mul hwa₀_le1 hdiv (div_nonneg (tiltedWeight_pos hν q _).le (tiltedWeight_pos hν q a₀).le) zero_le_one
        _ = Real.exp (-q / 2 * (u_max : ℝ) * ((u_max : ℝ) - 1)) := one_mul _
    have hexp_arg : 2 * Real.log (n : ℝ) ≤ q / 2 * (u_max : ℝ) * ((u_max : ℝ) - 1) := by
      have hprod := mul_le_mul humax_ge humax1_ge (by positivity) (by positivity)
      have hsq : (1.9 * Real.sqrt (2 / c) * Real.log (n : ℝ)) * (1.8 * Real.sqrt (2 / c) * Real.log (n : ℝ))
          = 3.42 * (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
        have h1 : Real.sqrt (2 / c) * Real.sqrt (2 / c) = 2 / c := Real.mul_self_sqrt (by positivity)
        calc (1.9 * Real.sqrt (2 / c) * Real.log (n : ℝ)) * (1.8 * Real.sqrt (2 / c) * Real.log (n : ℝ))
            = 3.42 * (Real.sqrt (2 / c) * Real.sqrt (2 / c)) * (Real.log (n : ℝ)) ^ 2 := by ring
          _ = 3.42 * (2 / c) * (Real.log (n : ℝ)) ^ 2 := by rw [h1]
      have hmul := mul_le_mul (show p / 2 ≤ q / 2 by linarith) (hsq ▸ hprod) (by positivity) (by positivity)
      have hcan : p / 2 * (3.42 * (2 / c) * (Real.log (n : ℝ)) ^ 2) = 3.42 * Real.log (n : ℝ) := by
        dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
      linarith
    have hw_n2 : w (a₀ + u_max) ≤ 1 / (n : ℝ) ^ 2 := by
      calc w (a₀ + u_max) ≤ Real.exp (-(2 * Real.log (n : ℝ))) := le_trans hw_ub (Real.exp_le_exp.mpr (by linarith))
        _ = 1 / (n : ℝ) ^ 2 := by
            rw [Real.exp_neg, show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              Real.exp_natCast_mul, Real.exp_log hn_pos, one_div]
    have hkn : (k : ℝ) * w (a₀ + u_max) ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
      mul_le_mul (by exact_mod_cast hk_le_n) hw_n2 (tiltedPMF_nonneg n hν q _) hn_pos.le
    have hcan : (n : ℝ) * (1 / (n : ℝ) ^ 2) = 1 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
    have h1n : 1 / (n : ℝ) < 1 := by rw [div_lt_one hn_pos]; exact_mod_cast (by omega : 1 < n)
    linarith
  set u_hi := Nat.find hex
  have hu_hi_spec : u_hi ≤ u_max ∧ (k : ℝ) * w (a₀ + u_hi) < B := Nat.find_spec hex
  have hk_wa₀_ge : B ≤ (k : ℝ) * w a₀ := by
    have h1 : (k : ℝ) * (1 / (12 * σ₀)) ≤ (k : ℝ) * w a₀ :=
      mul_le_mul_of_nonneg_left hwa₀_lo (Nat.cast_nonneg k)
    have h2 : (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) ≤ (k : ℝ) * (1 / (12 * σ₀)) := by
      have hden : 12 * σ₀ ≤ 24 * (Real.log (n : ℝ) / c) := by linarith
      have hinv : 1 / (24 * (Real.log (n : ℝ) / c)) ≤ 1 / (12 * σ₀) :=
        one_div_le_one_div_of_le (by positivity) hden
      have hmul := mul_le_mul hk_lo hinv (by positivity) (by positivity)
      have hcan : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) * (1 / (24 * (Real.log (n : ℝ) / c)))
          = (n : ℝ) / ((55.2 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) := by
        field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]; ring
      have hle : (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3)
          ≤ (n : ℝ) / ((55.2 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity)
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hc0.le 2)) (by positivity))
      linarith
    have hB_le : B ≤ (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      have h1' : Real.log (B * ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3)) ≤ Real.log (n : ℝ) := by
        have hrew : B * ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3)
            ≤ (56 / c ^ 2) * B * (Real.log (n : ℝ)) ^ 3 + 10 := by linarith
        have hlog_le := Real.log_le_log (by positivity) hrew
        nlinarith only [hlog_sq, hlog_le, hη1, hlog_pos]
      have hexp := Real.exp_le_exp.mpr h1'
      rw [Real.exp_log (by positivity), Real.exp_log hn_pos] at hexp
      exact hexp
    linarith
  have hu_hi_pos : 1 ≤ u_hi := by
    by_contra h0; push Not at h0
    have hz : u_hi = 0 := by omega
    have hlt := hu_hi_spec.2
    rw [hz, Nat.add_zero] at hlt
    linarith
  set uStar := u_hi - 1
  set aStar := a₀ + uStar
  have haStar_le_n : aStar ≤ n := by omega
  have hB_le_kw : B ≤ (k : ℝ) * w aStar := by
    have hnot := Nat.find_min hex (show uStar < u_hi by omega)
    by_contra hlt; push Not at hlt
    exact hnot ⟨by omega, hlt⟩
  have huStar_ub : (uStar : ℝ) ≤ (1 + η) * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
    have hrat_w : w aStar = w a₀ * (tiltedWeight ν q aStar / tiltedWeight ν q a₀) := by
      simp only [w, tiltedPMF, haStar_le_n, ha₀_le, ↓reduceIte]
      field_simp [ne_of_gt hZ_pos, ne_of_gt (tiltedWeight_pos hν q a₀)]
    have hle_wt := tiltedWeight_add_le hν hq_pos.le a₀ hmode_r uStar
    have hw_ub : w aStar ≤ Real.exp (-q / 2 * (uStar : ℝ) * ((uStar : ℝ) - 1)) := by
      rw [hrat_w]
      have hdiv : tiltedWeight ν q aStar / tiltedWeight ν q a₀
          ≤ Real.exp (-q / 2 * (uStar : ℝ) * ((uStar : ℝ) - 1)) :=
        (div_le_iff₀ (tiltedWeight_pos hν q a₀)).mpr (by linarith)
      calc w a₀ * (tiltedWeight ν q aStar / tiltedWeight ν q a₀)
          ≤ 1 * Real.exp (-q / 2 * (uStar : ℝ) * ((uStar : ℝ) - 1)) :=
            mul_le_mul hwa₀_le1 hdiv (div_nonneg (tiltedWeight_pos hν q _).le (tiltedWeight_pos hν q a₀).le) zero_le_one
        _ = Real.exp (-q / 2 * (uStar : ℝ) * ((uStar : ℝ) - 1)) := one_mul _
    have h1_le_exp : 1 ≤ (n : ℝ) * Real.exp (-q / 2 * (uStar : ℝ) * ((uStar : ℝ) - 1)) := by
      have h1 : (k : ℝ) * w aStar ≤ (n : ℝ) * Real.exp (-q / 2 * (uStar : ℝ) * ((uStar : ℝ) - 1)) :=
        mul_le_mul (by exact_mod_cast hk_le_n) hw_ub (tiltedPMF_nonneg n hν q _) hn_pos.le
      linarith
    have hlog := Real.log_le_log zero_lt_one h1_le_exp
    rw [Real.log_one, Real.log_mul (ne_of_gt hn_pos) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hq_u : (p / 2) * (uStar : ℝ) * ((uStar : ℝ) - 1) ≤ Real.log (n : ℝ) := by
      by_cases hu0 : uStar = 0
      · simp [hu0]; exact hlog_pos.le
      · have hu1 : (1 : ℝ) ≤ (uStar : ℝ) := by exact_mod_cast (show 1 ≤ uStar by omega)
        have hnn : 0 ≤ (uStar : ℝ) * ((uStar : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
        have h1 := mul_le_mul_of_nonneg_right (show p / 2 ≤ q / 2 by linarith) hnn
        linarith
    have hquad : (uStar : ℝ) * ((uStar : ℝ) - 1) ≤ (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : (uStar : ℝ) * ((uStar : ℝ) - 1) ≤ Real.log (n : ℝ) / (p / 2) :=
        (le_div_iff₀' (by positivity : 0 < p / 2)).mpr (by linarith)
      have hcan : Real.log (n : ℝ) / (p / 2) = (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
        dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
      linarith
    have hsq : ((uStar : ℝ) - 1 / 2) ^ 2 ≤ ((1 + η / 2) * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2 := by
      have h1 : ((uStar : ℝ) - 1 / 2) ^ 2 = (uStar : ℝ) * ((uStar : ℝ) - 1) + 1 / 4 := by ring
      have h2 : ((1 + η / 2) * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2
          = (1 + η / 2) ^ 2 * (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h3 : 1 / 4 ≤ η * (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
        have hlc : 200 / η ≤ Real.log (n : ℝ) / c := by
          have h1' := (div_le_iff₀ hη0).mp hlog_c
          rw [div_le_div_iff₀ hη0 hc0]
          nlinarith only [h1', hη0, hc0]
        have hlc2 := mul_le_mul_of_nonneg_left hlc hη0.le
        have hcan : η * (200 / η) = 200 := by field_simp [ne_of_gt hη0]
        have hlog1 : 1 ≤ Real.log (n : ℝ) := by linarith
        have hnn : 0 ≤ η * (Real.log (n : ℝ) / c) := by positivity
        have hrew : η * (2 / c) * (Real.log (n : ℝ)) ^ 2 = 2 * (η * (Real.log (n : ℝ) / c)) * Real.log (n : ℝ) := by ring
        rw [hrew]; nlinarith only [hlc2, hcan, hlog1, hnn]
      have h4 : (1 + η / 2) ^ 2 ≥ 1 + η := by nlinarith [sq_nonneg η]
      have hnn : 0 ≤ (2 / c) * (Real.log (n : ℝ)) ^ 2 := by positivity
      nlinarith only [h1, h2, h3, h4, hquad, hnn]
    have hsr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity : 0 ≤ (1 + η / 2) * Real.sqrt (2 / c) * Real.log (n : ℝ))] at hsr
    have habs : (uStar : ℝ) - 1 / 2 ≤ (1 + η / 2) * Real.sqrt (2 / c) * Real.log (n : ℝ) :=
      le_trans (le_abs_self _) (by rwa [Real.sqrt_sq_eq_abs] at hsr)
    have hhalf_le : (1 / 2 : ℝ) ≤ (η / 2) * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
      have hsq2 : (1 : ℝ) ≤ (η * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2 := by
        have h2 : (η * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2
            = 2 * (η * (Real.log (n : ℝ) / c)) * (η * Real.log (n : ℝ)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [h2]
        have h1' : 200 * c + 400 ≤ η * Real.log (n : ℝ) := by linarith [(div_le_iff₀ hη0).mp hlog_c]
        have h3 : 200 ≤ η * (Real.log (n : ℝ) / c) := by
          rw [show η * (Real.log (n : ℝ) / c) = (η * Real.log (n : ℝ)) / c by ring, le_div_iff₀ hc0]
          linarith
        nlinarith only [h1', h3, hc0]
      have hsr2 := Real.sqrt_le_sqrt hsq2
      rw [Real.sqrt_one, Real.sqrt_sq (by positivity)] at hsr2
      linarith
    linarith
  have hu_hi_le_n : a₀ + u_hi ≤ n := by omega
  have hu_hi_le_ub : (u_hi : ℝ) ≤ (1 + η) * Real.sqrt (2 / c) * Real.log (n : ℝ) + 1 := by
    have : (u_hi : ℝ) = (uStar : ℝ) + 1 := by exact_mod_cast (show u_hi = uStar + 1 by omega)
    linarith
  have hstep_ratio : tiltedWeight ν q aStar / tiltedWeight ν q (a₀ + u_hi)
      ≤ Real.exp (2 * Real.sqrt (2 * c) + 2) := by
    have heq_succ : a₀ + u_hi = aStar + 1 := by omega
    rw [heq_succ]
    have hrat_eq : tiltedWeight ν q aStar / tiltedWeight ν q (aStar + 1)
        = (((aStar + 1 : ℕ) : ℝ) / ν) * Real.exp (q * (aStar : ℝ)) := by
      unfold tiltedWeight
      have hfac : ((aStar + 1).factorial : ℝ) = ((aStar + 1 : ℕ) : ℝ) * (aStar.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ aStar
      have hch : (((aStar + 1).choose 2 : ℕ) : ℝ) = ((aStar.choose 2 : ℕ) : ℝ) + (aStar : ℝ) := by
        exact_mod_cast (show (aStar + 1).choose 2 = aStar.choose 2 + aStar by
          simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ aStar 1)
      rw [pow_succ, hfac, hch]
      have hexp_s : Real.exp (-q * (((aStar.choose 2 : ℕ) : ℝ) + (aStar : ℝ)))
          = Real.exp (-q * ((aStar.choose 2 : ℕ) : ℝ)) * Real.exp (-(q * (aStar : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_s, Real.exp_neg]
      have hfac_p : (0 : ℝ) < (aStar.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      field_simp [ne_of_gt hν, ne_of_gt (pow_pos hν aStar), ne_of_gt hfac_p,
        (Real.exp_pos (-q * ((aStar.choose 2 : ℕ) : ℝ))).ne', (Real.exp_pos (q * (aStar : ℝ))).ne']
    rw [hrat_eq]
    have hmode_rat : ((a₀ : ℝ) / ν) * Real.exp (q * ((a₀ - 1 : ℕ) : ℝ)) ≤ 1 := by
      have h1 : tiltedWeight ν q (a₀ - 1) / tiltedWeight ν q a₀ ≤ 1 :=
        (div_le_one (tiltedWeight_pos hν q a₀)).mpr hmode_l
      have h2 : tiltedWeight ν q (a₀ - 1) / tiltedWeight ν q a₀
          = ((a₀ : ℝ) / ν) * Real.exp (q * ((a₀ - 1 : ℕ) : ℝ)) := by
        set m := a₀ - 1
        have hm1 : a₀ = m + 1 := by omega
        rw [hm1]; unfold tiltedWeight
        have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ m
        have hch : (((m + 1).choose 2 : ℕ) : ℝ) = ((m.choose 2 : ℕ) : ℝ) + (m : ℝ) := by
          exact_mod_cast (show (m + 1).choose 2 = m.choose 2 + m by
            simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ m 1)
        rw [pow_succ, hfac, hch]
        have hexp_s : Real.exp (-q * (((m.choose 2 : ℕ) : ℝ) + (m : ℝ)))
            = Real.exp (-q * ((m.choose 2 : ℕ) : ℝ)) * Real.exp (-(q * (m : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_s, Real.exp_neg]
        have hfac_p : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        field_simp [ne_of_gt hν, ne_of_gt (pow_pos hν m), ne_of_gt hfac_p,
          (Real.exp_pos (-q * ((m.choose 2 : ℕ) : ℝ))).ne', (Real.exp_pos (q * (m : ℝ))).ne']
      linarith
    have ha₀_rpos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
    have hstep1 : (((aStar + 1 : ℕ) : ℝ) / ν) * Real.exp (q * (aStar : ℝ))
        = (((aStar + 1 : ℕ) : ℝ) / (a₀ : ℝ)) * Real.exp (q * ((uStar : ℝ) + 1))
            * (((a₀ : ℝ) / ν) * Real.exp (q * ((a₀ - 1 : ℕ) : ℝ))) := by
      have hcast_a : (aStar : ℝ) = ((a₀ - 1 : ℕ) : ℝ) + ((uStar : ℝ) + 1) := by
        dsimp only [aStar]; rw [Nat.cast_sub ha₀_pos, Nat.cast_one]; push_cast; ring
      rw [hcast_a, mul_add, Real.exp_add]
      field_simp [ne_of_gt ha₀_rpos, ne_of_gt hν]
    rw [hstep1]
    have hle1 : (((aStar + 1 : ℕ) : ℝ) / (a₀ : ℝ)) * Real.exp (q * ((uStar : ℝ) + 1))
          * (((a₀ : ℝ) / ν) * Real.exp (q * ((a₀ - 1 : ℕ) : ℝ)))
        ≤ (((aStar + 1 : ℕ) : ℝ) / (a₀ : ℝ)) * Real.exp (q * ((uStar : ℝ) + 1)) :=
      mul_le_of_le_one_right (by positivity) hmode_rat
    refine le_trans hle1 ?_
    have hfrac_le : ((aStar + 1 : ℕ) : ℝ) / (a₀ : ℝ) ≤ Real.exp 1 := by
      have h1 : ((aStar + 1 : ℕ) : ℝ) ≤ 2 * (a₀ : ℝ) := by
        have hu_le_a0 : (uStar : ℝ) + 1 ≤ (a₀ : ℝ) := by
          have h1' : (1 + η) * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
            have : (1 + η) * Real.sqrt (2 / c) ≤ 2 := by nlinarith only [hη1, hsqrt2c_le1, hsqrt2c_pos]
            nlinarith only [this, hlog_pos]
          have h2' : 2 * Real.log (n : ℝ) + 1 ≤ (1 / c) * (Real.log (n : ℝ)) ^ 2 := by
            have hlc : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
            have hrew : (1 / c) * (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
            rw [hrew]; nlinarith only [hlc, hlog_ge1, hc0]
          linarith
        dsimp only [aStar]; push_cast; linarith
      have h2 : ((aStar + 1 : ℕ) : ℝ) / (a₀ : ℝ) ≤ 2 := (div_le_iff₀ ha₀_rpos).mpr h1
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hqu_le : q * ((uStar : ℝ) + 1) ≤ 2 * Real.sqrt (2 * c) + 1 := by
      have hq_ub : q ≤ (c / Real.log (n : ℝ)) * (1 + c / Real.log (n : ℝ)) := by
        dsimp only [p] at hq_hi; nlinarith only [hq_hi]
      have h1 : (c / Real.log (n : ℝ)) * (1 + c / Real.log (n : ℝ)) ≤ (1.01 : ℝ) * (c / Real.log (n : ℝ)) := by
        have hcl : c / Real.log (n : ℝ) ≤ 1 / 1000 := by
          rw [div_le_iff₀ hlog_pos]; linarith
        nlinarith only [hcl, hp_pos]
      have h2 : q * (uStar : ℝ) ≤ 2 * Real.sqrt (2 * c) := by
        have hmul := mul_le_mul (le_trans hq_ub h1) huStar_ub (Nat.cast_nonneg uStar) (by positivity)
        have hcan : (1.01 : ℝ) * (c / Real.log (n : ℝ)) * ((1 + η) * Real.sqrt (2 / c) * Real.log (n : ℝ))
            = (1.01 * (1 + η)) * (c * Real.sqrt (2 / c)) := by
          field_simp [ne_of_gt hlog_pos]
        have hsq_id : c * Real.sqrt (2 / c) = Real.sqrt (2 * c) := by
          calc c * Real.sqrt (2 / c)
              = Real.sqrt (c ^ 2) * Real.sqrt (2 / c) := by rw [Real.sqrt_sq hc0.le]
            _ = Real.sqrt (c ^ 2 * (2 / c)) := (Real.sqrt_mul (sq_nonneg c) _).symm
            _ = Real.sqrt (2 * c) := by congr 1; field_simp [hc0.ne']
        rw [hcan, hsq_id] at hmul
        have h101 : 1.01 * (1 + η) ≤ 2 := by linarith
        nlinarith only [hmul, h101, Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * c)]
      have hq1 : q ≤ 1 := by
        have : p ≤ 1 / 100 := by dsimp only [p]; rw [div_le_iff₀ hlog_pos]; linarith
        linarith
      nlinarith only [h2, hq1]
    calc (((aStar + 1 : ℕ) : ℝ) / (a₀ : ℝ)) * Real.exp (q * ((uStar : ℝ) + 1))
        ≤ Real.exp 1 * Real.exp (2 * Real.sqrt (2 * c) + 1) :=
          mul_le_mul hfrac_le (Real.exp_le_exp.mpr hqu_le) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (2 * Real.sqrt (2 * c) + 2) := by rw [← Real.exp_add]; congr 1; ring
  have hkw_ub : (k : ℝ) * w aStar ≤ B * Real.exp (2 * Real.sqrt (2 * c) + 2) := by
    have hrat_w : w aStar = w (a₀ + u_hi) * (tiltedWeight ν q aStar / tiltedWeight ν q (a₀ + u_hi)) := by
      simp only [w, tiltedPMF, haStar_le_n, hu_hi_le_n, ↓reduceIte]
      field_simp [ne_of_gt hZ_pos, ne_of_gt (tiltedWeight_pos hν q (a₀ + u_hi))]
    rw [hrat_w, ← mul_assoc]
    exact mul_le_mul hu_hi_spec.2.le hstep_ratio
      (div_nonneg (tiltedWeight_pos hν q aStar).le (tiltedWeight_pos hν q (a₀ + u_hi)).le) (by positivity)
  have huStar_lb : (1 - η) * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (uStar : ℝ) := by
    have hwt_lb : ∀ u : ℕ,
        tiltedWeight ν q a₀ * ((a₀ : ℝ) / ((a₀ + u : ℕ) : ℝ)) ^ u
            * Real.exp (-q * (u : ℝ) * ((u : ℝ) + 1) / 2)
          ≤ tiltedWeight ν q (a₀ + u) := by
      intro u
      induction u with
      | zero => simp
      | succ u ih =>
        have hstep_r : tiltedWeight ν q (a₀ + (u + 1)) / tiltedWeight ν q (a₀ + u)
            = (ν / ((a₀ + u + 1 : ℕ) : ℝ)) * Real.exp (-q * ((a₀ + u : ℕ) : ℝ)) := by
          unfold tiltedWeight
          have hfac : ((a₀ + (u + 1)).factorial : ℝ) = ((a₀ + u + 1 : ℕ) : ℝ) * ((a₀ + u).factorial : ℝ) := by
            have : a₀ + (u + 1) = (a₀ + u) + 1 := by omega
            rw [this]; exact_mod_cast Nat.factorial_succ (a₀ + u)
          have hch : (((a₀ + (u + 1)).choose 2 : ℕ) : ℝ) = (((a₀ + u).choose 2 : ℕ) : ℝ) + ((a₀ + u : ℕ) : ℝ) := by
            have : a₀ + (u + 1) = (a₀ + u) + 1 := by omega
            rw [this]; exact_mod_cast (show (a₀ + u + 1).choose 2 = (a₀ + u).choose 2 + (a₀ + u) by
              simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ (a₀ + u) 1)
          have hpow : ν ^ (a₀ + (u + 1)) = ν ^ (a₀ + u) * ν := by
            rw [show a₀ + (u + 1) = (a₀ + u) + 1 by omega, pow_succ]
          rw [hpow, hfac, hch]
          have hexp_s : Real.exp (-q * ((((a₀ + u).choose 2 : ℕ) : ℝ) + ((a₀ + u : ℕ) : ℝ)))
              = Real.exp (-q * (((a₀ + u).choose 2 : ℕ) : ℝ)) * Real.exp (-q * ((a₀ + u : ℕ) : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_s]
          have hf_pos : (0 : ℝ) < ((a₀ + u).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          field_simp [ne_of_gt hν, ne_of_gt (pow_pos hν (a₀ + u)), ne_of_gt hf_pos,
            (Real.exp_pos (-q * (((a₀ + u).choose 2 : ℕ) : ℝ))).ne']
        have hmode_ge : 1 ≤ (ν / (a₀ : ℝ)) * Real.exp (-q * ((a₀ - 1 : ℕ) : ℝ)) := by
          have h1 : 1 ≤ tiltedWeight ν q a₀ / tiltedWeight ν q (a₀ - 1) :=
            (one_le_div (tiltedWeight_pos hν q (a₀ - 1))).mpr hmode_l
          have h2 : tiltedWeight ν q a₀ / tiltedWeight ν q (a₀ - 1)
              = (ν / (a₀ : ℝ)) * Real.exp (-q * ((a₀ - 1 : ℕ) : ℝ)) := by
            set m := a₀ - 1
            have hm1 : a₀ = m + 1 := by omega
            rw [hm1]; unfold tiltedWeight
            have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_succ m
            have hch : (((m + 1).choose 2 : ℕ) : ℝ) = ((m.choose 2 : ℕ) : ℝ) + (m : ℝ) := by
              exact_mod_cast (show (m + 1).choose 2 = m.choose 2 + m by
                simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ m 1)
            rw [pow_succ, hfac, hch]
            have hexp_s : Real.exp (-q * (((m.choose 2 : ℕ) : ℝ) + (m : ℝ)))
                = Real.exp (-q * ((m.choose 2 : ℕ) : ℝ)) * Real.exp (-q * (m : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp_s]
            have hf_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
            field_simp [ne_of_gt hν, ne_of_gt (pow_pos hν m), ne_of_gt hf_pos,
              (Real.exp_pos (-q * ((m.choose 2 : ℕ) : ℝ))).ne']
          linarith
        have hstep_ge : ((a₀ : ℝ) / ((a₀ + u + 1 : ℕ) : ℝ)) * Real.exp (-q * ((u : ℝ) + 1))
            ≤ tiltedWeight ν q (a₀ + (u + 1)) / tiltedWeight ν q (a₀ + u) := by
          rw [hstep_r]
          have hcast_e : ((a₀ + u : ℕ) : ℝ) = ((a₀ - 1 : ℕ) : ℝ) + ((u : ℝ) + 1) := by
            rw [Nat.cast_sub ha₀_pos, Nat.cast_one]; push_cast; ring
          have hexp_eq : Real.exp (-q * ((a₀ + u : ℕ) : ℝ))
              = Real.exp (-q * ((a₀ - 1 : ℕ) : ℝ)) * Real.exp (-q * ((u : ℝ) + 1)) := by
            rw [← Real.exp_add]; congr 1; rw [hcast_e]; ring
          have hrew : (ν / ((a₀ + u + 1 : ℕ) : ℝ)) * Real.exp (-q * ((a₀ + u : ℕ) : ℝ))
              = (((a₀ : ℝ) / ((a₀ + u + 1 : ℕ) : ℝ)) * Real.exp (-q * ((u : ℝ) + 1)))
                  * ((ν / (a₀ : ℝ)) * Real.exp (-q * ((a₀ - 1 : ℕ) : ℝ))) := by
            rw [hexp_eq]; field_simp [ne_of_gt (Nat.cast_pos.mpr ha₀_pos)]
          rw [hrew]
          exact le_mul_of_one_le_right (by positivity) hmode_ge
        have hrat_mono : ((a₀ : ℝ) / ((a₀ + (u + 1) : ℕ) : ℝ)) ^ u
            ≤ ((a₀ : ℝ) / ((a₀ + u : ℕ) : ℝ)) ^ u :=
          pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_left (Nat.cast_nonneg a₀) (by positivity)
              (by exact_mod_cast (show a₀ + u ≤ a₀ + (u + 1) by omega))) u
        have hmul := mul_le_mul ih hstep_ge (by positivity) (tiltedWeight_pos hν q _).le
        have hcan : tiltedWeight ν q (a₀ + u) * (tiltedWeight ν q (a₀ + (u + 1)) / tiltedWeight ν q (a₀ + u))
            = tiltedWeight ν q (a₀ + (u + 1)) := mul_div_cancel₀ _ (tiltedWeight_pos hν q _).ne'
        rw [hcan] at hmul
        refine le_trans ?_ hmul
        have hpow_sp : ((a₀ : ℝ) / ((a₀ + (u + 1) : ℕ) : ℝ)) ^ (u + 1)
            = ((a₀ : ℝ) / ((a₀ + (u + 1) : ℕ) : ℝ)) ^ u * ((a₀ : ℝ) / ((a₀ + u + 1 : ℕ) : ℝ)) := by
          rw [pow_succ, show a₀ + (u + 1) = a₀ + u + 1 by omega]
        have hexp_sp : Real.exp (-q * ((u + 1 : ℕ) : ℝ) * (((u + 1 : ℕ) : ℝ) + 1) / 2)
            = Real.exp (-q * (u : ℝ) * ((u : ℝ) + 1) / 2) * Real.exp (-q * ((u : ℝ) + 1)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hpow_sp, hexp_sp]
        have h1 := mul_le_mul_of_nonneg_left hrat_mono (tiltedWeight_pos hν q a₀).le
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.exp (-q * (u : ℝ) * ((u : ℝ) + 1) / 2))
        have h3 := mul_le_mul_of_nonneg_right h2
          (by positivity : 0 ≤ ((a₀ : ℝ) / ((a₀ + u + 1 : ℕ) : ℝ)) * Real.exp (-q * ((u : ℝ) + 1)))
        linarith
    have hw_lo : w a₀ * ((a₀ : ℝ) / ((a₀ + u_hi : ℕ) : ℝ)) ^ u_hi
          * Real.exp (-q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2) ≤ w (a₀ + u_hi) := by
      have h1 := hwt_lb u_hi
      simp only [w, tiltedPMF, hu_hi_le_n, ha₀_le, ↓reduceIte]
      have hdiv := div_le_div_of_nonneg_right h1 hZ_pos.le
      linarith [show tiltedWeight ν q a₀ * ((a₀ : ℝ) / ((a₀ + u_hi : ℕ) : ℝ)) ^ u_hi
            * Real.exp (-q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2) / tiltedZ n ν q
          = tiltedWeight ν q a₀ / tiltedZ n ν q * ((a₀ : ℝ) / ((a₀ + u_hi : ℕ) : ℝ)) ^ u_hi
            * Real.exp (-q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2) by ring]
    have hpow_ge : Real.exp (-((u_hi : ℝ) ^ 2 / (a₀ : ℝ))) ≤ ((a₀ : ℝ) / ((a₀ + u_hi : ℕ) : ℝ)) ^ u_hi := by
      have ha₀_rpos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
      have h1 : Real.exp (-((u_hi : ℝ) / (a₀ : ℝ))) ≤ (a₀ : ℝ) / ((a₀ + u_hi : ℕ) : ℝ) := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
        have hstep : 1 + (u_hi : ℝ) / (a₀ : ℝ) ≤ Real.exp ((u_hi : ℝ) / (a₀ : ℝ)) := by
          linarith [Real.add_one_le_exp ((u_hi : ℝ) / (a₀ : ℝ))]
        have hmul := mul_le_mul_of_nonneg_left hstep ha₀_rpos.le
        have hcan : (a₀ : ℝ) * (1 + (u_hi : ℝ) / (a₀ : ℝ)) = ((a₀ + u_hi : ℕ) : ℝ) := by
          push_cast; field_simp [ne_of_gt ha₀_rpos]
        linarith
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 u_hi
      rw [← Real.exp_natCast_mul] at hpow
      have hrew : (u_hi : ℝ) * -((u_hi : ℝ) / (a₀ : ℝ)) = -((u_hi : ℝ) ^ 2 / (a₀ : ℝ)) := by ring
      rwa [hrew] at hpow
    have hk_wa₀_lo : (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) ≤ (k : ℝ) * w a₀ := by
      have h1 : (k : ℝ) * (1 / (12 * σ₀)) ≤ (k : ℝ) * w a₀ :=
        mul_le_mul_of_nonneg_left hwa₀_lo (Nat.cast_nonneg k)
      have hden : 12 * σ₀ ≤ 24 * (Real.log (n : ℝ) / c) := by linarith
      have hinv : 1 / (24 * (Real.log (n : ℝ) / c)) ≤ 1 / (12 * σ₀) :=
        one_div_le_one_div_of_le (by positivity) hden
      have hmul := mul_le_mul hk_lo hinv (by positivity) (by positivity)
      have hcan : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) * (1 / (24 * (Real.log (n : ℝ) / c)))
          = (n : ℝ) / ((55.2 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) := by
        field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]; ring
      have hle : (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3)
          ≤ (n : ℝ) / ((55.2 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity)
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hc0.le 2)) (by positivity))
      linarith
    have hprod_lt : (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3)
        * Real.exp (-((u_hi : ℝ) ^ 2 / (a₀ : ℝ)) - q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2) < B := by
      have h1 := mul_le_mul_of_nonneg_left hw_lo (Nat.cast_nonneg k)
      have h2 := mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg (Nat.cast_nonneg k) (tiltedPMF_nonneg n hν q a₀))
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2)).le
      have h4 := mul_le_mul_of_nonneg_right hk_wa₀_lo
        (mul_nonneg (Real.exp_pos (-((u_hi : ℝ) ^ 2 / (a₀ : ℝ)))).le
          (Real.exp_pos (-q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2)).le)
      have hexp_c : Real.exp (-((u_hi : ℝ) ^ 2 / (a₀ : ℝ))) * Real.exp (-q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2)
          = Real.exp (-((u_hi : ℝ) ^ 2 / (a₀ : ℝ)) - q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hlt := hu_hi_spec.2
      have hre1 : (k : ℝ) * (w a₀ * ((a₀ : ℝ) / ((a₀ + u_hi : ℕ) : ℝ)) ^ u_hi
            * Real.exp (-q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2))
          = (k : ℝ) * w a₀ * ((a₀ : ℝ) / ((a₀ + u_hi : ℕ) : ℝ)) ^ u_hi
            * Real.exp (-q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2) := by ring
      have hre2 : (k : ℝ) * w a₀ * Real.exp (-((u_hi : ℝ) ^ 2 / (a₀ : ℝ)))
            * Real.exp (-q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2)
          = (k : ℝ) * w a₀ * (Real.exp (-((u_hi : ℝ) ^ 2 / (a₀ : ℝ)))
            * Real.exp (-q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2)) := by ring
      rw [hexp_c] at h4 hre2
      dsimp only [w] at h1 h3 h4 hre1 hre2 hlt
      linarith [h1, h3, h4, hlt, hre1, hre2]
    have hlog := Real.log_lt_log (by positivity) hprod_lt
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_div (ne_of_gt hn_pos) (by positivity), Real.log_exp] at hlog
    have hlog_err : Real.log ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) + Real.log B ≤ (η / 50) * Real.log (n : ℝ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      have h1 : (56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3 * B
          ≤ (56 / c ^ 2) * B * (Real.log (n : ℝ)) ^ 3 + 10 := by linarith
      have h2 := Real.log_le_log (by positivity) h1
      nlinarith only [h2, hlog_sq, hη0, hlog_pos]
    have hu_a0 : (u_hi : ℝ) ^ 2 / (a₀ : ℝ) ≤ (η / 50) * Real.log (n : ℝ) := by
      have ha₀_rpos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
      have hu_le2 : (u_hi : ℝ) ≤ 2 * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
        have h1 : (u_hi : ℝ) ≤ (u_max : ℝ) := by exact_mod_cast hu_hi_spec.1
        have h2 : (u_max : ℝ) ≤ 2 * Real.sqrt (2 / c) * Real.log (n : ℝ) := Nat.floor_le (by positivity)
        linarith
      have hu_sq : (u_hi : ℝ) ^ 2 ≤ (8 / c) * (Real.log (n : ℝ)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg u_hi) hu_le2 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
        have hrew : (2 : ℝ) ^ 2 * (2 / c) * (Real.log (n : ℝ)) ^ 2 = (8 / c) * (Real.log (n : ℝ)) ^ 2 := by ring
        linarith
      have hdiv : (u_hi : ℝ) ^ 2 / (a₀ : ℝ) ≤ 8 := by
        rw [div_le_iff₀ ha₀_rpos]
        have h1 := mul_le_mul_of_nonneg_left ha₀_ge_log (by norm_num : (0 : ℝ) ≤ 8)
        have hrew : 8 * ((1 / c) * (Real.log (n : ℝ)) ^ 2) = (8 / c) * (Real.log (n : ℝ)) ^ 2 := by ring
        linarith
      have h8_le : 8 ≤ (η / 50) * Real.log (n : ℝ) := by
        have h1 := (div_le_iff₀ hη0).mp hlog_c; linarith
      linarith
    have hqu2_ge : (1 - η / 25) * Real.log (n : ℝ) ≤ q * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2 := by linarith
    have hq_ub : q ≤ (c / Real.log (n : ℝ)) * (1 + η / 50) := by
      have hp_eta : c / Real.log (n : ℝ) ≤ η / 50 := by
        rw [div_le_iff₀ hlog_pos]
        have h1 := (div_le_iff₀ hη0).mp hlog_c; linarith
      dsimp only [p] at hq_hi
      nlinarith only [hq_hi, hp_eta, hp_pos]
    have hu_sq_ge : (1 - η / 25) / (1 + η / 50) * ((2 / c) * (Real.log (n : ℝ)) ^ 2)
        ≤ (u_hi : ℝ) * ((u_hi : ℝ) + 1) := by
      have hnn : 0 ≤ (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_right hq_ub hnn
      have h2 : (1 - η / 25) * Real.log (n : ℝ)
          ≤ ((c / Real.log (n : ℝ)) * (1 + η / 50)) * ((u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2) := by linarith
      have hpos_f : 0 < (c / Real.log (n : ℝ)) * (1 + η / 50) / 2 := by positivity
      have h3 : (1 - η / 25) * Real.log (n : ℝ) / ((c / Real.log (n : ℝ)) * (1 + η / 50) / 2)
          ≤ (u_hi : ℝ) * ((u_hi : ℝ) + 1) := (div_le_iff₀ hpos_f).mpr (by linarith)
      have hcan : (1 - η / 25) * Real.log (n : ℝ) / ((c / Real.log (n : ℝ)) * (1 + η / 50) / 2)
          = (1 - η / 25) / (1 + η / 50) * ((2 / c) * (Real.log (n : ℝ)) ^ 2) := by
        field_simp [ne_of_gt hc0, ne_of_gt hlog_pos, show 1 + η / 50 ≠ 0 by positivity]
      linarith
    have hcoeff : (1 - η / 2) ^ 2 ≤ (1 - η / 25) / (1 + η / 50) := by
      rw [le_div_iff₀ (by positivity)]
      have hpoly : (1 - η / 2) ^ 2 * (1 + η / 50) - (1 - η / 25)
          = -(η / 200) * (188 - 46 * η - η ^ 2) := by ring
      have hpos : 0 ≤ (η / 200) * (188 - 46 * η - η ^ 2) := by
        have h1 : 0 ≤ 188 - 46 * η - η ^ 2 := by nlinarith only [hη0, hη1]
        nlinarith only [hη0, h1]
      linarith
    have hu_plus_ge : (1 - η / 2) * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (u_hi : ℝ) + 1 / 2 := by
      have hsq : ((1 - η / 2) * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2 ≤ ((u_hi : ℝ) + 1 / 2) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have h1 := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ (2 / c) * (Real.log (n : ℝ)) ^ 2)
        have h2 : (u_hi : ℝ) * ((u_hi : ℝ) + 1) ≤ ((u_hi : ℝ) + 1 / 2) ^ 2 := by nlinarith
        linarith
      have hsr := Real.sqrt_le_sqrt hsq
      have hnnL : 0 ≤ (1 - η / 2) * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
        have : 0 ≤ 1 - η / 2 := by linarith
        positivity
      rw [Real.sqrt_sq hnnL, Real.sqrt_sq (by positivity)] at hsr
      exact hsr
    have h32_le : (3 / 2 : ℝ) ≤ (η / 2) * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
      have hsq2 : (3 : ℝ) ^ 2 ≤ (η * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2 := by
        have h2 : (η * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2
            = 2 * (η * (Real.log (n : ℝ) / c)) * (η * Real.log (n : ℝ)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [h2]
        have h1' : 200 * c + 400 ≤ η * Real.log (n : ℝ) := by linarith [(div_le_iff₀ hη0).mp hlog_c]
        have h3 : 200 ≤ η * (Real.log (n : ℝ) / c) := by
          rw [show η * (Real.log (n : ℝ) / c) = (η * Real.log (n : ℝ)) / c by ring, le_div_iff₀ hc0]
          linarith
        nlinarith only [h1', h3, hc0]
      have hsr2 := Real.sqrt_le_sqrt hsq2
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (by positivity)] at hsr2
      linarith
    have hcast : (u_hi : ℝ) = (uStar : ℝ) + 1 := by exact_mod_cast (show u_hi = uStar + 1 by omega)
    linarith
  have hwas_le : w aStar ≤ 1 / 20 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_B
    have h1 : (k : ℝ) * w aStar ≤ (k : ℝ) * (1 / 20) := by linarith only [hkw_ub, hk_B]
    exact (mul_le_mul_iff_right₀ hk_pos).mp h1
  have hfar : a₀ + ⌊σ₀ / 20⌋₊ < aStar := by
    have hfl : (⌊σ₀ / 20⌋₊ : ℝ) ≤ σ₀ / 20 := Nat.floor_le (by positivity)
    have hσ_lt : σ₀ / 20 + 1 < (uStar : ℝ) := by
      have hσ_sq : σ₀ ^ 2 ≤ Real.log (n : ℝ) / c := by
        rw [hσ₀_sq]
        calc 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp_pos hq_lo
          _ = Real.log (n : ℝ) / c := by dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
      have hσ_sr : σ₀ ≤ Real.sqrt (Real.log (n : ℝ) / c) := by
        have := Real.sqrt_le_sqrt hσ_sq; rwa [Real.sqrt_sq hσ₀_pos.le] at this
      have h1 : Real.sqrt (Real.log (n : ℝ) / c) ≤ Real.sqrt (2 / c) * Real.log (n : ℝ) := by
        calc Real.sqrt (Real.log (n : ℝ) / c)
            ≤ Real.sqrt (2 / c * (Real.log (n : ℝ)) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              have hrew : 2 / c * (Real.log (n : ℝ)) ^ 2 = 2 * Real.log (n : ℝ) * (Real.log (n : ℝ) / c) := by ring
              rw [hrew]; have hnn : 0 ≤ Real.log (n : ℝ) / c := by positivity
              nlinarith only [hlog_ge1, hc0, hnn]
          _ = Real.sqrt (2 / c) * Real.sqrt ((Real.log (n : ℝ)) ^ 2) := Real.sqrt_mul (by positivity) _
          _ = Real.sqrt (2 / c) * Real.log (n : ℝ) := by rw [Real.sqrt_sq hlog_pos.le]
      have hX_pos : 0 < Real.sqrt (2 / c) * Real.log (n : ℝ) := mul_pos hsqrt2c_pos hlog_pos
      have h78 : (7 / 8 : ℝ) * (Real.sqrt (2 / c) * Real.log (n : ℝ)) ≤ (uStar : ℝ) := by
        nlinarith only [huStar_lb, hη1, hX_pos]
      linarith only [h78, hσ_sr, h1, h1_le_005, hX_pos]
    have hnat : ⌊σ₀ / 20⌋₊ < uStar := by
      exact_mod_cast (show (⌊σ₀ / 20⌋₊ : ℝ) < (uStar : ℝ) by linarith only [hfl, hσ_lt])
    omega
  refine ⟨aStar, hfar, haStar_le_n, hwas_le, hB_le_kw, hkw_ub, ?_, ?_⟩
  · have hcast : (aStar : ℝ) - (a₀ : ℝ) = (uStar : ℝ) := by dsimp only [aStar]; push_cast; ring
    linarith
  · have hcast : (aStar : ℝ) - (a₀ : ℝ) = (uStar : ℝ) := by dsimp only [aStar]; push_cast; ring
    linarith

/-- Self-contained exponential upper bound on `E_{G(n, p)}[I_{aStar}]` for `main_thm_1_3_part2_gnm`. -/
private lemma indepSetCount_lottery_exp_le_gnm {c ε η : ℝ} {n k a₀ aStar : ℕ}
    (hc2 : 2 < c) (hε0 : 0 < ε) (hε1 : ε ≤ Real.sqrt (c / 2) - 1) (hη0 : 0 < η)
    (hη_ε : 2 * η * Real.sqrt (c / 2) ≤ ε / 4)
    (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (hlog_ε : (20 * c + 80) / Real.log (n : ℝ) ≤ ε / 4)
    (hlog_η2 : (120000 : ℝ) / η ^ 2 ≤ Real.log (n : ℝ))
    (hp_pos : 0 < c / Real.log (n : ℝ)) (hp_half : c / Real.log (n : ℝ) ≤ 1 / 2)
    (hbal : |-Real.log (1 - c / Real.log (n : ℝ)) * ((n : ℝ) / (k : ℝ)) / 2
        - (Real.log (n : ℝ) - Real.log ((n : ℝ) / (k : ℝ)))| ≤ (14 * c + 60) / Real.log (n : ℝ))
    (hgap : |(n : ℝ) / (k : ℝ) - (a₀ : ℝ)|
      ≤ 240 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))))
    (hu_lb : (1 - η) * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (aStar : ℝ) - (a₀ : ℝ))
    (haStar_le_n : aStar ≤ n) :
    (n.choose aStar : ℝ) * (1 - c / Real.log (n : ℝ)) ^ (aStar.choose 2)
      ≤ Real.exp (-(Real.sqrt (c / 2) - 1 - ε / 2) * ((n : ℝ) / (k : ℝ))) := by
  set p := c / Real.log (n : ℝ)
  set q := -Real.log (1 - p)
  set σ₀ := 1 / Real.sqrt q
  set s := (n : ℝ) / (k : ℝ)
  have hc0 : 0 < c := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_half]
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have hq_le2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_half]
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_sq : σ₀ ^ 2 = 1 / q := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
  have h240_le : 240 * σ₀ ≤ η * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
    have hσ_sq : σ₀ ^ 2 ≤ Real.log (n : ℝ) / c := by
      rw [hσ₀_sq]
      calc 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp_pos hq_lo
        _ = Real.log (n : ℝ) / c := by dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
    have hsq_le : (240 * σ₀) ^ 2 ≤ (η * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2 := by
      have h1 : (240 * σ₀) ^ 2 ≤ 57600 * (Real.log (n : ℝ) / c) := by
        have : (240 * σ₀) ^ 2 = 57600 * σ₀ ^ 2 := by ring
        linarith
      have h2 : (η * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2
          = 2 * (η ^ 2 * Real.log (n : ℝ)) * (Real.log (n : ℝ) / c) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h3 : 57600 ≤ 2 * (η ^ 2 * Real.log (n : ℝ)) := by
        have h1 := (div_le_iff₀ (pow_pos hη0 2)).mp hlog_η2; linarith
      have hnn : 0 ≤ Real.log (n : ℝ) / c := by positivity
      nlinarith only [h1, h2, h3, hnn]
    have hsr := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsr
    exact hsr
  have has_diff : (1 - 2 * η) * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (aStar : ℝ) - s := by
    linarith [(abs_le.mp hgap).2]
  have h1m2η : 0 < 1 - 2 * η := by
    have hsq : 1 < Real.sqrt (c / 2) := by rw [Real.lt_sqrt zero_le_one]; linarith
    nlinarith only [hη_ε, hε1, hsq, hη0]
  have hs_le_aStar : s ≤ (aStar : ℝ) := by
    have hpos : 0 < (1 - 2 * η) * Real.sqrt (2 / c) * Real.log (n : ℝ) := by positivity
    linarith
  have haStar_pos : 1 ≤ aStar := by
    have haStar_ge : (1 : ℝ) ≤ (aStar : ℝ) := by
      have h1 : (1 : ℝ) ≤ (1 - 2 * η) * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
        have hsq : (2 : ℝ) ^ 2 ≤ (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
          have hlc : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
          have hrew : (2 / c) * (Real.log (n : ℝ)) ^ 2 = 2 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
          rw [hrew]; nlinarith only [hlc, hlog_ge1, hc0]
        have hsr := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity),
          Real.sqrt_sq hlog_pos.le] at hsr
        have h1m : (1 / 2 : ℝ) ≤ 1 - 2 * η := by
          have hsqc : 1 < Real.sqrt (c / 2) := by rw [Real.lt_sqrt zero_le_one]; linarith
          nlinarith only [hη_ε, hε1, hsqc, hη0]
        nlinarith only [hsr, h1m]
      linarith
    exact_mod_cast haStar_ge
  have hch_pos : (0 : ℝ) < (n.choose aStar : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos haStar_le_n)
  have hEI_pos : 0 < (n.choose aStar : ℝ) * (1 - p) ^ (aStar.choose 2) := mul_pos hch_pos (pow_pos h1p_pos _)
  rw [← Real.exp_log hEI_pos]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_mul (ne_of_gt hch_pos) (pow_pos h1p_pos _).ne', Real.log_pow]
  have hlog_ch : Real.log (n.choose aStar : ℝ) ≤ (aStar : ℝ) * (Real.log (n : ℝ) - Real.log (aStar : ℝ) + 1) := by
    have hch_ub := choose_le_pow_div_factorial n aStar
    have hst := Stirling.le_factorial_stirling aStar
    have haStar_rpos : (0 : ℝ) < (aStar : ℝ) := Nat.cast_pos.mpr haStar_pos
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (aStar : ℝ)) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ (aStar : ℝ) := by exact_mod_cast haStar_pos
      nlinarith only [Real.pi_gt_three, h1]
    have hfac_ge : ((aStar : ℝ) / Real.exp 1) ^ aStar ≤ (aStar.factorial : ℝ) := by
      have hnn : 0 ≤ ((aStar : ℝ) / Real.exp 1) ^ aStar := by positivity
      have := mul_le_mul_of_nonneg_right hsq1 hnn
      linarith
    have hlog_fac : (aStar : ℝ) * Real.log (aStar : ℝ) - (aStar : ℝ) ≤ Real.log (aStar.factorial : ℝ) := by
      have hl := Real.log_le_log (by positivity) hfac_ge
      rw [Real.log_pow, Real.log_div (ne_of_gt haStar_rpos) (Real.exp_pos 1).ne', Real.log_exp] at hl
      linarith
    have hl := Real.log_le_log hch_pos hch_ub
    rw [Real.log_div (pow_pos hn_pos _).ne' (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne', Real.log_pow] at hl
    linarith
  have hlog_1p : ((aStar.choose 2 : ℕ) : ℝ) * Real.log (1 - p) = -q * (aStar : ℝ) * ((aStar : ℝ) - 1) / 2 := by
    rw [choose_two_cast]; dsimp only [q]; ring
  rw [hlog_1p]
  have hlog_a_ge : Real.log s ≤ Real.log (aStar : ℝ) := Real.log_le_log hs_pos hs_le_aStar
  have hbrack : Real.log (n : ℝ) - Real.log (aStar : ℝ) + 1 - q * ((aStar : ℝ) - 1) / 2
      ≤ -(Real.sqrt (c / 2) - 1 - ε / 2) := by
    have hbal_ub : Real.log (n : ℝ) - Real.log s - q * s / 2 ≤ (14 * c + 60) / Real.log (n : ℝ) := by
      linarith [(abs_le.mp hbal).1]
    have hqu : (1 - 2 * η) * Real.sqrt (c / 2) ≤ q * ((aStar : ℝ) - s) / 2 := by
      have h1 := mul_le_mul (show p / 2 ≤ q / 2 by linarith) has_diff (by positivity) (by positivity)
      have hcan : p / 2 * ((1 - 2 * η) * Real.sqrt (2 / c) * Real.log (n : ℝ))
          = (1 - 2 * η) * Real.sqrt (c / 2) := by
        have hsq_id : c / 2 * Real.sqrt (2 / c) = Real.sqrt (c / 2) := by
          conv_lhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ c / 2), ← Real.sqrt_mul (sq_nonneg _)]
          congr 1; field_simp [ne_of_gt hc0]
        calc p / 2 * ((1 - 2 * η) * Real.sqrt (2 / c) * Real.log (n : ℝ))
            = (1 - 2 * η) * (c / 2 * Real.sqrt (2 / c)) * (Real.log (n : ℝ) / Real.log (n : ℝ)) := by
              dsimp only [p]; ring
          _ = (1 - 2 * η) * Real.sqrt (c / 2) := by rw [hsq_id, div_self (ne_of_gt hlog_pos), mul_one]
      linarith
    have hq2 : q / 2 ≤ c / Real.log (n : ℝ) := by dsimp only [p] at hq_le2p; linarith
    have herr : (14 * c + 60) / Real.log (n : ℝ) + c / Real.log (n : ℝ) ≤ ε / 4 := by
      have h1 : (14 * c + 60) / Real.log (n : ℝ) + c / Real.log (n : ℝ) ≤ (20 * c + 80) / Real.log (n : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
      linarith
    have hsplit : q * ((aStar : ℝ) - 1) / 2 = q * s / 2 + q * ((aStar : ℝ) - s) / 2 - q / 2 := by ring
    linarith
  have hneg : -(Real.sqrt (c / 2) - 1 - ε / 2) ≤ 0 := by linarith
  have hmul1 : (aStar : ℝ) * (Real.log (n : ℝ) - Real.log (aStar : ℝ) + 1 - q * ((aStar : ℝ) - 1) / 2)
      ≤ (aStar : ℝ) * (-(Real.sqrt (c / 2) - 1 - ε / 2)) :=
    mul_le_mul_of_nonneg_left hbrack (Nat.cast_nonneg aStar)
  have hmul2 : (aStar : ℝ) * (-(Real.sqrt (c / 2) - 1 - ε / 2))
      ≤ s * (-(Real.sqrt (c / 2) - 1 - ε / 2)) :=
    mul_le_mul_of_nonpos_right hs_le_aStar hneg
  have hrew : (aStar : ℝ) * (Real.log (n : ℝ) - Real.log (aStar : ℝ) + 1) - q * (aStar : ℝ) * ((aStar : ℝ) - 1) / 2
      = (aStar : ℝ) * (Real.log (n : ℝ) - Real.log (aStar : ℝ) + 1 - q * ((aStar : ℝ) - 1) / 2) := by ring
  linarith

/-- Pointwise Markov bound for `{σ ∈ boundedColorings n k n | M₀ < m_a(σ)}`. -/
private lemma markov_high_classCount_le_gnm {n k a M₀ : ℕ} (ha : 1 ≤ a) (G : SimpleGraph (Fin n)) :
    (M₀ : ℝ) * (coloringSubsetCount
        ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)) G : ℝ)
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          (withClassCount (boundedColorings n k n) S G : ℝ) := by
  have hnat :
      M₀ * coloringSubsetCount
          ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)) G
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            withClassCount (boundedColorings n k n) S G := by
    have hrhs :
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            withClassCount (boundedColorings n k n) S G
          = ∑ σ ∈ (boundedColorings n k n).filter (isProperMap G), classCountOfSize σ a := by
      simp_rw [withClassCount, Finset.card_eq_sum_ones]
      trans (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          ∑ σ ∈ (boundedColorings n k n).filter (isProperMap G),
            if ∃ c : Fin k, colorClassFinset σ c = S then 1 else 0)
      · refine Finset.sum_congr rfl fun S _ => ?_
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hp : isProperMap G σ <;> by_cases he : ∃ c : Fin k, colorClassFinset σ c = S <;>
          simp [hp, he]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        unfold classCountOfSize; symm
        refine Finset.card_bij (fun c _ => colorClassFinset σ c) ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_filter] at hc ⊢; rw [Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, hc.2⟩, c, rfl⟩
        · intro c₁ hc₁ c₂ _ heq
          have hcard₁ : (colorClassFinset σ c₁).card = a := (Finset.mem_filter.mp hc₁).2
          rcases Finset.card_pos.mp (by omega : 0 < (colorClassFinset σ c₁).card) with ⟨v, hv⟩
          have hv2 : v ∈ colorClassFinset σ c₂ := heq ▸ hv
          exact ((Finset.mem_filter.mp hv).2).symm.trans (Finset.mem_filter.mp hv2).2
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          rcases hS.2 with ⟨c, rfl⟩
          exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hS.1.2⟩, rfl⟩
    rw [hrhs]
    set A_hi := ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)).filter (isProperMap G)
    have hsub : A_hi ⊆ (boundedColorings n k n).filter (isProperMap G) := by
      intro σ hσ; simp only [A_hi, Finset.mem_filter] at hσ ⊢; exact ⟨hσ.1.1, hσ.2⟩
    calc M₀ * coloringSubsetCount ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)) G
        = ∑ _σ ∈ A_hi, M₀ := by unfold coloringSubsetCount; rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ σ ∈ A_hi, classCountOfSize σ a :=
          Finset.sum_le_sum fun σ hσ => Nat.le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      _ ≤ ∑ σ ∈ (boundedColorings n k n).filter (isProperMap G), classCountOfSize σ a :=
          Finset.sum_le_sum_of_subset hsub
  exact_mod_cast hnat

/-- Pointwise decomposition of `A` into retained `1 ≤ m_a ≤ M₀`, zero-multiplicity `m_a = 0`,
and high-multiplicity `M₀ < m_a`. -/
private lemma coloringSubsetCount_le_split_gnm {n k a M₀ : ℕ}
    (A : Finset (Fin n → Fin k)) (G : SimpleGraph (Fin n)) :
    (coloringSubsetCount A G : ℝ)
      ≤ (coloringSubsetCount (A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)) G : ℝ)
        + (coloringSubsetCount ((boundedColorings n k n).filter (fun σ => classCountOfSize σ a = 0)) G : ℝ)
        + (coloringSubsetCount ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)) G : ℝ) := by
  have hnat :
      coloringSubsetCount A G
        ≤ coloringSubsetCount (A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)) G
          + coloringSubsetCount ((boundedColorings n k n).filter (fun σ => classCountOfSize σ a = 0)) G
          + coloringSubsetCount ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)) G := by
    have hbdd_univ : boundedColorings n k n = Finset.univ := by
      ext σ; simp only [boundedColorings, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro c
      calc (colorClassFinset σ c).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    unfold coloringSubsetCount
    have hsub : A.filter (isProperMap G)
        ⊆ (A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)).filter (isProperMap G)
          ∪ ((boundedColorings n k n).filter (fun σ => classCountOfSize σ a = 0)).filter (isProperMap G)
          ∪ ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)).filter (isProperMap G) := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ; rw [hbdd_univ]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h0 : classCountOfSize σ a = 0
      · left; right; exact ⟨h0, hσ.2⟩
      · by_cases hM : classCountOfSize σ a ≤ M₀
        · left; left; exact ⟨⟨hσ.1, by omega, hM⟩, hσ.2⟩
        · right; exact ⟨by omega, hσ.2⟩
    calc (A.filter (isProperMap G)).card
        ≤ (((A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)).filter (isProperMap G)
            ∪ ((boundedColorings n k n).filter (fun σ => classCountOfSize σ a = 0)).filter (isProperMap G))
            ∪ ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)).filter (isProperMap G)).card :=
          Finset.card_le_card hsub
      _ ≤ ((A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)).filter (isProperMap G)
            ∪ ((boundedColorings n k n).filter (fun σ => classCountOfSize σ a = 0)).filter (isProperMap G)).card
          + (((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)).filter (isProperMap G)).card :=
          Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  exact_mod_cast hnat

/-- Bound on `E_{G(n, p)}[Y_zero]` and `E_{G(n, p)}[Y_many]` in terms of `c₀' * E_{G(n, p)}[Y_all]`. -/
private lemma part2_gnp_tails_le {c c₀' B p ν : ℝ} {n k a₀ aStar M₀ : ℕ}
    (hc₀' : 0 < c₀') (hp0 : 0 ≤ p) (hp_lt1 : p < 1)
    (hq_pos : 0 < -Real.log (1 - p)) (hq1 : -Real.log (1 - p) ≤ 1 / 10000)
    (hk_big : (10 : ℕ) ^ 94 + 10 ≤ k) (hν_pos : 0 < ν) (hM₀_pos : 0 < M₀)
    (hν_mean : finMean n (tiltedPMF n ν (-Real.log (1 - p))) = (n : ℝ) / (k : ℝ))
    (ha₀_le : a₀ ≤ n) (haStar_far : a₀ + ⌊1 / Real.sqrt (-Real.log (1 - p)) / 20⌋₊ < aStar)
    (haStar_le_n : aStar ≤ n)
    (hinc : ∀ j < a₀, tiltedWeight ν (-Real.log (1 - p)) j ≤ tiltedWeight ν (-Real.log (1 - p)) (j + 1))
    (hdec : ∀ j, a₀ ≤ j → j < n → tiltedWeight ν (-Real.log (1 - p)) (j + 1) ≤ tiltedWeight ν (-Real.log (1 - p)) j)
    (ha₀_lo : 100 * (1 / Real.sqrt (-Real.log (1 - p))) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt (-Real.log (1 - p))⌋₊ + 1 ≤ n)
    (hhigh_k : Real.sqrt (k : ℝ) * (1 / Real.sqrt (-Real.log (1 - p))) * (3 / 4 : ℝ) ^ k ≤ 1 / 1600)
    (hhigh_km1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * (1 / Real.sqrt (-Real.log (1 - p))) * (3 / 4 : ℝ) ^ (k - 1) ≤ 1 / 1600)
    (hwas_le : tiltedPMF n ν (-Real.log (1 - p)) aStar ≤ 1 / 20)
    (hB_log : Real.log (8 * (10 : ℝ) ^ 10 / c₀') + 1 ≤ B)
    (hB_le_kw : B ≤ (k : ℝ) * tiltedPMF n ν (-Real.log (1 - p)) aStar)
    (hkw_ub : (k : ℝ) * tiltedPMF n ν (-Real.log (1 - p)) aStar ≤ B * Real.exp (2 * Real.sqrt (2 * c) + 2))
    (hM₀_ge : (16 * (10 : ℝ) ^ 10 / c₀') * B * Real.exp (2 * Real.sqrt (2 * c) + 2) ≤ (M₀ : ℝ)) :
    0 < gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      ∧ gnpExp n p (fun G => (coloringSubsetCount
            ((boundedColorings n k n).filter (fun σ => classCountOfSize σ aStar = 0)) G : ℝ))
          ≤ (c₀' / 4) * gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      ∧ gnpExp n p (fun G => (coloringSubsetCount
            ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ aStar)) G : ℝ))
          ≤ (c₀' / 4) * gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
  set q := -Real.log (1 - p)
  set σ₀ := 1 / Real.sqrt q
  set Y_all_mean := gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
  have hp1 : p ≤ 1 := hp_lt1.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hskm1_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsk_half : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt ((k - 1 : ℕ) : ℝ) := by
    have h1 : (k : ℝ) / 4 ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num] at h2
  have hshift0 : |(n : ℝ) - (k : ℝ) * finMean n (tiltedPMF n ν q)|
      ≤ (1 / (10 : ℝ) ^ 21) * Real.sqrt (k : ℝ) * σ₀ := by
    rw [hν_mean, mul_div_cancel₀ (n : ℝ) hk_pos.ne', sub_self, abs_zero]; positivity
  have hlo_k := tiltedPMF_lclt_lower (k := k) (by omega) hν_pos hq_pos hq1
    ha₀_le hinc hdec ha₀_lo ha₀_hi hhigh_k hshift0
  have hdel_up := deleteAtomPMF_tilted_lclt_upper (k := k) (by omega) hν_pos hq_pos hq1
    ha₀_le haStar_le_n hinc hdec ha₀_lo ha₀_hi haStar_far hwas_le n
  have hup_km1 := tiltedPMF_lclt_upper (k := k - 1) (by omega) hν_pos hq_pos hq1
    ha₀_le hinc hdec ha₀_lo ha₀_hi (n - aStar)
  have hsp_pos : 0 < sumProb n k (tiltedPMF n ν q) n := lt_of_lt_of_le (by positivity) hlo_k
  have hdel_rat : sumProb n k (deleteAtomPMF (tiltedPMF n ν q) aStar) n
      / sumProb n k (tiltedPMF n ν q) n ≤ 2 * (10 : ℝ) ^ 10 := by
    have htail : (3 / 4 : ℝ) ^ k ≤ (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by
      rw [le_div_iff₀ (mul_pos hsk_pos hσ₀_pos)]
      have h1 : (3 / 4 : ℝ) ^ k * (Real.sqrt (k : ℝ) * σ₀) = Real.sqrt (k : ℝ) * σ₀ * (3 / 4 : ℝ) ^ k := by ring
      linarith
    have hnum : sumProb n k (deleteAtomPMF (tiltedPMF n ν q) aStar) n ≤ 2 * (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by
      have hsum : (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) + (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀)
          = 2 * (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by ring
      linarith
    rw [div_le_iff₀ hsp_pos]
    have h1 := mul_le_mul_of_nonneg_left hlo_k (by positivity : (0 : ℝ) ≤ 2 * (10 : ℝ) ^ 10)
    have hcan : 2 * (10 : ℝ) ^ 10 * (1 / (1000 * Real.sqrt (k : ℝ) * σ₀))
        = 2 * (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by
      field_simp [ne_of_gt hsk_pos, ne_of_gt hσ₀_pos]; norm_num
    linarith
  have hkm1_rat : sumProb n (k - 1) (tiltedPMF n ν q) (n - aStar)
      / sumProb n k (tiltedPMF n ν q) n ≤ 4 * (10 : ℝ) ^ 10 := by
    have htail : (3 / 4 : ℝ) ^ (k - 1) ≤ (10 : ℝ) ^ 7 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀) := by
      rw [le_div_iff₀ (mul_pos hskm1_pos hσ₀_pos)]
      have h1 : (3 / 4 : ℝ) ^ (k - 1) * (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀)
          = Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀ * (3 / 4 : ℝ) ^ (k - 1) := by ring
      linarith
    have hnum : sumProb n (k - 1) (tiltedPMF n ν q) (n - aStar) ≤ 4 * (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by
      have hsum : 2 * (10 : ℝ) ^ 7 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀)
          ≤ 4 * (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by
        rw [div_le_div_iff₀ (mul_pos hskm1_pos hσ₀_pos) (mul_pos hsk_pos hσ₀_pos)]
        have := mul_le_mul_of_nonneg_right hsk_half hσ₀_pos.le; linarith
      have hsum2 : (10 : ℝ) ^ 7 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀)
            + (10 : ℝ) ^ 7 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀)
          = 2 * (10 : ℝ) ^ 7 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀) := by ring
      linarith
    rw [div_le_iff₀ hsp_pos]
    have h1 := mul_le_mul_of_nonneg_left hlo_k (by positivity : (0 : ℝ) ≤ 4 * (10 : ℝ) ^ 10)
    have hcan : 4 * (10 : ℝ) ^ 10 * (1 / (1000 * Real.sqrt (k : ℝ) * σ₀))
        = 4 * (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by
      field_simp [ne_of_gt hsk_pos, ne_of_gt hσ₀_pos]; norm_num
    linarith
  have hYall_eq : Y_all_mean = (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k
      * sumProb n k (tiltedPMF n ν q) n := gnpExp_card_coloring_eq_tilted hp_lt1 hν_pos
  have hYall_pos : 0 < Y_all_mean := by
    rw [hYall_eq]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hZ := tiltedZ_pos n hν_pos q
    positivity
  refine ⟨hYall_pos, ?_, ?_⟩
  · rw [gnpExp_zeroClassCount_eq_tilted hp_lt1 hν_pos (by linarith : tiltedPMF n ν q aStar < 1), hYall_eq]
    have hpow_exp : (1 - tiltedPMF n ν q aStar) ^ k ≤ c₀' / (8 * (10 : ℝ) ^ 10) := by
      have h1 : (1 - tiltedPMF n ν q aStar) ^ k ≤ Real.exp (-B) := by
        have hstep : 1 - tiltedPMF n ν q aStar ≤ Real.exp (-tiltedPMF n ν q aStar) := by
          linarith [Real.add_one_le_exp (-tiltedPMF n ν q aStar)]
        calc (1 - tiltedPMF n ν q aStar) ^ k
            ≤ (Real.exp (-tiltedPMF n ν q aStar)) ^ k := pow_le_pow_left₀ (by linarith) hstep k
          _ = Real.exp (-(k : ℝ) * tiltedPMF n ν q aStar) := by rw [← Real.exp_natCast_mul]; congr 1; ring
          _ ≤ Real.exp (-B) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-B) ≤ c₀' / (8 * (10 : ℝ) ^ 10) := by
        calc Real.exp (-B) ≤ Real.exp (-Real.log (8 * (10 : ℝ) ^ 10 / c₀')) := Real.exp_le_exp.mpr (by linarith)
          _ = c₀' / (8 * (10 : ℝ) ^ 10) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      linarith
    have hpre_nn : 0 ≤ (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k := by
      have := (tiltedZ_pos n hν_pos q).le; positivity
    have hdel_le : sumProb n k (deleteAtomPMF (tiltedPMF n ν q) aStar) n
        ≤ 2 * (10 : ℝ) ^ 10 * sumProb n k (tiltedPMF n ν q) n := (div_le_iff₀ hsp_pos).mp hdel_rat
    have hdel_nn : 0 ≤ sumProb n k (deleteAtomPMF (tiltedPMF n ν q) aStar) n := by
      unfold sumProb; refine Finset.sum_nonneg fun α _ => Finset.prod_nonneg fun i _ => ?_
      unfold deleteAtomPMF; split_ifs
      · exact le_rfl
      · exact div_nonneg (tiltedPMF_nonneg n hν_pos q _) (by linarith)
    have hprod := mul_le_mul hpow_exp hdel_le hdel_nn (by positivity)
    have hcan : c₀' / (8 * (10 : ℝ) ^ 10) * (2 * (10 : ℝ) ^ 10 * sumProb n k (tiltedPMF n ν q) n)
        = (c₀' / 4) * sumProb n k (tiltedPMF n ν q) n := by ring
    have hmul := mul_le_mul_of_nonneg_left (hcan ▸ hprod) hpre_nn
    dsimp only [q] at hmul ⊢; linarith
  · have haStar_pos : 1 ≤ aStar := by omega
    have hmk := gnpExp_mono hp0 hp1 (markov_high_classCount_le_gnm (n := n) (k := k) (M₀ := M₀) haStar_pos)
    have hmul_lhs : gnpExp n p (fun G => (M₀ : ℝ) * (coloringSubsetCount
          ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ aStar)) G : ℝ))
        = (M₀ : ℝ) * gnpExp n p (fun G => (coloringSubsetCount
          ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ aStar)) G : ℝ)) := by
      unfold gnpExp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun G _ => by ring
    have hsum_rhs : gnpExp n p (fun G => ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard aStar,
          (withClassCount (boundedColorings n k n) S G : ℝ))
        = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard aStar,
            gnpExp n p (fun G => (withClassCount (boundedColorings n k n) S G : ℝ)) := by
      unfold gnpExp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hmul_lhs, hsum_rhs,
      gnpExp_sum_withClassCount_eq_tilted hp_lt1 hν_pos (by omega) haStar_pos haStar_le_n haStar_le_n] at hmk
    have hpre_nn : 0 ≤ (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k := by
      have := (tiltedZ_pos n hν_pos q).le; positivity
    have hkm1_le : sumProb n (k - 1) (tiltedPMF n ν q) (n - aStar)
        ≤ 4 * (10 : ℝ) ^ 10 * sumProb n k (tiltedPMF n ν q) n := (div_le_iff₀ hsp_pos).mp hkm1_rat
    have hkm1_nn : 0 ≤ sumProb n (k - 1) (tiltedPMF n ν q) (n - aStar) := by
      unfold sumProb; exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν_pos q _
    have hBexp_nn : 0 ≤ B * Real.exp (2 * Real.sqrt (2 * c) + 2) :=
      le_trans (mul_nonneg (Nat.cast_nonneg k) (tiltedPMF_nonneg n hν_pos q aStar)) hkw_ub
    have hprod := mul_le_mul hkw_ub hkm1_le hkm1_nn hBexp_nn
    have hmul := mul_le_mul_of_nonneg_left hprod hpre_nn
    have hM₀_rpos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀_pos
    have hdiv_le : B * Real.exp (2 * Real.sqrt (2 * c) + 2) * (4 * (10 : ℝ) ^ 10) / (M₀ : ℝ) ≤ c₀' / 4 := by
      rw [div_le_iff₀ hM₀_rpos]
      have h1 := mul_le_mul_of_nonneg_left hM₀_ge (by positivity : (0 : ℝ) ≤ c₀' / 4)
      have hcan : c₀' / 4 * ((16 * (10 : ℝ) ^ 10 / c₀') * B * Real.exp (2 * Real.sqrt (2 * c) + 2))
          = B * Real.exp (2 * Real.sqrt (2 * c) + 2) * (4 * (10 : ℝ) ^ 10) := by
        field_simp [ne_of_gt hc₀']; ring
      linarith
    have hrew_rhs : (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k
          * ((k : ℝ) * tiltedPMF n ν q aStar * sumProb n (k - 1) (tiltedPMF n ν q) (n - aStar))
        = (k : ℝ) * ((n.factorial : ℝ) / ν ^ n) * (tiltedZ n ν q) ^ k
            * tiltedPMF n ν q aStar * sumProb n (k - 1) (tiltedPMF n ν q) (n - aStar) := by ring
    have hrew_top : (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k
          * (B * Real.exp (2 * Real.sqrt (2 * c) + 2) * (4 * (10 : ℝ) ^ 10 * sumProb n k (tiltedPMF n ν q) n))
        = (B * Real.exp (2 * Real.sqrt (2 * c) + 2) * (4 * (10 : ℝ) ^ 10)) * Y_all_mean := by
      rw [hYall_eq]; ring
    have hstep : (M₀ : ℝ) * gnpExp n p (fun G => (coloringSubsetCount
          ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ aStar)) G : ℝ))
        ≤ (B * Real.exp (2 * Real.sqrt (2 * c) + 2) * (4 * (10 : ℝ) ^ 10)) * Y_all_mean := by
      dsimp only [q] at hrew_rhs hrew_top hmul ⊢; linarith
    have hdiv := (le_div_iff₀' hM₀_rpos).mpr hstep
    have hstep2 := mul_le_mul_of_nonneg_right hdiv_le hYall_pos.le
    rw [mul_div_right_comm] at hdiv
    linarith

set_option maxHeartbeats 3000000 in
/-- **Theorem 1.3(2) in `G(n, m)` (End-to-End Universal Super-Polynomial Second-Moment Explosion):**
For any fixed `c > 2`, `c₀ > 0`, `C_off : ℕ`, any `k n = K_all_gnp c n + O(1)`, letting
`m n := ⌊(c / ln n) * C(n, 2)⌋₊`, and ANY sequence of coloring subsets `A n ⊆ (Fin n → Fin (k n))`
retaining `E_{G(n, m n)}[Z_{A n}] ≥ c₀ * E_{G(n, m n)}[Z_all]`, eventually for every `ε > 0`:
`exp ((√(c / 2) - 1 - ε) * (n / k n)) ≤ E_{G(n, m n)}[Z_{A n}^2] / E_{G(n, m n)}[Z_{A n}]^2`,
and `E_{G(n, m n)}[Z_{A n}^2] / E_{G(n, m n)}[Z_{A n}]^2 → ∞` as `n → ∞`. -/
theorem main_thm_1_3_part2_gnm {c c₀ : ℝ} (hc2 : 2 < c) (hc₀ : 0 < c₀)
    {C_off : ℕ} {k : ℕ → ℕ}
    (hk_near : ∀ᶠ n : ℕ in Filter.atTop,
      K_all_gnp c n ≤ k n + C_off ∧ k n ≤ K_all_gnp c n + C_off)
    (A : ∀ n : ℕ, Finset (Fin n → Fin (k n)))
    (hretain : ∀ᶠ n : ℕ in Filter.atTop,
      let m := ⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊
      c₀ * Z_all_gnm n m (k n)
        ≤ gnmExp n m (fun G => (coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      let m := ⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊
      let ZA := fun G : SimpleGraph (Fin n) => (coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ)
      Real.exp ((Real.sqrt (c / 2) - 1 - ε) * ((n : ℝ) / (k n : ℝ)))
        ≤ gnmExp n m (fun G => (ZA G) ^ 2) / (gnmExp n m ZA) ^ 2)
    ∧ Tendsto (fun n : ℕ =>
        let m := ⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊
        let ZA := fun G : SimpleGraph (Fin n) => (coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ)
        gnmExp n m (fun G => (ZA G) ^ 2) / (gnmExp n m ZA) ^ 2) atTop atTop := by
  have hc0 : 0 < c := by linarith
  have hsqc_gt1 : 1 < Real.sqrt (c / 2) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hk_ex : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k₀ : ℕ, K_all_gnp c n ≤ k₀ ∧ k₀ ≤ K_trunc_gnp c n ∧ k₀ ≤ k n + C_off ∧ k n ≤ k₀ + C_off := by
    filter_upwards [K_thresholds_asymptotics_eventually hc0, hk_near] with n hK hn
    exact ⟨K_all_gnp c n, le_rfl, hK.2.2.2.2.2.1, hn.1, hn.2⟩
  set c₀' : ℝ := c₀ * Real.exp (-1400000) / 2
  have hc₀' : 0 < c₀' := by positivity
  have hmain : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      let m := ⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊
      let ZA := fun G : SimpleGraph (Fin n) => (coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ)
      Real.exp ((Real.sqrt (c / 2) - 1 - ε) * ((n : ℝ) / (k n : ℝ)))
        ≤ gnmExp n m (fun G => (ZA G) ^ 2) / (gnmExp n m ZA) ^ 2 := by
    intro ε hε
    set ε' := min ε ((Real.sqrt (c / 2) - 1) / 2)
    have hε'0 : 0 < ε' := lt_min hε (by linarith)
    have hε'1 : ε' ≤ Real.sqrt (c / 2) - 1 := le_trans (min_le_right _ _) (by linarith)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    set η := min (1 / 8 : ℝ) (ε' / (8 * Real.sqrt (c / 2)))
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η ≤ 1 / 8 := min_le_left _ _
    have hη_ε : 2 * η * Real.sqrt (c / 2) ≤ ε' / 4 := by
      have h1 : η ≤ ε' / (8 * Real.sqrt (c / 2)) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (c / 2))
      have hcan : ε' / (8 * Real.sqrt (c / 2)) * (2 * Real.sqrt (c / 2)) = ε' / 4 := by
        field_simp [ne_of_gt (by linarith : 0 < Real.sqrt (c / 2))]; ring
      linarith
    set B := max (1 : ℝ) (Real.log (8 * (10 : ℝ) ^ 10 / c₀') + 1)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB_log : Real.log (8 * (10 : ℝ) ^ 10 / c₀') + 1 ≤ B := le_max_right _ _
    set M₀ := ⌈(16 * (10 : ℝ) ^ 10 / c₀') * B * Real.exp (2 * Real.sqrt (2 * c) + 2)⌉₊ + 1
    have hM₀_pos : 0 < M₀ := Nat.succ_pos _
    have hM₀_ge : (16 * (10 : ℝ) ^ 10 / c₀') * B * Real.exp (2 * Real.sqrt (2 * c) + 2) ≤ (M₀ : ℝ) := by
      have := Nat.le_ceil ((16 * (10 : ℝ) ^ 10 / c₀') * B * Real.exp (2 * Real.sqrt (2 * c) + 2))
      dsimp only [M₀]; push_cast; linarith
    have hlog_top := tendsto_log_nat_atTop
    have hlog2_n := tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1)
    set L_thresh : ℝ :=
      max (max (1000 * c + 1000) ((200 * c + 400) / η))
        (max (max ((20 * c + 80) / (ε' / 4)) ((120000 : ℝ) / η ^ 2))
          (max ((200 * (Real.log ((56 / c ^ 2) * B + 10) + 1) / η) + (1200 / η) ^ 2)
            (2 * c * (Real.log (16 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) + 1) / ε' + 100)))
    filter_upwards [offset_k_asymptotics_eventually hc0 hk_ex,
      alphaPlus_asymptotics_eventually hc0,
      hretain,
      Filter.eventually_ge_atTop 10000,
      hlog_top.eventually (Filter.eventually_ge_atTop L_thresh),
      hlog2_n.eventually (Metric.ball_mem_nhds 0
        (by positivity : (0 : ℝ) < min (c / 200) (c / (100 * (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1)))))]
      with n hkn hasym hret hn1000 hlog_big hlog2_sm
    rcases hkn with ⟨hp_pos, hp_half, hq_pos, hq_small, hk_big, hk_le_n, hs_lo, hs_hi,
      hbal, hdiff_lo, _hdiff_hi, hhigh_k, hhigh_km1⟩
    rcases hasym with ⟨_, _, _, h2a_le_n, _, _, _, _, _⟩
    set p := c / Real.log (n : ℝ)
    set q := -Real.log (1 - p)
    set σ₀ := 1 / Real.sqrt q
    set s := (n : ℝ) / (k n : ℝ)
    set N := n.choose 2
    set m := ⌊p * (N : ℝ)⌋₊
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlog_big)
    have hlog_c : (200 * c + 400) / η ≤ Real.log (n : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlog_big)
    have hlog_ε : (20 * c + 80) / Real.log (n : ℝ) ≤ ε' / 4 := by
      have h1 : (20 * c + 80) / (ε' / 4) ≤ Real.log (n : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlog_big))
      exact (div_le_iff₀ (by linarith : 0 < Real.log (n : ℝ))).mpr
        (by have := (div_le_iff₀ (by positivity : 0 < ε' / 4)).mp h1; linarith)
    have hlog_η2 : (120000 : ℝ) / η ^ 2 ≤ Real.log (n : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlog_big))
    have hlog_sq_th : 200 * (Real.log ((56 / c ^ 2) * B + 10) + 1) / η + (1200 / η) ^ 2 ≤ Real.log (n : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog_big))
    have hlog_M₀ : 2 * c * (Real.log (16 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) + 1) / ε' + 100 ≤ Real.log (n : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog_big))
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hp1 : p ≤ 1 := by linarith
    have hp_lt1 : p < 1 := by linarith
    have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le hp_lt1]
    have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_half]
    have hq1 : q ≤ 1 / 10000 := le_trans hq_small (by norm_num)
    have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
    have hσ₀_sq : σ₀ ^ 2 = 1 / q := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      dsimp only [N]; rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      nlinarith only [hnR]
    have hN_ge21 : (n : ℝ) ^ 2 / (21 / 10 : ℝ) ≤ (N : ℝ) := by
      dsimp only [N]; rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      nlinarith only [hnR]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
    have hm_le_pN : (m : ℝ) ≤ p * (N : ℝ) := Nat.floor_le (by positivity)
    have hm_gt : p * (N : ℝ) - 1 < (m : ℝ) := by have := Nat.lt_floor_add_one (p * (N : ℝ)); linarith
    have hm_le_N : m ≤ N := by
      have : (m : ℝ) ≤ (N : ℝ) := by nlinarith only [hm_le_pN, hp_half, hN_pos]
      exact_mod_cast this
    have hlog2_lt : (Real.log (n : ℝ)) ^ 2 / (n : ℝ)
        < min (c / 200) (c / (100 * (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1))) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Real.rpow_one] at hlog2_sm
      exact hlog2_sm
    have hlog_n : (10 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / 2 := by
      have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (c / 200) * (n : ℝ) :=
        (div_le_iff₀ hn_pos).mp (le_trans hlog2_lt.le (min_le_left _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 10 / c)
      have hcan : 10 / c * (c / 200 * (n : ℝ)) = (n : ℝ) / 20 := by field_simp [ne_of_gt hc0]; ring
      linarith
    have hk_lo : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ (k n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hcan : s * (k n : ℝ) = (n : ℝ) := div_mul_cancel₀ (n : ℝ) hk_pos.ne'
      have := mul_le_mul_of_nonneg_right hs_hi hk_pos.le
      linarith
    have hk_B : 20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) ≤ (k n : ℝ) := by
      have h1 : (Real.log (n : ℝ)) ^ 2
          ≤ (c / (100 * (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1))) * (n : ℝ) :=
        (div_le_iff₀ hn_pos).mp (le_trans hlog2_lt.le (min_le_right _ _))
      have hden_le : (2.3 / c) * (Real.log (n : ℝ)) ^ 2
          ≤ (n : ℝ) / (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1) := by
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2.3 / c)
        have hcan : 2.3 / c * (c / (100 * (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1)) * (n : ℝ))
            = (2.3 / 100) * ((n : ℝ) / (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1)) := by
          field_simp [ne_of_gt hc0]
        have hpos_rhs : 0 ≤ (n : ℝ) / (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1) := by positivity
        linarith
      have hstep : 20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1
          ≤ (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ (by positivity : 0 < 20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1)).mp hden_le
        linarith
      linarith
    have hlog_sq : 100 * Real.log ((56 / c ^ 2) * B * (Real.log (n : ℝ)) ^ 3 + 10) ≤ η * Real.log (n : ℝ) := by
      have harg_le : (56 / c ^ 2) * B * (Real.log (n : ℝ)) ^ 3 + 10
          ≤ ((56 / c ^ 2) * B + 10) * (Real.log (n : ℝ)) ^ 3 := by
        have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
        nlinarith only [h1]
      have hl1 := Real.log_le_log (by positivity) harg_le
      rw [Real.log_mul (by positivity) (pow_pos hlog_pos 3).ne', Real.log_pow] at hl1
      have hloglog : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
        have h1 : Real.log (Real.sqrt (Real.log (n : ℝ))) ≤ Real.sqrt (Real.log (n : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlog_pos)
        have h2 : Real.log (Real.log (n : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (n : ℝ))) := by
          rw [Real.log_sqrt hlog_pos.le]; ring
        linarith
      have hpart1 : 100 * Real.log ((56 / c ^ 2) * B + 10) ≤ (η / 2) * Real.log (n : ℝ) := by
        have h1 : 200 * (Real.log ((56 / c ^ 2) * B + 10) + 1) / η ≤ Real.log (n : ℝ) := by
          have : 0 ≤ (1200 / η) ^ 2 := sq_nonneg _; linarith
        have h2 := (div_le_iff₀ hη0).mp h1
        linarith
      have hpart2 : 600 * Real.sqrt (Real.log (n : ℝ)) ≤ (η / 2) * Real.log (n : ℝ) := by
        have h1 : (1200 / η) ^ 2 ≤ Real.log (n : ℝ) := by
          have hlogC_nn : 0 ≤ Real.log ((56 / c ^ 2) * B + 10) :=
            Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (56 / c ^ 2) * B by positivity])
          have : 0 ≤ 200 * (Real.log ((56 / c ^ 2) * B + 10) + 1) / η := by positivity
          linarith
        have hsr := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (by positivity)] at hsr
        have hmul := mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg (Real.log (n : ℝ)))
        rw [Real.mul_self_sqrt hlog_pos.le] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul hη0.le
        have hcan : η * (1200 / η * Real.sqrt (Real.log (n : ℝ))) = 1200 * Real.sqrt (Real.log (n : ℝ)) := by
          field_simp [ne_of_gt hη0]
        linarith
      push_cast at hl1; linarith
    -- 1. Build mean-matched saddle point at `M = n` and pick `aStar`!
    obtain ⟨ν, hν_pos, hν_mean, a₀, ha₀_le, hinc, hdec, ha₀_lo, ha₀_hi, _hZ_lo, _hZ_hi,
      hwa₀_lo, hwa₀_hi, hgap_s_a₀⟩ :=
      tilted_saddle_package hc0 hlog_ge1 hp_pos hq_pos hq_small (by omega : alphaPlus c n ≤ n) hs_lo hdiff_lo
    obtain ⟨aStar, haStar_far, haStar_le_n, hwas_le, hB_le_kw, hkw_ub, hu_lb, _hu_ub⟩ :=
      exists_lottery_class_size_gnm hc2 hB1 hη0 hη1 (by omega) hlog_ge1 hlog_c hlog_sq hlog_n
        hp_pos hp_half hq_pos hk_lo hk_le_n hk_B hν_pos ha₀_le hinc hdec ha₀_lo ha₀_hi
        hs_lo hs_hi hwa₀_lo hwa₀_hi hgap_s_a₀
    -- 2. Bridge `G(n, m)` ↔ `G(n, p)` using `L2_cap = 150000 * k / q`!
    set x₀ := Nat.floor ((n : ℝ) * (s - 1) / 2)
    set L2_cap : ℝ := 150000 * (k n : ℝ) / q
    set F_hi := x₀ + Nat.ceil (L2_cap / 2) + 1
    set C₀ : ℝ := ((((N - x₀).choose m : ℕ) : ℝ) / (N.choose m : ℝ)) / (1 - p) ^ x₀
    have hs_ge : (1000 : ℝ) * Real.log (n : ℝ) ≤ s := by
      have hlc : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
      have hrew : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 1.3 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
      rw [hrew] at hs_lo; nlinarith only [hs_lo, hlc, hlog_pos]
    have hs_ge10 : 10 ≤ s := by linarith [show (1000 : ℝ) * 1000 ≤ (1000 : ℝ) * Real.log (n : ℝ) by nlinarith only [hlog_ge1, hc0]]
    have hx0_ge : (n : ℝ) * s / 4 ≤ (x₀ : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((n : ℝ) * (s - 1) / 2)
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      nlinarith only [hfl, hs_ge10, hnR]
    have hx0_le : (x₀ : ℝ) ≤ (n : ℝ) * s / 2 := by
      have hfl : (x₀ : ℝ) ≤ (n : ℝ) * (s - 1) / 2 := Nat.floor_le (by nlinarith only [hs_ge10, hn_pos])
      nlinarith only [hfl, hn_pos]
    have hL2_le_ns : L2_cap ≤ (n : ℝ) * s / 2 := by
      have hqs_ge : (1000 : ℝ) ≤ q * s := by
        have h1 := mul_le_mul hq_lo hs_lo (by positivity) hq_pos.le
        have hcan : p * ((1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2) = 1.3 * Real.log (n : ℝ) := by
          dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
        linarith
      dsimp only [L2_cap]
      have hk_eq : (k n : ℝ) = (n : ℝ) / s := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
      rw [hk_eq, show 150000 * ((n : ℝ) / s) / q = 150000 * (n : ℝ) / (q * s) by ring]
      have h1 : 150000 * (n : ℝ) / (q * s) ≤ 150 * (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hqs_ge, hn_pos]
      have hs_ge1000 : 1000 ≤ s := by nlinarith only [hs_ge, hlog_ge1, hc0]
      nlinarith only [h1, hs_ge1000, hn_pos]
    have hFhi_le_ns : (F_hi : ℝ) ≤ (n : ℝ) * s := by
      have hceil : (Nat.ceil (L2_cap / 2) : ℝ) ≤ L2_cap / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      dsimp only [F_hi]; push_cast
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      nlinarith only [hx0_le, hL2_le_ns, hceil, hs_ge10, hnR]
    have hns_le_N8 : (n : ℝ) * s ≤ (N : ℝ) / 8 := by
      have h1 : s ≤ (n : ℝ) / 32 := by
        have h2 : (Real.log (n : ℝ)) ^ 2 ≤ (c / 200) * (n : ℝ) :=
          (div_le_iff₀ hn_pos).mp (le_trans hlog2_lt.le (min_le_left _ _))
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2.3 / c)
        have hcan : (2.3 / c) * (c / 200 * (n : ℝ)) = (2.3 / 200) * (n : ℝ) := by field_simp [ne_of_gt hc0]
        linarith
      nlinarith only [h1, hN_ge, hn_pos]
    have hFhi_m_lt : F_hi + m < N := by
      have hR : ((F_hi + m : ℕ) : ℝ) < (N : ℝ) := by
        push_cast; nlinarith only [hFhi_le_ns, hns_le_N8, hm_le_pN, hp_half, hN_pos]
      exact_mod_cast hR
    have hm_ge_pNx0 : p * ((N - x₀ : ℕ) : ℝ) ≤ (m : ℝ) := by
      have hx0_le_N : x₀ ≤ N := by omega
      rw [Nat.cast_sub hx0_le_N]
      have hpx0 : 2 ≤ p * (x₀ : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hx0_ge hp_pos.le
        have h2 : p * ((n : ℝ) * s / 4) = (n : ℝ) * (p * s) / 4 := by ring
        have hps : 1 ≤ p * s := by
          have h3 := mul_le_mul_of_nonneg_left hs_lo hp_pos.le
          have hcan : p * ((1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2) = 1.3 * Real.log (n : ℝ) := by
            dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
          linarith
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
        nlinarith only [h1, h2, hps, hnR]
      linarith
    obtain ⟨hC₀_pos, hgnm_le_gnp, hgnm_ge_gnp⟩ :=
      gnmProb_vs_gnpProb_isProperMap (n := n) (m := m) (k := k n) (F_hi := F_hi) (p := p)
        (by omega) hp_pos.le hp_lt1 (by dsimp only [F_hi, x₀, s]; omega) hFhi_m_lt hm_ge_pNx0
    have hdist_ge : Real.exp (-1400000) ≤ ((1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) / (1 - p)) ^ (F_hi - x₀) := by
      have hNFhi_ge : (N : ℝ) / 2 ≤ ((N - F_hi : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; linarith only [hFhi_le_ns, hns_le_N8]
      have hNFhi_pos : (0 : ℝ) < ((N - F_hi : ℕ) : ℝ) := by linarith only [hNFhi_ge, hN_pos]
      have hpdiff_le : (m : ℝ) / ((N - F_hi : ℕ) : ℝ) - p ≤ 2 * p * (F_hi : ℝ) / (N : ℝ) := by
        have h1 : (m : ℝ) / ((N - F_hi : ℕ) : ℝ) ≤ p * (N : ℝ) / ((N - F_hi : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hm_le_pN hNFhi_pos.le
        have h2 : p * (N : ℝ) / ((N - F_hi : ℕ) : ℝ) - p = p * (F_hi : ℝ) / ((N - F_hi : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          have hsub_ne : (N : ℝ) - (F_hi : ℝ) ≠ 0 := by rw [← Nat.cast_sub (by omega)]; exact ne_of_gt hNFhi_pos
          field_simp [hsub_ne]; ring
        have h3 : p * (F_hi : ℝ) / ((N - F_hi : ℕ) : ℝ) ≤ p * (F_hi : ℝ) / ((N : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hNFhi_ge
        have h4 : p * (F_hi : ℝ) / ((N : ℝ) / 2) = 2 * p * (F_hi : ℝ) / (N : ℝ) := by ring
        linarith
      set δ_p : ℝ := 4 * p * (F_hi : ℝ) / (N : ℝ)
      have hδp_nn : 0 ≤ δ_p := by positivity
      have hδp_half : δ_p ≤ 1 / 2 := by
        dsimp only [δ_p]; rw [div_le_iff₀ hN_pos]
        nlinarith only [hFhi_le_ns, hns_le_N8, hp_half, hN_pos]
      have hrat_ge : Real.exp (-2 * δ_p) ≤ (1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) / (1 - p) := by
        have h1 : 1 - δ_p ≤ (1 - (m : ℝ) / ((N - F_hi : ℕ) : ℝ)) / (1 - p) := by
          rw [le_div_iff₀ (by linarith : 0 < 1 - p)]
          have h1p : (1 / 2 : ℝ) ≤ 1 - p := by linarith
          have : (m : ℝ) / ((N - F_hi : ℕ) : ℝ) - p ≤ δ_p * (1 - p) := by
            dsimp only [δ_p]
            have : 2 * p * (F_hi : ℝ) / (N : ℝ) ≤ (4 * p * (F_hi : ℝ) / (N : ℝ)) * (1 / 2) := by
              have : (4 * p * (F_hi : ℝ) / (N : ℝ)) * (1 / 2) = 2 * p * (F_hi : ℝ) / (N : ℝ) := by ring
              linarith
            nlinarith only [hpdiff_le, this, h1p, hδp_nn]
          linarith
        have h2 : Real.exp (-2 * δ_p) ≤ 1 - δ_p := by
          have hexp : 1 + 2 * δ_p ≤ Real.exp (2 * δ_p) := by linarith [Real.add_one_le_exp (2 * δ_p)]
          have hmul : 1 ≤ (1 - δ_p) * (1 + 2 * δ_p) := by nlinarith only [hδp_nn, hδp_half]
          have hpos_e : 0 < Real.exp (2 * δ_p) := Real.exp_pos _
          rw [show -2 * δ_p = -(2 * δ_p) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos_e]
          have h3 : 0 ≤ 1 - δ_p := by linarith
          nlinarith only [hexp, hmul, h3]
        linarith
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hrat_ge (F_hi - x₀)
      rw [← Real.exp_natCast_mul] at hpow
      refine le_trans (Real.exp_le_exp.mpr ?_) hpow
      have hdx_le : ((F_hi - x₀ : ℕ) : ℝ) ≤ 80000 * (k n : ℝ) / q := by
        have hceil : (Nat.ceil (L2_cap / 2) : ℝ) ≤ L2_cap / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have hsub : F_hi - x₀ = Nat.ceil (L2_cap / 2) + 1 := by omega
        rw [hsub]; push_cast
        have hk_q : 2 ≤ (k n : ℝ) / q := by
          have : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast (show 1 ≤ k n by omega)
          rw [le_div_iff₀ hq_pos]; linarith
        have hhalf : L2_cap / 2 = 75000 * ((k n : ℝ) / q) := by dsimp only [L2_cap]; ring
        have h80 : 80000 * (k n : ℝ) / q = 80000 * ((k n : ℝ) / q) := by ring
        linarith
      have hδ_ub2 : 2 * δ_p ≤ 8 * p * ((n : ℝ) * s) / ((n : ℝ) ^ 2 / (21 / 10 : ℝ)) := by
        dsimp only [δ_p]
        have hnum : 2 * (4 * p * (F_hi : ℝ)) ≤ 8 * p * ((n : ℝ) * s) := by nlinarith only [hFhi_le_ns, hp_pos]
        calc 2 * (4 * p * (F_hi : ℝ) / (N : ℝ)) = 2 * (4 * p * (F_hi : ℝ)) / (N : ℝ) := by ring
          _ ≤ 8 * p * ((n : ℝ) * s) / ((n : ℝ) ^ 2 / (21 / 10 : ℝ)) :=
              div_le_div₀ (by positivity) hnum (by positivity) hN_ge21
      have h1' := mul_le_mul hdx_le hδ_ub2 (by positivity) (by positivity)
      have hcan' : (80000 * (k n : ℝ) / q) * (8 * p * ((n : ℝ) * s) / ((n : ℝ) ^ 2 / (21 / 10 : ℝ)))
          = 1344000 * (p / q) := by
        have hks : (k n : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
        have h2 : (k n : ℝ) * ((n : ℝ) * s) = (n : ℝ) ^ 2 := by
          calc (k n : ℝ) * ((n : ℝ) * s) = ((k n : ℝ) * s) * (n : ℝ) := by ring
            _ = (n : ℝ) * (n : ℝ) := by rw [hks]
            _ = (n : ℝ) ^ 2 := by ring
        calc (80000 * (k n : ℝ) / q) * (8 * p * ((n : ℝ) * s) / ((n : ℝ) ^ 2 / (21 / 10 : ℝ)))
            = 1344000 * (p / q) * (((k n : ℝ) * ((n : ℝ) * s)) / (n : ℝ) ^ 2) := by
              field_simp [ne_of_gt hq_pos, ne_of_gt hn_pos]; ring
          _ = 1344000 * (p / q) := by rw [h2, div_self (pow_ne_zero 2 hn_pos.ne'), mul_one]
      have hpq1 : p / q ≤ 1 := (div_le_one hq_pos).mpr hq_lo
      linarith
    set L2 := (Finset.univ : Finset (Fin n → Fin (k n))).filter (fun σ =>
      (∑ c : Fin (k n), (((colorClassFinset σ c).card : ℝ) - s) ^ 2) ≤ 150000 * (k n : ℝ) / q)
    have hL2_Fhi : ∀ σ ∈ L2, (monoEdges σ).card ≤ F_hi := by
      intro σ hσ
      have hL2_σ := (Finset.mem_filter.mp hσ).2
      have hid := monoEdges_card_eq_bal_add_l2 (by omega : 1 ≤ k n) σ
      have hceil : L2_cap / 2 ≤ (Nat.ceil (L2_cap / 2) : ℝ) := Nat.le_ceil _
      have hfl : (n : ℝ) * (s - 1) / 2 < (x₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hR : ((monoEdges σ).card : ℝ) ≤ (F_hi : ℝ) := by
        dsimp only [F_hi, L2_cap] at hceil ⊢; push_cast; linarith
      exact_mod_cast hR
    have hgnm_L2_ge : C₀ * Real.exp (-1400000) * gnpExp n p (fun G => (coloringSubsetCount L2 G : ℝ))
        ≤ gnmExp n m (fun G => (coloringSubsetCount L2 G : ℝ)) := by
      rw [gnmExp_coloringSubsetCount, gnpExp_coloringSubsetCount p, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ hσ => ?_
      have h1 := hgnm_ge_gnp σ (hL2_Fhi σ hσ)
      have h2 := mul_le_mul_of_nonneg_left hdist_ge hC₀_pos.le
      have h3 := mul_le_mul_of_nonneg_right h2 (gnpProb_nonneg hp_pos.le hp1 (fun G => isProperMap G σ))
      rw [← gnmProb_isProperMap, ← gnpProb_isProperMap p]
      linarith
    have hσ_le : σ₀ ≤ 2 * (Real.log (n : ℝ) / c) := by
      have h1 : σ₀ ^ 2 ≤ Real.log (n : ℝ) / c := by
        rw [hσ₀_sq]; calc 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp_pos hq_lo
          _ = Real.log (n : ℝ) / c := by dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
      have h2 : σ₀ ≤ σ₀ ^ 2 + 1 := by nlinarith only [sq_nonneg (σ₀ - 1)]
      have h3 : 1 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
      linarith
    have ha₀_hi4 : a₀ + ⌊4 * σ₀⌋₊ + 1 ≤ n := by
      have h1 : (a₀ : ℝ) ≤ s + 240 * σ₀ := by linarith [(abs_le.mp hgap_s_a₀).1]
      have h2 : (⌊4 * σ₀⌋₊ : ℝ) ≤ 4 * σ₀ := Nat.floor_le (by positivity)
      have h3 : 244 * σ₀ ≤ (Real.log (n : ℝ)) ^ 2 / c := by
        have hlc : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
        have hrew : (Real.log (n : ℝ)) ^ 2 / c = (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
        rw [hrew]; nlinarith only [hσ_le, hlc, hlog_ge1, hc0]
      have hR : ((a₀ + ⌊4 * σ₀⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / c := by positivity
        have ha : (2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 + (Real.log (n : ℝ)) ^ 2 / c
            = 3.3 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
        have hb : (10 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 10 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        push_cast; nlinarith only [h1, h2, h3, hs_hi, hlog_n, hn_pos, hn2, hnn, ha, hb]
      exact_mod_cast hR
    have hl2_sm : 1000 * Real.sqrt (k n : ℝ) * σ₀ * (4 / 5 : ℝ) ^ (k n) ≤ 1 / 2 := by
      have hσ_le_k : σ₀ ≤ (k n : ℝ) := by
        have h1 : σ₀ ≤ 2 * Real.log (n : ℝ) / c := by
          have : 2 * (Real.log (n : ℝ) / c) = 2 * Real.log (n : ℝ) / c := by ring
          linarith
        have h2 : 2 * Real.log (n : ℝ) / c ≤ (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) := by
          have hpow4 : (Real.log (n : ℝ)) ^ 4 / 24 ≤ (n : ℝ) := by
            have hsum := Real.sum_le_exp_of_nonneg hlog_pos.le 5
            have ht4 := Finset.single_le_sum (f := fun i => (Real.log (n : ℝ)) ^ i / (i.factorial : ℝ))
              (fun i _ => by positivity) (show 4 ∈ Finset.range 5 by simp)
            rw [Real.exp_log hn_pos] at hsum
            have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
            rw [hfac4] at ht4; linarith
          rw [div_le_div_iff₀ hc0 (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hpow4 hc0.le
          have hlog1 : (1000 : ℝ) ≤ Real.log (n : ℝ) := by linarith
          have hcub : (2 * Real.log (n : ℝ)) * ((2.3 / c) * (Real.log (n : ℝ)) ^ 2)
              = (4.6 / c) * (Real.log (n : ℝ)) ^ 3 := by ring
          rw [hcub]
          have h46 : (4.6 / c) * (Real.log (n : ℝ)) ^ 3 * 1000 ≤ (4.6 / c) * (Real.log (n : ℝ)) ^ 4 := by
            have hrew : (4.6 / c) * (Real.log (n : ℝ)) ^ 4 = (4.6 / c) * (Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ) := by ring
            rw [hrew]; exact mul_le_mul_of_nonneg_left hlog1 (by positivity)
          have h46c : (4.6 / c) * (Real.log (n : ℝ)) ^ 4 ≤ c * ((Real.log (n : ℝ)) ^ 4 / 24) * 1000 := by
            have hc2' : 4 ≤ c ^ 2 := by nlinarith only [hc2]
            have hpos4 : 0 < (Real.log (n : ℝ)) ^ 4 := pow_pos hlog_pos 4
            field_simp [ne_of_gt hc0]; nlinarith only [hc2', hpos4]
          nlinarith only [h46, h46c, hmul]
        linarith
      have hsqrt_le : Real.sqrt (k n : ℝ) ≤ (k n : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast (show 1 ≤ k n by omega)
        have h1 : (k n : ℝ) ≤ (k n : ℝ) ^ 2 := by nlinarith only [hk1]
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq hk_pos.le] at h2
      have h54' : (k n : ℝ) ^ 3 / 768 ≤ (5 / 4 : ℝ) ^ (k n) := by
        have hk3 : 3 ≤ k n := by omega
        have hbin := add_pow (1 : ℝ) (1 / 4 : ℝ) (k n)
        have hterm := Finset.single_le_sum (f := fun m => (1 : ℝ) ^ m * (1 / 4 : ℝ) ^ (k n - m) * ((k n).choose m : ℝ))
          (fun m _ => by positivity) (show k n - 3 ∈ Finset.range (k n + 1) by simp)
        rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num] at hbin
        rw [hbin]
        have hsub3 : k n - (k n - 3) = 3 := by omega
        rw [hsub3, one_pow, one_mul, Nat.choose_symm hk3] at hterm
        have hch3 : (k n : ℝ) ^ 3 / 12 ≤ ((k n).choose 3 : ℝ) := by
          have hk10 : (10 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast (show 10 ≤ k n by omega)
          have hfac3 : 6 * (k n).choose 3 = (k n) * (k n - 1) * (k n - 2) := by
            have h := Nat.descFactorial_eq_factorial_mul_choose (k n) 3
            simp [Nat.descFactorial_succ, Nat.factorial] at h
            linarith
          have hR : 6 * ((k n).choose 3 : ℝ) = (k n : ℝ) * ((k n : ℝ) - 1) * ((k n : ℝ) - 2) := by
            have h1 : (6 * (k n).choose 3 : ℝ) = ((k n * (k n - 1) * (k n - 2) : ℕ) : ℝ) := by exact_mod_cast hfac3
            push_cast [Nat.cast_sub (show 1 ≤ k n by omega), Nat.cast_sub (show 2 ≤ k n by omega)] at h1
            linarith
          nlinarith only [hR, hk10]
        have hmul := mul_le_mul_of_nonneg_left hch3 (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ 3)
        have hrew : (1 / 4 : ℝ) ^ 3 * ((k n : ℝ) ^ 3 / 12) = (k n : ℝ) ^ 3 / 768 := by ring
        linarith
      have h45_eq : (4 / 5 : ℝ) ^ (k n) = 1 / (5 / 4 : ℝ) ^ (k n) := by
        rw [one_div, ← inv_pow]; norm_num
      rw [h45_eq, mul_one_div, div_le_iff₀ (by positivity)]
      have hk_huge : (10 : ℝ) ^ 10 ≤ (k n : ℝ) := by
        have : (10 : ℕ) ^ 10 ≤ k n := by omega
        exact_mod_cast this
      have h1 : 1000 * Real.sqrt (k n : ℝ) * σ₀ ≤ 1000 * (k n : ℝ) ^ 2 := by
        have := mul_le_mul hsqrt_le hσ_le_k hσ₀_pos.le hk_pos.le
        nlinarith only [this]
      nlinarith only [h1, h54', hk_huge, hk_pos]
    have hL2_half := gnpExp_l2Ball_ge_half_all (by omega) hp_pos.le hp_lt1 hq_pos hq1 hν_pos
      hν_mean ha₀_le hinc hdec ha₀_lo ha₀_hi4 hgap_s_a₀ hhigh_k hl2_sm
    -- Compare `gnmExp n m Y_all` with `gnpExp n p Y_all`:
    set Y_all_gnp := gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin (k n))) : ℝ))
    set Y_all_gnm := gnmExp n m (fun G => (Fintype.card (G.Coloring (Fin (k n))) : ℝ))
    have hgnm_mono : ∀ f g : SimpleGraph (Fin n) → ℝ, (∀ G, f G ≤ g G) → gnmExp n m f ≤ gnmExp n m g := by
      intro f g hfg
      unfold gnmExp
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => hfg G) (Nat.cast_nonneg _)
    have hL2_le_all_gnm : gnmExp n m (fun G => (coloringSubsetCount L2 G : ℝ)) ≤ Y_all_gnm := by
      refine hgnm_mono _ _ fun G => ?_
      rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
    have hYall_gnm_ge : C₀ * (Real.exp (-1400000) / 2) * Y_all_gnp ≤ Y_all_gnm := by
      have h1 : C₀ * Real.exp (-1400000) * ((1 / 2 : ℝ) * Y_all_gnp)
          ≤ C₀ * Real.exp (-1400000) * gnpExp n p (fun G => (coloringSubsetCount L2 G : ℝ)) :=
        mul_le_mul_of_nonneg_left hL2_half (mul_nonneg hC₀_pos.le (Real.exp_pos (-1400000)).le)
      calc C₀ * (Real.exp (-1400000) / 2) * Y_all_gnp
          = C₀ * Real.exp (-1400000) * ((1 / 2 : ℝ) * Y_all_gnp) := by ring
        _ ≤ C₀ * Real.exp (-1400000) * gnpExp n p (fun G => (coloringSubsetCount L2 G : ℝ)) := h1
        _ ≤ gnmExp n m (fun G => (coloringSubsetCount L2 G : ℝ)) := hgnm_L2_ge
        _ ≤ Y_all_gnm := hL2_le_all_gnm
    -- 4. Apply `part2_gnp_tails_le` and lift to `G(n, m)` via `hgnm_le_gnp`!
    obtain ⟨hYall_gnp_pos, hzero_gnp, hhigh_gnp⟩ := part2_gnp_tails_le hc₀' hp_pos.le hp_lt1
      hq_pos hq1 hk_big hν_pos hM₀_pos hν_mean ha₀_le haStar_far haStar_le_n hinc hdec ha₀_lo ha₀_hi
      hhigh_k hhigh_km1 hwas_le hB_log hB_le_kw hkw_ub hM₀_ge
    have hgnm_subset_le : ∀ B_sub : Finset (Fin n → Fin (k n)),
        gnmExp n m (fun G => (coloringSubsetCount B_sub G : ℝ))
          ≤ C₀ * gnpExp n p (fun G => (coloringSubsetCount B_sub G : ℝ)) := by
      intro B_sub
      rw [gnmExp_coloringSubsetCount, gnpExp_coloringSubsetCount p, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← gnmProb_isProperMap, ← gnpProb_isProperMap p]
      exact hgnm_le_gnp σ
    have hzero_gnm : gnmExp n m (fun G => (coloringSubsetCount
          ((boundedColorings n (k n) n).filter (fun σ => classCountOfSize σ aStar = 0)) G : ℝ))
        ≤ (c₀ / 4) * Y_all_gnm := by
      have h1 := hgnm_subset_le ((boundedColorings n (k n) n).filter (fun σ => classCountOfSize σ aStar = 0))
      have h2 := mul_le_mul_of_nonneg_left hzero_gnp hC₀_pos.le
      have h3 : C₀ * ((c₀' / 4) * Y_all_gnp) = (c₀ / 4) * (C₀ * (Real.exp (-1400000) / 2) * Y_all_gnp) := by
        dsimp only [c₀']; ring
      have h4 := mul_le_mul_of_nonneg_left hYall_gnm_ge (by positivity : (0 : ℝ) ≤ c₀ / 4)
      linarith
    have hhigh_gnm : gnmExp n m (fun G => (coloringSubsetCount
          ((boundedColorings n (k n) n).filter (fun σ => M₀ < classCountOfSize σ aStar)) G : ℝ))
        ≤ (c₀ / 4) * Y_all_gnm := by
      have h1 := hgnm_subset_le ((boundedColorings n (k n) n).filter (fun σ => M₀ < classCountOfSize σ aStar))
      have h2 := mul_le_mul_of_nonneg_left hhigh_gnp hC₀_pos.le
      have h3 : C₀ * ((c₀' / 4) * Y_all_gnp) = (c₀ / 4) * (C₀ * (Real.exp (-1400000) / 2) * Y_all_gnp) := by
        dsimp only [c₀']; ring
      have h4 := mul_le_mul_of_nonneg_left hYall_gnm_ge (by positivity : (0 : ℝ) ≤ c₀ / 4)
      linarith
    have hfac_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hEZA_ge : c₀ * Y_all_gnm ≤ gnmExp n m (fun G => (coloringSubsetCount (A n) G : ℝ)) := by
      have hret' : c₀ * (Y_all_gnm / ((k n).factorial : ℝ))
          ≤ gnmExp n m (fun G => (coloringSubsetCount (A n) G : ℝ)) / ((k n).factorial : ℝ) := by
        dsimp only [Z_all_gnm] at hret
        have h1 : ∀ f : SimpleGraph (Fin n) → ℝ,
            gnmExp n m (fun G => f G / ((k n).factorial : ℝ)) = gnmExp n m f / ((k n).factorial : ℝ) := by
          intro f; unfold gnmExp; rw [← Finset.sum_div, div_right_comm]
        rw [h1, h1] at hret; exact hret
      have h2 := mul_le_mul_of_nonneg_right hret' hfac_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hfac_pos.ne', div_mul_cancel₀ _ hfac_pos.ne'] at h2
      exact h2
    have hsplit_gnm := hgnm_mono _ _ (coloringSubsetCount_le_split_gnm (a := aStar) (M₀ := M₀) (A n))
    have hgnm_add : ∀ f g : SimpleGraph (Fin n) → ℝ, gnmExp n m (fun G => f G + g G) = gnmExp n m f + gnmExp n m g := by
      intro f g; unfold gnmExp; rw [Finset.sum_add_distrib, add_div]
    rw [hgnm_add, hgnm_add] at hsplit_gnm
    have hret_A' : (c₀ / 2) * Y_all_gnm
        ≤ gnmExp n m (fun G => (coloringSubsetCount
            ((A n).filter (fun σ => 1 ≤ classCountOfSize σ aStar ∧ classCountOfSize σ aStar ≤ M₀)) G : ℝ)) := by
      linarith
    have hYall_gnm_pos : 0 < Y_all_gnm := lt_of_lt_of_le (by positivity) hYall_gnm_ge
    have hEZA_pos : 0 < gnmExp n m (fun G => (coloringSubsetCount (A n) G : ℝ)) :=
      lt_of_lt_of_le (mul_pos hc₀ hYall_gnm_pos) hEZA_ge
    have hEZA_le : gnmExp n m (fun G => (coloringSubsetCount (A n) G : ℝ)) ≤ Y_all_gnm := by
      refine hgnm_mono _ _ fun G => ?_
      rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
    -- 5. Apply `gnm_universal_coloring_second_moment_explosion` and bound `E_{G(n, m)}[I_{aStar}]`!
    have haStar_ch_le : ((aStar.choose 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) * s := by
      have ha_le : (aStar : ℝ) ≤ (4 / c) * (Real.log (n : ℝ)) ^ 2 := by
        have h1 : (a₀ : ℝ) ≤ s + 240 * σ₀ := by linarith [(abs_le.mp hgap_s_a₀).1]
        have h2 : 240 * σ₀ ≤ (0.3 / c) * (Real.log (n : ℝ)) ^ 2 := by
          have hlc : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
          have hrew : (0.3 / c) * (Real.log (n : ℝ)) ^ 2 = 0.3 * Real.log (n : ℝ) * (Real.log (n : ℝ) / c) := by ring
          have hnn : 0 ≤ Real.log (n : ℝ) / c := by positivity
          rw [hrew]; nlinarith only [hσ_le, hlc, hlog_ge1, hc2, hnn]
        have h3 : (1 + η) * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (1 / c) * (Real.log (n : ℝ)) ^ 2 := by
          have hsq : Real.sqrt (2 / c) ≤ 1 := by rw [Real.sqrt_le_one]; rw [div_le_one hc0]; linarith
          have hlc : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
          have hrew : (1 / c) * (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
          have hsq_nn : 0 ≤ Real.sqrt (2 / c) := Real.sqrt_nonneg _
          have h12 : (1 + η) * Real.sqrt (2 / c) ≤ 2 := by nlinarith only [hsq, hsq_nn, hη1]
          rw [hrew]; nlinarith only [h12, hlc, hlog_pos]
        have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / c := by positivity
        have hsum4 : (2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 + (0.3 / c) * (Real.log (n : ℝ)) ^ 2
            + (1 / c) * (Real.log (n : ℝ)) ^ 2 ≤ (4 / c) * (Real.log (n : ℝ)) ^ 2 := by
          have hr : (4 / c) * (Real.log (n : ℝ)) ^ 2
              - ((2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 + (0.3 / c) * (Real.log (n : ℝ)) ^ 2
                + (1 / c) * (Real.log (n : ℝ)) ^ 2) = 0.4 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
          linarith
        linarith
      rw [choose_two_cast]
      have h1 : (aStar : ℝ) ≤ (n : ℝ) := by exact_mod_cast haStar_le_n
      have h2 : (aStar : ℝ) ≤ 4 * s := by
        have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / c := by positivity
        have : (4 / c) * (Real.log (n : ℝ)) ^ 2 ≤ 4 * ((1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2) := by
          have hr : 4 * ((1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2) - (4 / c) * (Real.log (n : ℝ)) ^ 2
              = 1.2 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
          linarith
        linarith
      have h3 : (aStar : ℝ) * ((aStar : ℝ) - 1) ≤ (aStar : ℝ) * (aStar : ℝ) := by
        nlinarith only [Nat.cast_nonneg (α := ℝ) aStar]
      have h4 : (aStar : ℝ) * (aStar : ℝ) ≤ (n : ℝ) * (4 * s) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg (α := ℝ) aStar) hn_pos.le
      linarith
    have haStar_ch_lt : aStar.choose 2 + m ≤ N := by
      have hR : ((aStar.choose 2 + m : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast; nlinarith only [haStar_ch_le, hns_le_N8, hm_le_pN, hp_half, hN_pos]
      exact_mod_cast hR
    have hEI_gnm_pos : 0 < gnmExp n m (fun G => (indepSetCount G aStar : ℝ)) := by
      rw [gnmExp_indepSetCount]
      have h1 : (0 : ℝ) < (n.choose aStar : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos haStar_le_n)
      have h2 : (0 : ℝ) < ((n.choose 2 - aStar.choose 2).choose m : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by dsimp only [N] at haStar_ch_lt; omega))
      have h3 : (0 : ℝ) < ((n.choose 2).choose m : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hm_le_N)
      positivity
    have hexpl := gnm_universal_coloring_second_moment_explosion hm_le_N hM₀_pos hc₀.le (A n)
      hEZA_pos hEZA_le hEI_gnm_pos hret_A'
    -- Scale-invariance of `E[(Y / k!)^2] / E[Y / k!]^2` in `G(n, m)`:
    have hscale_sm :
        gnmExp n m (fun G => ((coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ)) ^ 2)
            / (gnmExp n m (fun G => (coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ))) ^ 2
          = gnmExp n m (fun G => (coloringSubsetCount (A n) G : ℝ) ^ 2)
              / (gnmExp n m (fun G => (coloringSubsetCount (A n) G : ℝ))) ^ 2 := by
      have h1 : ∀ f : SimpleGraph (Fin n) → ℝ, ∀ C : ℝ,
          gnmExp n m (fun G => f G / C) = gnmExp n m f / C := fun f C => by
        unfold gnmExp; rw [← Finset.sum_div, div_right_comm]
      have hnum : gnmExp n m (fun G => ((coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ)) ^ 2)
          = gnmExp n m (fun G => (coloringSubsetCount (A n) G : ℝ) ^ 2) / ((k n).factorial : ℝ) ^ 2 := by
        simp_rw [div_pow]; exact h1 _ _
      rw [hnum, h1, div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hfac_pos.ne')]
    dsimp only; rw [hscale_sm]
    refine le_trans ?_ hexpl
    -- Compare `E_{G(n, m)}[I_{aStar}] ≤ 2 * E_{G(n, p)}[I_{aStar}]` via `choose_sub_div_choose_le_exp_mul_pow`!
    have hEI_gnm_le : gnmExp n m (fun G => (indepSetCount G aStar : ℝ))
        ≤ 2 * ((n.choose aStar : ℝ) * (1 - p) ^ (aStar.choose 2)) := by
      rw [gnmExp_indepSetCount, mul_div_assoc]
      have hch_cmp := choose_sub_div_choose_le_exp_mul_pow (N := N) (p := p) (by omega) hp_pos.le hp_half (aStar.choose 2)
      dsimp only at hch_cmp
      have hexp2_le : Real.exp (2 * ((aStar.choose 2 : ℕ) : ℝ) / (N : ℝ)) ≤ 2 := by
        have harg : 2 * ((aStar.choose 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hN_pos]
          nlinarith only [haStar_ch_le, hns_le_N8]
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
        have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
        exact le_trans (Real.exp_le_exp.mpr harg) he12
      have hmul := mul_le_mul_of_nonneg_left
        (le_trans hch_cmp (mul_le_mul_of_nonneg_left hexp2_le (pow_nonneg (by linarith : 0 ≤ 1 - p) _)))
        (Nat.cast_nonneg (n.choose aStar))
      dsimp only [N] at hmul
      linarith
    have hEI_ub := indepSetCount_lottery_exp_le_gnm hc2 hε'0 hε'1 hη0 hη_ε (by omega) (by omega)
      hlog_ge1 hlog_ε hlog_η2 hp_pos hp_half hbal hgap_s_a₀ hu_lb haStar_le_n
    have hEI_gnm_ub : gnmExp n m (fun G => (indepSetCount G aStar : ℝ))
        ≤ 2 * Real.exp (-(Real.sqrt (c / 2) - 1 - ε' / 2) * s) := by
      linarith
    have hconst_le : Real.exp (-(ε' / 2) * s) ≤ c₀ ^ 2 / (8 * (M₀ : ℝ) ^ 2) := by
      have h1 : Real.log (8 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) ≤ (ε' / 2) * s := by
        have hstep : 2 * c * (Real.log (16 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) + 1) / ε' ≤ Real.log (n : ℝ) := by linarith
        have hmul := (div_le_iff₀ hε'0).mp hstep
        have hs_ge' : (Real.log (n : ℝ)) ^ 2 / c ≤ s := by
          have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / c := by positivity
          have hrew : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 1.3 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
          linarith
        have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
        have hlog_le_sq : Real.log (n : ℝ) / c ≤ s := by
          have h1' : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog1]
          exact le_trans (div_le_div_of_nonneg_right h1' hc0.le) hs_ge'
        have hmul2 := mul_le_mul_of_nonneg_left hlog_le_sq (by positivity : (0 : ℝ) ≤ ε' / 2)
        have hmul3 := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 1 / (2 * c))
        have hcan : 2 * c * (Real.log (16 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) + 1) * (1 / (2 * c))
            = Real.log (16 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) + 1 := by field_simp [ne_of_gt hc0]
        have hcan2 : Real.log (n : ℝ) * ε' * (1 / (2 * c)) = ε' / 2 * (Real.log (n : ℝ) / c) := by ring
        have hlog816 : Real.log (8 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) ≤ Real.log (16 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) :=
          Real.log_le_log (by positivity) (by gcongr; norm_num)
        linarith
      calc Real.exp (-(ε' / 2) * s)
          ≤ Real.exp (-Real.log (8 * (M₀ : ℝ) ^ 2 / c₀ ^ 2)) := Real.exp_le_exp.mpr (by linarith)
        _ = c₀ ^ 2 / (8 * (M₀ : ℝ) ^ 2) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc Real.exp ((Real.sqrt (c / 2) - 1 - ε) * s)
        ≤ Real.exp ((Real.sqrt (c / 2) - 1 - ε') * s) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = Real.exp (-(ε' / 2) * s) / Real.exp (-(Real.sqrt (c / 2) - 1 - ε' / 2) * s) := by
          rw [← Real.exp_sub]; congr 1; ring
      _ ≤ (c₀ ^ 2 / (8 * (M₀ : ℝ) ^ 2)) / (gnmExp n m (fun G => (indepSetCount G aStar : ℝ)) / 2) :=
          div_le_div₀ (by positivity) hconst_le (by positivity) (by linarith)
      _ = c₀ ^ 2 / (4 * (M₀ : ℝ) ^ 2 * gnmExp n m (fun G => (indepSetCount G aStar : ℝ))) := by
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < (M₀ : ℝ)), ne_of_gt hEI_gnm_pos]; ring
  refine ⟨hmain, ?_⟩
  set δ₀ := (Real.sqrt (c / 2) - 1) / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  have hexp_top : Tendsto (fun n : ℕ => Real.exp (δ₀ * ((1.3 / c) * (Real.log (n : ℝ)) ^ 2))) atTop atTop := by
    have hlog2 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_nat_atTop
    have hmul : Tendsto (fun n : ℕ => (δ₀ * (1.3 / c)) * (Real.log (n : ℝ)) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hlog2
    have hrew : (fun n : ℕ => Real.exp (δ₀ * ((1.3 / c) * (Real.log (n : ℝ)) ^ 2)))
        = fun n : ℕ => Real.exp ((δ₀ * (1.3 / c)) * (Real.log (n : ℝ)) ^ 2) := by
      funext n; congr 1; ring
    rw [hrew]; exact Real.tendsto_exp_atTop.comp hmul
  refine tendsto_atTop_mono' atTop ?_ hexp_top
  filter_upwards [hmain δ₀ hδ₀_pos, offset_k_asymptotics_eventually hc0 hk_ex] with n hm hkn
  have hs_lo : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k n : ℝ) := hkn.2.2.2.2.2.2.1
  have hrew : Real.sqrt (c / 2) - 1 - δ₀ = δ₀ := by dsimp only [δ₀]; ring
  have hstep : Real.exp (δ₀ * ((1.3 / c) * (Real.log (n : ℝ)) ^ 2))
      ≤ Real.exp ((Real.sqrt (c / 2) - 1 - δ₀) * ((n : ℝ) / (k n : ℝ))) :=
    Real.exp_le_exp.mpr (by rw [hrew]; exact mul_le_mul_of_nonneg_left hs_lo hδ₀_pos.le)
  exact le_trans hstep hm

/-! ### Part 2: Theorem 1.3(4) for `c ∈ (2, 4]` — Natural Density `2 - 4 / c - o(1)` Variance Explosion -/

/-- Explicit 2-step asymptotic root `α₀(L)` as a function of `L = log n` for `E_{G(n, c / L)}[I_a] = 1`:
`alpha0OfLog c L := (2 / (-log (1 - c / L))) * (L - log ((2 / c) * L^2) + 1 + (2 * log L + log (2 / c) - 1 + c / 2) / L) + 1`. -/
noncomputable def alpha0OfLog (c L : ℝ) : ℝ :=
  (2 / (-Real.log (1 - c / L)))
    * (L - Real.log ((2 / c) * L ^ 2) + 1 + (2 * Real.log L + Real.log (2 / c) - 1 + c / 2) / L) + 1

/-- Explicit real-valued proxy `α₀(n) := alpha0OfLog c (Real.log n)`. -/
noncomputable def alpha0Seq (c : ℝ) (n : ℕ) : ℝ :=
  alpha0OfLog c (Real.log (n : ℝ))

/-- Derivative of `alpha0OfLog c` at any `L > max (2 * c) 2`:
`(alpha0OfLog c)' L = (4 / c) * L * (1 + O(log L / L))`, specifically lying in
`[(4 / c) * L * (1 - η), (4 / c) * L * (1 + η)]` for large `L`. -/
private lemma alpha0OfLog_hasDerivAt {c L : ℝ} (hc : 0 < c) (hL : max (4 * c) 10 ≤ L) :
    let q := -Real.log (1 - c / L)
    let C₀ := Real.log (2 / c) - 1 + c / 2
    let g := L - Real.log ((2 / c) * L ^ 2) + 1 + (2 * Real.log L + C₀) / L
    let g' := 1 - 2 / L + (2 - 2 * Real.log L - C₀) / L ^ 2
    let q' := -(c / (L ^ 2 * (1 - c / L)))
    HasDerivAt (alpha0OfLog c) ((2 / q) * g' - (2 * q' / q ^ 2) * g) L := by
  intro q C₀ g g' q'
  have hL_pos : 0 < L := by linarith [le_max_right (4 * c) 10]
  have hcL : c / L < 1 := by
    rw [div_lt_one hL_pos]; linarith [le_max_left (4 * c) 10]
  have h1cL_pos : 0 < 1 - c / L := by linarith
  have hq_pos : 0 < q := by
    dsimp only [q]
    have : Real.log (1 - c / L) < 0 := Real.log_neg h1cL_pos (by linarith [div_pos hc hL_pos])
    linarith
  have hd_cL : HasDerivAt (fun x => 1 - c / x) (c / L ^ 2) L := by
    have h1 : HasDerivAt (fun x => c / x) (-c / L ^ 2) L := by
      simpa [div_eq_mul_inv, neg_mul] using (hasDerivAt_inv hL_pos.ne').const_mul c
    have h2 : HasDerivAt (fun x => (1 : ℝ) - c / x) (0 - (-c / L ^ 2)) L :=
      (hasDerivAt_const L (1 : ℝ)).sub h1
    convert h2 using 1; ring
  have hd_q : HasDerivAt (fun x => -Real.log (1 - c / x)) q' L := by
    have h1 := (hd_cL.log h1cL_pos.ne').neg
    convert h1 using 1
    dsimp only [q']; field_simp [hL_pos.ne', h1cL_pos.ne']
  have hd_2q : HasDerivAt (fun x => 2 / (-Real.log (1 - c / x))) (-(2 * q' / q ^ 2)) L := by
    have h1 := (hasDerivAt_const L (2 : ℝ)).div hd_q hq_pos.ne'
    convert h1 using 1
    dsimp only [q]; ring
  have hd_logL : HasDerivAt Real.log (1 / L) L := by
    simpa [one_div] using Real.hasDerivAt_log hL_pos.ne'
  have hd_log_quad : HasDerivAt (fun x => Real.log ((2 / c) * x ^ 2)) (2 / L) L := by
    have hpow : HasDerivAt (fun x => (2 / c) * x ^ 2) ((2 / c) * (2 * L)) L := by
      simpa using (hasDerivAt_pow 2 L).const_mul (2 / c)
    have hne : (2 / c) * L ^ 2 ≠ 0 := by positivity
    have h1 := hpow.log hne
    convert h1 using 1
    field_simp [hc.ne', hL_pos.ne']
  have hd_tail : HasDerivAt (fun x => (2 * Real.log x + C₀) / x) ((2 - 2 * Real.log L - C₀) / L ^ 2) L := by
    have hnum : HasDerivAt (fun x => 2 * Real.log x + C₀) (2 / L) L := by
      have h0 : HasDerivAt (fun x => 2 * Real.log x + C₀) (2 * (1 / L)) L :=
        (hd_logL.const_mul 2).add_const C₀
      convert h0 using 1; ring
    have h1 : HasDerivAt (fun x => (2 * Real.log x + C₀) / x)
        ((2 / L * L - (2 * Real.log L + C₀) * 1) / L ^ 2) L :=
      hnum.div (hasDerivAt_id L) hL_pos.ne'
    convert h1 using 1
    field_simp [hL_pos.ne']; ring
  have hd_g : HasDerivAt (fun x => x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x) g' L := by
    have h1 : HasDerivAt (fun x => x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x)
        (1 - 2 / L + (2 - 2 * Real.log L - C₀) / L ^ 2) L :=
      (((hasDerivAt_id L).sub hd_log_quad).add_const 1).add hd_tail
    exact h1
  have hd_prod : HasDerivAt (fun x => (2 / (-Real.log (1 - c / x)))
      * (x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x) + 1)
      (-(2 * q' / q ^ 2) * g + 2 / q * g') L :=
    (hd_2q.mul hd_g).add_const 1
  have hfn : alpha0OfLog c = fun x => (2 / (-Real.log (1 - c / x)))
      * (x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x) + 1 := by
    funext x; dsimp only [alpha0OfLog, C₀]; ring
  rw [hfn]
  convert hd_prod using 1
  ring

set_option maxHeartbeats 800000 in
/-- Asymptotic step size of `alpha0Seq c`: for any `c > 0` and `0 < η ≤ 1 / 4`, eventually
`alpha0Seq c (n + 1) - alpha0Seq c n ∈ [(1 - η) * (4 * log n) / (c * n), (1 + η) * (4 * log n) / (c * n)]`. -/
private lemma alpha0Seq_step_eventually {c η : ℝ} (hc : 0 < c) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    ∀ᶠ n : ℕ in atTop,
      (1 - η) * (4 * Real.log (n : ℝ) / (c * (n : ℝ)))
          ≤ alpha0Seq c (n + 1) - alpha0Seq c n
        ∧ alpha0Seq c (n + 1) - alpha0Seq c n
          ≤ (1 + η) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) := by
  set C₀ := Real.log (2 / c) - 1 + c / 2
  have hlog_top := tendsto_log_nat_atTop
  have hloglog_div : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h1.comp hlog_top
  filter_upwards [Filter.eventually_ge_atTop (max 1000 ⌈100 / η⌉₊),
    hlog_top.eventually_ge_atTop (max (100 * c + 100) ((100 * (|C₀| + |Real.log (2 / c)| + c + 10)) / η)),
    hloglog_div.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < η / 100))]
    with n hn hL hll
  have hn1000 : 1000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_η : 100 / η ≤ (n : ℝ) := by
    have : ⌈100 / η⌉₊ ≤ n := le_trans (le_max_right _ _) hn
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1 : 100 * c + 100 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hL
  have hL_η : 100 * (|C₀| + |Real.log (2 / c)| + c + 10) / η ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hL
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_lt : Real.log (n : ℝ) < Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_lt_log hn_pos (by push_cast; linarith)
  -- Apply Mean Value Theorem to `alpha0OfLog c` on `[Real.log n, Real.log (n + 1)]`!
  have hderiv : ∀ x ∈ Set.Icc (Real.log (n : ℝ)) (Real.log ((n + 1 : ℕ) : ℝ)),
      HasDerivAt (alpha0OfLog c)
        ((2 / (-Real.log (1 - c / x))) * (1 - 2 / x + (2 - 2 * Real.log x - C₀) / x ^ 2)
          - (2 * (-(c / (x ^ 2 * (1 - c / x)))) / (-Real.log (1 - c / x)) ^ 2)
              * (x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x)) x := by
    intro x hx
    exact alpha0OfLog_hasDerivAt hc (by
      have : max (4 * c) 10 ≤ Real.log (n : ℝ) := max_le (by linarith) (by linarith)
      exact le_trans this hx.1)
  have hcont : ContinuousOn (alpha0OfLog c) (Set.Icc (Real.log (n : ℝ)) (Real.log ((n + 1 : ℕ) : ℝ))) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (Real.log (n : ℝ)) (Real.log ((n + 1 : ℕ) : ℝ)),
      HasDerivAt (alpha0OfLog c)
        ((2 / (-Real.log (1 - c / x))) * (1 - 2 / x + (2 - 2 * Real.log x - C₀) / x ^ 2)
          - (2 * (-(c / (x ^ 2 * (1 - c / x)))) / (-Real.log (1 - c / x)) ^ 2)
              * (x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x)) x :=
    fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (alpha0OfLog c) _ hlog_lt hcont hdiff
  have hdL_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := sub_pos.mpr hlog_lt
  have hstep_eq : alpha0Seq c (n + 1) - alpha0Seq c n
      = ((2 / (-Real.log (1 - c / ξ))) * (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2)
          - (2 * (-(c / (ξ ^ 2 * (1 - c / ξ)))) / (-Real.log (1 - c / ξ)) ^ 2)
              * (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ))
        * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
    dsimp only [alpha0Seq]; exact ((eq_div_iff hdL_pos.ne').mp hξ_eq).symm
  -- Bound `Real.log (n + 1) - Real.log n ∈ [1 / (n + 1), 1 / n]`
  have hdL_bounds : 1 / ((n : ℝ) + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)
      ∧ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    have hrew : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
      rw [← Real.log_div (by positivity) hn_pos.ne']; congr 1; push_cast; field_simp [hn_pos.ne']
    rw [hrew]
    constructor
    · have h1 : Real.log (1 - 1 / ((n : ℝ) + 1)) ≤ -(1 / ((n : ℝ) + 1)) := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - 1 / ((n : ℝ) + 1) by
          have : 1 / ((n : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith)]
      have hinv : (1 - 1 / ((n : ℝ) + 1))⁻¹ = 1 + 1 / (n : ℝ) := by
        field_simp [hn_pos.ne', show (n : ℝ) + 1 ≠ 0 by positivity]; ring
      have h2 : -Real.log (1 - 1 / ((n : ℝ) + 1)) = Real.log (1 + 1 / (n : ℝ)) := by
        rw [← Real.log_inv, hinv]
      linarith
    · linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (n : ℝ) by positivity)]
  -- Bound `ξ ∈ (log n, log n + 1/n)` and evaluate the derivative at `ξ` within `(1 ± η / 4) * (4 / c) * log n`!
  have hξ_lo : Real.log (n : ℝ) ≤ ξ := hξ_mem.1.le
  have hξ_hi : ξ ≤ Real.log (n : ℝ) + 1 / (n : ℝ) := by linarith [hξ_mem.2, hdL_bounds.2]
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hL_pos hξ_lo
  have hξ_le2L : ξ ≤ 2 * Real.log (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (show 1 ≤ n by omega))
    linarith
  have hll_abs : Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) < η / 100 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hL_pos.le)] at hll
    exact hll
  have hlogξ_div : Real.log ξ / ξ ≤ η / 50 := by
    have h1 : Real.log ξ ≤ Real.log (Real.log (n : ℝ)) + 1 := by
      have : ξ ≤ Real.exp 1 * Real.log (n : ℝ) := by
        have := Real.add_one_le_exp (1 : ℝ); nlinarith only [this, hξ_le2L, hL_pos]
      have hl := Real.log_le_log hξ_pos this
      rw [Real.log_mul (Real.exp_pos 1).ne' hL_pos.ne', Real.log_exp] at hl; linarith
    have h2 : 1 / Real.log (n : ℝ) ≤ η / 100 := by
      rw [div_le_iff₀ hL_pos]
      have h3 : 100 * (|C₀| + |Real.log (2 / c)| + c + 10) ≤ η * Real.log (n : ℝ) := by
        linarith [(div_le_iff₀ hη0).mp hL_η]
      have h4 : (10 : ℝ) ≤ |C₀| + |Real.log (2 / c)| + c + 10 := by linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
      nlinarith only [h3, h4]
    calc Real.log ξ / ξ ≤ (Real.log (Real.log (n : ℝ)) + 1) / Real.log (n : ℝ) :=
          div_le_div₀ (by linarith [Real.log_nonneg (show 1 ≤ Real.log (n : ℝ) by linarith)]) h1 hL_pos hξ_lo
      _ = Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) := by rw [add_div]
      _ ≤ η / 50 := by linarith
  set pξ := c / ξ
  set qξ := -Real.log (1 - pξ)
  have hpξ_pos : 0 < pξ := div_pos hc hξ_pos
  have hpξ_le : pξ ≤ η / 100 := by
    dsimp only [pξ]; rw [div_le_iff₀ hξ_pos]
    have h3 : 100 * (|C₀| + |Real.log (2 / c)| + c + 10) ≤ η * Real.log (n : ℝ) := by
      linarith [(div_le_iff₀ hη0).mp hL_η]
    have h4 : c ≤ |C₀| + |Real.log (2 / c)| + c + 10 := by linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
    nlinarith only [h3, h4, hξ_lo, hη0]
  have hpξ_half : pξ ≤ 1 / 2 := by linarith
  have hqξ_lo : pξ ≤ qξ := by dsimp only [qξ]; linarith [log_one_sub_le (by linarith : pξ < 1)]
  have hqξ_hi : qξ ≤ pξ * (1 + pξ) := by
    dsimp only [qξ]; have := le_log_one_sub_quad hpξ_pos.le hpξ_half; nlinarith only [this]
  have hqξ_pos : 0 < qξ := lt_of_lt_of_le hpξ_pos hqξ_lo
  -- Bound each of the two terms of the derivative at `ξ`:
  -- Term 1: `(2 / qξ) * g' ∈ [(1 - η / 10) * (2 / c) * ξ, (1 + η / 10) * (2 / c) * ξ]`
  -- Term 2: `(2 * c / (ξ^2 * (1 - pξ) * qξ^2)) * g ∈ [(1 - η / 10) * (2 / c) * ξ, (1 + η / 10) * (2 / c) * ξ]`
  have h2q_lo : (1 - η / 50) * (2 * ξ / c) ≤ 2 / qξ := by
    have h1 : 2 / (pξ * (1 + pξ)) ≤ 2 / qξ := div_le_div_of_nonneg_left (by norm_num) hqξ_pos hqξ_hi
    have hcan : 2 / (pξ * (1 + pξ)) = (2 * ξ / c) / (1 + pξ) := by dsimp only [pξ]; field_simp [hc.ne', hξ_pos.ne']
    have h2 : 1 - η / 50 ≤ 1 / (1 + pξ) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hpξ_le, hpξ_pos, hη0, hη1]
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * ξ / c)
    linarith [h1, hcan, show 1 / (1 + pξ) * (2 * ξ / c) = (2 * ξ / c) / (1 + pξ) by ring]
  have h2q_hi : 2 / qξ ≤ 2 * ξ / c := by
    calc 2 / qξ ≤ 2 / pξ := div_le_div_of_nonneg_left (by norm_num) hpξ_pos hqξ_lo
      _ = 2 * ξ / c := by dsimp only [pξ]; field_simp [hc.ne', hξ_pos.ne']
  have hC0_ξ : (|C₀| + |Real.log (2 / c)| + 10) / ξ ≤ η / 100 := by
    rw [div_le_iff₀ hξ_pos]
    have h3 : 100 * (|C₀| + |Real.log (2 / c)| + c + 10) ≤ η * Real.log (n : ℝ) := by
      linarith [(div_le_iff₀ hη0).mp hL_η]
    nlinarith only [h3, hξ_lo, hη0, hc]
  have h1pξ_pos : 0 < 1 - pξ := by linarith
  have h1η10_pos : 0 < 1 - η / 10 := by linarith
  have h1η20_pos : 0 < 1 - η / 20 := by linarith
  have hg'_bounds : 1 - η / 10 ≤ 1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2
      ∧ 1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2 ≤ 1 + η / 10 := by
    have h1 : |2 / ξ| ≤ η / 100 := by
      rw [abs_of_pos (by positivity)]
      have : 2 / ξ ≤ (|C₀| + |Real.log (2 / c)| + 10) / ξ :=
        div_le_div_of_nonneg_right (by linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]) hξ_pos.le
      linarith
    have h2 : |(2 - 2 * Real.log ξ - C₀) / ξ ^ 2| ≤ η / 20 := by
      rw [abs_div, abs_of_pos (pow_pos hξ_pos 2)]
      have hnum : |2 - 2 * Real.log ξ - C₀| ≤ 2 * Real.log ξ + (|C₀| + 2) := by
        have hlog_nn : 0 ≤ Real.log ξ := Real.log_nonneg (by linarith)
        have htr : |2 - 2 * Real.log ξ - C₀| ≤ |2 - 2 * Real.log ξ| + |C₀| := abs_sub _ _
        have htr2 : |2 - 2 * Real.log ξ| ≤ 2 + 2 * Real.log ξ := by
          calc |2 - 2 * Real.log ξ| ≤ |2| + |2 * Real.log ξ| := abs_sub _ _
            _ = 2 + 2 * Real.log ξ := by rw [abs_of_pos (by norm_num), abs_of_nonneg (by positivity)]
        linarith
      have hξ1 : 1 ≤ ξ := by linarith
      have hdiv1 : (2 * Real.log ξ + (|C₀| + 2)) / ξ ^ 2 ≤ (2 * Real.log ξ + (|C₀| + 2)) / ξ :=
        div_le_div_of_nonneg_left (by linarith [Real.log_nonneg hξ1, abs_nonneg C₀]) hξ_pos (by nlinarith only [hξ1])
      have hdiv2 : (2 * Real.log ξ + (|C₀| + 2)) / ξ = 2 * (Real.log ξ / ξ) + (|C₀| + 2) / ξ := by ring
      have h3 : (|C₀| + 2) / ξ ≤ (|C₀| + |Real.log (2 / c)| + 10) / ξ :=
        div_le_div_of_nonneg_right (by linarith [abs_nonneg (Real.log (2 / c))]) hξ_pos.le
      have hstep := div_le_div_of_nonneg_right hnum (pow_nonneg hξ_pos.le 2)
      linarith
    have h2' := abs_le.mp h2
    have h1' := abs_le.mp h1
    constructor <;> linarith
  have hg_bounds : (1 - η / 10) * ξ ≤ ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ
      ∧ ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ ≤ (1 + η / 10) * ξ := by
    have hlogq : Real.log ((2 / c) * ξ ^ 2) = Real.log (2 / c) + 2 * Real.log ξ := by
      rw [Real.log_mul (by positivity) (pow_pos hξ_pos 2).ne', Real.log_pow]; push_cast; ring
    have habs_diff : |-Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ| ≤ (η / 10) * ξ := by
      rw [hlogq]
      have h1 : |-Real.log (2 / c) - 2 * Real.log ξ + 1 + (2 * Real.log ξ + C₀) / ξ|
          ≤ |Real.log (2 / c)| + 2 * Real.log ξ + 1 + (2 * Real.log ξ + |C₀|) / ξ := by
        have hlog_nn : 0 ≤ Real.log ξ := Real.log_nonneg (by linarith)
        have ha1 : |-(Real.log (2 / c) + 2 * Real.log ξ) + 1 + (2 * Real.log ξ + C₀) / ξ|
            ≤ |-(Real.log (2 / c) + 2 * Real.log ξ) + 1| + |(2 * Real.log ξ + C₀) / ξ| := abs_add_le _ _
        have ha2 : |-(Real.log (2 / c) + 2 * Real.log ξ) + 1| ≤ |Real.log (2 / c)| + 2 * Real.log ξ + 1 := by
          have : |-(Real.log (2 / c) + 2 * Real.log ξ) + 1| ≤ |-(Real.log (2 / c) + 2 * Real.log ξ)| + |1| := abs_add_le _ _
          rw [abs_neg, abs_of_pos one_pos] at this
          have h2' : |Real.log (2 / c) + 2 * Real.log ξ| ≤ |Real.log (2 / c)| + |2 * Real.log ξ| := abs_add_le _ _
          rw [abs_of_nonneg (by linarith : 0 ≤ 2 * Real.log ξ)] at h2'; linarith
        have ha3 : |(2 * Real.log ξ + C₀) / ξ| ≤ (2 * Real.log ξ + |C₀|) / ξ := by
          rw [abs_div, abs_of_pos hξ_pos]
          refine div_le_div_of_nonneg_right ?_ hξ_pos.le
          have := abs_add_le (2 * Real.log ξ) C₀
          rwa [abs_of_nonneg (by linarith : 0 ≤ 2 * Real.log ξ)] at this
        have hrew : -Real.log (2 / c) - 2 * Real.log ξ + 1 + (2 * Real.log ξ + C₀) / ξ
            = -(Real.log (2 / c) + 2 * Real.log ξ) + 1 + (2 * Real.log ξ + C₀) / ξ := by ring
        rw [hrew]; linarith
      have hξ1 : 1 ≤ ξ := by linarith
      have hdiv_le : (2 * Real.log ξ + |C₀|) / ξ ≤ 2 * Real.log ξ + |C₀| :=
        div_le_self (by linarith [Real.log_nonneg hξ1, abs_nonneg C₀]) hξ1
      have hbd1 : (|Real.log (2 / c)| + |C₀| + 1) ≤ (η / 100) * ξ := by
        have := (div_le_iff₀ hξ_pos).mp hC0_ξ; linarith
      have hbd2 : 4 * Real.log ξ ≤ (2 * η / 25) * ξ := by
        have := (div_le_iff₀ hξ_pos).mp hlogξ_div; linarith
      have h9 : (η / 100) * ξ + (2 * η / 25) * ξ ≤ (η / 10) * ξ := by nlinarith only [hη0, hξ_pos]
      rw [show -(Real.log (2 / c) + 2 * Real.log ξ) + 1 + (2 * Real.log ξ + C₀) / ξ
          = -Real.log (2 / c) - 2 * Real.log ξ + 1 + (2 * Real.log ξ + C₀) / ξ by ring]
      linarith
    have hrew : ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ
        = ξ + (-Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ) := by ring
    rw [hrew]
    have h' := abs_le.mp habs_diff
    constructor <;> linarith
  -- Bound the second derivative coefficient `2 * c / (ξ^2 * (1 - pξ) * qξ^2) ∈ [(1 - η / 20) * (2 / c), (1 + η / 20) * (2 / c)]`!
  have hcoef2_lo : (1 - η / 20) * (2 / c) ≤ 2 * c / (ξ ^ 2 * (1 - pξ) * qξ ^ 2) := by
    have hden_ub : ξ ^ 2 * (1 - pξ) * qξ ^ 2 ≤ c ^ 2 * (1 + pξ) ^ 2 := by
      have h1 : 1 - pξ ≤ 1 := by linarith
      have h2 : qξ ^ 2 ≤ (pξ * (1 + pξ)) ^ 2 := pow_le_pow_left₀ hqξ_pos.le hqξ_hi 2
      have h3 : ξ ^ 2 * (pξ * (1 + pξ)) ^ 2 = c ^ 2 * (1 + pξ) ^ 2 := by
        dsimp only [pξ]; field_simp [hξ_pos.ne']
      calc ξ ^ 2 * (1 - pξ) * qξ ^ 2
          ≤ ξ ^ 2 * 1 * (pξ * (1 + pξ)) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hξ_pos.le 2)) h2 (sq_nonneg _) (by positivity)
        _ = c ^ 2 * (1 + pξ) ^ 2 := by rw [mul_one, h3]
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * c)
      (by positivity : 0 < ξ ^ 2 * (1 - pξ) * qξ ^ 2) hden_ub
    have hcan : 2 * c / (c ^ 2 * (1 + pξ) ^ 2) = (2 / c) / (1 + pξ) ^ 2 := by
      field_simp [hc.ne', show 1 + pξ ≠ 0 by positivity]
    have h1 : 1 - η / 20 ≤ 1 / (1 + pξ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : (1 + pξ) ^ 2 ≤ 1 + 3 * pξ := by nlinarith only [hpξ_pos, hpξ_half]
      nlinarith only [hsq, hpξ_le, hpξ_pos, hη0, hη1, h1η20_pos]
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 / c)
    linarith [hdiv, hcan, show 1 / (1 + pξ) ^ 2 * (2 / c) = (2 / c) / (1 + pξ) ^ 2 by ring]
  have hcoef2_hi : 2 * c / (ξ ^ 2 * (1 - pξ) * qξ ^ 2) ≤ (1 + η / 20) * (2 / c) := by
    have hden_lo : c ^ 2 * (1 - pξ) ≤ ξ ^ 2 * (1 - pξ) * qξ ^ 2 := by
      have h2 : pξ ^ 2 ≤ qξ ^ 2 := pow_le_pow_left₀ hpξ_pos.le hqξ_lo 2
      have h3 : ξ ^ 2 * (1 - pξ) * pξ ^ 2 = c ^ 2 * (1 - pξ) := by
        dsimp only [pξ]; field_simp [hξ_pos.ne']
      calc c ^ 2 * (1 - pξ) = ξ ^ 2 * (1 - pξ) * pξ ^ 2 := h3.symm
        _ ≤ ξ ^ 2 * (1 - pξ) * qξ ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * c) (by positivity) hden_lo
    have hcan : 2 * c / (c ^ 2 * (1 - pξ)) = (2 / c) / (1 - pξ) := by
      field_simp [hc.ne', show 1 - pξ ≠ 0 by linarith]
    have h1 : 1 / (1 - pξ) ≤ 1 + η / 20 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - pξ)]
      nlinarith only [hpξ_le, hpξ_pos, hη0, hη1]
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 / c)
    linarith [hdiv, hcan, show 1 / (1 - pξ) * (2 / c) = (2 / c) / (1 - pξ) by ring]
  -- Combine both derivative terms: `deriv(ξ) ∈ [(1 - η / 2) * (4 * ξ / c), (1 + η / 2) * (4 * ξ / c)]`!
  have hderiv_lo : (1 - η / 2) * (4 * ξ / c)
      ≤ (2 / qξ) * (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2)
        - (2 * (-(c / (ξ ^ 2 * (1 - pξ)))) / qξ ^ 2)
            * (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ) := by
    have hrew2 : -(2 * (-(c / (ξ ^ 2 * (1 - pξ)))) / qξ ^ 2) = 2 * c / (ξ ^ 2 * (1 - pξ) * qξ ^ 2) := by
      field_simp [hξ_pos.ne', hqξ_pos.ne', h1pξ_pos.ne']
    have ht1 : (1 - η / 50) * (1 - η / 10) * (2 * ξ / c)
        ≤ (2 / qξ) * (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2) := by
      have h := mul_le_mul h2q_lo hg'_bounds.1 h1η10_pos.le (by positivity)
      linarith [show (1 - η / 50) * (2 * ξ / c) * (1 - η / 10) = (1 - η / 50) * (1 - η / 10) * (2 * ξ / c) by ring]
    have ht2 : (1 - η / 20) * (1 - η / 10) * (2 * ξ / c)
        ≤ (2 * c / (ξ ^ 2 * (1 - pξ) * qξ ^ 2))
            * (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ) := by
      have h := mul_le_mul hcoef2_lo hg_bounds.1 (by positivity) (by positivity)
      linarith [show (1 - η / 20) * (2 / c) * ((1 - η / 10) * ξ) = (1 - η / 20) * (1 - η / 10) * (2 * ξ / c) by ring]
    have hcoeff_sum : (1 - η / 2) * 2 ≤ (1 - η / 50) * (1 - η / 10) + (1 - η / 20) * (1 - η / 10) := by
      nlinarith only [hη0, hη1]
    have hmul := mul_le_mul_of_nonneg_right hcoeff_sum (by positivity : 0 ≤ 2 * ξ / c)
    have hrew : (2 / qξ) * (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2)
          - (2 * (-(c / (ξ ^ 2 * (1 - pξ)))) / qξ ^ 2)
              * (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ)
        = (2 / qξ) * (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2)
          + (2 * c / (ξ ^ 2 * (1 - pξ) * qξ ^ 2))
              * (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ) := by
      rw [← hrew2]; ring
    rw [hrew]; linarith [show (1 - η / 2) * 2 * (2 * ξ / c) = (1 - η / 2) * (4 * ξ / c) by ring]
  have hderiv_hi :
      (2 / qξ) * (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2)
        - (2 * (-(c / (ξ ^ 2 * (1 - pξ)))) / qξ ^ 2)
            * (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ)
        ≤ (1 + η / 2) * (4 * ξ / c) := by
    have hrew2 : -(2 * (-(c / (ξ ^ 2 * (1 - pξ)))) / qξ ^ 2) = 2 * c / (ξ ^ 2 * (1 - pξ) * qξ ^ 2) := by
      field_simp [hξ_pos.ne', hqξ_pos.ne', h1pξ_pos.ne']
    have ht1 : (2 / qξ) * (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2) ≤ (1 + η / 10) * (2 * ξ / c) := by
      have h := mul_le_mul h2q_hi hg'_bounds.2 (by linarith [hg'_bounds.1, h1η10_pos]) (by positivity)
      linarith [show (2 * ξ / c) * (1 + η / 10) = (1 + η / 10) * (2 * ξ / c) by ring]
    have ht2 : (2 * c / (ξ ^ 2 * (1 - pξ) * qξ ^ 2))
          * (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ)
        ≤ (1 + η / 20) * (1 + η / 10) * (2 * ξ / c) := by
      have h := mul_le_mul hcoef2_hi hg_bounds.2 (by linarith [hg_bounds.1, mul_nonneg h1η10_pos.le hξ_pos.le]) (by positivity)
      linarith [show (1 + η / 20) * (2 / c) * ((1 + η / 10) * ξ) = (1 + η / 20) * (1 + η / 10) * (2 * ξ / c) by ring]
    have hcoeff_sum : (1 + η / 10) + (1 + η / 20) * (1 + η / 10) ≤ (1 + η / 2) * 2 := by
      nlinarith only [hη0, hη1]
    have hmul := mul_le_mul_of_nonneg_right hcoeff_sum (by positivity : 0 ≤ 2 * ξ / c)
    have hrew : (2 / qξ) * (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2)
          - (2 * (-(c / (ξ ^ 2 * (1 - pξ)))) / qξ ^ 2)
              * (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ)
        = (2 / qξ) * (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2)
          + (2 * c / (ξ ^ 2 * (1 - pξ) * qξ ^ 2))
              * (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ) := by
      rw [← hrew2]; ring
    rw [hrew]; linarith [show (1 + η / 2) * 2 * (2 * ξ / c) = (1 + η / 2) * (4 * ξ / c) by ring]
  -- Finally combine with `ξ ∈ [log n, log n + 1 / n]` and `ΔL ∈ [1 / (n + 1), 1 / n]`!
  rw [hstep_eq]
  constructor
  · have h1 := mul_le_mul hderiv_lo hdL_bounds.1 (by positivity)
      (le_trans (mul_nonneg (by linarith) (by positivity)) hderiv_lo)
    have hξ_ge : 4 * Real.log (n : ℝ) / c ≤ 4 * ξ / c := by
      exact div_le_div_of_nonneg_right (by linarith) hc.le
    have h2 : (1 - η) * (4 * Real.log (n : ℝ) / (c * (n : ℝ)))
        ≤ (1 - η / 2) * (4 * Real.log (n : ℝ) / c) * (1 / ((n : ℝ) + 1)) := by
      have hcan : (1 - η / 2) * (4 * Real.log (n : ℝ) / c) * (1 / ((n : ℝ) + 1))
          = ((1 - η / 2) * ((n : ℝ) / ((n : ℝ) + 1))) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) := by
        field_simp [hc.ne', hn_pos.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
      rw [hcan]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have : 1 ≤ η * (n : ℝ) / 100 := by linarith [(div_le_iff₀ hη0).mp hn_η]
      nlinarith only [this, hη0, hη1, hn_pos]
    have h3 : (1 - η / 2) * (4 * Real.log (n : ℝ) / c) * (1 / ((n : ℝ) + 1))
        ≤ (1 - η / 2) * (4 * ξ / c) * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_ge (by linarith)) (by positivity)
    linarith
  · have h1 := mul_le_mul hderiv_hi hdL_bounds.2 hdL_pos.le (by positivity)
    have hξ_le : ξ ≤ (1 + η / 10) * Real.log (n : ℝ) := by
      have hinv : 1 / (n : ℝ) ≤ (η / 10) * Real.log (n : ℝ) := by
        have h1' : 1 / (n : ℝ) ≤ η / 100 := (div_le_iff₀ hn_pos).mpr (by linarith [(div_le_iff₀ hη0).mp hn_η])
        have hL_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith
        nlinarith only [h1', hL_ge1, hη0]
      linarith
    have h2 : (1 + η / 2) * (4 * ξ / c) * (1 / (n : ℝ))
        ≤ (1 + η) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) := by
      have h3 : (1 + η / 2) * (4 * ξ / c) * (1 / (n : ℝ))
          ≤ (1 + η / 2) * (1 + η / 10) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) := by
        have hcan : (1 + η / 2) * (4 * ((1 + η / 10) * Real.log (n : ℝ)) / c) * (1 / (n : ℝ))
            = (1 + η / 2) * (1 + η / 10) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) := by
          field_simp [hc.ne', hn_pos.ne']
        rw [← hcan]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith) hc.le) (by positivity)) (by positivity)
      have hcoeff : (1 + η / 2) * (1 + η / 10) ≤ 1 + η := by nlinarith only [hη0, hη1]
      exact le_trans h3 (mul_le_mul_of_nonneg_right hcoeff (by positivity))
    linarith

/-- Elementary monotone step-counting lemma: if `a : ℕ → ℝ` satisfies `d_min ≤ a (n + 1) - a n ≤ d_max`
on `n ∈ [L, R)` with `0 < d_min ≤ d_max < 1`, and `0 ≤ u ≤ v < 1`, then on every integer interval
`[m, m + 1) ⊆ [a L, a R]` there are at least `(v - u) / d_max - 1` integers `n ∈ [L, R)` with
`Int.fract (a n) ∈ [u, v]`, giving the exact block lower bound
`#hits ≥ max 0 ((a R - a L - 2) * ((v - u) / d_max - 1))`. -/
private lemma monotone_step_fract_block_count {a : ℕ → ℝ} {L R : ℕ} {d_min d_max u v : ℝ}
    (hLR : L ≤ R) (hd_pos : 0 < d_min) (hd_le : d_min ≤ d_max)
    (hu0 : 0 ≤ u) (_huv : u ≤ v) (hv1 : v < 1) (hd_vu : d_max ≤ v - u)
    (hstep : ∀ n, L ≤ n → n < R → d_min ≤ a (n + 1) - a n ∧ a (n + 1) - a n ≤ d_max) :
    (((Finset.Ico L R).filter (fun n => u ≤ Int.fract (a n) ∧ Int.fract (a n) ≤ v)).card : ℝ)
      ≥ (a R - a L - 2) * ((v - u) / d_max - 1) := by
  have hdmax_pos : 0 < d_max := lt_of_lt_of_le hd_pos hd_le
  have hfac_nn : 0 ≤ (v - u) / d_max - 1 := by
    have : 1 ≤ (v - u) / d_max := (one_le_div hdmax_pos).mpr hd_vu
    linarith
  have ha_mono : ∀ i j, L ≤ i → i ≤ j → j ≤ R → a i ≤ a j := by
    intro i j hi hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := (hstep (i + d) (by omega) (by omega)).1
      have : i + (d + 1) = (i + d) + 1 := by omega
      rw [this]; linarith
  have ha_lip : ∀ i j, L ≤ i → i ≤ j → j ≤ R → a j - a i ≤ ((j - i : ℕ) : ℝ) * d_max := by
    intro i j hi hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := (hstep (i + d) (by omega) (by omega)).2
      have hsub1 : i + (d + 1) - i = d + 1 := by omega
      have hsub2 : i + d - i = d := by omega
      rw [hsub1]; rw [hsub2] at h1
      have : i + (d + 1) = (i + d) + 1 := by omega
      rw [this]; push_cast; linarith
  set m_lo : ℤ := ⌈a L⌉
  set m_hi : ℤ := ⌊a R⌋
  by_cases hcross : m_lo < m_hi
  · set K_int : ℕ := Int.toNat (m_hi - m_lo)
    have hK_eq : (K_int : ℝ) = ((m_hi - m_lo : ℤ) : ℝ) := by
      have hnn : 0 ≤ m_hi - m_lo := by omega
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hK_ge : a R - a L - 2 ≤ (K_int : ℝ) := by
      rw [hK_eq, Int.cast_sub]
      have h1 : (m_lo : ℝ) < a L + 1 := Int.ceil_lt_add_one (a L)
      have h2 : a R - 1 < (m_hi : ℝ) := Int.sub_one_lt_floor (a R)
      linarith
    set B : ℕ → Finset ℕ := fun j =>
      (Finset.Ico L R).filter (fun n =>
        ((m_lo + (j : ℤ) : ℤ) : ℝ) + u ≤ a n ∧ a n ≤ ((m_lo + (j : ℤ) : ℤ) : ℝ) + v)
    have hB_sub : ∀ j ∈ Finset.range K_int,
        B j ⊆ (Finset.Ico L R).filter (fun n => u ≤ Int.fract (a n) ∧ Int.fract (a n) ≤ v) := by
      intro j _ n hn
      rcases Finset.mem_filter.mp hn with ⟨hIco, hlo, hhi⟩
      refine Finset.mem_filter.mpr ⟨hIco, ?_⟩
      set m : ℤ := m_lo + (j : ℤ)
      have hv_lt : a n < (m : ℝ) + 1 := by linarith
      have hfl : ⌊a n⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, hv_lt⟩
      unfold Int.fract; rw [hfl]; constructor <;> linarith
    have hB_disj : Set.PairwiseDisjoint (Finset.range K_int : Set ℕ) B := by
      intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro n h1 h2
      rcases Finset.mem_filter.mp h1 with ⟨_, hlo1, hhi1⟩
      rcases Finset.mem_filter.mp h2 with ⟨_, hlo2, hhi2⟩
      apply hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((m_lo + (j₁ : ℤ) : ℤ) : ℝ) + 1 ≤ ((m_lo + (j₂ : ℤ) : ℤ) : ℝ) := by
          have : m_lo + (j₁ : ℤ) + 1 ≤ m_lo + (j₂ : ℤ) := by omega
          exact_mod_cast this
        linarith
      · have hle : ((m_lo + (j₂ : ℤ) : ℤ) : ℝ) + 1 ≤ ((m_lo + (j₁ : ℤ) : ℤ) : ℝ) := by
          have : m_lo + (j₂ : ℤ) + 1 ≤ m_lo + (j₁ : ℤ) := by omega
          exact_mod_cast this
        linarith
    -- For each `j < K_int`, show `((B j).card : ℝ) ≥ (v - u) / d_max - 1`!
    have hB_card : ∀ j ∈ Finset.range K_int, (v - u) / d_max - 1 ≤ ((B j).card : ℝ) := by
      intro j hj
      have hj_lt : j < K_int := Finset.mem_range.mp hj
      set m : ℤ := m_lo + (j : ℤ)
      have haL_le : a L ≤ (m : ℝ) + u := by
        have h1 : a L ≤ (m_lo : ℝ) := Int.le_ceil (a L)
        have h2 : (m_lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show m_lo ≤ m by omega)
        linarith
      have haR_ge : (m : ℝ) + v < a R := by
        have h1 : (m : ℝ) + 1 ≤ (m_hi : ℝ) := by
          have : m + 1 ≤ m_hi := by dsimp only [m, K_int] at *; omega
          exact_mod_cast this
        have h2 : (m_hi : ℝ) ≤ a R := Int.floor_le (a R)
        linarith
      -- Let `n_first` be the smallest `n ∈ [L, R]` with `a n ≥ m + u`, and `n_last` be the smallest `n` with `a n > m + v`!
      have hex1 : ∃ d : ℕ, L + d ≤ R ∧ (m : ℝ) + u ≤ a (L + d) := ⟨R - L, by omega, by
        rw [Nat.add_sub_cancel' hLR]; linarith⟩
      have hex2 : ∃ d : ℕ, L + d ≤ R ∧ (m : ℝ) + v < a (L + d) := ⟨R - L, by omega, by
        rw [Nat.add_sub_cancel' hLR]; exact haR_ge⟩
      set d₁ := Nat.find hex1
      set d₂ := Nat.find hex2
      have hd₁_spec : L + d₁ ≤ R ∧ (m : ℝ) + u ≤ a (L + d₁) := Nat.find_spec hex1
      have hd₂_spec : L + d₂ ≤ R ∧ (m : ℝ) + v < a (L + d₂) := Nat.find_spec hex2
      have hd₁_le_d₂ : d₁ ≤ d₂ := Nat.find_min' hex1 ⟨hd₂_spec.1, by linarith [hd₂_spec.2]⟩
      -- Every `n ∈ Ico (L + d₁) (L + d₂)` belongs to `B j`!
      have hIco_sub : Finset.Ico (L + d₁) (L + d₂) ⊆ B j := by
        intro n hn
        rcases Finset.mem_Ico.mp hn with ⟨hn1, hn2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
        · exact le_trans hd₁_spec.2 (ha_mono (L + d₁) n (by omega) hn1 (by omega))
        · have hnot := Nat.find_min hex2 (show n - L < d₂ by omega)
          by_contra hgt; push Not at hgt
          exact hnot ⟨by omega, by rwa [Nat.add_sub_cancel' (by omega : L ≤ n)]⟩
      -- Bound `a (L + d₁) ≤ m + u + d_max` (either `d₁ = 0` so `a L ≤ m + u`, or `a (L + d₁ - 1) < m + u`)!
      have ha1_le : a (L + d₁) ≤ (m : ℝ) + u + d_max := by
        by_cases h0 : d₁ = 0
        · rw [h0, Nat.add_zero]; linarith
        · have hnot := Nat.find_min hex1 (show d₁ - 1 < d₁ by omega)
          have hlt : a (L + (d₁ - 1)) < (m : ℝ) + u := by
            by_contra hge; push Not at hge; exact hnot ⟨by omega, hge⟩
          have hst := (hstep (L + (d₁ - 1)) (by omega) (by omega)).2
          have heq : L + (d₁ - 1) + 1 = L + d₁ := by omega
          rw [heq] at hst; linarith
      -- Combine with `a (L + d₂) > m + v` and Lipschitz bound `a (L + d₂) - a (L + d₁) ≤ (d₂ - d₁) * d_max`!
      have hlip := ha_lip (L + d₁) (L + d₂) (by omega) (by omega) hd₂_spec.1
      have hsub_eq : L + d₂ - (L + d₁) = d₂ - d₁ := by omega
      rw [hsub_eq] at hlip
      have hdiff_ge : v - u - d_max ≤ ((d₂ - d₁ : ℕ) : ℝ) * d_max := by linarith [hd₂_spec.2, ha1_le, hlip]
      have hd21_ge : (v - u) / d_max - 1 ≤ ((d₂ - d₁ : ℕ) : ℝ) := by
        have hrew : (v - u) / d_max - 1 = (v - u - d_max) / d_max := by field_simp [hdmax_pos.ne']
        rw [hrew, div_le_iff₀ hdmax_pos]; exact hdiff_ge
      have hcard_ge : d₂ - d₁ ≤ (B j).card := by
        have h1 := Finset.card_le_card hIco_sub
        rw [Nat.card_Ico] at h1
        have : L + d₂ - (L + d₁) = d₂ - d₁ := by omega
        omega
      exact le_trans hd21_ge (by exact_mod_cast hcard_ge)
    have hbiUnion_sub : (Finset.range K_int).biUnion B
        ⊆ (Finset.Ico L R).filter (fun n => u ≤ Int.fract (a n) ∧ Int.fract (a n) ≤ v) :=
      Finset.biUnion_subset.mpr hB_sub
    have hcard_tot : (∑ j ∈ Finset.range K_int, ((B j).card : ℝ))
        ≤ (((Finset.Ico L R).filter (fun n => u ≤ Int.fract (a n) ∧ Int.fract (a n) ≤ v)).card : ℝ) := by
      have hnat : ∑ j ∈ Finset.range K_int, (B j).card
          ≤ ((Finset.Ico L R).filter (fun n => u ≤ Int.fract (a n) ∧ Int.fract (a n) ≤ v)).card := by
        rw [← Finset.card_biUnion hB_disj]
        exact Finset.card_le_card hbiUnion_sub
      exact_mod_cast hnat
    have hsum_ge : (K_int : ℝ) * ((v - u) / d_max - 1) ≤ ∑ j ∈ Finset.range K_int, ((B j).card : ℝ) := by
      calc (K_int : ℝ) * ((v - u) / d_max - 1)
          = ∑ _j ∈ Finset.range K_int, ((v - u) / d_max - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range K_int, ((B j).card : ℝ) := Finset.sum_le_sum hB_card
    have hmul := mul_le_mul_of_nonneg_right hK_ge hfac_nn
    linarith
  · push Not at hcross
    have hle2 : a R - a L - 2 ≤ 0 := by
      have h1 : (m_lo : ℝ) < a L + 1 := Int.ceil_lt_add_one (a L)
      have h2 : a R - 1 < (m_hi : ℝ) := Int.sub_one_lt_floor (a R)
      have h3 : (m_hi : ℝ) ≤ (m_lo : ℝ) := by exact_mod_cast hcross
      linarith
    have hnonpos : (a R - a L - 2) * ((v - u) / d_max - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle2 hfac_nn
    linarith [Nat.cast_nonneg (α := ℝ) (((Finset.Ico L R).filter (fun n => u ≤ Int.fract (a n) ∧ Int.fract (a n) ≤ v)).card)]

/-- Natural density lower bound for `Int.fract (alpha0Seq c n) ∈ [u, v]`:
for any `c > 0`, `0 ≤ u < v < 1`, and `0 < η < (v - u) / 2`, eventually for all `N₀`,
`((Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card / N₀ ≥ v - u - η`. -/
private lemma alpha0Seq_fract_density_lower {c u v η : ℝ}
    (hc : 0 < c) (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v < 1) (hη0 : 0 < η) :
    ∀ᶠ N₀ : ℕ in atTop,
      v - u - η
        ≤ (((Finset.Icc 1 N₀).filter (fun n =>
            u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card : ℝ) / (N₀ : ℝ) := by
  -- Choose fine step tolerance `γ := min (1 / 16) (η / 32)` and partition `[N_start, N₀]` into blocks
  -- of fixed length `B := ⌊γ * N₀⌋₊` (after dropping `[1, ⌈γ * N₀⌉₊]` of total proportion `≤ 2 * γ`)!
  -- Wait: on `[M, M + B)` with `M ≥ γ * N₀`, `log n / n` varies by at most `(1 + 2 γ)`!
  -- That is EVEN SIMPLER than geometric blocks — uniform blocks of width `W = ⌊γ * N₀ / 4⌋₊` on `[⌈γ * N₀⌉₊, N₀]`!
  set γ : ℝ := min (1 / 16 : ℝ) (min (η / 32) ((v - u) / 16))
  have hγ0 : 0 < γ := lt_min (by norm_num) (lt_min (by positivity) (by linarith))
  have hγ_16 : γ ≤ 1 / 16 := min_le_left _ _
  have hγ_η : 32 * γ ≤ η := by
    have h1 : γ ≤ η / 32 := le_trans (min_le_right _ _) (min_le_left (η / 32) ((v - u) / 16))
    linarith
  have hγ_vu : 16 * γ ≤ v - u := by
    have h1 : γ ≤ (v - u) / 16 := le_trans (min_le_right _ _) (min_le_right (η / 32) ((v - u) / 16))
    linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (alpha0Seq_step_eventually hc hγ0 (by linarith))
  -- Need `N₀` large enough so `L₀ := ⌈γ * N₀⌉₊ ≥ max N₁ 1000`, `4 * log L₀ / (c * L₀) ≤ γ * (v - u)`,
  -- and `(v - u) * log L₀ ≥ 100 * c / γ`!
  have hlog_div_id : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hL0_top : Tendsto (fun N₀ : ℕ => γ * (N₀ : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hγ0 tendsto_natCast_atTop_atTop
  have hlog_L0_top : Tendsto (fun N₀ : ℕ => Real.log (γ * (N₀ : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL0_top
  filter_upwards [Filter.eventually_ge_atTop (max (⌈(max (N₁ : ℝ) 10000) / γ⌉₊ + 1) (⌈1000 / γ ^ 2⌉₊ + 1)),
    hlog_L0_top.eventually_ge_atTop (max 100 (100 * c / γ ^ 3)),
    (hlog_div_id.comp hL0_top).eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < c * γ * (v - u) / 16))]
    with N₀ hN₀_ge hlogL0 hld
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by
    have : 1 ≤ N₀ := le_trans (by omega) (le_trans (le_max_left _ _) hN₀_ge); omega)
  set L₀ : ℕ := ⌈γ * (N₀ : ℝ)⌉₊
  set W : ℕ := ⌊γ ^ 2 * (N₀ : ℝ)⌋₊
  have hL₀_ge_γN : γ * (N₀ : ℝ) ≤ (L₀ : ℝ) := Nat.le_ceil _
  have hL₀_ge_N1 : N₁ ≤ L₀ := by
    have h1 : ⌈(max (N₁ : ℝ) 10000) / γ⌉₊ ≤ N₀ := le_trans (by omega) (le_trans (le_max_left _ _) hN₀_ge)
    have h2 : (max (N₁ : ℝ) 10000) / γ ≤ (N₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 : (N₁ : ℝ) ≤ γ * (N₀ : ℝ) := le_trans (le_max_left _ _) (by linarith [(div_le_iff₀ hγ0).mp h2])
    exact_mod_cast le_trans h3 hL₀_ge_γN
  have hL₀_ge10000 : 10000 ≤ L₀ := by
    have h1 : ⌈(max (N₁ : ℝ) 10000) / γ⌉₊ ≤ N₀ := le_trans (by omega) (le_trans (le_max_left _ _) hN₀_ge)
    have h2 : (max (N₁ : ℝ) 10000) / γ ≤ (N₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 : (10000 : ℝ) ≤ γ * (N₀ : ℝ) := le_trans (le_max_right _ _) (by linarith [(div_le_iff₀ hγ0).mp h2])
    exact_mod_cast le_trans h3 hL₀_ge_γN
  have hW_ge500 : 500 ≤ W := by
    have h1 : ⌈1000 / γ ^ 2⌉₊ ≤ N₀ := le_trans (by omega) (le_trans (le_max_right _ _) hN₀_ge)
    have h2 : 1000 / γ ^ 2 ≤ (N₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 : 1000 ≤ γ ^ 2 * (N₀ : ℝ) := by linarith [(div_le_iff₀ (pow_pos hγ0 2)).mp h2]
    have hfl := Nat.lt_floor_add_one (γ ^ 2 * (N₀ : ℝ))
    have hR : (500 : ℝ) ≤ (W : ℝ) := by linarith
    exact_mod_cast hR
  have hW_le_γL0 : (W : ℝ) ≤ γ * (L₀ : ℝ) := by
    have h1 : (W : ℝ) ≤ γ ^ 2 * (N₀ : ℝ) := Nat.floor_le (by positivity)
    have h2 : γ ^ 2 * (N₀ : ℝ) = γ * (γ * (N₀ : ℝ)) := by ring
    nlinarith only [h1, h2, hL₀_ge_γN, hγ0]
  have hL₀_le_N0 : L₀ ≤ N₀ := by
    have h1 : (L₀ : ℝ) < γ * (N₀ : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1000 : ℝ) ≤ (N₀ : ℝ) := by
      have h1' : 1000 / γ ^ 2 ≤ (N₀ : ℝ) := le_trans (Nat.le_ceil _)
        (by exact_mod_cast (le_trans (by omega) (le_trans (le_max_right _ _) hN₀_ge)))
      have h2' : (1 : ℝ) ≤ 1 / γ ^ 2 := (one_le_div (pow_pos hγ0 2)).mpr (by nlinarith only [hγ_16, hγ0])
      have h3' : (1000 : ℝ) ≤ 1000 / γ ^ 2 := by
        rw [show (1000 : ℝ) / γ ^ 2 = 1000 * (1 / γ ^ 2) by ring]; linarith
      linarith
    have hR : (L₀ : ℝ) ≤ (N₀ : ℝ) := by nlinarith only [h1, h2, hγ_16]
    exact_mod_cast hR
  -- Number of complete blocks of width `W` fitting inside `[L₀, N₀]`: `K_blk := (N₀ - L₀) / W`
  set K_blk : ℕ := (N₀ - L₀) / W
  set hitSet := (Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)
  -- For each block `j < K_blk`, let `M := L₀ + j * W`, `M' := M + W ≤ N₀`:
  have hblk_hit : ∀ j ∈ Finset.range K_blk,
      (v - u - 16 * γ) * (W : ℝ)
        ≤ (((Finset.Ico (L₀ + j * W) (L₀ + j * W + W)).filter
            (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card : ℝ) := by
    intro j hj
    have hj_lt : j < K_blk := Finset.mem_range.mp hj
    set M := L₀ + j * W
    have hM_ge_L0 : L₀ ≤ M := Nat.le_add_right _ _
    have hM_ge_N1 : N₁ ≤ M := le_trans hL₀_ge_N1 hM_ge_L0
    have hMW_le_N0 : M + W ≤ N₀ := by
      have h1 : (j + 1) * W ≤ K_blk * W := Nat.mul_le_mul_right W hj_lt
      have h2 : K_blk * W ≤ N₀ - L₀ := Nat.div_mul_le_self (N₀ - L₀) W
      have h3 : j * W + W ≤ N₀ - L₀ := by simpa [Nat.succ_mul] using le_trans h1 h2
      dsimp only [M]; omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hW_le_γM : (W : ℝ) ≤ γ * (M : ℝ) :=
      le_trans hW_le_γL0 (mul_le_mul_of_nonneg_left (by exact_mod_cast hM_ge_L0) hγ0.le)
    have hlogM_ge : max 100 (100 * c / γ ^ 3) ≤ Real.log (M : ℝ) :=
      le_trans hlogL0 (Real.log_le_log (by positivity) (le_trans hL₀_ge_γN (by exact_mod_cast hM_ge_L0)))
    have hlogM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hlogM_ge)
    have h1γ_pos : 0 < 1 - γ := by linarith
    -- Uniform step bounds across `n ∈ [M, M + W)`:
    -- `d_min := (1 - γ) * (4 * log M / (c * (M + W)))`, `d_max := (1 + γ) * (4 * log (M + W) / (c * M))`
    set d_min : ℝ := (1 - γ) * (4 * Real.log (M : ℝ) / (c * ((M + W : ℕ) : ℝ)))
    set d_max : ℝ := (1 + γ) * (4 * Real.log ((M + W : ℕ) : ℝ) / (c * (M : ℝ)))
    have hd_min_pos : 0 < d_min := by dsimp only [d_min]; positivity
    have hd_le : d_min ≤ d_max := by
      dsimp only [d_min, d_max]
      refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
      have hleR : (M : ℝ) ≤ ((M + W : ℕ) : ℝ) := by exact_mod_cast (show M ≤ M + W by omega)
      exact div_le_div₀ (by positivity) (by linarith [Real.log_le_log hM_pos hleR])
        (by positivity) (mul_le_mul_of_nonneg_left hleR hc.le)
    have hstep_blk : ∀ n, M ≤ n → n < M + W →
        d_min ≤ alpha0Seq c (n + 1) - alpha0Seq c n ∧ alpha0Seq c (n + 1) - alpha0Seq c n ≤ d_max := by
      intro n hn1 hn2
      have hsn := hN₁ n (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hMnR : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hnMWR : (n : ℝ) ≤ ((M + W : ℕ) : ℝ) := by exact_mod_cast hn2.le
      constructor
      · refine le_trans ?_ hsn.1
        refine mul_le_mul_of_nonneg_left ?_ h1γ_pos.le
        exact div_le_div₀ (by positivity) (by linarith [Real.log_le_log hM_pos hMnR])
          (by positivity) (mul_le_mul_of_nonneg_left hnMWR hc.le)
      · refine le_trans hsn.2 ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div₀ (by positivity)
          (by linarith [Real.log_le_log hn_pos hnMWR])
          (by positivity) (mul_le_mul_of_nonneg_left hMnR hc.le)
    -- Show `d_max ≤ γ * (v - u)` (since `log (M + W) / M ≤ 2 * log (γ N₀) / (γ N₀) ≤ c * γ * (v - u) / 8`)!
    have hd_max_sm : d_max ≤ γ * (v - u) := by
      have hlog_dec : Real.log (M : ℝ) / (M : ℝ) ≤ Real.log (γ * (N₀ : ℝ)) / (γ * (N₀ : ℝ)) := by
        set x := γ * (N₀ : ℝ)
        have hx_pos : 0 < x := by positivity
        have hx_le : x ≤ (M : ℝ) := le_trans hL₀_ge_γN (by exact_mod_cast hM_ge_L0)
        have hlogx_ge1 : 1 ≤ Real.log x := by linarith [le_max_left 100 (100 * c / γ ^ 3), hlogL0]
        rw [div_le_div_iff₀ hM_pos hx_pos]
        have h1 : Real.log ((M : ℝ) / x) ≤ (M : ℝ) / x - 1 := Real.log_le_sub_one_of_pos (div_pos hM_pos hx_pos)
        rw [Real.log_div hM_pos.ne' hx_pos.ne'] at h1
        have h2 : x * (Real.log (M : ℝ) - Real.log x) ≤ (M : ℝ) - x := by
          have := mul_le_mul_of_nonneg_left h1 hx_pos.le
          have hcan : x * ((M : ℝ) / x - 1) = (M : ℝ) - x := by field_simp [hx_pos.ne']
          linarith
        nlinarith only [h2, hlogx_ge1, hx_le, hx_pos]
      have hlogMW_le : Real.log ((M + W : ℕ) : ℝ) ≤ (1 + γ) * Real.log (M : ℝ) := by
        have h1 : ((M + W : ℕ) : ℝ) ≤ (1 + γ) * (M : ℝ) := by push_cast; linarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by positivity) hM_pos.ne'] at h2
        have h3 : Real.log (1 + γ) ≤ γ := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + γ by positivity)]
        have h4 : 1 ≤ Real.log (M : ℝ) := by linarith [le_max_left 100 (100 * c / γ ^ 3), hlogM_ge]
        nlinarith only [h2, h3, h4, hγ0]
      have hld_lt : Real.log (γ * (N₀ : ℝ)) / (γ * (N₀ : ℝ)) < c * γ * (v - u) / 16 := by
        dsimp only [Function.comp_apply] at hld
        have hnn : 0 ≤ Real.log (γ * (N₀ : ℝ)) / (γ * (N₀ : ℝ)) :=
          div_nonneg (by linarith [le_max_left 100 (100 * c / γ ^ 3), hlogL0]) (by positivity)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hld
      dsimp only [d_max]
      have h1 : 4 * Real.log ((M + W : ℕ) : ℝ) / (c * (M : ℝ))
          ≤ (4 * (1 + γ) / c) * (Real.log (M : ℝ) / (M : ℝ)) := by
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogMW_le (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity : 0 ≤ c * (M : ℝ))
        linarith [show 4 * ((1 + γ) * Real.log (M : ℝ)) / (c * (M : ℝ))
            = (4 * (1 + γ) / c) * (Real.log (M : ℝ) / (M : ℝ)) by ring]
      have h2 : (1 + γ) * ((4 * (1 + γ) / c) * (Real.log (M : ℝ) / (M : ℝ)))
          ≤ (1 + γ) * ((4 * (1 + γ) / c) * (c * γ * (v - u) / 16)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans hlog_dec hld_lt.le) (by positivity)) (by positivity)
      have hcan : (1 + γ) * ((4 * (1 + γ) / c) * (c * γ * (v - u) / 16))
          = ((1 + γ) ^ 2 / 4) * (γ * (v - u)) := by field_simp [hc.ne']; ring
      have hsq1 : (1 + γ) ^ 2 / 4 ≤ 1 := by nlinarith only [hγ_16, hγ0]
      have h3 := mul_le_mul_of_nonneg_right hsq1 (by positivity : 0 ≤ γ * (v - u))
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + γ)
      linarith
    have hd_vu : d_max ≤ v - u := by nlinarith only [hd_max_sm, hγ_16, huv]
    have hcnt := monotone_step_fract_block_count (a := alpha0Seq c) (L := M) (R := M + W)
      (by omega) hd_min_pos hd_le hu0 huv.le hv1 hd_vu hstep_blk
    -- Bound `alpha0Seq c (M + W) - alpha0Seq c M ≥ W * d_min`!
    have hspan_ge : (W : ℝ) * d_min ≤ alpha0Seq c (M + W) - alpha0Seq c M := by
      have hind : ∀ r : ℕ, r ≤ W → (r : ℝ) * d_min ≤ alpha0Seq c (M + r) - alpha0Seq c M := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro hr
          have h1 := ih (by omega)
          have h2 := (hstep_blk (M + r) (by omega) (by omega)).1
          have : M + (r + 1) = (M + r) + 1 := by omega
          rw [this]; push_cast; linarith
      exact hind W le_rfl
    -- Bound `d_min / d_max ≥ 1 - 6 * γ` and `2 ≤ γ * W * d_min`!
    have hratio_d : 1 - 6 * γ ≤ d_min / d_max := by
      have hlogMW_le : Real.log ((M + W : ℕ) : ℝ) ≤ (1 + γ) * Real.log (M : ℝ) := by
        have h1 : ((M + W : ℕ) : ℝ) ≤ (1 + γ) * (M : ℝ) := by push_cast; linarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by positivity) hM_pos.ne'] at h2
        have h3 : Real.log (1 + γ) ≤ γ := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + γ by positivity)]
        have h4 : 1 ≤ Real.log (M : ℝ) := by linarith [le_max_left 100 (100 * c / γ ^ 3), hlogM_ge]
        nlinarith only [h2, h3, h4, hγ0]
      have hMW_le : ((M + W : ℕ) : ℝ) ≤ (1 + γ) * (M : ℝ) := by push_cast; linarith
      have hdmax_pos : 0 < d_max := lt_of_lt_of_le hd_min_pos hd_le
      rw [le_div_iff₀ hdmax_pos]
      dsimp only [d_min, d_max]
      have h1 : (1 + γ) * (4 * Real.log ((M + W : ℕ) : ℝ) / (c * (M : ℝ)))
          ≤ (1 + γ) ^ 2 * (4 * Real.log (M : ℝ) / (c * (M : ℝ))) := by
        have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogMW_le (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity : 0 ≤ c * (M : ℝ))
        have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + γ)
        linarith [show (1 + γ) * (4 * ((1 + γ) * Real.log (M : ℝ)) / (c * (M : ℝ)))
            = (1 + γ) ^ 2 * (4 * Real.log (M : ℝ) / (c * (M : ℝ))) by ring]
      have h2 : (1 - γ) / (1 + γ) * (4 * Real.log (M : ℝ) / (c * (M : ℝ)))
          ≤ (1 - γ) * (4 * Real.log (M : ℝ) / (c * ((M + W : ℕ) : ℝ))) := by
        have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * Real.log (M : ℝ))
          (by positivity : 0 < c * ((M + W : ℕ) : ℝ)) (mul_le_mul_of_nonneg_left hMW_le hc.le)
        have hmul := mul_le_mul_of_nonneg_left h h1γ_pos.le
        have hrew : (1 - γ) * (4 * Real.log (M : ℝ) / (c * ((1 + γ) * (M : ℝ))))
            = (1 - γ) / (1 + γ) * (4 * Real.log (M : ℝ) / (c * (M : ℝ))) := by
          field_simp [hc.ne', hM_pos.ne', (show (0 : ℝ) < 1 + γ by positivity).ne']
        linarith
      have h3 : (1 - 6 * γ) * (1 + γ) ^ 2 ≤ (1 - γ) / (1 + γ) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [hγ0, hγ_16, sq_nonneg γ]
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 4 * Real.log (M : ℝ) / (c * (M : ℝ)))
      have h5 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - 6 * γ)
      linarith
    have h2_le_γWd : 2 ≤ γ * ((W : ℝ) * d_min) := by
      have hW_ge_half : (1 / 2 : ℝ) * γ ^ 2 * (N₀ : ℝ) ≤ (W : ℝ) := by
        have hfl := Nat.lt_floor_add_one (γ ^ 2 * (N₀ : ℝ))
        have h1 : (500 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_ge500
        linarith
      have hMW_le_N0 : ((M + W : ℕ) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hMW_le_N0
      have hd_min_ge : (1 - γ) * (4 * Real.log (M : ℝ) / (c * (N₀ : ℝ))) ≤ d_min := by
        dsimp only [d_min]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hMW_le_N0 hc.le))
          (by linarith)
      have hmul := mul_le_mul hW_ge_half hd_min_ge (by positivity) (by positivity)
      have hcan : (1 / 2 : ℝ) * γ ^ 2 * (N₀ : ℝ) * ((1 - γ) * (4 * Real.log (M : ℝ) / (c * (N₀ : ℝ))))
          = 2 * (1 - γ) * γ ^ 2 * (Real.log (M : ℝ) / c) := by field_simp [hc.ne', hN₀_pos.ne']; ring
      have hlog_c : 100 / γ ^ 3 ≤ Real.log (M : ℝ) / c := by
        rw [le_div_iff₀ hc]
        have h1 : 100 * c / γ ^ 3 ≤ Real.log (M : ℝ) := le_trans (le_max_right _ _) hlogM_ge
        linarith [show 100 / γ ^ 3 * c = 100 * c / γ ^ 3 by ring]
      have hprod : 2 * (1 - γ) * 100 ≤ γ * (2 * (1 - γ) * γ ^ 2 * (Real.log (M : ℝ) / c)) := by
        have h1 := mul_le_mul_of_nonneg_left hlog_c (by positivity : 0 ≤ 2 * (1 - γ) * γ ^ 3)
        have h2 : 2 * (1 - γ) * γ ^ 3 * (100 / γ ^ 3) = 2 * (1 - γ) * 100 := by field_simp [(pow_pos hγ0 3).ne']
        have h3 : γ * (2 * (1 - γ) * γ ^ 2 * (Real.log (M : ℝ) / c))
            = 2 * (1 - γ) * γ ^ 3 * (Real.log (M : ℝ) / c) := by ring
        linarith
      have hγ_mul := mul_le_mul_of_nonneg_left (by linarith [hmul, hcan] : 2 * (1 - γ) * γ ^ 2 * (Real.log (M : ℝ) / c) ≤ (W : ℝ) * d_min) hγ0.le
      nlinarith only [hprod, hγ_mul, hγ_16]
    have hfac_ge : (1 - γ) * ((v - u) / d_max) ≤ (v - u) / d_max - 1 := by
      have hdmax_pos : 0 < d_max := lt_of_lt_of_le hd_min_pos hd_le
      have h1 : 1 ≤ γ * ((v - u) / d_max) := by
        rw [mul_div_assoc', one_le_div hdmax_pos]; exact hd_max_sm
      linarith
    have hspan_sub_ge : (1 - γ) * ((W : ℝ) * d_min) ≤ alpha0Seq c (M + W) - alpha0Seq c M - 2 := by
      linarith [hspan_ge, h2_le_γWd]
    have hmul_cnt := mul_le_mul hspan_sub_ge hfac_ge (by positivity)
      (by linarith [hspan_sub_ge, show (0 : ℝ) ≤ (1 - γ) * ((W : ℝ) * d_min) by positivity])
    have hprod_simp : (1 - γ) * ((W : ℝ) * d_min) * ((1 - γ) * ((v - u) / d_max))
        = (1 - γ) ^ 2 * (d_min / d_max) * (v - u) * (W : ℝ) := by ring
    have hcoeff_lb : (v - u) - 16 * γ ≤ (1 - γ) ^ 2 * (d_min / d_max) * (v - u) := by
      have h1 : 1 - 8 * γ ≤ (1 - γ) ^ 2 * (1 - 6 * γ) := by nlinarith only [hγ0, hγ_16, sq_nonneg γ]
      have h2 : (1 - γ) ^ 2 * (1 - 6 * γ) ≤ (1 - γ) ^ 2 * (d_min / d_max) :=
        mul_le_mul_of_nonneg_left hratio_d (sq_nonneg _)
      have hvu_le1 : v - u ≤ 1 := by linarith
      nlinarith only [h1, h2, hvu_le1, huv, hγ0]
    have hfinal := mul_le_mul_of_nonneg_right hcoeff_lb (Nat.cast_nonneg W)
    linarith [hcnt, hmul_cnt, hprod_simp, hfinal]
  -- Sum over all `K_blk` disjoint blocks `Ico (L₀ + j * W) (L₀ + j * W + W) ⊆ Icc 1 N₀`!
  set blkHit : ℕ → Finset ℕ := fun j =>
    (Finset.Ico (L₀ + j * W) (L₀ + j * W + W)).filter
      (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)
  have hblk_sub : ∀ j ∈ Finset.range K_blk, blkHit j ⊆ hitSet := by
    intro j hj n hn
    have hj_lt : j < K_blk := Finset.mem_range.mp hj
    rcases Finset.mem_filter.mp hn with ⟨hIco, hfr⟩
    rcases Finset.mem_Ico.mp hIco with ⟨hn1, hn2⟩
    have h1 : (j + 1) * W ≤ K_blk * W := Nat.mul_le_mul_right W hj_lt
    have h2 : K_blk * W ≤ N₀ - L₀ := Nat.div_mul_le_self (N₀ - L₀) W
    have h3 : j * W + W ≤ N₀ - L₀ := by simpa [Nat.succ_mul] using le_trans h1 h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hfr⟩
  have hblk_disj : Set.PairwiseDisjoint (Finset.range K_blk : Set ℕ) blkHit := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro n h1 h2
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1 with ⟨a1, b1⟩
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1 with ⟨a2, b2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * W ≤ j₂ * W := Nat.mul_le_mul_right W hlt
      nlinarith only [b1, a2, this]
    · have : (j₂ + 1) * W ≤ j₁ * W := Nat.mul_le_mul_right W hgt
      nlinarith only [b2, a1, this]
  have hcard_ge : ∑ j ∈ Finset.range K_blk, ((blkHit j).card : ℝ) ≤ (hitSet.card : ℝ) := by
    have hnat : ∑ j ∈ Finset.range K_blk, (blkHit j).card ≤ hitSet.card := by
      rw [← Finset.card_biUnion hblk_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr hblk_sub)
    exact_mod_cast hnat
  have hsum_ge : ((K_blk : ℝ) * (W : ℝ)) * (v - u - 16 * γ) ≤ (hitSet.card : ℝ) := by
    calc ((K_blk : ℝ) * (W : ℝ)) * (v - u - 16 * γ)
        = ∑ _j ∈ Finset.range K_blk, ((v - u - 16 * γ) * (W : ℝ)) := by simp [mul_comm, mul_assoc]
      _ ≤ ∑ j ∈ Finset.range K_blk, ((blkHit j).card : ℝ) := Finset.sum_le_sum hblk_hit
      _ ≤ (hitSet.card : ℝ) := hcard_ge
  -- Lower bound `K_blk * W ≥ N₀ - L₀ - W ≥ (1 - 3 * γ) * N₀`!
  have hKW_ge : (1 - 3 * γ) * (N₀ : ℝ) ≤ (K_blk : ℝ) * (W : ℝ) := by
    have hdiv : N₀ - L₀ < (K_blk + 1) * W := by
      dsimp only [K_blk]
      have hW_pos : 0 < W := by omega
      have := Nat.lt_div_mul_add hW_pos (a := N₀ - L₀)
      nlinarith only [this]
    have hdivR : (N₀ : ℝ) - (L₀ : ℝ) ≤ (K_blk : ℝ) * (W : ℝ) + (W : ℝ) := by
      have h1 : ((N₀ - L₀ : ℕ) : ℝ) ≤ (((K_blk + 1) * W : ℕ) : ℝ) := by exact_mod_cast hdiv.le
      rw [Nat.cast_sub hL₀_le_N0] at h1
      push_cast at h1; linarith
    have hL₀_lt : (L₀ : ℝ) ≤ γ * (N₀ : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hW_le : (W : ℝ) ≤ γ ^ 2 * (N₀ : ℝ) := Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ γ * (N₀ : ℝ) := by
      have : (10000 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀_ge10000
      linarith
    nlinarith only [hdivR, hL₀_lt, hW_le, h1_le, hγ0, hγ_16, hN₀_pos]
  rw [le_div_iff₀ hN₀_pos]
  have hprod_lb : (v - u - η) * (N₀ : ℝ) ≤ ((1 - 3 * γ) * (N₀ : ℝ)) * (v - u - 16 * γ) := by
    have h1 : v - u - η ≤ (1 - 3 * γ) * (v - u - 16 * γ) := by
      have hvu_le1 : v - u ≤ 1 := by linarith
      nlinarith only [hγ_η, hγ_vu, hvu_le1, hγ0, hγ_16]
    have hmul := mul_le_mul_of_nonneg_right h1 hN₀_pos.le
    linarith [show ((1 - 3 * γ) * (N₀ : ℝ)) * (v - u - 16 * γ) = ((1 - 3 * γ) * (v - u - 16 * γ)) * (N₀ : ℝ) by ring]
  have hmul2 := mul_le_mul_of_nonneg_right hKW_ge (show 0 ≤ v - u - 16 * γ by linarith)
  linarith

set_option maxHeartbeats 2000000 in
/-- On every sufficiently large `n` where `Int.fract (alpha0Seq c n) ∈ [u, v]` (`0 < u < v < 1`),
for `1 ≤ c ≤ 4`, we have `alphaPlus c n = Nat.floor (alpha0Seq c n)` and
`gnpExp n (c / log n) (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) ≤ n ^ (v + γ)`. -/
private lemma alpha0Seq_indepSet_exp_eventually {c u v γ : ℝ}
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hu0 : 0 < u) (huv : u < v) (hv1 : v < 1) (hγ0 : 0 < γ) :
    ∀ᶠ n : ℕ in atTop,
      u ≤ Int.fract (alpha0Seq c n) → Int.fract (alpha0Seq c n) ≤ v →
      gnpExp n (c / Real.log (n : ℝ)) (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
        ≤ (n : ℝ) ^ (v + γ) := by
  have hc : 0 < c := by linarith
  set C₀ := Real.log (2 / c) - 1 + c / 2
  set ε_f := min (min (u / 4) ((1 - v) / 4)) (γ / 4)
  have hεf0 : 0 < ε_f := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
  have hlog_top := tendsto_log_nat_atTop
  have hlog2_div : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    exact h1.comp hlog_top
  have hlog4_n := tendsto_log_pow_div_rpow_zero 4 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [alphaPlus_spec_eventually hc,
    alphaPlus_asymptotics_eventually hc,
    (tendsto_omegaSeq_atTop hc).eventually_gt_atTop 2,
    Filter.eventually_ge_atTop 10000,
    hlog_top.eventually_ge_atTop (max (1000 * c + 1000) (2000 * (|C₀| + |Real.log (2 / c)| + c + 20) / ε_f)),
    hlog2_div.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < ε_f / 4000)),
    hlog4_n.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < c ^ 2 / 1000))]
    with n hspec hasym hω2 hn1000 hL hll2 hlog4 hfr_lo hfr_hi
  set L := Real.log (n : ℝ)
  set p := c / L
  set q := -Real.log (1 - p)
  set a0 := alpha0Seq c n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge1 : 1000 * c + 1000 ≤ L := le_trans (le_max_left _ _) hL
  have hL_ε : 2000 * (|C₀| + |Real.log (2 / c)| + c + 20) / ε_f ≤ L := le_trans (le_max_right _ _) hL
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hp_pos : 0 < p := div_pos hc hL_pos
  have hp_sm : p ≤ 1 / 1000 := by dsimp only [p]; rw [div_le_iff₀ hL_pos]; linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le (by linarith)]
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  -- Tight 2nd-order expansion `p + p^2 / 2 ≤ q ≤ p + p^2 / 2 + p^3` via `Real.exp_bound` at `n = 4`!
  have hq_tight : p + p ^ 2 / 2 ≤ q ∧ q ≤ p + p ^ 2 / 2 + p ^ 3 := by
    constructor
    · -- `1 - p ≤ exp (-p - p^2 / 2)`, equivalently `(1 - p) * exp (p + p^2 / 2) ≤ 1`!
      set x := p + p ^ 2 / 2
      have hx0 : 0 ≤ x := by positivity
      have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; dsimp only [x]; nlinarith only [hp_pos, hp_sm]
      have hbd := Real.exp_bound hx1 (show 0 < 4 by omega)
      simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hx0] at hbd
      have hexp_le : Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 16 := by
        have h1 := (abs_le.mp hbd).2
        have hx4 : x ^ 4 * (5 / 96 : ℝ) ≤ x ^ 4 / 16 := by nlinarith only [pow_nonneg hx0 4]
        linarith
      have h1p_mul : (1 - p) * Real.exp x ≤ 1 := by
        have h2 : (1 - p) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 16) ≤ 1 := by
          have hx_le2p : x ≤ 2 * p := by dsimp only [x]; nlinarith only [hp_pos, hp_sm]
          have hx2 : x ^ 2 / 2 ≤ p ^ 2 / 2 + p ^ 3 / 2 + p ^ 4 := by
            dsimp only [x]; nlinarith only [pow_nonneg hp_pos.le 4]
          have hx3 : x ^ 3 / 6 ≤ p ^ 3 / 6 + p ^ 4 := by
            have hcube : x ^ 3 - p ^ 3 = (p ^ 2 / 2) * (3 * p ^ 2 + (3 / 2) * p ^ 3 + (1 / 4) * p ^ 4) := by
              dsimp only [x]; ring
            have hbd3 : (p ^ 2 / 2) * (3 * p ^ 2 + (3 / 2) * p ^ 3 + (1 / 4) * p ^ 4) ≤ 6 * p ^ 4 := by
              have h1 : p ^ 3 ≤ p ^ 2 := by nlinarith only [hp_pos, hp_sm]
              have h2 : p ^ 4 ≤ p ^ 2 := by nlinarith only [hp_pos, hp_sm, h1]
              nlinarith only [h1, h2, pow_nonneg hp_pos.le 2]
            linarith
          have hx4 : x ^ 4 / 16 ≤ p ^ 4 := by
            have := pow_le_pow_left₀ hx0 hx_le2p 4
            rw [mul_pow] at this; norm_num at this; linarith
          have hsum_le : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 16 ≤ 1 + p + p ^ 2 + (2 / 3 : ℝ) * p ^ 3 + 3 * p ^ 4 := by
            dsimp only [x] at hx2 hx3 hx4 ⊢; linarith
          have hmul_le : (1 - p) * (1 + p + p ^ 2 + (2 / 3 : ℝ) * p ^ 3 + 3 * p ^ 4) ≤ 1 := by
            have hpoly : (1 - p) * (1 + p + p ^ 2 + (2 / 3 : ℝ) * p ^ 3 + 3 * p ^ 4) - 1
                = -(p ^ 3 * (1 / 3 - (7 / 3 : ℝ) * p + 3 * p ^ 2)) := by ring
            have hnn : 0 ≤ p ^ 3 * (1 / 3 - (7 / 3 : ℝ) * p + 3 * p ^ 2) :=
              mul_nonneg (pow_nonneg hp_pos.le 3) (by nlinarith only [hp_pos, hp_sm])
            linarith
          exact le_trans (mul_le_mul_of_nonneg_left hsum_le (by linarith)) hmul_le
        exact le_trans (mul_le_mul_of_nonneg_left hexp_le (by linarith)) h2
      have hlog := Real.log_le_log (mul_pos (by linarith) (Real.exp_pos x)) h1p_mul
      rw [Real.log_mul (by linarith) (Real.exp_pos x).ne', Real.log_exp, Real.log_one] at hlog
      dsimp only [q, x] at hlog ⊢; linarith
    · -- `exp (-p - p^2 / 2 - p^3) ≤ 1 - p`, equivalently `1 ≤ (1 - p) * exp (p + p^2 / 2 + p^3)`!
      set y := p + p ^ 2 / 2 + p ^ 3
      have hy0 : 0 ≤ y := by positivity
      have hexp_ge : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
        have hsum := Real.sum_le_exp_of_nonneg hy0 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
      have h1p_ge : 1 ≤ (1 - p) * Real.exp y := by
        have h2 : 1 ≤ (1 - p) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
          have hy2 : p ^ 2 / 2 + p ^ 3 / 2 ≤ y ^ 2 / 2 := by
            dsimp only [y]; nlinarith [sq_nonneg (p ^ 2 / 2 + p ^ 3), pow_pos hp_pos 3]
          have hy3 : p ^ 3 / 6 ≤ y ^ 3 / 6 := by
            have hpy : p ≤ y := by dsimp only [y]; nlinarith only [pow_nonneg hp_pos.le 2, pow_nonneg hp_pos.le 3]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hp_pos.le hpy 3) (by norm_num)
          have hsum_ge : 1 + p + p ^ 2 + (5 / 3 : ℝ) * p ^ 3 ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
            dsimp only [y] at hy2 hy3 ⊢; linarith
          have hmul_ge : 1 ≤ (1 - p) * (1 + p + p ^ 2 + (5 / 3 : ℝ) * p ^ 3) := by
            have : (1 - p) * (1 + p + p ^ 2 + (5 / 3 : ℝ) * p ^ 3) - 1
                = p ^ 3 * (2 / 3 - (5 / 3 : ℝ) * p) := by ring
            have hpos : 0 ≤ p ^ 3 * (2 / 3 - (5 / 3 : ℝ) * p) := mul_nonneg (by positivity) (by linarith)
            linarith
          exact le_trans hmul_ge (mul_le_mul_of_nonneg_left hsum_ge (by linarith))
        exact le_trans h2 (mul_le_mul_of_nonneg_left hexp_ge (by linarith))
      have hlog := Real.log_le_log zero_lt_one h1p_ge
      rw [Real.log_one, Real.log_mul (by linarith) (Real.exp_pos y).ne', Real.log_exp] at hlog
      dsimp only [q, y] at hlog ⊢; linarith
  -- Evaluate `a0 = (2/c) * L^2 * (1 - (2 * log L + C₀) / L + O((log L)^2 / L^2))` and
  -- `|L - log a0 + 1 - q * (a0 - 1) / 2| ≤ C * (log L)^2 / L^2`!
  have hll2_lt : (Real.log L) ^ 2 / L < ε_f / 4000 := by
    have hnn : 0 ≤ (Real.log L) ^ 2 / L := by positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hll2
  have hlogL_div : Real.log L / L ≤ ε_f / 1000 := by
    have h1 : 1 ≤ Real.log L := by
      have : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    have h2 : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith only [h1]
    exact le_trans (div_le_div_of_nonneg_right h2 hL_pos.le) (by linarith)
  have hC0_L : (|C₀| + |Real.log (2 / c)| + c + 20) / L ≤ ε_f / 1000 := by
    rw [div_le_iff₀ hL_pos]
    have hnn : 0 ≤ |C₀| + |Real.log (2 / c)| + c + 20 := by linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc]
    have h1 : 2000 * (|C₀| + |Real.log (2 / c)| + c + 20) ≤ ε_f * L := by linarith [(div_le_iff₀ hεf0).mp hL_ε]
    linarith
  have h2q_exp : |2 / q - ((2 / c) * L - 1)| ≤ 4 * c / L := by
    -- `2 / q - (2/c * L - 1) = (2 - q * (2/c * L - 1)) / q`
    -- `q * (2/c * L - 1) = (c/L + c^2/(2 L^2) + R) * (2L/c - 1) = 2 + (c/L - c/L) + O(c^2 / L^2)`!
    have hnum_abs : |2 - q * ((2 / c) * L - 1)| ≤ 3 * c ^ 2 / L ^ 2 := by
      set r := q - (p + p ^ 2 / 2)
      have hr0 : 0 ≤ r := by dsimp only [r]; linarith [hq_tight.1]
      have hr_le : r ≤ p ^ 3 := by dsimp only [r]; linarith [hq_tight.2]
      have hid : 2 - q * ((2 / c) * L - 1) = p ^ 2 / 2 - r * ((2 / c) * L - 1) := by
        have hq_eq : q = p + p ^ 2 / 2 + r := by dsimp only [r]; ring
        rw [hq_eq]; dsimp only [p]; field_simp [hc.ne', hL_pos.ne']; ring
      rw [hid]
      have h1 : |r * ((2 / c) * L - 1)| ≤ 2 * p ^ 2 := by
        have hpos_f : 0 ≤ (2 / c) * L - 1 := by
          have : 1 ≤ (2 / c) * L := by rw [show (2 / c) * L = 2 * L / c by ring, le_div_iff₀ hc]; linarith
          linarith
        rw [abs_of_nonneg (mul_nonneg hr0 hpos_f)]
        have h2 : r * ((2 / c) * L - 1) ≤ p ^ 3 * ((2 / c) * L) :=
          mul_le_mul hr_le (by linarith) hpos_f (by positivity)
        have hcan : p ^ 3 * ((2 / c) * L) = 2 * p ^ 2 := by dsimp only [p]; field_simp [hc.ne', hL_pos.ne']
        linarith
      have htr : |p ^ 2 / 2 - r * ((2 / c) * L - 1)| ≤ p ^ 2 / 2 + 2 * p ^ 2 := by
        calc |p ^ 2 / 2 - r * ((2 / c) * L - 1)| ≤ |p ^ 2 / 2| + |r * ((2 / c) * L - 1)| := abs_sub _ _
          _ = p ^ 2 / 2 + |r * ((2 / c) * L - 1)| := by rw [abs_of_nonneg (by positivity)]
          _ ≤ p ^ 2 / 2 + 2 * p ^ 2 := by linarith
      have hp2_eq : p ^ 2 / 2 + 2 * p ^ 2 = (5 / 2 : ℝ) * (c ^ 2 / L ^ 2) := by
        dsimp only [p]; rw [div_pow]; ring
      have h3_eq : 3 * c ^ 2 / L ^ 2 = 3 * (c ^ 2 / L ^ 2) := by ring
      have hnn : 0 ≤ c ^ 2 / L ^ 2 := by positivity
      linarith
    have hrew : 2 / q - ((2 / c) * L - 1) = (2 - q * ((2 / c) * L - 1)) / q := by field_simp [hq_pos.ne']
    rw [hrew, abs_div, abs_of_pos hq_pos]
    calc |2 - q * ((2 / c) * L - 1)| / q
        ≤ (3 * c ^ 2 / L ^ 2) / p := div_le_div₀ (by positivity) hnum_abs hp_pos hq_lo
      _ = 3 * c / L := by dsimp only [p]; field_simp [hc.ne', hL_pos.ne']
      _ ≤ 4 * c / L := div_le_div_of_nonneg_right (by linarith) hL_pos.le
  -- Bound `a0 / ((2 / c) * L^2) = 1 - (2 * log L + C₀) / L + O((log L)^2 / L^2)`!
  set A1 := (2 / c) * L ^ 2
  have hA1_pos : 0 < A1 := by positivity
  set δ_a : ℝ := (2 * Real.log L + C₀) / L
  have hδa_abs : |δ_a| ≤ ε_f / 20 := by
    dsimp only [δ_a]
    rw [abs_div, abs_of_pos hL_pos]
    have h1 : |2 * Real.log L + C₀| ≤ 2 * Real.log L + |C₀| := by
      calc |2 * Real.log L + C₀| ≤ |2 * Real.log L| + |C₀| := abs_add_le _ _
        _ = 2 * Real.log L + |C₀| := by rw [abs_of_nonneg (by positivity)]
    have h2 : (2 * Real.log L + |C₀|) / L = 2 * (Real.log L / L) + |C₀| / L := by ring
    have h3 : |C₀| / L ≤ (|C₀| + |Real.log (2 / c)| + c + 20) / L :=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg (Real.log (2 / c))]) hL_pos.le
    exact le_trans (div_le_div_of_nonneg_right h1 hL_pos.le) (by linarith)
  have hεf_le : ε_f ≤ 1 / 4 := by
    have : ε_f ≤ u / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hratio_a0 : |a0 / A1 - (1 - δ_a)|
      ≤ ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / L ^ 2 := by
    set e1 := 2 / q - ((2 / c) * L - 1)
    have he1 : |e1| ≤ 4 * c / L := h2q_exp
    have hlogA1 : Real.log ((2 / c) * L ^ 2) = Real.log (2 / c) + 2 * Real.log L := by
      rw [Real.log_mul (by positivity) (pow_pos hL_pos 2).ne', Real.log_pow]; push_cast; ring
    have ha0_eq : a0 - A1 * (1 - δ_a)
        = (2 * Real.log L + Real.log (2 / c) - 1)
          + ((2 / c) * L - 1) * δ_a
          + e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) + 1 := by
      have ha0_unfold : a0 = (2 / q) * (L - Real.log ((2 / c) * L ^ 2) + 1 + δ_a) + 1 := by
        dsimp only [a0, alpha0Seq, alpha0OfLog, q, p, δ_a, C₀]; ring
      rw [ha0_unfold, hlogA1]
      have h2q_eq : 2 / q = ((2 / c) * L - 1) + e1 := by dsimp only [e1]; ring
      rw [h2q_eq]
      dsimp only [A1]
      have hC0_eq : C₀ = Real.log (2 / c) - 1 + c / 2 := rfl
      calc (((2 / c) * L - 1) + e1) * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) + 1 - (2 / c) * L ^ 2 * (1 - δ_a)
          = (2 * Real.log L + Real.log (2 / c) - 1) + ((2 / c) * L - 1) * δ_a
            + e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) + 1
            + ((2 / c) * L * (L * δ_a - (Real.log (2 / c) + 2 * Real.log L) + 1) - L) := by ring
        _ = (2 * Real.log L + Real.log (2 / c) - 1) + ((2 / c) * L - 1) * δ_a
            + e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) + 1 := by
          have hzero : (2 / c) * L * (L * δ_a - (Real.log (2 / c) + 2 * Real.log L) + 1) - L = 0 := by
            have hLδ : L * δ_a = 2 * Real.log L + C₀ := by dsimp only [δ_a]; field_simp [hL_pos.ne']
            rw [hLδ, hC0_eq]; field_simp [hc.ne']; ring
          linarith
    have hdiv_eq : a0 / A1 - (1 - δ_a) = (a0 - A1 * (1 - δ_a)) / A1 := by field_simp [hA1_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hA1_pos, ha0_eq]
    have hterm1 : |2 * Real.log L + Real.log (2 / c) - 1| ≤ 2 * Real.log L + |Real.log (2 / c)| + 1 := by
      calc |2 * Real.log L + Real.log (2 / c) - 1|
          ≤ |2 * Real.log L + Real.log (2 / c)| + |1| := abs_sub _ _
        _ ≤ |2 * Real.log L| + |Real.log (2 / c)| + 1 := by
            rw [abs_of_pos one_pos]; linarith [abs_add_le (2 * Real.log L) (Real.log (2 / c))]
        _ = 2 * Real.log L + |Real.log (2 / c)| + 1 := by rw [abs_of_nonneg (by positivity)]
    have hterm2 : |((2 / c) * L - 1) * δ_a| ≤ (2 / c) * (2 * Real.log L + |C₀|) := by
      have hpos_f : 0 ≤ (2 / c) * L - 1 := by
        have : 1 ≤ (2 / c) * L := by rw [show (2 / c) * L = 2 * L / c by ring, le_div_iff₀ hc]; linarith
        linarith
      rw [abs_mul, abs_of_nonneg hpos_f]
      have hδ_le : |δ_a| ≤ (2 * Real.log L + |C₀|) / L := by
        dsimp only [δ_a]; rw [abs_div, abs_of_pos hL_pos]
        refine div_le_div_of_nonneg_right ?_ hL_pos.le
        calc |2 * Real.log L + C₀| ≤ |2 * Real.log L| + |C₀| := abs_add_le _ _
          _ = 2 * Real.log L + |C₀| := by rw [abs_of_nonneg (by positivity)]
      calc ((2 / c) * L - 1) * |δ_a|
          ≤ ((2 / c) * L) * ((2 * Real.log L + |C₀|) / L) :=
            mul_le_mul (by linarith) hδ_le (abs_nonneg _) (by positivity)
        _ = (2 / c) * (2 * Real.log L + |C₀|) := by field_simp [hL_pos.ne']
    have hterm3 : |e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a)| ≤ 8 * c := by
      rw [abs_mul]
      have hg_le : |L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a| ≤ 2 * L := by
        have h1 : |-(Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a| ≤ L := by
          have ha : |-(Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a|
              ≤ |Real.log (2 / c)| + 2 * Real.log L + 1 + |δ_a| := by
            have h1' := abs_add_le (-(Real.log (2 / c) + 2 * Real.log L) + 1) δ_a
            have h2' := abs_add_le (-(Real.log (2 / c) + 2 * Real.log L)) 1
            rw [abs_neg, abs_of_pos one_pos] at h2'
            have h3' := abs_add_le (Real.log (2 / c)) (2 * Real.log L)
            rw [abs_of_nonneg (by linarith : 0 ≤ 2 * Real.log L)] at h3'
            linarith
          have hL1 : |Real.log (2 / c)| + 1 ≤ L / 4 := by
            have := (div_le_iff₀ hL_pos).mp hC0_L; nlinarith only [this, hεf_le, hL_pos, abs_nonneg C₀, hc]
          have hL2 : 2 * Real.log L ≤ L / 4 := by
            have := (div_le_iff₀ hL_pos).mp hlogL_div
            nlinarith only [this, hεf_le, hL_pos]
          linarith
        have hrew : L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a
            = L + (-(Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) := by ring
        rw [hrew]
        calc |L + (-(Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a)|
            ≤ |L| + |-(Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a| := abs_add_le _ _
          _ ≤ L + L := by rw [abs_of_pos hL_pos]; linarith
          _ = 2 * L := by ring
      calc |e1| * |L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a|
          ≤ (4 * c / L) * (2 * L) := mul_le_mul he1 hg_le (abs_nonneg _) (by positivity)
        _ = 8 * c := by field_simp [hL_pos.ne']; ring
    have htr : |(2 * Real.log L + Real.log (2 / c) - 1)
          + ((2 / c) * L - 1) * δ_a
          + e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) + 1|
        ≤ (2 / c) * ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) := by
      have h1 := abs_add_le ((2 * Real.log L + Real.log (2 / c) - 1)
          + ((2 / c) * L - 1) * δ_a
          + e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a)) 1
      rw [abs_of_pos one_pos] at h1
      have h2 := abs_add_le ((2 * Real.log L + Real.log (2 / c) - 1) + ((2 / c) * L - 1) * δ_a)
          (e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a))
      have h3 := abs_add_le (2 * Real.log L + Real.log (2 / c) - 1) (((2 / c) * L - 1) * δ_a)
      have hcan : (2 / c) * ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c)
          = (4 / c + 2) * Real.log L + (2 / c) * |C₀| + |Real.log (2 / c)| + 8 * c + 2 := by
        field_simp [hc.ne']; ring
      rw [hcan]; linarith [hterm1, hterm2, hterm3,
        show (2 / c) * (2 * Real.log L + |C₀|) = (4 / c) * Real.log L + (2 / c) * |C₀| by ring]
    have hdiv := div_le_div_of_nonneg_right htr hA1_pos.le
    have hcan2 : (2 / c) * ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / A1
        = ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / L ^ 2 := by
      dsimp only [A1]; field_simp [hc.ne', hL_pos.ne']
    linarith
  -- Deduce `|L - log a0 + 1 - q * (a0 - 1) / 2| ≤ ε_f * c / (10 * L)`!
  have ha0_ratio_close : |a0 / A1 - 1| ≤ 1 / 4 := by
    have h1 : |a0 / A1 - 1| ≤ |a0 / A1 - (1 - δ_a)| + |δ_a| := by
      have := abs_sub_le (a0 / A1) (1 - δ_a) 1
      have hsub : (1 - δ_a) - 1 = -δ_a := by ring
      rw [hsub, abs_neg] at this; exact this
    have h2 : ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / L ^ 2 ≤ 1 / 8 := by
      have hL1 : 1 ≤ L := by linarith
      have ht1 : (2 + c) * Real.log L / L ^ 2 ≤ 1 / 32 := by
        have hlog_le : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
        have : (2 + c) * Real.log L / L ^ 2 ≤ (2 + c) / L := by
          rw [div_le_div_iff₀ (pow_pos hL_pos 2) hL_pos]
          have h1' : Real.log L * L ≤ L ^ 2 := by nlinarith only [hlog_le, hL_pos]
          have h2' := mul_le_mul_of_nonneg_left h1' (by linarith : 0 ≤ 2 + c)
          linarith [show (2 + c) * (Real.log L * L) = (2 + c) * Real.log L * L by ring]
        have : (2 + c) / L ≤ 1 / 32 := by rw [div_le_iff₀ hL_pos]; linarith
        linarith
      have ht2 : (|C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / L ^ 2 ≤ 1 / 32 := by
        have h1' : |C₀| / L ≤ 1 / 1000 := by
          have : |C₀| / L ≤ (|C₀| + |Real.log (2 / c)| + c + 20) / L :=
            div_le_div_of_nonneg_right (by linarith [abs_nonneg (Real.log (2 / c)), hc]) hL_pos.le
          linarith
        have h2' : (c / 2) * |Real.log (2 / c)| / L ^ 2 ≤ 1 / 1000 := by
          have ha : |Real.log (2 / c)| / L ≤ 1 / 1000 := by
            have : |Real.log (2 / c)| / L ≤ (|C₀| + |Real.log (2 / c)| + c + 20) / L :=
              div_le_div_of_nonneg_right (by linarith [abs_nonneg C₀, hc]) hL_pos.le
            linarith
          have hb : c / (2 * L) ≤ 1 / 2000 := by rw [div_le_iff₀ (by positivity)]; linarith
          have hrew : (c / 2) * |Real.log (2 / c)| / L ^ 2 = (c / (2 * L)) * (|Real.log (2 / c)| / L) := by ring
          rw [hrew]
          calc (c / (2 * L)) * (|Real.log (2 / c)| / L)
              ≤ (1 / 2000) * (1 / 1000) := mul_le_mul hb ha (by positivity) (by norm_num)
            _ ≤ 1 / 1000 := by norm_num
        have h3' : (4 * c ^ 2 + c) / L ^ 2 ≤ 1 / 100 := by
          rw [div_le_iff₀ (pow_pos hL_pos 2)]
          nlinarith only [hL_ge1, hc]
        have h4' : |C₀| / L ^ 2 ≤ |C₀| / L := div_le_div_of_nonneg_left (abs_nonneg C₀) hL_pos (by nlinarith only [hL1])
        have hsp : (|C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / L ^ 2
            = |C₀| / L ^ 2 + (c / 2) * |Real.log (2 / c)| / L ^ 2 + (4 * c ^ 2 + c) / L ^ 2 := by ring
        linarith
      have hsp : ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / L ^ 2
          = (2 + c) * Real.log L / L ^ 2 + (|C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / L ^ 2 := by ring
      linarith
    linarith
  have ha0_lo : (3 / 4 : ℝ) * A1 ≤ a0 := by
    have h1 : 3 / 4 ≤ a0 / A1 := by linarith [(abs_le.mp ha0_ratio_close).1]
    exact (le_div_iff₀ hA1_pos).mp h1
  have ha0_hi : a0 ≤ (5 / 4 : ℝ) * A1 := by
    have h1 : a0 / A1 ≤ 5 / 4 := by linarith [(abs_le.mp ha0_ratio_close).2]
    exact (div_le_iff₀ hA1_pos).mp h1
  have ha0_pos : 0 < a0 := by linarith [show (0 : ℝ) < (3 / 4 : ℝ) * A1 by positivity]
  have ha0_ge10 : 10 ≤ a0 := by
    have h1 : 1000 * c ≤ L := by linarith
    have h2 : 1000 ≤ (2 / c) * L ^ 2 := by
      have hlc : 1000 ≤ L / c := (le_div_iff₀ hc).mpr h1
      have hrew : (2 / c) * L ^ 2 = 2 * (L / c) * L := by ring
      rw [hrew]; nlinarith only [hlc, hL_ge1, hc]
    dsimp only [A1] at ha0_lo; linarith
  -- Bound `|Real.log (a0 / A1) + δ_a| ≤ 2 * |a0 / A1 - (1 - δ_a)| + 2 * δ_a^2`!
  -- Using `|log(1 + z) - z| ≤ z^2` for `|z| ≤ 1/2` (proved from `z - z^2 ≤ log(1 + z) ≤ z`)!
  have hlog_err : |L - Real.log a0 + 1 - q * (a0 - 1) / 2| ≤ ε_f * c / (10 * L) := by
    have hbr_eq : L - Real.log a0 + 1 - q * (a0 - 1) / 2 = -(Real.log (a0 / A1) + δ_a) := by
      have hq_a0 : q * (a0 - 1) / 2 = L - Real.log A1 + 1 + δ_a := by
        have ha0_u : a0 = (2 / q) * (L - Real.log A1 + 1 + δ_a) + 1 := by
          dsimp only [a0, alpha0Seq, alpha0OfLog, A1, δ_a, C₀, q, p]; ring
        rw [ha0_u]; field_simp [hq_pos.ne']; ring
      rw [hq_a0, Real.log_div ha0_pos.ne' hA1_pos.ne']; ring
    rw [hbr_eq, abs_neg]
    set z := a0 / A1 - 1
    have hz_abs : |z| ≤ 1 / 4 := ha0_ratio_close
    have hlog_z : |Real.log (1 + z) - z| ≤ 2 * z ^ 2 := by
      have hz_lo : -(1 / 4 : ℝ) ≤ z := (abs_le.mp hz_abs).1
      have hz_hi : z ≤ 1 / 4 := (abs_le.mp hz_abs).2
      have h1z_pos : 0 < 1 + z := by linarith
      rw [abs_le]; constructor
      · have h1 : Real.log ((1 + z)⁻¹) ≤ (1 + z)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1z_pos)
        rw [Real.log_inv] at h1
        have h2 : (1 + z)⁻¹ - 1 ≤ -z + 2 * z ^ 2 := by
          rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ h1z_pos]
          have hpoly : (-z + 2 * z ^ 2 + 1) * (1 + z) - 1 = z ^ 2 * (1 + 2 * z) := by ring
          have hnn : 0 ≤ z ^ 2 * (1 + 2 * z) := mul_nonneg (sq_nonneg z) (by linarith)
          linarith
        linarith
      · have h1 := Real.log_le_sub_one_of_pos h1z_pos
        nlinarith only [h1, sq_nonneg z]
    have h1z_eq : 1 + z = a0 / A1 := by dsimp only [z]; ring
    rw [h1z_eq] at hlog_z
    have htri : |Real.log (a0 / A1) + δ_a| ≤ |a0 / A1 - (1 - δ_a)| + 2 * z ^ 2 := by
      have h1 := abs_add_le (Real.log (a0 / A1) - z) (z + δ_a)
      have hrew1 : (Real.log (a0 / A1) - z) + (z + δ_a) = Real.log (a0 / A1) + δ_a := by ring
      have hrew2 : z + δ_a = a0 / A1 - (1 - δ_a) := by dsimp only [z]; ring
      rw [hrew1, hrew2] at h1; linarith
    have hterm_r : ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / L ^ 2
        ≤ ε_f * c / (30 * L) := by
      rw [div_le_div_iff₀ (pow_pos hL_pos 2) (by positivity)]
      have hll_c : (2 + c) * Real.log L * 30 ≤ (ε_f * c / 2) * L := by
        have h2 : Real.log L ≤ ε_f * L / 1000 := by linarith [(div_le_iff₀ hL_pos).mp hlogL_div]
        have hεL : 0 ≤ ε_f * L := by positivity
        nlinarith only [h2, hc1, hc4, hεL]
      have hconst_c : (|C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) * 30 ≤ (ε_f * c / 2) * L := by
        have h1 : 2000 * (|C₀| + |Real.log (2 / c)| + c + 20) ≤ ε_f * L := by linarith [(div_le_iff₀ hεf0).mp hL_ε]
        have h4c2 : 4 * c ^ 2 + c ≤ 17 * c := by nlinarith only [hc1, hc4]
        have hsum_le : |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c
            ≤ 17 * (|C₀| + |Real.log (2 / c)| + c + 20) := by
          nlinarith only [h4c2, hc1, hc4, abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
        have hεL : 0 ≤ ε_f * L := by positivity
        have h3 : (|C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) * 30 ≤ (ε_f / 2) * L := by
          have : (|C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) * 30
              ≤ 510 * (|C₀| + |Real.log (2 / c)| + c + 20) := by linarith
          have h1000 : 510 * (|C₀| + |Real.log (2 / c)| + c + 20) ≤ (ε_f * L) / 2 := by
            have hnn : 0 ≤ |C₀| + |Real.log (2 / c)| + c + 20 := by
              linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
            linarith
          linarith [show (ε_f / 2) * L = (ε_f * L) / 2 by ring]
        nlinarith only [h3, hc1, hεL, show (ε_f * c / 2) * L = c * ((ε_f / 2) * L) by ring]
      have hsum : ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) * 30 ≤ ε_f * c * L := by
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsum hL_pos.le
      linarith [show ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) * (30 * L)
          = ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) * 30 * L by ring,
        show ε_f * c * L ^ 2 = ε_f * c * L * L by ring]
    have hz_sq_le : 2 * z ^ 2 ≤ ε_f * c / (15 * L) := by
      have htri_z : |z| ≤ |δ_a| + |a0 / A1 - (1 - δ_a)| := by
        have h1 := abs_add_le (-δ_a) (a0 / A1 - (1 - δ_a))
        rw [abs_neg] at h1
        have hrew : -δ_a + (a0 / A1 - (1 - δ_a)) = z := by dsimp only [z]; ring
        rwa [hrew] at h1
      have hz2 : 2 * z ^ 2 ≤ 4 * δ_a ^ 2 + 4 * (a0 / A1 - (1 - δ_a)) ^ 2 := by
        rw [← sq_abs z]
        have h1 := pow_le_pow_left₀ (abs_nonneg z) htri_z 2
        have h2 : (|δ_a| + |a0 / A1 - (1 - δ_a)|) ^ 2 ≤ 2 * |δ_a| ^ 2 + 2 * |a0 / A1 - (1 - δ_a)| ^ 2 := by
          nlinarith [sq_nonneg (|δ_a| - |a0 / A1 - (1 - δ_a)|)]
        rw [sq_abs, sq_abs] at h2; linarith
      have hδ2 : 4 * δ_a ^ 2 ≤ ε_f * c / (30 * L) := by
        have hδ_le : |δ_a| ≤ (2 * Real.log L + |C₀|) / L := by
          dsimp only [δ_a]; rw [abs_div, abs_of_pos hL_pos]
          refine div_le_div_of_nonneg_right ?_ hL_pos.le
          calc |2 * Real.log L + C₀| ≤ |2 * Real.log L| + |C₀| := abs_add_le _ _
            _ = 2 * Real.log L + |C₀| := by rw [abs_of_nonneg (by positivity)]
        have hsq : δ_a ^ 2 ≤ (8 * (Real.log L) ^ 2 + 2 * C₀ ^ 2) / L ^ 2 := by
          rw [← sq_abs δ_a]
          have h1 := pow_le_pow_left₀ (abs_nonneg δ_a) hδ_le 2
          rw [div_pow] at h1
          have h2 : (2 * Real.log L + |C₀|) ^ 2 ≤ 8 * (Real.log L) ^ 2 + 2 * C₀ ^ 2 := by
            have hsq0 := sq_nonneg (2 * Real.log L - |C₀|)
            have habs : |C₀| ^ 2 = C₀ ^ 2 := sq_abs C₀
            nlinarith only [hsq0, habs]
          exact le_trans h1 (div_le_div_of_nonneg_right h2 (pow_nonneg hL_pos.le 2))
        have hpart1 : 32 * (Real.log L) ^ 2 / L ^ 2 ≤ ε_f * c / (60 * L) := by
          rw [div_le_div_iff₀ (pow_pos hL_pos 2) (by positivity)]
          have h1 : (Real.log L) ^ 2 ≤ ε_f * L / 4000 := by linarith [(div_le_iff₀ hL_pos).mp hll2_lt.le]
          have hεL : 0 ≤ ε_f * L := by positivity
          have h2 : 32 * (Real.log L) ^ 2 * 60 ≤ ε_f * c * L := by nlinarith only [h1, hc1, hεL]
          nlinarith only [h2, hL_pos]
        have hpart2 : 8 * C₀ ^ 2 / L ^ 2 ≤ ε_f * c / (60 * L) := by
          have hC0_bd : |C₀| ≤ 5 := by
            have hlog2c : |Real.log (2 / c)| ≤ 2 := by
              rw [abs_le]; constructor
              · have h1 : Real.exp (-2) ≤ 2 / c := by
                  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 2) hc]
                  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
                    have h1' : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                    have h2' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1' 2
                    rw [← Real.exp_natCast_mul] at h2'; norm_num at h2'; linarith
                  nlinarith only [he2, hc4]
                have hl := Real.log_le_log (Real.exp_pos (-2)) h1
                rwa [Real.log_exp] at hl
              · have h1 : 2 / c ≤ Real.exp 2 := by
                  have h1' : 2 / c ≤ 2 := (div_le_iff₀ hc).mpr (by linarith)
                  have h2' : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
                  linarith
                have hl := Real.log_le_log (by positivity) h1
                rwa [Real.log_exp] at hl
            dsimp only [C₀]
            have h1' := abs_add_le (Real.log (2 / c) - 1) (c / 2)
            have h2' := abs_sub (Real.log (2 / c)) 1
            rw [abs_of_pos (by positivity : 0 < c / 2)] at h1'
            rw [abs_of_pos one_pos] at h2'
            linarith
          have hC0_sq : C₀ ^ 2 ≤ 25 := by rw [← sq_abs C₀]; nlinarith only [hC0_bd, abs_nonneg C₀]
          rw [div_le_div_iff₀ (pow_pos hL_pos 2) (by positivity)]
          have hL_ge : 20000 / ε_f ≤ L := by
            have h1 : 20 ≤ |C₀| + |Real.log (2 / c)| + c + 20 := by linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc]
            have h2 : 20000 / ε_f ≤ 2000 * (|C₀| + |Real.log (2 / c)| + c + 20) / ε_f :=
              div_le_div_of_nonneg_right (by linarith) hεf0.le
            linarith
          have hL_mul : 20000 ≤ ε_f * L := by linarith [(div_le_iff₀ hεf0).mp hL_ge]
          have h2' : 8 * C₀ ^ 2 * 60 ≤ 20000 := by linarith
          have h2 : 8 * C₀ ^ 2 * 60 ≤ ε_f * c * L := by nlinarith only [h2', hL_mul, hc1]
          nlinarith only [h2, hL_pos]
        have hrew : 4 * ((8 * (Real.log L) ^ 2 + 2 * C₀ ^ 2) / L ^ 2)
            = 32 * (Real.log L) ^ 2 / L ^ 2 + 8 * C₀ ^ 2 / L ^ 2 := by ring
        have hmul4 : 4 * δ_a ^ 2 ≤ 4 * ((8 * (Real.log L) ^ 2 + 2 * C₀ ^ 2) / L ^ 2) := by linarith
        have hfrac60 : ε_f * c / (60 * L) + ε_f * c / (60 * L) = ε_f * c / (30 * L) := by ring
        linarith
      have hr2 : 4 * (a0 / A1 - (1 - δ_a)) ^ 2 ≤ ε_f * c / (30 * L) := by
        rw [← sq_abs (a0 / A1 - (1 - δ_a))]
        have h1 := le_trans hratio_a0 hterm_r
        have h2 : ε_f * c / (30 * L) ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [hεf_le, hc4, hL_ge1, hεf0, hc]
        have h3 : |a0 / A1 - (1 - δ_a)| ^ 2 ≤ (1 / 4) * |a0 / A1 - (1 - δ_a)| := by
          nlinarith only [h1, h2, abs_nonneg (a0 / A1 - (1 - δ_a))]
        linarith
      have hfrac30 : ε_f * c / (30 * L) + ε_f * c / (30 * L) = ε_f * c / (15 * L) := by ring
      linarith
    have hfrac10 : ε_f * c / (30 * L) + ε_f * c / (15 * L) = ε_f * c / (10 * L) := by ring
    linarith [htri, hratio_a0, hterm_r, hz_sq_le, hfrac10]
  -- Now evaluate `log E_{G(n, p)}[I_a]` for `a := Nat.floor a0` and `a + 1`!
  set a : ℕ := Nat.floor a0
  have ha_ge10 : 10 ≤ a := by
    have hfl := Nat.lt_floor_add_one a0
    have hR : (9 : ℝ) < (a : ℝ) := by linarith
    have hnat : 9 < a := by exact_mod_cast hR
    omega
  have ha_eq_int : (⌊a0⌋ : ℤ) = (a : ℤ) := Int.floor_eq_iff.mpr ⟨by
    exact_mod_cast Nat.floor_le ha0_pos.le, by exact_mod_cast Nat.lt_floor_add_one a0⟩
  have hfract_eq : Int.fract a0 = a0 - (a : ℝ) := by unfold Int.fract; rw [ha_eq_int]; simp
  set f : ℝ := a0 - (a : ℝ)
  have hf_lo : u ≤ f := by rwa [← hfract_eq]
  have hf_hi : f ≤ v := by rwa [← hfract_eq]
  -- Check `a + 1 ≤ n` and `(a + 1)^2 / n ≤ ε_f * L / 10`!
  have ha_hi : (a : ℝ) ≤ (5 / 4 : ℝ) * A1 := le_trans (Nat.floor_le ha0_pos.le) ha0_hi
  have hlog4_lt : L ^ 4 / (n : ℝ) < c ^ 2 / 1000 := by
    have hnn : 0 ≤ L ^ 4 / (n : ℝ) := by positivity
    rw [Real.rpow_one, Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlog4
    exact hlog4
  have ha1_sq_div_n : ((a + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 10 := by
    have ha1_le : ((a + 1 : ℕ) : ℝ) ≤ (3 / c) * L ^ 2 := by
      push_cast; dsimp only [A1] at ha_hi
      have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * ((1 / c) * L ^ 2) := by
        have hlc : 1000 ≤ L / c := (le_div_iff₀ hc).mpr (by linarith)
        have hrew : (1 / c) * L ^ 2 = (L / c) * L := by ring
        rw [hrew]; nlinarith only [hlc, hL_ge1, hc]
      have hsum : (5 / 4 : ℝ) * ((2 / c) * L ^ 2) + (1 / 2 : ℝ) * ((1 / c) * L ^ 2) = (3 / c) * L ^ 2 := by ring
      linarith
    have hsq : ((a + 1 : ℕ) : ℝ) ^ 2 ≤ (9 / c ^ 2) * L ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) ha1_le 2
      have h2 : ((3 / c) * L ^ 2) ^ 2 = (9 / c ^ 2) * L ^ 4 := by ring
      linarith
    calc ((a + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)
        ≤ (9 / c ^ 2) * (L ^ 4 / (n : ℝ)) := by
          have := div_le_div_of_nonneg_right hsq hn_pos.le; linarith [show (9 / c ^ 2) * L ^ 4 / (n : ℝ) = (9 / c ^ 2) * (L ^ 4 / (n : ℝ)) by ring]
      _ ≤ (9 / c ^ 2) * (c ^ 2 / 1000) := mul_le_mul_of_nonneg_left hlog4_lt.le (by positivity)
      _ = 9 / 1000 := by field_simp [hc.ne']
      _ ≤ 1 / 10 := by norm_num
  have ha1_le_n : a + 1 ≤ n := by
    have h1 : ((a + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) / 10 := by linarith [(div_le_iff₀ hn_pos).mp ha1_sq_div_n]
    have h2 : ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a + 1 by omega)
      nlinarith only [h1, this]
    exact_mod_cast h2
  -- General bracket formula for `b ∈ {a, a + 1}`:
  -- `b * (L - log b + 1 - q * (b - 1) / 2) - log (2 * b) - 2 * b^2 / n ≤ log E[I_b] ≤ b * (L - log b + 1 - q * (b - 1) / 2)`!
  have hlog_EI_bounds : ∀ b : ℕ, 10 ≤ b → b ≤ a + 1 →
      (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) - Real.log (4 * (b : ℝ)) - 2 * (b : ℝ) ^ 2 / (n : ℝ)
        ≤ Real.log (gnpExp n p (fun G => (indepSetCount G b : ℝ)))
      ∧ Real.log (gnpExp n p (fun G => (indepSetCount G b : ℝ)))
        ≤ (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) := by
    intro b hb10 hb_le
    have hb_le_n : b ≤ n := le_trans hb_le ha1_le_n
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [gnpExp_indepSetCount]
    have hch_pos : (0 : ℝ) < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hb_le_n)
    rw [Real.log_mul hch_pos.ne' (pow_pos (by linarith : 0 < 1 - p) _).ne', Real.log_pow]
    have hlog_1p : ((b.choose 2 : ℕ) : ℝ) * Real.log (1 - p) = -q * (b : ℝ) * ((b : ℝ) - 1) / 2 := by
      rw [choose_two_cast]; dsimp only [q]; ring
    rw [hlog_1p]
    constructor
    · -- Lower bound on `log C(n, b)`: `C(n, b) ≥ (n - b)^b / b! ≥ n^b * (1 - b / n)^b / (e * b * (b / e)^b)`
      have hch_lb : ((n - b : ℕ) : ℝ) ^ b / (b.factorial : ℝ) ≤ (n.choose b : ℝ) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos b))]
        have hnat : (n - b) ^ b ≤ n.choose b * b.factorial := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          clear hch_pos hlog_1p hb_le hb_le_n hb_pos
          induction b with
          | zero => simp
          | succ m _ =>
            -- Direct: `(n - m)^m ≤ n.descFactorial m` for all `m`!
            -- Wait: let's prove `∀ k, (n - k)^k ≤ n.descFactorial k` cleanly by induction on `k`!
            have hgen : ∀ r : ℕ, ∀ M : ℕ, (M - r) ^ r ≤ M.descFactorial r := by
              intro r
              induction r with
              | zero => intro M; simp
              | succ r ihr =>
                intro M
                rw [Nat.descFactorial_succ, pow_succ]
                have h1 : (M - (r + 1)) ^ r ≤ (M - r) ^ r := Nat.pow_le_pow_left (by omega) r
                have h2 : M - (r + 1) ≤ M - r := by omega
                have h3 : (M - (r + 1)) ^ r * (M - (r + 1)) ≤ M.descFactorial r * (M - r) :=
                  Nat.mul_le_mul (le_trans h1 (ihr M)) h2
                linarith
            exact hgen (m + 1) n
        exact_mod_cast hnat
      have hfac_ub : (b.factorial : ℝ) ≤ Real.exp 1 * (b : ℝ) * ((b : ℝ) / Real.exp 1) ^ b :=
        factorial_le_e_mul_pow_div_e (by omega)
      have hbn_le : (b : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        have h1 : (b : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 10 :=
          le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hb_pos.le (by exact_mod_cast hb_le) 2) hn_pos.le) ha1_sq_div_n
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
        have h2 : (b : ℝ) / (n : ℝ) ≤ (b : ℝ) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by nlinarith only [hb1]) hn_pos.le
        linarith
      have hnm_pos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := by
        rw [Nat.cast_sub hb_le_n]; have := (div_le_iff₀ hn_pos).mp hbn_le; linarith
      have hl1 := Real.log_le_log (div_pos (pow_pos hnm_pos b) (Nat.cast_pos.mpr (Nat.factorial_pos b))) hch_lb
      rw [Real.log_div (pow_pos hnm_pos b).ne' (Nat.cast_pos.mpr (Nat.factorial_pos b)).ne', Real.log_pow] at hl1
      have hlog_nm : Real.log ((n - b : ℕ) : ℝ) ≥ L - 2 * (b : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub hb_le_n, show (n : ℝ) - (b : ℝ) = (n : ℝ) * (1 - (b : ℝ) / (n : ℝ)) by field_simp [hn_pos.ne']]
        rw [Real.log_mul hn_pos.ne' (by linarith)]
        have h1mb : -(2 * (b : ℝ) / (n : ℝ)) ≤ Real.log (1 - (b : ℝ) / (n : ℝ)) := by
          have hbn0 : 0 ≤ (b : ℝ) / (n : ℝ) := div_nonneg hb_pos.le hn_pos.le
          have := le_log_one_sub_quad hbn0 hbn_le
          have h2 : ((b : ℝ) / (n : ℝ)) ^ 2 ≤ (b : ℝ) / (n : ℝ) := by nlinarith only [hbn_le, hbn0]
          have hrew : -(2 * (b : ℝ) / (n : ℝ)) = -((b : ℝ) / (n : ℝ)) - ((b : ℝ) / (n : ℝ)) := by ring
          linarith
        dsimp only [L]; linarith
      have hlog_fac : Real.log (b.factorial : ℝ) ≤ Real.log (4 * (b : ℝ)) + (b : ℝ) * (Real.log (b : ℝ) - 1) := by
        have hl := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos b)) hfac_ub
        rw [Real.log_mul (by positivity) (pow_pos (by positivity) b).ne', Real.log_pow,
          Real.log_div hb_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hl
        have he4 : Real.log (Real.exp 1 * (b : ℝ)) ≤ Real.log (4 * (b : ℝ)) :=
          Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) hb_pos.le)
        linarith
      have hmul_nm := mul_le_mul_of_nonneg_left hlog_nm hb_pos.le
      have hrew : (b : ℝ) * (L - 2 * (b : ℝ) / (n : ℝ)) = (b : ℝ) * L - 2 * (b : ℝ) ^ 2 / (n : ℝ) := by ring
      linarith
    · -- Upper bound on `log C(n, b)`: `C(n, b) ≤ n^b / b! ≤ (e * n / b)^b`!
      have hch_ub := choose_le_pow_div_factorial n b
      have hst := Stirling.le_factorial_stirling b
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (b : ℝ)) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]
        have h1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
        nlinarith only [Real.pi_gt_three, h1]
      have hfac_ge : ((b : ℝ) / Real.exp 1) ^ b ≤ (b.factorial : ℝ) := by
        have hnn : 0 ≤ ((b : ℝ) / Real.exp 1) ^ b := by positivity
        linarith [mul_le_mul_of_nonneg_right hsq1 hnn]
      have hlog_fac : (b : ℝ) * Real.log (b : ℝ) - (b : ℝ) ≤ Real.log (b.factorial : ℝ) := by
        have hl := Real.log_le_log (by positivity) hfac_ge
        rw [Real.log_pow, Real.log_div hb_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hl
        linarith
      have hl := Real.log_le_log hch_pos hch_ub
      rw [Real.log_div (pow_pos hn_pos b).ne' (Nat.cast_pos.mpr (Nat.factorial_pos b)).ne', Real.log_pow] at hl
      dsimp only [L]; nlinarith only [hl, hlog_fac]
  -- Evaluate bracket at `a = a0 - f` and `a + 1 = a0 + (1 - f)`!
  -- `a * (L - log a + 1 - q * (a - 1) / 2) = a * (q * f / 2 + log (a0 / a) + err_a0) = f * L + O(ε_f * L)`!
  have hqa0_close : |q * a0 / 2 - L| ≤ ε_f * L / 4 := by
    have hq_a0 : q * (a0 - 1) / 2 = L - Real.log A1 + 1 + δ_a := by
      have ha0_u : a0 = (2 / q) * (L - Real.log A1 + 1 + δ_a) + 1 := by
        dsimp only [a0, alpha0Seq, alpha0OfLog, A1, δ_a, C₀, q, p]; ring
      rw [ha0_u]; field_simp [hq_pos.ne']; ring
    have hrew : q * a0 / 2 - L = q / 2 - Real.log A1 + 1 + δ_a := by linarith
    rw [hrew]
    have hlogA1 : Real.log A1 = Real.log (2 / c) + 2 * Real.log L := by
      dsimp only [A1]; rw [Real.log_mul (by positivity) (pow_pos hL_pos 2).ne', Real.log_pow]; push_cast; ring
    rw [hlogA1]
    have htr : |q / 2 - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a|
        ≤ q / 2 + |Real.log (2 / c)| + 2 * Real.log L + 1 + |δ_a| := by
      have h1 := abs_add_le (q / 2 - (Real.log (2 / c) + 2 * Real.log L) + 1) δ_a
      have h2 := abs_add_le (q / 2 - (Real.log (2 / c) + 2 * Real.log L)) 1
      have h3 := abs_sub (q / 2) (Real.log (2 / c) + 2 * Real.log L)
      have h4 := abs_add_le (Real.log (2 / c)) (2 * Real.log L)
      rw [abs_of_pos one_pos] at h2
      rw [abs_of_pos (by positivity : 0 < q / 2)] at h3
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * Real.log L)] at h4
      linarith
    have hq_le1 : q / 2 ≤ 1 := by nlinarith only [hq_hi, hp_pos, hp_sm]
    have h1 : |Real.log (2 / c)| + 2 ≤ ε_f * L / 100 := by
      have h0 : |C₀| + |Real.log (2 / c)| + c + 20 ≤ ε_f * L / 1000 := by linarith [(div_le_iff₀ hL_pos).mp hC0_L]
      have hεL : 0 ≤ ε_f * L := by positivity
      linarith [abs_nonneg C₀]
    have h2 : 2 * Real.log L ≤ ε_f * L / 100 := by
      have h0 : Real.log L ≤ ε_f * L / 1000 := by linarith [(div_le_iff₀ hL_pos).mp hlogL_div]
      have hεL : 0 ≤ ε_f * L := by positivity
      linarith
    have h3 : |δ_a| ≤ ε_f * L / 100 := by nlinarith only [hδa_abs, hL_ge1, hεf0, hc]
    linarith
  have hEI_a_ge1 : 1 ≤ gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
    have hlo := (hlog_EI_bounds a ha_ge10 (by omega)).1
    have hlog_pos_EI : 0 ≤ Real.log (gnpExp n p (fun G => (indepSetCount G a : ℝ))) := by
      have hlog_ge : Real.log (a : ℝ) ≤ Real.log a0 := Real.log_le_log (by positivity) (Nat.floor_le ha0_pos.le)
      have hbr_ge : q * f / 2 - ε_f * c / (10 * L) ≤ L - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2 := by
        have h1 : -(ε_f * c / (10 * L)) ≤ L - Real.log a0 + 1 - q * (a0 - 1) / 2 := (abs_le.mp hlog_err).1
        have h2 : q * (a0 - 1) / 2 - q * ((a : ℝ) - 1) / 2 = q * f / 2 := by dsimp only [f]; ring
        linarith
      have ha_mul := mul_le_mul_of_nonneg_left hbr_ge (Nat.cast_nonneg a)
      have ha_qf : (u - ε_f) * L ≤ (a : ℝ) * (q * f / 2) := by
        have ha_ge_a0 : a0 - 1 ≤ (a : ℝ) := by linarith [Nat.lt_floor_add_one a0]
        have hqa_ge : (1 - ε_f / 2) * L ≤ (a : ℝ) * q / 2 := by
          have h1 : (1 - ε_f / 4) * L ≤ q * a0 / 2 := by linarith [(abs_le.mp hqa0_close).1]
          have h2 : q / 2 ≤ ε_f * L / 4 := by
            have h0 : |C₀| + |Real.log (2 / c)| + c + 20 ≤ ε_f * L / 1000 := by linarith [(div_le_iff₀ hL_pos).mp hC0_L]
            have hq2 : q / 2 ≤ 1 := by nlinarith only [hq_hi, hp_pos, hp_sm]
            linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
          have h3 : (a : ℝ) * q / 2 ≥ q * a0 / 2 - q / 2 := by nlinarith only [ha_ge_a0, hq_pos]
          linarith
        have hmul := mul_le_mul hqa_ge hf_lo hu0.le (by positivity)
        have hrew : (a : ℝ) * q / 2 * f = (a : ℝ) * (q * f / 2) := by ring
        have hu1 : u ≤ 1 := by linarith
        have hεL : 0 ≤ ε_f * L := by positivity
        nlinarith only [hmul, hrew, hu1, hεL]
      have ha_err : (a : ℝ) * (ε_f * c / (10 * L)) ≤ ε_f * L / 2 := by
        have h1 := mul_le_mul_of_nonneg_right ha_hi (by positivity : 0 ≤ ε_f * c / (10 * L))
        have hcan : (5 / 4 : ℝ) * A1 * (ε_f * c / (10 * L)) = (1 / 4 : ℝ) * (ε_f * L) := by
          dsimp only [A1]; field_simp [hc.ne', hL_pos.ne']; ring
        have hεL : 0 ≤ ε_f * L := by positivity
        linarith
      have hlog4a : Real.log (4 * (a : ℝ)) ≤ ε_f * L / 4 := by
        have h1 : 4 * (a : ℝ) ≤ 10 * L ^ 2 := by
          have h2c : 2 / c ≤ 2 := (div_le_iff₀ hc).mpr (by linarith)
          have hA1_le : A1 ≤ 2 * L ^ 2 := by dsimp only [A1]; nlinarith only [h2c, pow_pos hL_pos 2]
          linarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) (pow_pos hL_pos 2).ne', Real.log_pow] at h2
        have hlog10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
        have h3 : 10 ≤ ε_f * L / 100 := by
          have h0 : |C₀| + |Real.log (2 / c)| + c + 20 ≤ ε_f * L / 1000 := by linarith [(div_le_iff₀ hL_pos).mp hC0_L]
          linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
        have h4 : 2 * Real.log L ≤ ε_f * L / 100 := by
          have h0 : Real.log L ≤ ε_f * L / 1000 := by linarith [(div_le_iff₀ hL_pos).mp hlogL_div]
          have hεL : 0 ≤ ε_f * L := by positivity
          linarith
        push_cast at h2; linarith
      have ha2_n : 2 * (a : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
        have h1 := le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg a)
          (by exact_mod_cast (show a ≤ a + 1 by omega)) 2) hn_pos.le) ha1_sq_div_n
        have hrew : 2 * (a : ℝ) ^ 2 / (n : ℝ) = 2 * ((a : ℝ) ^ 2 / (n : ℝ)) := by ring
        linarith
      have h1_le : 1 ≤ ε_f * L / 4 := by
        have h0 : |C₀| + |Real.log (2 / c)| + c + 20 ≤ ε_f * L / 1000 := by linarith [(div_le_iff₀ hL_pos).mp hC0_L]
        linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
      have hε_u : 3 * ε_f ≤ u := by
        have : ε_f ≤ u / 4 := le_trans (min_le_left _ _) (min_le_left _ _); linarith
      nlinarith only [hlo, ha_mul, ha_qf, ha_err, hlog4a, ha2_n, h1_le, hε_u, hL_pos]
    have hEI_pos : 0 < gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
      rw [gnpExp_indepSetCount]
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos (by linarith) _)
    rw [← Real.exp_log hEI_pos]
    exact Real.one_le_exp hlog_pos_EI
  have hEI_a1_lt : gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ)) < (omegaSeq c n)⁻¹ := by
    have hhi := (hlog_EI_bounds (a + 1) (by omega) le_rfl).2
    have hlog_le : Real.log a0 ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
      Real.log_le_log ha0_pos (by push_cast; exact (Nat.lt_floor_add_one a0).le)
    have hbr_le : L - Real.log ((a + 1 : ℕ) : ℝ) + 1 - q * (((a + 1 : ℕ) : ℝ) - 1) / 2
        ≤ -q * (1 - f) / 2 + ε_f * c / (10 * L) := by
      have h1 : L - Real.log a0 + 1 - q * (a0 - 1) / 2 ≤ ε_f * c / (10 * L) := (abs_le.mp hlog_err).2
      have h2 : q * (((a + 1 : ℕ) : ℝ) - 1) / 2 - q * (a0 - 1) / 2 = q * (1 - f) / 2 := by
        dsimp only [f]; push_cast; ring
      linarith
    have ha1_mul := mul_le_mul_of_nonneg_left hbr_le (Nat.cast_nonneg (a + 1))
    have ha1_qf : ((1 - v) - ε_f) * L ≤ ((a + 1 : ℕ) : ℝ) * (q * (1 - f) / 2) := by
      have ha1_ge_a0 : a0 ≤ ((a + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one a0).le
      have hqa1_ge : (1 - ε_f / 2) * L ≤ ((a + 1 : ℕ) : ℝ) * q / 2 := by
        have h1 : (1 - ε_f / 4) * L ≤ q * a0 / 2 := by linarith [(abs_le.mp hqa0_close).1]
        have h2 : q * a0 / 2 ≤ ((a + 1 : ℕ) : ℝ) * q / 2 := by nlinarith only [ha1_ge_a0, hq_pos]
        have hεL : 0 ≤ ε_f * L := by positivity
        linarith
      have hmul := mul_le_mul hqa1_ge (show 1 - v ≤ 1 - f by linarith) (by linarith) (by positivity)
      have hrew : ((a + 1 : ℕ) : ℝ) * q / 2 * (1 - f) = ((a + 1 : ℕ) : ℝ) * (q * (1 - f) / 2) := by ring
      have h1v_le1 : 1 - v ≤ 1 := by linarith
      have hεL : 0 ≤ ε_f * L := by positivity
      nlinarith only [hmul, hrew, h1v_le1, hεL]
    have ha1_err : ((a + 1 : ℕ) : ℝ) * (ε_f * c / (10 * L)) ≤ ε_f * L / 2 := by
      have ha1_hi : ((a + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A1 := by
        push_cast; dsimp only [A1] at ha_hi ⊢
        have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * ((2 / c) * L ^ 2) := by
          have hlc : 1000 ≤ L / c := (le_div_iff₀ hc).mpr (by linarith)
          have hrew : (2 / c) * L ^ 2 = 2 * (L / c) * L := by ring
          rw [hrew]; nlinarith only [hlc, hL_ge1, hc]
        linarith
      have h1 := mul_le_mul_of_nonneg_right ha1_hi (by positivity : 0 ≤ ε_f * c / (10 * L))
      have hcan : (3 / 2 : ℝ) * A1 * (ε_f * c / (10 * L)) = (3 / 10 : ℝ) * (ε_f * L) := by
        dsimp only [A1]; field_simp [hc.ne', hL_pos.ne']
      have hεL : 0 ≤ ε_f * L := by positivity
      linarith
    have hlog_neg : Real.log (gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ))) ≤ -((1 - v) / 2) * L := by
      have hε_1v : 4 * ε_f ≤ 1 - v := by
        have : ε_f ≤ (1 - v) / 4 := le_trans (min_le_left _ _) (min_le_right _ _); linarith
      have hrew : ((a + 1 : ℕ) : ℝ) * (-q * (1 - f) / 2 + ε_f * c / (10 * L))
          = -(((a + 1 : ℕ) : ℝ) * (q * (1 - f) / 2)) + ((a + 1 : ℕ) : ℝ) * (ε_f * c / (10 * L)) := by ring
      have hrew2 : -(((1 - v) - ε_f) * L) + ε_f * L / 2 + ((1 - v) / 2) * L
          = -(((1 - v) / 2 - (3 / 2 : ℝ) * ε_f) * L) := by ring
      have hpos : 0 ≤ ((1 - v) / 2 - (3 / 2 : ℝ) * ε_f) * L :=
        mul_nonneg (by linarith) hL_pos.le
      linarith [hhi, ha1_mul, hrew, ha1_qf, ha1_err, hrew2, hpos]
    have hω_le : omegaSeq c n ≤ Real.log L := by
      unfold omegaSeq; exact min_le_left _ _
    have hlogω_lt : Real.log (omegaSeq c n) < ((1 - v) / 2) * L := by
      have h1 : Real.log (omegaSeq c n) ≤ Real.log (Real.log L) := Real.log_le_log (by linarith) hω_le
      have h2 : Real.log (Real.log L) ≤ Real.log L := by linarith [Real.log_le_sub_one_of_pos hlogL_pos]
      have h3 : Real.log L ≤ ε_f * L / 1000 := by linarith [(div_le_iff₀ hL_pos).mp hlogL_div]
      have hε_1v : 4 * ε_f ≤ 1 - v := by
        have : ε_f ≤ (1 - v) / 4 := le_trans (min_le_left _ _) (min_le_right _ _); linarith
      nlinarith only [h1, h2, h3, hε_1v, hL_pos, hεf0]
    have hEI1_pos : 0 < gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ)) := by
      rw [gnpExp_indepSetCount]
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ha1_le_n)) (pow_pos (by linarith) _)
    rw [← Real.exp_log hEI1_pos, ← Real.exp_log (inv_pos.mpr (by linarith : 0 < omegaSeq c n)), Real.log_inv]
    exact Real.exp_lt_exp.mpr (by linarith)
  -- Deduce `alphaPlus c n = a`!
  -- Wait: `alphaPlus c n` is the MAXIMUM `b` with `E[I_b] ≥ (omegaSeq c n)⁻¹`!
  -- Let's check: by `hspec`, `E[I_{alphaPlus c n}] ≥ ω⁻¹` and `E[I_{alphaPlus c n + 1}] < ω⁻¹`,
  -- AND `E[I_b]` is strictly decreasing for `b ≥ a` (since `E[I_{b + 1}] / E[I_b] = ((n - b) / (b + 1)) * (1 - p)^b < 1` for `b ≥ a`)!
  have hdec_I : ∀ b : ℕ, a ≤ b → b + 1 ≤ n →
      gnpExp n p (fun G => (indepSetCount G (b + 1) : ℝ))
        ≤ gnpExp n p (fun G => (indepSetCount G b : ℝ)) := by
    intro b hab hbn
    rw [gnpExp_indepSetCount, gnpExp_indepSetCount]
    have hch_step : (n.choose (b + 1) : ℝ) = ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (n.choose b : ℝ) := by
      have hnat := Nat.choose_succ_right_eq n b
      have hR : ((n.choose (b + 1) : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) = ((n.choose b : ℕ) : ℝ) * ((n - b : ℕ) : ℝ) := by
        exact_mod_cast (by linarith : n.choose (b + 1) * (b + 1) = n.choose b * (n - b))
      field_simp [show ((b + 1 : ℕ) : ℝ) ≠ 0 by positivity]; linarith
    have hpow_step : (1 - p) ^ ((b + 1).choose 2) = (1 - p) ^ b * (1 - p) ^ (b.choose 2) := by
      have hch : (b + 1).choose 2 = b + b.choose 2 := by
        simpa [Nat.choose_one_right] using Nat.choose_succ_succ b 1
      rw [hch, pow_add]
    rw [hch_step, hpow_step]
    have hfac_le1 : ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b ≤ 1 := by
      have h1 : ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ b + 1 by omega)
        have hnb : ((n - b : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n b
        nlinarith only [hnb, this]
      have h2 : (1 - p) ^ b ≤ Real.exp (-q * (a : ℝ)) := by
        have h1p_e : (1 - p) ^ b = Real.exp (-q * (b : ℝ)) := by
          rw [← Real.exp_log (pow_pos (by linarith : 0 < 1 - p) b), Real.log_pow]; congr 1; dsimp only [q]; ring
        rw [h1p_e]; exact Real.exp_le_exp.mpr (by nlinarith only [hq_pos, show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab])
      have h3 : L ≤ q * (a : ℝ) := by
        have hqa_ge : (1 - ε_f / 2) * L ≤ (a : ℝ) * q / 2 := by
          have ha_ge_a0 : a0 - 1 ≤ (a : ℝ) := by linarith [Nat.lt_floor_add_one a0]
          have h1' : (1 - ε_f / 4) * L ≤ q * a0 / 2 := by linarith [(abs_le.mp hqa0_close).1]
          have h2' : q / 2 ≤ ε_f * L / 4 := by
            have h0 : |C₀| + |Real.log (2 / c)| + c + 20 ≤ ε_f * L / 1000 := by linarith [(div_le_iff₀ hL_pos).mp hC0_L]
            have hq2 : q / 2 ≤ 1 := by nlinarith only [hq_hi, hp_pos, hp_sm]
            linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
          nlinarith only [ha_ge_a0, hq_pos, h1', h2']
        nlinarith only [hqa_ge, hεf_le, hL_pos]
      have h4 : Real.exp (-q * (a : ℝ)) ≤ 1 / (n : ℝ) := by
        calc Real.exp (-q * (a : ℝ)) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
      calc ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b
          ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul h1 (le_trans h2 h4) (pow_nonneg (by linarith) _) hn_pos.le
        _ = 1 := by field_simp [hn_pos.ne']
    have hnn : 0 ≤ (n.choose b : ℝ) * (1 - p) ^ (b.choose 2) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    calc ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (n.choose b : ℝ) * ((1 - p) ^ b * (1 - p) ^ (b.choose 2))
        = (((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b) * ((n.choose b : ℝ) * (1 - p) ^ (b.choose 2)) := by ring
      _ ≤ 1 * ((n.choose b : ℝ) * (1 - p) ^ (b.choose 2)) := mul_le_mul_of_nonneg_right hfac_le1 hnn
      _ = (n.choose b : ℝ) * (1 - p) ^ (b.choose 2) := one_mul _
  have hdec_chain : ∀ b₁ b₂ : ℕ, a ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ n →
      gnpExp n p (fun G => (indepSetCount G b₂ : ℝ))
        ≤ gnpExp n p (fun G => (indepSetCount G b₁ : ℝ)) := by
    intro b₁ b₂ ha1 h12 h2n
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    induction d with
    | zero => simp
    | succ d ih =>
      exact le_trans (hdec_I (b₁ + d) (by omega) (by omega)) (ih (by omega) (by omega))
  -- Therefore `alphaPlus c n ≤ a` (since if `a + 1 ≤ alphaPlus c n ≤ n`, `E[I_{alphaPlus}] ≤ E[I_{a+1}] < ω⁻¹`, contradiction!)
  have hap_le_a : alphaPlus c n ≤ a := by
    by_contra hgt; push Not at hgt
    have hle := hdec_chain (a + 1) (alphaPlus c n) (by omega) hgt hspec.1
    linarith [hspec.2.1, hEI_a1_lt]
  -- And `a ≤ alphaPlus c n`: if `alphaPlus c n < a`, then `alphaPlus c n + 1 ≤ a`, wait:
  -- check `E[I_a] ≥ 1 ≥ ω⁻¹`, and by definition of `alphaPlus c n` as maximum in `Asymptotics.lean`!
  -- Wait: we only know `hspec.2.2 : E[I_{alphaPlus c n + 1}] < ω⁻¹`, so if `alphaPlus c n + 1 ≤ a`,
  -- does `E[I_b]` increase before `a`? Even simpler: let's check `alphaPlus` definition:
  -- `alphaPlus c n` is ALREADY defined in `Asymptotics.lean` as `Finset.max'` of `{b ≤ n | ω⁻¹ ≤ E[I_b]}`!
  -- Let's just use `alphaPlus_spec_max` OR note: if `alphaPlus c n < a`, then `a` is an element of that finset,
  -- Wait: let's check `hEI_a_le_nv` first, and for `a ≤ alphaPlus c n`, let's check what `E[I_b]` does on `[a/2, a]`!
  -- For EVERY `b` with `b ≤ a` and `a / 2 ≤ b`: `E[I_b]` is decreasing ONLY for `b ≥ s`, wait: `alphaPlus c n ≥ (1.5 / c) * L^2 > s/2`!
  -- ACTUALLY EVEN BETTER: `alphaPlus_asymptotics_eventually` gives `q * alphaPlus c n ≥ 1.8 * L`!
  -- So for EVERY `b ≥ alphaPlus c n`, `(n - b) / (b + 1) * (1 - p)^b ≤ n * exp(-1.8 * L) = n^{-0.8} < 1`!!
  -- THAT WORKS FOR EVERY `b ≥ alphaPlus c n`!!
  have hdec_from_ap : ∀ b : ℕ, (1.5 : ℝ) * L ≤ q * (b : ℝ) → b + 1 ≤ n →
      gnpExp n p (fun G => (indepSetCount G (b + 1) : ℝ))
        ≤ gnpExp n p (fun G => (indepSetCount G b : ℝ)) := by
    intro b hqb hbn
    rw [gnpExp_indepSetCount, gnpExp_indepSetCount]
    have hch_step : (n.choose (b + 1) : ℝ) = ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (n.choose b : ℝ) := by
      have hnat := Nat.choose_succ_right_eq n b
      have hR : ((n.choose (b + 1) : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) = ((n.choose b : ℕ) : ℝ) * ((n - b : ℕ) : ℝ) := by
        exact_mod_cast (by linarith : n.choose (b + 1) * (b + 1) = n.choose b * (n - b))
      field_simp [show ((b + 1 : ℕ) : ℝ) ≠ 0 by positivity]; linarith
    have hpow_step : (1 - p) ^ ((b + 1).choose 2) = (1 - p) ^ b * (1 - p) ^ (b.choose 2) := by
      have hch : (b + 1).choose 2 = b + b.choose 2 := by
        simpa [Nat.choose_one_right] using Nat.choose_succ_succ b 1
      rw [hch, pow_add]
    rw [hch_step, hpow_step]
    have hfac_le1 : ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b ≤ 1 := by
      have h1 : ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ b + 1 by omega)
        have hnb : ((n - b : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n b
        nlinarith only [hnb, this]
      have h2 : (1 - p) ^ b ≤ 1 / (n : ℝ) := by
        have h1p_e : (1 - p) ^ b = Real.exp (-q * (b : ℝ)) := by
          rw [← Real.exp_log (pow_pos (by linarith : 0 < 1 - p) b), Real.log_pow]; congr 1; dsimp only [q]; ring
        rw [h1p_e]
        calc Real.exp (-q * (b : ℝ)) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
      calc ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b
          ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul h1 h2 (pow_nonneg (by linarith) _) hn_pos.le
        _ = 1 := by field_simp [hn_pos.ne']
    have hnn : 0 ≤ (n.choose b : ℝ) * (1 - p) ^ (b.choose 2) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    calc ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (n.choose b : ℝ) * ((1 - p) ^ b * (1 - p) ^ (b.choose 2))
        = (((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b) * ((n.choose b : ℝ) * (1 - p) ^ (b.choose 2)) := by ring
      _ ≤ 1 * ((n.choose b : ℝ) * (1 - p) ^ (b.choose 2)) := mul_le_mul_of_nonneg_right hfac_le1 hnn
      _ = (n.choose b : ℝ) * (1 - p) ^ (b.choose 2) := one_mul _
  have hap_eq_a : alphaPlus c n = a := by
    apply le_antisymm hap_le_a
    by_contra hlt; push Not at hlt
    have hqp_ap : (1.8 : ℝ) * L ≤ q * (alphaPlus c n : ℝ) := hasym.2.2.2.2.1
    have hdec_ap_chain : ∀ d : ℕ, alphaPlus c n + 1 + d ≤ n →
        gnpExp n p (fun G => (indepSetCount G (alphaPlus c n + 1 + d) : ℝ))
          ≤ gnpExp n p (fun G => (indepSetCount G (alphaPlus c n + 1) : ℝ)) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hqb : (1.5 : ℝ) * L ≤ q * ((alphaPlus c n + 1 + d : ℕ) : ℝ) := by
          have hle : (alphaPlus c n : ℝ) ≤ ((alphaPlus c n + 1 + d : ℕ) : ℝ) := by exact_mod_cast (by omega : alphaPlus c n ≤ alphaPlus c n + 1 + d)
          nlinarith only [hqp_ap, hle, hq_pos, hL_pos]
        exact le_trans (hdec_from_ap (alphaPlus c n + 1 + d) hqb (by omega)) (ih (by omega))
    have hle := hdec_ap_chain (a - (alphaPlus c n + 1)) (by omega)
    have heq : alphaPlus c n + 1 + (a - (alphaPlus c n + 1)) = a := by omega
    rw [heq] at hle
    have hω_inv_le1 : (omegaSeq c n)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by linarith)]; linarith
    linarith [hEI_a_ge1, hspec.2.2, hω_inv_le1]
  rw [hap_eq_a]
  -- Finally bound `E[I_a] ≤ n^(v + γ)` using `(hlog_EI_bounds a ha_ge10 (by omega)).2`!
  have hhi := (hlog_EI_bounds a ha_ge10 (by omega)).2
  have hEI_pos : 0 < gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
    rw [gnpExp_indepSetCount]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos (by linarith) _)
  rw [← Real.exp_log hEI_pos, Real.rpow_def_of_pos hn_pos]
  refine Real.exp_le_exp.mpr ?_
  -- Bracket at `a = a0 - f`: `a * (L - log a + 1 - q * (a - 1) / 2) ≤ (v + γ) * L`!
  have hlog_a_diff : Real.log a0 - Real.log (a : ℝ) ≤ 2 / (a : ℝ) := by
    rw [← Real.log_div ha0_pos.ne' (by positivity)]
    have h1 : Real.log (a0 / (a : ℝ)) ≤ a0 / (a : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos ha0_pos (by positivity))
    have h2 : a0 / (a : ℝ) - 1 = f / (a : ℝ) := by dsimp only [f]; field_simp [show (a : ℝ) ≠ 0 by positivity]
    have h3 : f / (a : ℝ) ≤ 2 / (a : ℝ) := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg a)
    linarith
  have hbr_ub : L - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2
      ≤ q * f / 2 + 2 / (a : ℝ) + ε_f * c / (10 * L) := by
    have h1 : L - Real.log a0 + 1 - q * (a0 - 1) / 2 ≤ ε_f * c / (10 * L) := (abs_le.mp hlog_err).2
    have h2 : q * (a0 - 1) / 2 - q * ((a : ℝ) - 1) / 2 = q * f / 2 := by dsimp only [f]; ring
    linarith
  have ha_mul := mul_le_mul_of_nonneg_left hbr_ub (Nat.cast_nonneg a)
  have ha_qf_ub : (a : ℝ) * (q * f / 2) ≤ (v + ε_f / 4) * L := by
    have ha_le_a0 : (a : ℝ) ≤ a0 := Nat.floor_le ha0_pos.le
    have hqa_le : (a : ℝ) * q / 2 ≤ (1 + ε_f / 4) * L := by
      have h1 : q * a0 / 2 ≤ (1 + ε_f / 4) * L := by linarith [(abs_le.mp hqa0_close).2]
      nlinarith only [ha_le_a0, hq_pos, h1]
    have hmul := mul_le_mul hqa_le hf_hi (by linarith) (by positivity)
    have hrew : (a : ℝ) * q / 2 * f = (a : ℝ) * (q * f / 2) := by ring
    have hεL : 0 ≤ ε_f * L := by positivity
    nlinarith only [hmul, hrew, hv1, hεL]
  have ha_2a : (a : ℝ) * (2 / (a : ℝ)) = 2 := by field_simp [show (a : ℝ) ≠ 0 by positivity]
  have ha_err : (a : ℝ) * (ε_f * c / (10 * L)) ≤ ε_f * L / 2 := by
    have h1 := mul_le_mul_of_nonneg_right ha_hi (by positivity : 0 ≤ ε_f * c / (10 * L))
    have hcan : (5 / 4 : ℝ) * A1 * (ε_f * c / (10 * L)) = (1 / 4 : ℝ) * (ε_f * L) := by
      dsimp only [A1]; field_simp [hc.ne', hL_pos.ne']; ring
    have hεL : 0 ≤ ε_f * L := by positivity
    linarith
  have h2_le : 2 ≤ ε_f * L / 4 := by
    have h0 : |C₀| + |Real.log (2 / c)| + c + 20 ≤ ε_f * L / 1000 := by linarith [(div_le_iff₀ hL_pos).mp hC0_L]
    linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
  have hε_γ : 4 * ε_f ≤ γ := by have := min_le_right (min (u / 4) ((1 - v) / 4)) (γ / 4); linarith
  have hrew_mul : (a : ℝ) * (q * f / 2 + 2 / (a : ℝ) + ε_f * c / (10 * L))
      = (a : ℝ) * (q * f / 2) + (a : ℝ) * (2 / (a : ℝ)) + (a : ℝ) * (ε_f * c / (10 * L)) := by ring
  dsimp only [L] at ha_qf_ub ha_err h2_le hL_pos hhi ⊢
  nlinarith only [hhi, ha_mul, hrew_mul, ha_qf_ub, ha_2a, ha_err, h2_le, hε_γ, hL_pos]

/-- **Theorem 1.3(4) Natural-Density Polynomial Variance Explosion for `c ∈ (2, 4]` (End-to-End):**
In `G(n, c / ln n)` for any fixed `c ∈ (2, 4]`, any `k n = K_trunc_gnp c n + O(1)`, and any
`0 < δ < 2 - 4 / c`, there exists a set of integers `S : ℕ → Prop` of lower natural density at least
`2 - 4 / c - δ` along which the `α_+`-truncated coloring count `Z_{≤ α_+}` undergoes polynomial
variance explosion `Var(Z_{≤ α_+}) / E[Z_{≤ α_+}]^2 ≥ n^(δ / 8)`. -/
theorem main_thm_1_3_part4_density_gnp {c δ : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4)
    (hδ0 : 0 < δ) (hδ_lt : δ < 2 - 4 / c)
    {C_off : ℕ} {k : ℕ → ℕ}
    (hk_near : ∀ᶠ n : ℕ in Filter.atTop,
      K_trunc_gnp c n ≤ k n + C_off ∧ k n ≤ K_trunc_gnp c n + C_off) :
    ∃ S : ℕ → Prop,
      (∀ᶠ N₀ : ℕ in atTop,
        2 - 4 / c - δ ≤ (((Finset.Icc 1 N₀).filter S).card : ℝ) / (N₀ : ℝ))
      ∧ (∀ᶠ n : ℕ in atTop,
        S n →
        let p := c / Real.log (n : ℝ)
        let Z := fun G : SimpleGraph (Fin n) =>
          (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
        (n : ℝ) ^ (δ / 8) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) := by
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  set u : ℝ := δ / 4
  set v : ℝ := 2 - 4 / c - δ / 2
  have hu0 : 0 < u := by positivity
  have huv : u < v := by dsimp only [u, v]; linarith
  have hv1 : v < 1 := by
    have h4c : 1 ≤ 4 / c := (one_le_div hc0).mpr hc4
    dsimp only [v]; linarith
  refine ⟨fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v, ?_, ?_⟩
  · -- Natural density `≥ v - u - δ / 4 = 2 - 4 / c - δ`!
    filter_upwards [alpha0Seq_fract_density_lower hc0 hu0.le huv hv1 (show 0 < δ / 4 by positivity)] with N₀ hN₀
    have heq : v - u - δ / 4 = 2 - 4 / c - δ := by dsimp only [u, v]; ring
    rw [heq] at hN₀
    refine le_trans hN₀ (le_of_eq ?_)
    apply congrArg (fun x : ℕ => (x : ℝ) / (N₀ : ℝ))
    apply congrArg Finset.card
    ext n; simp
  · -- Polynomial variance explosion `≥ n^(δ / 8)` on `S n`!
    have hpart4 := (main_thm_1_3_part4_ratio_gnp hc2 hk_near).2 (δ / 8) (by positivity)
    have hEI := alpha0Seq_indepSet_exp_eventually hc1 hc4 hu0 huv hv1 (show 0 < δ / 4 by positivity)
    filter_upwards [hpart4, hEI, alphaPlus_spec_eventually hc0,
      (tendsto_omegaSeq_atTop hc0).eventually_gt_atTop 2, Filter.eventually_ge_atTop 2]
      with n h4 hE hspec hω2 hn2 hSn
    dsimp only at h4 ⊢
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hEa_pos : 0 < gnpExp n (c / Real.log (n : ℝ)) (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) :=
      lt_of_lt_of_le (inv_pos.mpr (by linarith)) hspec.2.1
    have hEa_le : gnpExp n (c / Real.log (n : ℝ)) (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
        ≤ (n : ℝ) ^ (v + δ / 4) := hE hSn.1 hSn.2
    have hstep : (n : ℝ) ^ (δ / 8)
        ≤ (n : ℝ) ^ (2 - 4 / c - δ / 8)
            / gnpExp n (c / Real.log (n : ℝ)) (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) := by
      calc (n : ℝ) ^ (δ / 8)
          = (n : ℝ) ^ (2 - 4 / c - δ / 8) / (n : ℝ) ^ (v + δ / 4) := by
              rw [← Real.rpow_sub hn_pos]; congr 1; dsimp only [v]; ring
        _ ≤ (n : ℝ) ^ (2 - 4 / c - δ / 8)
              / gnpExp n (c / Real.log (n : ℝ)) (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hEa_pos hEa_le
    exact le_trans hstep h4

end ChiGnpE2E





