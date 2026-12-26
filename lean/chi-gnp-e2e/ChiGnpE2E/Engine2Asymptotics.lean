module

public import ChiGnpE2E.TameMassAndEngine2
public import Mathlib.Tactic

/-!
# Engine 2 Threshold Location, Tame-Profile Mass Equivalence, and Region I Asymptotic Closure

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Milestone 5B of the end-to-end Lean 4.37.0 formalization of Paper 13
(*Sharp Concentration of the Chromatic Number of Random Graphs up to the Lottery Onset
`p = 2 / ln n`*):

1. **Finite `G(n, M)` Lower & Window-Transfer Bounds:**
   - `choose_sub_div_choose_ge_pow_eff`: exact lower bound `(1 - m / (N - F))^F ≤ C(N - F, m) / C(N, m)`.
   - `choose_sub_div_choose_window_ratio_ge`: exact edge-window transfer across `m₁ ≤ m₂`.
   - `Z_all_gnm_ge_equitable`: Stirling-free equitable lower bound on `Z_all_gnm n M k`.
   - `poisson_tail_le_geom` & `poisson_prefix_ge`: exact geometric tail/prefix bounds for `exp(-α) α^r / r!`.
2. **Threshold Location, Tame-Mass Equivalence (`Z_tame / Z_all → 1`), & Unit-Step Lower Bound:**
   - `engine2_threshold_and_tame_asymptotics`: for every `ε ∈ (0, 2)`, every `p(n) ∈ [n^{-0.15}, (2 - ε) / log n]`,
     and every `ω(n) → ∞` with `ω(n) ≤ log n`, uniformly across the typical edge window
     `|M - p(n) C(n, 2)| ≤ ω(n) √(p(n)(1 - p(n)) C(n, 2))`, locates `K = K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)`,
     proves `E[Z_tame] / E[Z_all] → 1` at both `K` and `K + 1`, and proves
     `E_{G(n, M)}[Z_tame(K + 1)] ≥ exp ((1 / 4) * s * log (K + 1))`.
3. **Unconditional Engine 2 Region I Asymptotics & Residual Light-Table Bound:**
   - `engine2_regionI_asymptotic`: uniformly across the edge window,
     `gnmSecondMomentRegion (tameColorings n (K + 1) t_cap L2_cap) (isRegionI 3) ≤ 1 + n^{-1/20}`.
   - `engine2_residual_light_table_bound`: uniform `≤ 2` residual light-table bound on `n' ∈ [n/2, n]`
     vertices for Region III.
-/

@[expose] public section

namespace ChiGnpE2E

open Filter Topology

/-! ### Part 1: Finite Hypergeometric Lower Bounds, Equitable `G(n, M)` Lower Bound, & Poisson Tails -/

/-- Exact hypergeometric lower bound: for `F + m ≤ N` and `F < N`,
`(1 - m / (N - F)) ^ F ≤ choose (N - F) m / choose N m`. -/
theorem choose_sub_div_choose_ge_pow_eff {N m F : ℕ} (hFm : F + m ≤ N) (hFN : F < N) :
    (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)) ^ F
      ≤ (((N - F).choose m : ℕ) : ℝ) / (N.choose m : ℝ) := by
  induction F with
  | zero =>
    simp only [Nat.sub_zero, pow_zero]
    rw [div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))]
  | succ F ih =>
    have hstep_ih := ih (by omega) (by omega)
    have hpos_NF : (0 : ℝ) < ((N - F : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - F by omega)
    have hpos_NF1 : (0 : ℝ) < ((N - (F + 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - (F + 1) by omega)
    have hbase_le : 1 - (m : ℝ) / ((N - (F + 1) : ℕ) : ℝ) ≤ 1 - (m : ℝ) / ((N - F : ℕ) : ℝ) := by
      have hle : ((N - (F + 1) : ℕ) : ℝ) ≤ ((N - F : ℕ) : ℝ) := by exact_mod_cast (show N - (F + 1) ≤ N - F by omega)
      linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg m) hpos_NF1 hle]
    have hbase_nn : 0 ≤ 1 - (m : ℝ) / ((N - (F + 1) : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one hpos_NF1]; exact_mod_cast (show m ≤ N - (F + 1) by omega)
    have hpow_le : (1 - (m : ℝ) / ((N - (F + 1) : ℕ) : ℝ)) ^ F ≤ (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)) ^ F :=
      pow_le_pow_left₀ hbase_nn hbase_le F
    have hratio : (((N - (F + 1)).choose m : ℕ) : ℝ) / (((N - F).choose m : ℕ) : ℝ)
        = 1 - (m : ℝ) / ((N - F : ℕ) : ℝ) := by
      have hpos_c : (0 : ℝ) < (((N - F).choose m : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hnat : (N - F - m) * (N - F).choose m = (N - F) * (N - (F + 1)).choose m := by
        set a := N - (F + 1)
        have ha : N - F = a + 1 := by omega
        rw [ha]
        have hm_le : m ≤ a := by omega
        have h1 := Nat.choose_mul_factorial_mul_factorial (le_trans hm_le (Nat.le_succ a))
        have h2 := Nat.choose_mul_factorial_mul_factorial hm_le
        have hfac1 : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
        have hfac2 : (a + 1 - m).factorial = (a + 1 - m) * (a - m).factorial := by
          have heq : a + 1 - m = (a - m) + 1 := by omega
          rw [heq]; exact Nat.factorial_succ (a - m)
        have hprod : (a + 1 - m) * (a + 1).choose m * (m.factorial * (a - m).factorial)
            = (a + 1) * a.choose m * (m.factorial * (a - m).factorial) := by
          calc
            (a + 1 - m) * (a + 1).choose m * (m.factorial * (a - m).factorial)
                = (a + 1).choose m * m.factorial * ((a + 1 - m) * (a - m).factorial) := by ring
            _ = (a + 1).choose m * m.factorial * (a + 1 - m).factorial := by rw [← hfac2]
            _ = (a + 1).factorial := h1
            _ = (a + 1) * a.factorial := hfac1
            _ = (a + 1) * (a.choose m * m.factorial * (a - m).factorial) := by rw [← h2]
            _ = (a + 1) * a.choose m * (m.factorial * (a - m).factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (a - m))) hprod
      have hR : ((N - F - m : ℕ) : ℝ) * (((N - F).choose m : ℕ) : ℝ)
          = ((N - F : ℕ) : ℝ) * (((N - (F + 1)).choose m : ℕ) : ℝ) := by exact_mod_cast hnat
      have hsub : ((N - F - m : ℕ) : ℝ) = ((N - F : ℕ) : ℝ) - (m : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [div_eq_iff (ne_of_gt hpos_c)]
      have h1 : (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)) * (((N - F).choose m : ℕ) : ℝ)
          = (((N - F : ℕ) : ℝ) - (m : ℝ)) * (((N - F).choose m : ℕ) : ℝ) / ((N - F : ℕ) : ℝ) := by
        field_simp [ne_of_gt hpos_NF]
      rw [h1, ← hsub, hR, mul_div_cancel_left₀ _ (ne_of_gt hpos_NF)]
    have hpos_cF : (0 : ℝ) < (((N - F).choose m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpos_cN : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hfac : (((N - (F + 1)).choose m : ℕ) : ℝ) / (N.choose m : ℝ)
        = ((((N - (F + 1)).choose m : ℕ) : ℝ) / (((N - F).choose m : ℕ) : ℝ))
            * ((((N - F).choose m : ℕ) : ℝ) / (N.choose m : ℝ)) := by
      field_simp [ne_of_gt hpos_cF, ne_of_gt hpos_cN]
    rw [hfac, hratio, pow_succ']
    exact mul_le_mul hbase_le (le_trans hpow_le hstep_ih) (pow_nonneg hbase_nn F) (by linarith)

/-- Exact edge-window lower transfer for hypergeometric proper-coloring probabilities:
for `m₁ ≤ m₂`, `F + m₂ ≤ N`, and `m₂ < N`,
`(1 - F / (N - m₂)) ^ (m₂ - m₁) * (C(N - F, m₁) / C(N, m₁)) ≤ C(N - F, m₂) / C(N, m₂)`. -/
theorem choose_sub_div_choose_window_ratio_ge {N F m₁ m₂ : ℕ}
    (hm12 : m₁ ≤ m₂) (hFm : F + m₂ ≤ N) (hmN : m₂ < N) :
    (1 - (F : ℝ) / ((N - m₂ : ℕ) : ℝ)) ^ (m₂ - m₁)
        * ((((N - F).choose m₁ : ℕ) : ℝ) / (N.choose m₁ : ℝ))
      ≤ (((N - F).choose m₂ : ℕ) : ℝ) / (N.choose m₂ : ℝ) := by
  induction m₂, hm12 using Nat.le_induction with
  | base => simp
  | succ m hm_ge ih =>
    have hih := ih (by omega) (by omega)
    have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - m by omega)
    have hNm1_pos : (0 : ℝ) < ((N - (m + 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - (m + 1) by omega)
    have hbase_le : 1 - (F : ℝ) / ((N - (m + 1) : ℕ) : ℝ) ≤ 1 - (F : ℝ) / ((N - m : ℕ) : ℝ) := by
      have hle : ((N - (m + 1) : ℕ) : ℝ) ≤ ((N - m : ℕ) : ℝ) := by exact_mod_cast (show N - (m + 1) ≤ N - m by omega)
      linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg F) hNm1_pos hle]
    have hbase_nn : 0 ≤ 1 - (F : ℝ) / ((N - (m + 1) : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one hNm1_pos]; exact_mod_cast (show F ≤ N - (m + 1) by omega)
    have hratio : (((N - F).choose (m + 1) : ℕ) : ℝ) / (N.choose (m + 1) : ℝ)
        = (1 - (F : ℝ) / ((N - m : ℕ) : ℝ)) * ((((N - F).choose m : ℕ) : ℝ) / (N.choose m : ℝ)) := by
      have h1 : (N - F).choose (m + 1) * (m + 1) = (N - F - m) * (N - F).choose m := by
        have h := Nat.choose_succ_right_eq (N - F) m; linarith
      have h2 : N.choose (m + 1) * (m + 1) = (N - m) * N.choose m := by
        have h := Nat.choose_succ_right_eq N m; linarith
      have h1R : (((N - F).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
          = ((N - F - m : ℕ) : ℝ) * (((N - F).choose m : ℕ) : ℝ) := by exact_mod_cast h1
      have h2R : (N.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)
          = ((N - m : ℕ) : ℝ) * (N.choose m : ℝ) := by exact_mod_cast h2
      have hsub : ((N - F - m : ℕ) : ℝ) = ((N - m : ℕ) : ℝ) - (F : ℝ) := by
        have hnat : N - F - m = N - m - F := by omega
        rw [hnat, Nat.cast_sub (by omega)]
      have hNm_ne : ((N - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hNm_pos
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hc1_ne : (N.choose (m + 1) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      have hc0_ne : (N.choose m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      rw [div_eq_iff hc1_ne]
      have hmul_eq : (((N - F).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (N.choose m : ℝ) * ((N - m : ℕ) : ℝ)
          = ((N - m : ℕ) : ℝ) * (N.choose m : ℝ) * ((N - F - m : ℕ) : ℝ) * (((N - F).choose m : ℕ) : ℝ) := by
        rw [h1R]; ring
      have hmul2 : (1 - (F : ℝ) / ((N - m : ℕ) : ℝ)) * ((((N - F).choose m : ℕ) : ℝ) / (N.choose m : ℝ))
            * (N.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)
          = ((N - F - m : ℕ) : ℝ) * (((N - F).choose m : ℕ) : ℝ) := by
        calc
          (1 - (F : ℝ) / ((N - m : ℕ) : ℝ)) * ((((N - F).choose m : ℕ) : ℝ) / (N.choose m : ℝ))
              * (N.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)
            = ((((N - m : ℕ) : ℝ) - (F : ℝ)) / ((N - m : ℕ) : ℝ)) * ((((N - F).choose m : ℕ) : ℝ) / (N.choose m : ℝ))
                * ((N.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
              field_simp [hNm_ne, hc0_ne]
          _ = (((N - F - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ)) * ((((N - F).choose m : ℕ) : ℝ) / (N.choose m : ℝ))
                * (((N - m : ℕ) : ℝ) * (N.choose m : ℝ)) := by rw [hsub, h2R]
          _ = ((N - F - m : ℕ) : ℝ) * (((N - F).choose m : ℕ) : ℝ) := by
              field_simp [hNm_ne, hc0_ne]
      have : (((N - F).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
          = (1 - (F : ℝ) / ((N - m : ℕ) : ℝ)) * ((((N - F).choose m : ℕ) : ℝ) / (N.choose m : ℝ))
              * (N.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by linarith
      exact mul_right_cancel₀ hm1_ne this
    rw [hratio]
    have hsub_succ : m + 1 - m₁ = (m - m₁) + 1 := by omega
    rw [hsub_succ, pow_succ', mul_assoc]
    have hpow_le : (1 - (F : ℝ) / ((N - (m + 1) : ℕ) : ℝ)) ^ (m - m₁)
        ≤ (1 - (F : ℝ) / ((N - m : ℕ) : ℝ)) ^ (m - m₁) :=
      pow_le_pow_left₀ hbase_nn hbase_le (m - m₁)
    have hprob_nn : 0 ≤ (((N - F).choose m₁ : ℕ) : ℝ) / (N.choose m₁ : ℝ) := by positivity
    exact mul_le_mul hbase_le
      (le_trans (mul_le_mul_of_nonneg_right hpow_le hprob_nn) hih)
      (mul_nonneg (pow_nonneg hbase_nn _) hprob_nn) (by linarith)

/-- **Stirling-Free Equitable Lower Bound on `Z_all_gnm n M k`:**
Whenever `2 ≤ n`, `1 ≤ k ≤ n`, and `M + equitableMonoPairs n k < n.choose 2`:
writing `p_eff := M / (n.choose 2 - equitableMonoPairs n k)` and `q_eff := -Real.log (1 - p_eff)`,
`exp (n * (log k - q_eff * (n / k + 1) / 2) - k * (2 * log n + 5)) ≤ Z_all_gnm n M k`. -/
theorem Z_all_gnm_ge_equitable {n M k : ℕ}
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hMF : M + equitableMonoPairs n k < n.choose 2) :
    let F_eq := equitableMonoPairs n k
    let p_eff : ℝ := (M : ℝ) / ((n.choose 2 - F_eq : ℕ) : ℝ)
    let q_eff : ℝ := -Real.log (1 - p_eff)
    Real.exp ((n : ℝ) * (Real.log (k : ℝ) - q_eff * ((n : ℝ) / (k : ℝ) + 1) / 2)
        - (k : ℝ) * (2 * Real.log (n : ℝ) + 5))
      ≤ Z_all_gnm n M k := by
  intro F_eq p_eff q_eff
  have hNF_pos : (0 : ℝ) < ((n.choose 2 - F_eq : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n.choose 2 - F_eq by omega)
  have hp1 : p_eff < 1 := by
    dsimp only [p_eff]; rw [div_lt_one hNF_pos]; exact_mod_cast (show M < n.choose 2 - F_eq by omega)
  have hp0 : 0 ≤ p_eff := by dsimp only [p_eff]; positivity
  have h1p_pos : 0 < 1 - p_eff := by linarith
  -- Compare `Z_all_gnm n M k` against `equitableColorings n k` using `choose_sub_div_choose_ge_pow_eff`,
  -- then reuse `Z_trunc_gnp_ge_equitable`? Even cleaner: apply `Z_trunc_gnp_ge_equitable` directly
  -- by noting `Z_trunc_gnp n k (n/k + 1) p_eff` only counts colorings with max class ≤ `n/k + 1`!
  -- Wait: for any `σ ∈ equitableColorings n k`, `(monoEdges σ).card = F_eq`, so
  -- `gnmProb n M (isProperMap σ) ≥ (1 - p_eff)^F_eq = gnpProb n p_eff (isProperMap σ)`.
  -- And we can lower bound `equitableColorings n k` directly via `card_maps_with_profile_mul_prod_factorial`
  -- in the exact same way as `Z_trunc_gnp_ge_equitable`!
  have hZ_ge_eq : ((equitableColorings n k).card : ℝ) * (1 - p_eff) ^ F_eq / (k.factorial : ℝ)
      ≤ Z_all_gnm n M k := by
    rw [Z_all_gnm_eq_div_factorial, gnmExp_card_coloring]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc
      ((equitableColorings n k).card : ℝ) * (1 - p_eff) ^ F_eq
          = ∑ _σ ∈ equitableColorings n k, (1 - p_eff) ^ F_eq := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ equitableColorings n k,
            (((n.choose 2 - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℕ) : ℝ)
              / ((n.choose 2).choose M : ℝ) := by
            refine Finset.sum_le_sum fun σ hσ => ?_
            have hFσ : ∑ c : Fin k, (colorClassFinset σ c).card.choose 2 = F_eq := by
              rw [← card_monoEdges σ]; exact card_monoEdges_of_equitable hk1 hσ
            rw [hFσ]
            exact choose_sub_div_choose_ge_pow_eff (by omega) (by omega)
      _ ≤ ∑ σ : Fin n → Fin k,
            (((n.choose 2 - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℕ) : ℝ)
              / ((n.choose 2).choose M : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  -- Now compare `equitableColorings n k` with the canonical profile `α` from `Z_trunc_gnp_ge_equitable`:
  set b := n / k
  set r := n % k
  have hb1 : 1 ≤ b := Nat.div_pos hkn hk1
  have hr_lt : r < k := Nat.mod_lt n hk1
  have hdiv_mod : k * b + r = n := by have := Nat.div_add_mod n k; omega
  let α : Fin k → ℕ := fun c => if (c : ℕ) < r then b + 1 else b
  have hα_sum : ∑ c : Fin k, α c = n := by
    have hsplit : ∑ c : Fin k, α c = (∑ c : Fin k, if (c : ℕ) < r then 1 else 0) + ∑ _c : Fin k, b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by dsimp only [α]; split_ifs <;> omega
    have hrcard : ∑ c : Fin k, (if (c : ℕ) < r then 1 else 0) = r := by
      rw [Finset.sum_boole]
      have hfilt : ((Finset.univ : Finset (Fin k)).filter (fun c : Fin k => (c : ℕ) < r)).card = r := by
        trans (Finset.range r).card
        · refine Finset.card_bij (fun c _ => (c : ℕ)) ?_ ?_ ?_
          · intro c hc; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hc).2
          · intro c₁ _ c₂ _ h; exact Fin.ext h
          · intro i hi; rw [Finset.mem_range] at hi
            exact ⟨⟨i, lt_trans hi hr_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
        · exact Finset.card_range r
      simpa using hfilt
    rw [hsplit, hrcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  let Fset := mapsWithProfile (n := n) α
  have hF_sub : Fset ⊆ equitableColorings n k := by
    classical
    intro σ hσ
    rw [equitableColorings, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun c => ?_⟩
    rw [(Finset.mem_filter.mp hσ).2 c]
    dsimp only [α]; split_ifs <;> omega
  have hcard_ge : (Fset.card : ℝ) ≤ ((equitableColorings n k).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hF_sub
  -- Note `F_eq = ∑ c, (α c).choose 2 ≤ n * (n/k + 1) / 2`!
  have hFeq_le : (F_eq : ℝ) ≤ (n : ℝ) * ((n : ℝ) / (k : ℝ) + 1) / 2 := by
    have hnat : 2 * F_eq ≤ n * (b + 1) := by
      dsimp only [F_eq, equitableMonoPairs]
      have hch1 : 2 * (b.choose 2) = b * (b - 1) := by
        rw [Nat.choose_two_right, mul_comm]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self b).two_dvd
      have hch2 : 2 * ((b + 1).choose 2) = (b + 1) * b := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
        have hev : Even ((b + 1) * b) := by
          rw [mul_comm]; exact Nat.even_mul_succ_self b
        exact Nat.div_mul_cancel hev.two_dvd
      have hmul : 2 * (r * (b + 1).choose 2 + (k - r) * b.choose 2)
          = r * ((b + 1) * b) + (k - r) * (b * (b - 1)) := by
        have h1 : 2 * (r * (b + 1).choose 2) = r * (2 * (b + 1).choose 2) := by ring
        have h2 : 2 * ((k - r) * b.choose 2) = (k - r) * (2 * b.choose 2) := by ring
        rw [mul_add, h1, h2, hch1, hch2]
      have hle1 : b - 1 ≤ b + 1 := by omega
      have hle2 : r * ((b + 1) * b) + (k - r) * (b * (b - 1)) ≤ (r * (b + 1) + (k - r) * b) * (b + 1) := by
        have hA : r * ((b + 1) * b) ≤ (r * (b + 1)) * (b + 1) := by
          have : r * ((b + 1) * b) = r * (b + 1) * b := by ring
          rw [this]; exact Nat.mul_le_mul_left _ (by omega)
        have hB : (k - r) * (b * (b - 1)) ≤ ((k - r) * b) * (b + 1) := by
          have : (k - r) * (b * (b - 1)) = (k - r) * b * (b - 1) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ hle1
        linarith
      have hsum_eq : r * (b + 1) + (k - r) * b = n := by
        have hkr : r + (k - r) = k := by omega
        calc r * (b + 1) + (k - r) * b = (r + (k - r)) * b + r := by ring
          _ = k * b + r := by rw [hkr]
          _ = n := hdiv_mod
      rw [hsum_eq] at hle2
      change 2 * ((k - r) * b.choose 2 + r * (b + 1).choose 2) ≤ n * (b + 1)
      linarith
    have hb_le : (b : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]; exact_mod_cast Nat.div_mul_le_self n k
    have hR : 2 * (F_eq : ℝ) ≤ (n : ℝ) * ((b : ℝ) + 1) := by exact_mod_cast hnat
    have hmul : (n : ℝ) * ((b : ℝ) + 1) ≤ (n : ℝ) * ((n : ℝ) / (k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    linarith
  have hmult : (Fset.card : ℝ) * ∏ c : Fin k, ((α c).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast card_maps_with_profile_mul_prod_factorial α hα_sum
  have hprod_pos : (0 : ℝ) < ∏ c : Fin k, ((α c).factorial : ℝ) :=
    Finset.prod_pos fun c _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hFcard : (Fset.card : ℝ) = (n.factorial : ℝ) / ∏ c : Fin k, ((α c).factorial : ℝ) :=
    eq_div_of_mul_eq (ne_of_gt hprod_pos) hmult
  have hterm_pos : 0 < (Fset.card : ℝ) * (1 - p_eff) ^ F_eq / (k.factorial : ℝ) := by
    rw [hFcard]; positivity
  refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard_ge (pow_nonneg h1p_pos.le F_eq)) (Nat.cast_nonneg _)) hZ_ge_eq)
  rw [← Real.exp_log hterm_pos]
  refine Real.exp_le_exp.mpr ?_
  rw [hFcard, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (ne_of_gt (pow_pos h1p_pos _)),
    Real.log_div (by positivity) (ne_of_gt hprod_pos),
    Real.log_pow, Real.log_prod fun c _ => by positivity]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hlog_n : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    have hst := Stirling.le_factorial_stirling n
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_gt_three]
    have hle : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
      have hnn : 0 ≤ ((n : ℝ) / Real.exp 1) ^ n := by positivity
      nlinarith
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_pow, Real.log_div (ne_of_gt hn_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at hlog
    linarith
  have hlog_k : Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := by
    have hle : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos k)) hle
    rwa [Real.log_pow] at hlog
  have hlog_prod : ∑ c : Fin k, Real.log ((α c).factorial : ℝ)
      ≤ (n : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - (n : ℝ) + (k : ℝ) * (Real.log (n : ℝ) + 5) := by
    have hpt : ∀ c : Fin k, Real.log ((α c).factorial : ℝ)
        ≤ (α c : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - (α c : ℝ) + (Real.log (n : ℝ) + 5) := fun c => by
      have hα_pos : 1 ≤ α c := by dsimp only [α]; split_ifs <;> omega
      have hα_le_n : α c ≤ n := by
        calc α c ≤ ∑ j : Fin k, α j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
          _ = n := hα_sum
      have hrob := log_factorial_le_robbins hα_pos
      have hsq : Real.log (2 * Real.pi) / 2 + Real.log (α c : ℝ) / 2 ≤ Real.log (n : ℝ) / 2 + 2 := by
        have h1 : 2 * Real.pi * (α c : ℝ) ≤ 8 * (n : ℝ) := by
          have : (α c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hα_le_n
          nlinarith [Real.pi_lt_four]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at h2
        have hlog8 : Real.log 8 ≤ 4 := by
          have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
          rw [h8, Real.log_pow]; push_cast
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h12 : 1 / (12 * (α c : ℝ)) ≤ 1 := by
        have : (1 : ℝ) ≤ (α c : ℝ) := by exact_mod_cast hα_pos
        rw [div_le_one (by positivity)]; linarith
      have hα_le_s1 : (α c : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
        have hb_le : (b : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
        dsimp only [α]; split_ifs
        · push_cast; linarith
        · linarith
      have hlog_α : (α c : ℝ) * Real.log (α c : ℝ) ≤ (α c : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + 2 := by
        have hs_pos : 0 < (n : ℝ) / (k : ℝ) := by positivity
        have h1 : Real.log (α c : ℝ) - Real.log ((n : ℝ) / (k : ℝ)) ≤ (k : ℝ) / (n : ℝ) := by
          rw [← Real.log_div (by positivity) (ne_of_gt hs_pos)]
          have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (α c : ℝ) / ((n : ℝ) / (k : ℝ)))
          have h2 : (α c : ℝ) / ((n : ℝ) / (k : ℝ)) - 1 ≤ (k : ℝ) / (n : ℝ) := by
            rw [sub_le_iff_le_add, div_le_iff₀ hs_pos]
            have hrew : ((k : ℝ) / (n : ℝ) + 1) * ((n : ℝ) / (k : ℝ)) = 1 + (n : ℝ) / (k : ℝ) := by
              field_simp [ne_of_gt hn_pos, ne_of_gt hk_pos]
            linarith
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α c))
        have h2 : (α c : ℝ) * ((k : ℝ) / (n : ℝ)) ≤ 2 := by
          have h3 := mul_le_mul_of_nonneg_right hα_le_s1 (show 0 ≤ (k : ℝ) / (n : ℝ) by positivity)
          have h4 : ((n : ℝ) / (k : ℝ) + 1) * ((k : ℝ) / (n : ℝ)) = 1 + (k : ℝ) / (n : ℝ) := by
            field_simp [ne_of_gt hn_pos, ne_of_gt hk_pos]
          have hknR : (k : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hkn
          linarith
        linarith
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      linarith
    calc
      ∑ c : Fin k, Real.log ((α c).factorial : ℝ)
          ≤ ∑ c : Fin k, ((α c : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - (α c : ℝ) + (Real.log (n : ℝ) + 5)) :=
            Finset.sum_le_sum fun c _ => hpt c
      _ = (∑ c : Fin k, (α c : ℝ)) * Real.log ((n : ℝ) / (k : ℝ)) - (∑ c : Fin k, (α c : ℝ))
            + (k : ℝ) * (Real.log (n : ℝ) + 5) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - (n : ℝ) + (k : ℝ) * (Real.log (n : ℝ) + 5) := by
            have hsumR : ∑ c : Fin k, (α c : ℝ) = (n : ℝ) := by exact_mod_cast hα_sum
            rw [hsumR]
  have hlog_div : Real.log ((n : ℝ) / (k : ℝ)) = Real.log (n : ℝ) - Real.log (k : ℝ) :=
    Real.log_div (ne_of_gt hn_pos) (ne_of_gt hk_pos)
  have hlog_k_le_n : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hq_nn : 0 ≤ q_eff := by
    dsimp only [q_eff]; linarith [Real.log_nonpos h1p_pos.le (by linarith : 1 - p_eff ≤ 1)]
  have hFeq_mul : (F_eq : ℝ) * q_eff ≤ (n : ℝ) * (q_eff * ((n : ℝ) / (k : ℝ) + 1) / 2) := by
    have := mul_le_mul_of_nonneg_right hFeq_le hq_nn
    linarith
  have hneg : (F_eq : ℝ) * Real.log (1 - p_eff) = -(F_eq : ℝ) * q_eff := by dsimp only [q_eff]; ring
  have hk_log : (k : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_k_le_n hk_pos.le
  rw [hlog_div] at hlog_prod
  linarith

/-- Pointwise factorial-tail domination: for `0 ≤ α` and `4 * α ≤ r`,
`α ^ r / r! ≤ (3 / 4) ^ r`. -/
theorem pow_div_factorial_le_three_quarters {α : ℝ} {r : ℕ}
    (hα : 0 ≤ α) (hr : 1 ≤ r) (h4α : 4 * α ≤ (r : ℝ)) :
    α ^ r / (r.factorial : ℝ) ≤ (3 / 4 : ℝ) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hfac_ge : ((r : ℝ) / Real.exp 1) ^ r ≤ (r.factorial : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg r) (r + 1)
    have hsingle := le_trans (Finset.single_le_sum
      (f := fun j => (r : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))) hsum
    have hexp_pow : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by rw [← Real.exp_natCast_mul, mul_one]
    rw [hexp_pow] at hsingle
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) r)]
    linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))).mp hsingle]
  have hbase : α * Real.exp 1 / (r : ℝ) ≤ 3 / 4 := by
    rw [div_le_iff₀ hr_pos]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  calc
    α ^ r / (r.factorial : ℝ)
        ≤ α ^ r / ((r : ℝ) / Real.exp 1) ^ r :=
          div_le_div_of_nonneg_left (pow_nonneg hα r) (by positivity) hfac_ge
    _ = (α * Real.exp 1 / (r : ℝ)) ^ r := by
          rw [div_pow, div_div_eq_mul_div, ← mul_pow, ← div_pow]
    _ ≤ (3 / 4 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hbase r

/-- Finite geometric upper bound on the Poisson upper tail: for `0 ≤ α` and `4 * α ≤ C + 1`,
`∑_{r ∈ Ico (C + 1) q_cut} α ^ r / r! ≤ 4 * (3 / 4) ^ (C + 1)`. -/
theorem poisson_tail_le_geom {α : ℝ} (C q_cut : ℕ) (hα : 0 ≤ α) (h4α : 4 * α ≤ ((C + 1 : ℕ) : ℝ)) :
    ∑ r ∈ Finset.Ico (C + 1) q_cut, α ^ r / (r.factorial : ℝ)
      ≤ 4 * (3 / 4 : ℝ) ^ (C + 1) := by
  by_cases hCq : C + 1 ≤ q_cut
  · have hpt : ∀ r ∈ Finset.Ico (C + 1) q_cut, α ^ r / (r.factorial : ℝ) ≤ (3 / 4 : ℝ) ^ r := fun r hr => by
      have hr1 : C + 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hrR : ((C + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      exact pow_div_factorial_le_three_quarters hα (by omega) (by linarith)
    refine le_trans (Finset.sum_le_sum hpt) ?_
    have hbij : ∑ r ∈ Finset.Ico (C + 1) q_cut, (3 / 4 : ℝ) ^ r
        = (3 / 4 : ℝ) ^ (C + 1) * ∑ j ∈ Finset.range (q_cut - (C + 1)), (3 / 4 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun r => r - (C + 1)) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_range]; omega
      · intro a h1 b h2 heq
        have h1' := Finset.mem_Ico.mp (Finset.mem_coe.mp h1)
        have h2' := Finset.mem_Ico.mp (Finset.mem_coe.mp h2)
        dsimp only at heq; omega
      · intro j hj; have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        exact ⟨C + 1 + j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by dsimp only; omega⟩
      · intro r hr; have hr' := Finset.mem_Ico.mp hr
        rw [← pow_add]; congr 1; omega
    rw [hbij, geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    have hgeom_le : ((3 / 4 : ℝ) ^ (q_cut - (C + 1)) - 1) / (3 / 4 - 1) ≤ 4 := by
      have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (q_cut - (C + 1)) := by positivity
      have hrew : ((3 / 4 : ℝ) ^ (q_cut - (C + 1)) - 1) / (3 / 4 - 1)
          = 4 * (1 - (3 / 4 : ℝ) ^ (q_cut - (C + 1))) := by ring
      linarith
    have := mul_le_mul_of_nonneg_left hgeom_le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (C + 1))
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity

/-- Finite Poisson prefix lower bound: for `0 ≤ α` and `4 * α ≤ C + 1`,
`1 - 4 * (3 / 4) ^ (C + 1) ≤ ∑_{r ≤ C} exp(-α) * α^r / r!`. -/
theorem poisson_prefix_ge {α : ℝ} (C : ℕ) (hα : 0 ≤ α) (h4α : 4 * α ≤ ((C + 1 : ℕ) : ℝ)) :
    1 - 4 * (3 / 4 : ℝ) ^ (C + 1)
      ≤ ∑ r ∈ Finset.range (C + 1), Real.exp (-α) * α ^ r / (r.factorial : ℝ) := by
  have hhas : HasSum (fun r : ℕ => α ^ r / (r.factorial : ℝ)) (Real.exp α) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) α
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h
  have hrem_has : HasSum (fun j : ℕ => α ^ (j + (C + 1)) / ((j + (C + 1)).factorial : ℝ))
      (Real.exp α - ∑ r ∈ Finset.range (C + 1), α ^ r / (r.factorial : ℝ)) := by
    have hshift := (hasSum_nat_add_iff' (C + 1)).mpr hhas
    exact hshift
  have hgeom_has : HasSum (fun j : ℕ => (3 / 4 : ℝ) ^ (C + 1) * (3 / 4 : ℝ) ^ j)
      ((3 / 4 : ℝ) ^ (C + 1) * 4) := by
    have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    have h4 : (1 - (3 / 4 : ℝ))⁻¹ = 4 := by norm_num
    rw [h4] at h0
    exact h0.mul_left ((3 / 4 : ℝ) ^ (C + 1))
  have hrem_le : Real.exp α - ∑ r ∈ Finset.range (C + 1), α ^ r / (r.factorial : ℝ)
      ≤ (3 / 4 : ℝ) ^ (C + 1) * 4 := by
    refine hasSum_le (fun j => ?_) hrem_has hgeom_has
    have h1 := pow_div_factorial_le_three_quarters (r := j + (C + 1)) hα (by omega) (by
      have : ((C + 1 : ℕ) : ℝ) ≤ ((j + (C + 1) : ℕ) : ℝ) := by exact_mod_cast (show C + 1 ≤ j + (C + 1) by omega)
      linarith)
    refine le_trans h1 (le_of_eq ?_)
    rw [pow_add, mul_comm]
  have hexp_le1 : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hrem_le (Real.exp_pos (-α)).le
  have hcancel : Real.exp (-α) * Real.exp α = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrew : Real.exp (-α) * ∑ r ∈ Finset.range (C + 1), α ^ r / (r.factorial : ℝ)
      = ∑ r ∈ Finset.range (C + 1), Real.exp (-α) * α ^ r / (r.factorial : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hbound : Real.exp (-α) * ((3 / 4 : ℝ) ^ (C + 1) * 4) ≤ 4 * (3 / 4 : ℝ) ^ (C + 1) := by
    have := mul_le_mul_of_nonneg_right hexp_le1 (show 0 ≤ (3 / 4 : ℝ) ^ (C + 1) * 4 by positivity)
    linarith
  linarith [mul_sub (Real.exp (-α)) (Real.exp α) (∑ r ∈ Finset.range (C + 1), α ^ r / (r.factorial : ℝ))]

/-! ### Part 2: Deterministic Single-Scale Tame-Mass & Region-I Reductions -/

set_option maxHeartbeats 600000 in
/-- **Single-Scale Tame-Profile Mass Equivalence in `G(n, M)`:**
Deterministic wrapper combining `exists_tiltedMean_eq`, `exists_tiltedMode`,
`tilted_mode_interior_of_mean`, `tiltedPMF_tame_compl_prob_le`, and
`gnm_tame_mass_ratio_bound` at any single `(n, M, k)` in the Engine 2 regime. -/
theorem engine2_tame_mass_single {n M k : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε2 : ε < 2)
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM_pos : 1 ≤ M) (_hM_lt : M < n.choose 2)
    (hlogn : 100 ≤ Real.log (n : ℝ))
    (hp_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ))
    (hq_small : -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) ≤ 1 / (25000 : ℝ) ^ 2)
    (hs_lo : 200 / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) ≤ (n : ℝ) / (k : ℝ))
    (hs_hi : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / 100)
    (hqs_ge : Real.log (n : ℝ) ≤ (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hσ_small : 1 / Real.sqrt (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) ≤ (n : ℝ) / 10000)
    (hlogk_ge : (10 : ℝ) ^ 10 / ε ^ 2 ≤ Real.log (k : ℝ))
    (hhigh : Real.sqrt k * (1 / Real.sqrt (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))))
      * (3 / 4 : ℝ) ^ k ≤ 1 / 1600)
    (hl2_tail : 1000 * Real.sqrt k * (1 / Real.sqrt (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))))
      * (92 / 100 : ℝ) ^ k ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)))
    (hk_pow_small : 4 * (10 : ℝ) ^ 10 * (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 / 2) :
    let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
    let L2_cap : ℝ := 2 * (k : ℝ) / q_M
    0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
    ∧ (gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
        - gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)))
        / gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
      ≤ 4 * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
  intro p_M q_M t_cap L2_cap
  set N := n.choose 2
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set x₀ := Nat.floor ((n : ℝ) * (s - 1) / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hp_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM_pos) hN_pos
  have hp_le02 : p_M ≤ 1 / 50 := by
    have : 2 / Real.log (n : ℝ) ≤ 2 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn
    linarith
  have hq_pos : 0 < q_M := by
    dsimp only [q_M]
    linarith [log_one_sub_le (show p_M < 1 by linarith)]
  have h1s_ge : 1 ≤ s := by
    dsimp only [s]; rw [one_le_div hk_pos]; exact_mod_cast hkn
  have hx0_le : (x₀ : ℝ) ≤ (n : ℝ) ^ 2 / 200 := by
    have hfl : (x₀ : ℝ) ≤ (n : ℝ) * (s - 1) / 2 := Nat.floor_le (by nlinarith only [hn_pos, h1s_ge])
    nlinarith only [hfl, hs_hi, hn_pos]
  have hx0_lt_N4 : (x₀ : ℝ) ≤ (N : ℝ) / 4 := by linarith
  have hL2_le : L2_cap ≤ 2 * (n : ℝ) / Real.log (n : ℝ) := by
    dsimp only [L2_cap]
    have hk_eq : (k : ℝ) = (n : ℝ) / s := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
    have hrew : 2 * (k : ℝ) / q_M = 2 * ((n : ℝ) / (q_M * s)) := by rw [hk_eq]; ring
    rw [hrew, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine div_le_div_of_nonneg_left hn_pos.le (by linarith) hqs_ge
  have hFhi_sub_le : ((Nat.ceil (L2_cap / 2) + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / Real.log (n : ℝ) := by
    have hL2_nn : 0 ≤ L2_cap / 2 := by dsimp only [L2_cap]; positivity
    have hceil : (Nat.ceil (L2_cap / 2) : ℝ) < L2_cap / 2 + 1 := Nat.ceil_lt_add_one hL2_nn
    have h2 : (2 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) / 2)
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at this
        linarith
      linarith
    have hmul2 : 2 * (n : ℝ) / Real.log (n : ℝ) = 2 * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    push_cast; linarith
  have hFhi_le_N4 : ((Nat.ceil (L2_cap / 2) + 1 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
    have h1 : 2 * (n : ℝ) / Real.log (n : ℝ) ≤ 2 * (n : ℝ) / 100 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hlogn
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hFhi_sub_le, h1, hN_ge, hnR]
  have hM_le_N4 : (M : ℝ) ≤ (N : ℝ) / 4 := by
    have h1 := (div_le_iff₀ hN_pos).mp hp_le02
    linarith
  have hFmax_lt : x₀ + Nat.ceil (L2_cap / 2) + 1 + M < N := by
    have hsumR : (x₀ : ℝ) + ((Nat.ceil (L2_cap / 2) + 1 : ℕ) : ℝ) + (M : ℝ) < (N : ℝ) := by linarith
    have hcast : ((x₀ + Nat.ceil (L2_cap / 2) + 1 + M : ℕ) : ℝ) < (N : ℝ) := by push_cast at hsumR ⊢; linarith
    exact_mod_cast hcast
  have hx0_lt : x₀ + M < N := by omega
  set p_eff : ℝ := (M : ℝ) / ((N - x₀ : ℕ) : ℝ)
  set q_eff : ℝ := -Real.log (1 - p_eff)
  have hNx0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ ((N - x₀ : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; linarith
  have hNx0_pos : (0 : ℝ) < ((N - x₀ : ℕ) : ℝ) := by linarith
  have hp_eff_ge : p_M ≤ p_eff :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg M) hNx0_pos (by exact_mod_cast Nat.sub_le N x₀)
  have hp_eff_le : p_eff ≤ (4 / 3 : ℝ) * p_M := by
    dsimp only [p_eff, p_M]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (3 / 4 : ℝ) * (N : ℝ)) hNx0_ge
    linarith [show (M : ℝ) / ((3 / 4 : ℝ) * (N : ℝ)) = (4 / 3 : ℝ) * ((M : ℝ) / (N : ℝ)) by ring]
  have hp_eff_lt1 : p_eff < 1 := by linarith
  have hq_eff_ge : q_M ≤ q_eff := by
    dsimp only [q_M, q_eff]
    linarith [Real.log_le_log (by linarith : 0 < 1 - p_eff) (by linarith : 1 - p_eff ≤ 1 - p_M)]
  have hq_eff_pos : 0 < q_eff := lt_of_lt_of_le hq_pos hq_eff_ge
  have hq_eff_le : q_eff ≤ 1 / (18000 : ℝ) ^ 2 := by
    have hq_le_2p : q_eff ≤ p_eff + p_eff ^ 2 := by
      have := le_log_one_sub_quad (show 0 ≤ p_eff by linarith) (show p_eff ≤ 1 / 2 by linarith)
      dsimp only [q_eff]; linarith
    have hp_le_qM : p_M ≤ q_M := by
      dsimp only [q_M]; linarith [log_one_sub_le (show p_M < 1 by linarith)]
    have hsq : p_eff ^ 2 ≤ (3 / 100 : ℝ) * p_eff := by nlinarith only [hp_eff_le, hp_le02, hp_eff_ge, hp_pos]
    have h1 : q_eff ≤ (103 / 100 : ℝ) * ((4 / 3 : ℝ) * q_M) := by nlinarith only [hq_le_2p, hsq, hp_eff_le, hp_le_qM]
    have h2 : (103 / 100 : ℝ) * (4 / 3 : ℝ) * (1 / (25000 : ℝ) ^ 2) ≤ 1 / (18000 : ℝ) ^ 2 := by norm_num
    have hq_small' : q_M ≤ 1 / (25000 : ℝ) ^ 2 := hq_small
    nlinarith only [h1, h2, hq_small']
  -- Mean-matched tilt `ν > 0` and unimodal interior mode `a₀ ≤ n`:
  have hs_lo' : 200 / q_M ≤ s := hs_lo
  have hs_hi' : s ≤ (n : ℝ) / 100 := hs_hi
  have hs_pos : 0 < s := by linarith
  have hs_lt_n : s < (n : ℝ) := by linarith
  obtain ⟨ν, hν_pos, hν_mean⟩ := exists_tiltedMean_eq (by omega : 1 ≤ n) q_eff hs_pos hs_lt_n
  obtain ⟨a₀, ha₀_le, hinc, hdec⟩ := exists_tiltedMode n hν_pos hq_eff_pos.le
  set σ₀_eff := 1 / Real.sqrt q_eff
  have hσ_eff_le : σ₀_eff ≤ 1 / Real.sqrt q_M :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hq_pos) (Real.sqrt_le_sqrt hq_eff_ge)
  have hσ_eff_sq : σ₀_eff ^ 2 = 1 / q_eff := by
    dsimp only [σ₀_eff]; rw [div_pow, one_pow, Real.sq_sqrt hq_eff_pos.le]
  have hs_ge200 : 200 * σ₀_eff ^ 2 ≤ finMean n (tiltedPMF n ν q_eff) := by
    rw [hν_mean, hσ_eff_sq]
    have h1 : 1 / q_eff ≤ 1 / q_M := one_div_le_one_div_of_le hq_pos hq_eff_ge
    linarith [show 200 * (1 / q_M) = 200 / q_M by ring]
  have hs_hi_n : finMean n (tiltedPMF n ν q_eff) + (1 / 2) * σ₀_eff ^ 2 ≤ (n : ℝ) := by
    rw [hν_mean, hσ_eff_sq]
    have h1 : 1 / q_eff ≤ 1 / q_M := one_div_le_one_div_of_le hq_pos hq_eff_ge
    have h2 : 1 / q_M ≤ (n : ℝ) / 2 := by
      linarith [show 200 / q_M = 200 * (1 / q_M) by ring]
    linarith
  have hint := tilted_mode_interior_of_mean hν_pos hq_eff_pos hq_eff_le ha₀_le hinc hdec hs_ge200 hs_hi_n
  have hq_eff_10k : q_eff ≤ 1 / 10000 := le_trans hq_eff_le (by norm_num)
  have hm := tiltedPMF_master_lclt_hypotheses hν_pos hq_eff_pos hq_eff_10k ha₀_le hinc hdec hint.1 hint.2
  have hmean_dist : |s - (a₀ : ℝ)| ≤ 240 * σ₀_eff := by
    have := hm.2.2.2.2.1; rw [hν_mean] at this; exact this
  have ha₀_hi4 : a₀ + ⌊4 * σ₀_eff⌋₊ ≤ n := by
    have ha₀_leR : (a₀ : ℝ) ≤ s + 240 * σ₀_eff := by linarith [(abs_le.mp hmean_dist).1]
    have hfl : (⌊4 * σ₀_eff⌋₊ : ℝ) ≤ 4 * σ₀_eff := Nat.floor_le (by positivity)
    have hsumR : (a₀ : ℝ) + (⌊4 * σ₀_eff⌋₊ : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hsumR
  -- Choose `u₀ := ⌊t_cap - 240 * σ₀_eff⌋₊` and invoke `tiltedPMF_tame_compl_prob_le`!
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le (by positivity) hlogk_ge
  have htcap_ge : 20000 / ε * σ₀_eff ≤ t_cap := by
    have h1 : (20000 / ε) ^ 2 * (1 / q_eff) ≤ (2 + ε / 4) * Real.log (k : ℝ) / q_M := by
      have hdiv_le : 1 / q_eff ≤ 1 / q_M := one_div_le_one_div_of_le hq_pos hq_eff_ge
      have hcoef : (20000 / ε) ^ 2 ≤ (2 + ε / 4) * Real.log (k : ℝ) := by
        have hrew : (20000 / ε) ^ 2 = 4 * (10 : ℝ) ^ 8 / ε ^ 2 := by ring
        have hsmall : 4 * (10 : ℝ) ^ 8 / ε ^ 2 ≤ (10 : ℝ) ^ 10 / ε ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
        have h2ge : 2 ≤ 2 + ε / 4 := by linarith
        nlinarith only [hrew, hsmall, hlogk_ge, h2ge, hlogk_pos]
      have hmul := mul_le_mul hcoef hdiv_le (by positivity) (by positivity)
      linarith [show (2 + ε / 4) * Real.log (k : ℝ) * (1 / q_M) = (2 + ε / 4) * Real.log (k : ℝ) / q_M by ring]
    have hsq_eq : (20000 / ε * σ₀_eff) ^ 2 = (20000 / ε) ^ 2 * (1 / q_eff) := by
      rw [mul_pow, hσ_eff_sq]
    rw [Real.le_sqrt (by positivity) (by positivity), hsq_eq]; exact h1
  have hσ_eff_ge100 : 100 ≤ σ₀_eff := by
    dsimp only [σ₀_eff]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hq_eff_pos)]
    have hsq : Real.sqrt q_eff ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  set u₀ := ⌊t_cap - 240 * σ₀_eff⌋₊
  have hu₀_le : 240 * σ₀_eff + (u₀ : ℝ) ≤ t_cap := by
    have hdiff_nn : 0 ≤ t_cap - 240 * σ₀_eff := by
      have : 240 ≤ 20000 / ε := by rw [le_div_iff₀ hε0]; linarith
      nlinarith only [this, htcap_ge, hσ_eff_ge100]
    linarith [Nat.floor_le hdiff_nn]
  have hu₀_ge : (1 - ε / 64) * t_cap ≤ (u₀ : ℝ) - 1 := by
    have hfl : t_cap - 240 * σ₀_eff - 1 ≤ (u₀ : ℝ) := by linarith [Nat.lt_floor_add_one (t_cap - 240 * σ₀_eff)]
    have h1 : 240 * σ₀_eff + 2 ≤ (ε / 64) * t_cap := by
      have h242 : 242 * σ₀_eff ≤ (ε / 64) * (20000 / ε * σ₀_eff) := by
        have hrew : (ε / 64) * (20000 / ε * σ₀_eff) = (20000 / 64 : ℝ) * σ₀_eff := by
          field_simp [ne_of_gt hε0]
        rw [hrew]; linarith
      have hmul := mul_le_mul_of_nonneg_left htcap_ge (show 0 ≤ ε / 64 by positivity)
      linarith
    linarith
  have hu₀_1 : 1 ≤ u₀ := by
    have : (1 : ℝ) ≤ (u₀ : ℝ) := by
      have : 0 ≤ (1 - ε / 64) * t_cap := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      linarith
    exact_mod_cast this
  have hhigh_eff : Real.sqrt k * σ₀_eff * (3 / 4 : ℝ) ^ k ≤ 1 / 1600 := by
    have h1 := mul_le_mul_of_nonneg_left hσ_eff_le (Real.sqrt_nonneg k)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) k)
    linarith
  have hL2_eff : 2 * (k : ℝ) / q_eff ≤ L2_cap :=
    div_le_div_of_nonneg_left (by positivity) hq_pos hq_eff_ge
  have htame_prob := tiltedPMF_tame_compl_prob_le hk94 hν_pos hq_eff_pos hq_eff_10k ha₀_le hinc hdec
    hint.1 ha₀_hi4 hhigh_eff hν_mean hu₀_1 hu₀_le hL2_eff
  dsimp only at htame_prob
  -- Bound the two RHS terms of `htame_prob.2` by `(1/2) * k^{-ε/32}` each!
  have hterm1_le : 4 * (10 : ℝ) ^ 10 * (k : ℝ) * Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))
      ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have hexp_ge : (1 + ε / 16) * Real.log (k : ℝ) ≤ (q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1) := by
      have hu₀_sq : ((1 - ε / 64) * t_cap) ^ 2 ≤ (u₀ : ℝ) * ((u₀ : ℝ) - 1) := by
        have hnn : 0 ≤ (1 - ε / 64) * t_cap := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        have hu1 : (1 - ε / 64) * t_cap ≤ (u₀ : ℝ) := by linarith
        nlinarith only [hu₀_ge, hu1, hnn]
      have htcap_sq : t_cap ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_M :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) hlogk_pos.le) hq_pos.le)
      have hcoef : 1 + ε / 16 ≤ (1 - ε / 64) ^ 2 * (1 + ε / 8) := by
        have hdiff : (1 - ε / 64) ^ 2 * (1 + ε / 8) - (1 + ε / 16)
            = ε * (1 / 32 - 15 / 4096 * ε + ε ^ 2 / 32768) := by ring
        have hinner : 0 ≤ 1 / 32 - 15 / 4096 * ε + ε ^ 2 / 32768 := by nlinarith only [hε0, hε2]
        nlinarith only [hdiff, hinner, hε0]
      have h1 : (q_M / 2) * ((1 - ε / 64) * t_cap) ^ 2
          = (1 - ε / 64) ^ 2 * (1 + ε / 8) * Real.log (k : ℝ) := by
        rw [mul_pow, htcap_sq]; field_simp [ne_of_gt hq_pos]; ring
      have h2 : (q_M / 2) * ((1 - ε / 64) * t_cap) ^ 2 ≤ (q_eff / 2) * ((u₀ : ℝ) * ((u₀ : ℝ) - 1)) :=
        mul_le_mul (by linarith only [hq_eff_ge]) hu₀_sq (sq_nonneg _) (by linarith only [hq_eff_pos])
      have h3 : (1 + ε / 16) * Real.log (k : ℝ) ≤ (1 - ε / 64) ^ 2 * (1 + ε / 8) * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hlogk_pos.le
      linarith only [h1, h2, h3]
    have hexp_le : Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))
        ≤ (k : ℝ) ^ (-(1 + ε / 16 : ℝ)) := by
      rw [Real.rpow_def_of_pos hk_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hexp_ge])
    have hmul_k : (k : ℝ) * (k : ℝ) ^ (-(1 + ε / 16 : ℝ))
        = (k : ℝ) ^ (-(ε / 32 : ℝ)) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
      have hk1 : (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      conv_lhs => lhs; rw [hk1]
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
      congr 1; ring
    have h4_nn : (0 : ℝ) ≤ 4 * (10 : ℝ) ^ 10 * (k : ℝ) := by positivity
    calc
      4 * (10 : ℝ) ^ 10 * (k : ℝ) * Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))
          ≤ 4 * (10 : ℝ) ^ 10 * (k : ℝ) * (k : ℝ) ^ (-(1 + ε / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le h4_nn
      _ = (4 * (10 : ℝ) ^ 10 * (k : ℝ) ^ (-(ε / 32 : ℝ))) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
            rw [mul_assoc, hmul_k]; ring
      _ ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_pow_small (Real.rpow_nonneg hk_pos.le _)
  have hterm2_le : 1000 * Real.sqrt k * σ₀_eff * (92 / 100 : ℝ) ^ k
      ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hσ_eff_le (show 0 ≤ 1000 * Real.sqrt k by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 92 / 100) k)
    linarith
  set P_tot := sumProb n k (tiltedPMF n ν q_eff) n
  set isTameProf : (Fin k → ℕ) → Prop := fun α =>
    (∀ c : Fin k, |(α c : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap) ∧
    (∑ c : Fin k, ((α c : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2) ≤ L2_cap
  set P_bad := ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ¬ isTameProf (fun c => (α c : ℕ))),
    ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)
  have hPtot_pos : 0 < P_tot := htame_prob.1
  have hratio_le : P_bad / P_tot ≤ (k : ℝ) ^ (-(ε / 32 : ℝ)) := by linarith [htame_prob.2]
  have hk_pow_le_half : (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 / 2 := by
    have hnn : 0 ≤ (k : ℝ) ^ (-(ε / 32 : ℝ)) := Real.rpow_nonneg hk_pos.le _
    linarith
  have hPbad_lt : P_bad < P_tot := by
    have h1 : P_bad ≤ (1 / 2 : ℝ) * P_tot := (div_le_iff₀ hPtot_pos).mp (le_trans hratio_le hk_pow_le_half)
    linarith
  -- Apply `gnm_tame_mass_ratio_bound` and bound `err ≤ 1 / 2` so `exp err ≤ 2`!
  have hgnm := gnm_tame_mass_ratio_bound (n := n) (M := M) (k := k)
    (t_cap := t_cap) (L2_cap := L2_cap) (ν := ν) (by omega) hν_pos (by dsimp only [L2_cap]; positivity)
    hx0_lt hFmax_lt
  dsimp only at hgnm
  have hgnm_res := hgnm.resolve_right (not_le.mpr hPbad_lt)
  set F_hi := x₀ + Nat.ceil (L2_cap / 2) + 1
  set err : ℝ := (M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) ^ 2 / (((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ))
  have herr_le : err ≤ 1 / 2 := by
    have hNFM_ge : (N : ℝ) / 4 ≤ ((N - F_hi - M : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      dsimp only [F_hi]; push_cast at hFhi_le_N4 ⊢; linarith only [hx0_lt_N4, hFhi_le_N4, hM_le_N4]
    have hdiff_eq : ((F_hi - x₀ : ℕ) : ℝ) = ((Nat.ceil (L2_cap / 2) + 1 : ℕ) : ℝ) := by
      dsimp only [F_hi]; congr 1; omega
    have hden_ge : (3 / 16 : ℝ) * (N : ℝ) ^ 2 ≤ ((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ) := by
      have h1 := mul_le_mul hNx0_ge hNFM_ge (by linarith only [hN_pos]) (by linarith only [hNx0_pos])
      linarith only [h1]
    have hnum_le : (M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) ^ 2
        ≤ (2 / Real.log (n : ℝ)) * (N : ℝ) * (4 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2) := by
      have hM_le : (M : ℝ) ≤ (2 / Real.log (n : ℝ)) * (N : ℝ) := (div_le_iff₀ hN_pos).mp hp_hi
      have hsq : ((F_hi - x₀ : ℕ) : ℝ) ^ 2 ≤ (2 * (n : ℝ) / Real.log (n : ℝ)) ^ 2 := by
        rw [hdiff_eq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hFhi_sub_le 2
      have h1 := mul_le_mul hM_le hsq (sq_nonneg _) (by positivity)
      rwa [show (2 * (n : ℝ) / Real.log (n : ℝ)) ^ 2 = 4 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 by ring] at h1
    have hden_pos : 0 < ((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ) :=
      mul_pos hNx0_pos (by linarith only [hNFM_ge, hN_pos])
    dsimp only [err]
    rw [div_le_iff₀ hden_pos]
    have h4n2 : 4 * (n : ℝ) ^ 2 ≤ 16 * (N : ℝ) := by linarith only [hN_ge]
    have hlog2 : (10 : ℝ) ^ 4 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
    have hlog3 : (10 : ℝ) ^ 6 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn, hlog2]
    have hfrac_le : (2 / Real.log (n : ℝ)) * (N : ℝ) * (4 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2)
        ≤ 32 / (10 : ℝ) ^ 6 * (N : ℝ) ^ 2 := by
      have hrew : (2 / Real.log (n : ℝ)) * (N : ℝ) * (4 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2)
          = (8 * (n : ℝ) ^ 2) * (N : ℝ) / (Real.log (n : ℝ)) ^ 3 := by ring
      rw [hrew, div_le_iff₀ (by positivity)]
      have h1 : 8 * (n : ℝ) ^ 2 * (N : ℝ) ≤ 32 * (N : ℝ) ^ 2 := by nlinarith only [h4n2, hN_pos]
      have h2 : 32 * (N : ℝ) ^ 2 ≤ 32 / (10 : ℝ) ^ 6 * (N : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
        have hrew2 : 32 / (10 : ℝ) ^ 6 * (N : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3
            = 32 * (N : ℝ) ^ 2 * ((Real.log (n : ℝ)) ^ 3 / (10 : ℝ) ^ 6) := by ring
        rw [hrew2]
        have hge1 : 1 ≤ (Real.log (n : ℝ)) ^ 3 / (10 : ℝ) ^ 6 := (one_le_div (by positivity)).mpr hlog3
        nlinarith only [hge1, sq_nonneg (N : ℝ)]
      linarith
    linarith
  have hexp_err : Real.exp err ≤ 2 := by
    refine le_trans (Real.exp_le_exp.mpr herr_le) ?_
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hPdiff_ge : (1 / 2 : ℝ) * P_tot ≤ P_tot - P_bad := by
    have := (div_le_iff₀ hPtot_pos).mp (le_trans hratio_le hk_pow_le_half); linarith
  have hfrac_bad : P_bad / (P_tot - P_bad) ≤ 2 * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have hPbad_nn : 0 ≤ P_bad :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν_pos q_eff _
    calc
      P_bad / (P_tot - P_bad) ≤ P_bad / ((1 / 2 : ℝ) * P_tot) :=
          div_le_div_of_nonneg_left hPbad_nn (by positivity) hPdiff_ge
      _ = 2 * (P_bad / P_tot) := by ring
      _ ≤ 2 * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by linarith
  have hcoef_le : Real.exp err * (P_bad / (P_tot - P_bad)) ≤ 4 * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have hmul := mul_le_mul hexp_err hfrac_bad (div_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν_pos q_eff _)
      (by linarith)) zero_le_two
    linarith
  -- Show `0 < E[Y_all]` via `Z_all_gnm_ge_equitable`, which forces `0 < E[Y_tame]`!
  have hEall_pos : 0 < gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
    have hFeq_lt : M + equitableMonoPairs n k < N := by
      have hFeq_le : (equitableMonoPairs n k : ℝ) ≤ (n : ℝ) * (s + 1) / 2 := by
        set b := n / k
        set r := n % k
        have hb_le : (b : ℝ) ≤ s := by
          dsimp only [s, b]; rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
        have hch1 : 2 * (b.choose 2) = b * (b - 1) := by
          rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self b).two_dvd
        have hch2 : 2 * ((b + 1).choose 2) = (b + 1) * b := by
          rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
          have hev : Even ((b + 1) * b) := by rw [mul_comm]; exact Nat.even_mul_succ_self b
          exact Nat.div_mul_cancel hev.two_dvd
        have hnat : 2 * equitableMonoPairs n k ≤ n * (b + 1) := by
          unfold equitableMonoPairs
          change 2 * ((k - r) * b.choose 2 + r * (b + 1).choose 2) ≤ n * (b + 1)
          have h1 : 2 * ((k - r) * b.choose 2 + r * (b + 1).choose 2)
              = (k - r) * (b * (b - 1)) + r * ((b + 1) * b) := by
            have ha : 2 * ((k - r) * b.choose 2) = (k - r) * (2 * b.choose 2) := by ring
            have hb' : 2 * (r * (b + 1).choose 2) = r * (2 * (b + 1).choose 2) := by ring
            rw [mul_add, ha, hb', hch1, hch2]
          have hsum_eq : (k - r) * b + r * (b + 1) = n := by
            have hr_lt : r < k := Nat.mod_lt n (by omega)
            have hdiv : k * b + r = n := by have := Nat.div_add_mod n k; omega
            have hkr : (k - r) + r = k := by omega
            calc (k - r) * b + r * (b + 1) = ((k - r) + r) * b + r := by ring
              _ = k * b + r := by rw [hkr]
              _ = n := hdiv
          have hA : (k - r) * (b * (b - 1)) ≤ ((k - r) * b) * (b + 1) := by
            have : (k - r) * (b * (b - 1)) = ((k - r) * b) * (b - 1) := by ring
            rw [this]; exact Nat.mul_le_mul_left _ (le_trans (Nat.sub_le b 1) (Nat.le_succ b))
          have hB : r * ((b + 1) * b) ≤ (r * (b + 1)) * (b + 1) := by
            have : r * ((b + 1) * b) = (r * (b + 1)) * b := by ring
            rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ b)
          calc
            2 * ((k - r) * b.choose 2 + r * (b + 1).choose 2)
                = (k - r) * (b * (b - 1)) + r * ((b + 1) * b) := h1
            _ ≤ ((k - r) * b) * (b + 1) + (r * (b + 1)) * (b + 1) := Nat.add_le_add hA hB
            _ = ((k - r) * b + r * (b + 1)) * (b + 1) := by ring
            _ = n * (b + 1) := by rw [hsum_eq]
        have hR : 2 * (equitableMonoPairs n k : ℝ) ≤ (n : ℝ) * ((b : ℝ) + 1) := by exact_mod_cast hnat
        have hmul : (n : ℝ) * ((b : ℝ) + 1) ≤ (n : ℝ) * (s + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
        linarith
      have hFeq_N4 : (equitableMonoPairs n k : ℝ) ≤ (N : ℝ) / 4 := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hFeq_le, hs_hi', hN_ge, hnR]
      have hsumR : (M : ℝ) + (equitableMonoPairs n k : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast (show ((M + equitableMonoPairs n k : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith)
    have hZpos : 0 < Z_all_gnm n M k :=
      lt_of_lt_of_le (Real.exp_pos _) (Z_all_gnm_ge_equitable (by omega) (by omega) hkn hFeq_lt)
    rw [Z_all_gnm_eq_div_factorial] at hZpos
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hZpos
  have hEtame_nn : 0 ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hEtame_pos : 0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := by
    by_contra hle; push Not at hle
    have h0 : gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) = 0 := le_antisymm hle hEtame_nn
    rw [h0, sub_zero, mul_zero] at hgnm_res
    linarith
  refine ⟨hEtame_pos, ?_⟩
  rw [div_le_iff₀ hEtame_pos]
  exact le_trans hgnm_res (mul_le_mul_of_nonneg_right hcoef_le hEtame_pos.le)

set_option maxHeartbeats 800000 in
/-- **Single-Scale Engine 2 Region-I Bound (`gnmSecondMomentRegion A (isRegionI 3) ≤ 1 + n^{-1/20}`):**
Deterministic wrapper combining `gnm_secondMomentRegion_le_of_profile_avg`,
`engine2_regionI_profile_avg_le`, and `poisson_tail_le_geom` / `poisson_prefix_ge`
at `Q_max = n^{0.92}`, `C_max = ⌊10 * s_max^2 + 10 * log n⌋₊`, `q_cut = n / 10`. -/
theorem engine2_regionI_single {n M k s_max : ℕ} {t_cap L2_cap : ℝ}
    (hn : 10000 ≤ n) (_hk : 1 ≤ k) (hs_max : 1 ≤ s_max)
    (hM_lt : M < n.choose 2)
    (hEpos : 0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)))
    (hs_ub : (n : ℝ) / (k : ℝ) + t_cap ≤ (s_max : ℝ))
    (hs_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ))
    (hlogn : 100 ≤ Real.log (n : ℝ))
    (hp_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ))
    (hps2 : ((M : ℝ) / (n.choose 2 : ℝ)) * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 1000)
    (hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ)) :
    gnmSecondMomentRegion (n := n) (m := M) (tameColorings n k t_cap L2_cap) (isRegionI 3)
      ≤ 1 + (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  set N := n.choose 2
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set A := tameColorings n k t_cap L2_cap
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hp_le02 : p_M ≤ 1 / 50 := by
    have : 2 / Real.log (n : ℝ) ≤ 2 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn
    linarith
  -- Useful power comparisons from `hn04 : 10^6 ≤ n^{0.04}`:
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  -- Every `σ ∈ A` has class sizes `≤ s_max` and `F(σ) ≤ n * s_max / 2`.
  have hclass_le : ∀ σ ∈ A, ∀ c : Fin k, (colorClassFinset σ c).card ≤ s_max := by
    intro σ hσ c
    have hpt := (Finset.mem_filter.mp hσ).2.1 c
    have hleR : ((colorClassFinset σ c).card : ℝ) ≤ (s_max : ℝ) := by
      linarith [(abs_le.mp hpt).2]
    exact_mod_cast hleR
  have hF_le : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := by
    intro σ hσ
    rw [card_monoEdges σ]
    have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc_le : ((colorClassFinset σ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hclass_le σ hσ c
      have hc_nn : (0 : ℝ) ≤ ((colorClassFinset σ c).card : ℝ) := Nat.cast_nonneg _
      nlinarith only [hc_le, hc_nn]
    have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by
      exact_mod_cast sum_card_colorClassFinset σ
    push_cast
    calc
      ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s_max : ℝ) / 2 := hsum
      _ = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ)) * (s_max : ℝ) / 2 := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
      _ = (n : ℝ) * (s_max : ℝ) / 2 := by rw [htot]
  have hF_le_N8 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 8 := by
    intro σ hσ
    have h1 := hF_le σ hσ
    have h2 : (s_max : ℝ) ≤ (n : ℝ) / 16 := by
      have h84 : (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) ^ (4 / 100 : ℝ) * (n : ℝ) ^ (80 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hge16 : (16 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) := by
        have h80 : (1 : ℝ) ≤ (n : ℝ) ^ (80 / 100 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
        nlinarith only [h84, hn04, h80]
      have hprod : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hs_rpow, hge16, hprod, hrpow_pos (16 / 100 : ℝ)]
    nlinarith only [h1, h2, hN_ge, hn_pos]
  have hM_le_N4 : (M : ℝ) ≤ (N : ℝ) / 4 := by
    have := (div_le_iff₀ hN_pos).mp hp_le02; linarith
  have hprof_inv : ∀ σ τ : Fin n → Fin k,
      (∀ c : Fin k, (colorClassFinset σ c).card = (colorClassFinset τ c).card) → (σ ∈ A ↔ τ ∈ A) := by
    intro σ τ heq
    simp only [A, tameColorings, Finset.mem_filter, Finset.mem_univ, true_and, heq]
  have hF_sum_le : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card + M ≤ N := by
    intro σ hσ τ hτ
    have h1 := hF_le_N8 σ hσ
    have h2 := hF_le_N8 τ hτ
    have hR : ((monoEdges σ).card : ℝ) + ((monoEdges τ).card : ℝ) + (M : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hR
  classical
  refine gnm_secondMomentRegion_le_of_profile_avg A (isRegionI 3) hM_lt.le hprof_inv
    (fun σ hσ τ hτ => by have := hF_sum_le σ hσ τ hτ; omega)
    (fun σ hσ => by have := hF_sum_le σ hσ σ hσ; omega) hEpos ?_
  -- Uniform profile-average bound `≤ 1 + n^{-1/20}` for every `σ, τ₀ ∈ A`:
  intro σ hσ τ₀ hτ₀
  set F₁ := (monoEdges σ).card
  set F₂ := (monoEdges τ₀).card
  set lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
  set c₀ : ℕ := min (Nat.floor lam) (min F₁ F₂)
  set C_max : ℕ := Nat.floor (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ))
  set q_cut : ℕ := n / 10
  set Q_max : ℝ := (n : ℝ) ^ (92 / 100 : ℝ)
  have hlam_le : lam ≤ (s_max : ℝ) ^ 2 := by
    dsimp only [lam]
    have h1 := hF_le σ hσ
    have h2 := hF_le τ₀ hτ₀
    have hmul : (F₁ : ℝ) * (F₂ : ℝ) ≤ ((n : ℝ) * (s_max : ℝ) / 2) * ((n : ℝ) * (s_max : ℝ) / 2) :=
      mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    rw [div_le_iff₀ hN_pos]
    nlinarith only [hmul, hN_ge, sq_nonneg (s_max : ℝ)]
  have hs2_le : (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (32 / 100 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 2
    have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 2 = (n : ℝ) ^ (32 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith
  have hC_le : (C_max : ℝ) ≤ 20 * (n : ℝ) ^ (32 / 100 : ℝ) := by
    have hfl : (C_max : ℝ) ≤ 10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have hlog_le32 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (32 / 100 : ℝ) :=
      le_trans hlog_rpow (hrpow_mono _ _ (by norm_num))
    linarith
  have hC_ge : 10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ) - 1 ≤ (C_max : ℝ) := by
    linarith [Nat.lt_floor_add_one (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ))]
  have hQ_half : (C_max : ℝ) * (s_max : ℝ) ^ 2 ≤ Q_max / 2 := by
    have h1 : (C_max : ℝ) * (s_max : ℝ) ^ 2 ≤ 20 * (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (32 / 100 : ℝ) :=
      mul_le_mul hC_le hs2_le (sq_nonneg _) (by positivity)
    have h64 : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (32 / 100 : ℝ) = (n : ℝ) ^ (64 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h92 : (n : ℝ) ^ (92 / 100 : ℝ) = (n : ℝ) ^ (28 / 100 : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h28 : (40 : ℝ) ≤ (n : ℝ) ^ (28 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
    dsimp only [Q_max]
    nlinarith only [h1, h64, h92, h28, hrpow_pos (64 / 100 : ℝ)]
  have hCq : C_max < q_cut := by
    have h32_small : 20 * (n : ℝ) ^ (32 / 100 : ℝ) + 2 ≤ (n : ℝ) / 10 := by
      have h68 : (220 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      have hmul : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (68 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h32_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (32 / 100 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      nlinarith only [h68, hmul, h32_ge1]
    have hq_ge : (n : ℝ) / 10 - 1 ≤ (q_cut : ℝ) := by
      have hnat : n < 10 * (n / 10) + 10 := by omega
      have hR : (n : ℝ) < 10 * ((n / 10 : ℕ) : ℝ) + 10 := by exact_mod_cast hnat
      dsimp only [q_cut]; linarith
    have hlt : (C_max : ℝ) < (q_cut : ℝ) := by linarith
    exact_mod_cast hlt
  have hqn : 2 * q_cut < n := by dsimp only [q_cut]; omega
  have hF_pos_ge : (n : ℝ) / 2 ≤ (n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2 := by
    have hq_le : (q_cut : ℝ) ≤ (n : ℝ) / 10 := by
      dsimp only [q_cut]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 10
    have hs2_n10 : 2 * (s_max : ℝ) ^ 2 ≤ (n : ℝ) / 10 := by
      have h68 : (20 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      have hmul : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (68 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hs2_le, h68, hmul, hrpow_pos (32 / 100 : ℝ)]
    linarith
  have havg := engine2_regionI_profile_avg_le (n := n) (m := M) (k := k) (s_max := s_max)
    (C_max := C_max) (q_cut := q_cut) (c₀ := c₀) (by omega) hs_max hM_lt σ τ₀
    (hclass_le σ hσ) (hclass_le τ₀ hτ₀) (hF_sum_le σ hσ τ₀ hτ₀)
    (le_trans (min_le_right _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (min_le_right _ _))
    (hrpow_pos (92 / 100 : ℝ)) hQ_half hCq hqn (by linarith)
  dsimp only at havg
  refine le_trans havg ?_
  -- Bound each of the 4 terms on the RHS of `havg` cleanly!
  set M0 : ℕ := N - F₁ - F₂ + c₀ + 1
  set θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ))
  set f_den : ℝ := 2 * ((n : ℝ) - 2 * (C_max : ℝ) - 2 * (s_max : ℝ) ^ 2)
  set α₂ : ℝ := (2 * lam * ((n : ℝ) - 1) + Q_max) / f_den
  set α_mid : ℝ := (n : ℝ) * (s_max : ℝ) ^ 2 / (2 * ((n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2))
  set E_cancel : ℝ :=
    lam * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)))
      + ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
  have hM0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M0 : ℝ) := by
    have h1 := hF_le_N8 σ hσ
    have h2 := hF_le_N8 τ₀ hτ₀
    have hle : F₁ + F₂ ≤ N := by have := hF_sum_le σ hσ τ₀ hτ₀; omega
    dsimp only [M0]
    have hcast : ((N - F₁ - F₂ + c₀ + 1 : ℕ) : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
      have : N - F₁ - F₂ = N - (F₁ + F₂) := by omega
      rw [Nat.cast_add, Nat.cast_add, this, Nat.cast_sub hle, Nat.cast_add]; ring
    rw [hcast]; linarith only [h1, h2, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ (c₀ : ℝ))]
  have hM0m_ge : (N : ℝ) / 2 ≤ ((M0 - M : ℕ) : ℝ) := by
    have hle : M ≤ M0 := by have := hF_sum_le σ hσ τ₀ hτ₀; dsimp only [M0]; omega
    rw [Nat.cast_sub hle]; linarith
  have hNm_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub hM_lt.le]; linarith
  have hexpθ_sub : Real.exp θ - 1 ≤ 2 * p_M := by
    have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by linarith
    have hM0m_pos : (0 : ℝ) < ((M0 - M : ℕ) : ℝ) := by linarith
    have hexp_eq : Real.exp θ = (M0 : ℝ) / ((M0 - M : ℕ) : ℝ) :=
      Real.exp_log (div_pos hM0_pos hM0m_pos)
    have hsub : (M0 : ℝ) / ((M0 - M : ℕ) : ℝ) - 1 = (M : ℝ) / ((M0 - M : ℕ) : ℝ) := by
      have hle : M ≤ M0 := by have := hF_sum_le σ hσ τ₀ hτ₀; dsimp only [M0]; omega
      have hc : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub hle
      field_simp [ne_of_gt hM0m_pos]; linarith
    rw [hexp_eq, hsub]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (N : ℝ) / 2) hM0m_ge
    linarith [show (M : ℝ) / ((N : ℝ) / 2) = 2 * p_M by dsimp only [p_M]; ring]
  have hθ_le : θ ≤ 2 * p_M := by
    have h1 : θ ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
    linarith
  have hθ_nn : 0 ≤ θ := by
    dsimp only [θ]
    refine Real.log_nonneg ((one_le_div (by linarith)).mpr ?_)
    exact_mod_cast Nat.sub_le M0 M
  have hexpθ_le2 : Real.exp θ ≤ 2 := by linarith
  -- Bound `E_cancel ≤ (1/8) * n^{-0.05}`:
  have hEcancel_le : E_cancel ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hc0_le : (c₀ : ℝ) ≤ lam := le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by dsimp only [lam]; positivity))
    have hF1_le := hF_le σ hσ
    have hF2_le := hF_le τ₀ hτ₀
    have ht1 : lam * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)))
        ≤ 16 * (s_max : ℝ) ^ 3 / (n : ℝ) := by
      have hden_ge : (3 / 8 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ) := by
        have := mul_le_mul hM0m_ge hNm_ge (by positivity) (by positivity); linarith
      have hM_le : (M : ℝ) ≤ (N : ℝ) / 50 := by linarith only [(div_le_iff₀ hN_pos).mp hp_le02]
      have hnum_le : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) ≤ ((N : ℝ) / 50) * ((n : ℝ) * (s_max : ℝ)) :=
        mul_le_mul hM_le (by linarith only [hF1_le, hF2_le]) (by positivity) (by linarith only [hN_pos])
      have hdiv : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))
          ≤ 16 * (s_max : ℝ) / (n : ℝ) := by
        rw [div_le_iff₀ (mul_pos (by linarith only [hM0m_ge, hN_pos]) (by linarith only [hNm_ge, hN_pos]))]
        have h1 : 16 * (s_max : ℝ) / (n : ℝ) * ((3 / 8 : ℝ) * (N : ℝ) ^ 2)
            = 6 * (s_max : ℝ) * ((N : ℝ) / (n : ℝ)) * (N : ℝ) := by field_simp [ne_of_gt hn_pos]; ring
        have hNn : (n : ℝ) / 4 ≤ (N : ℝ) / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith
        have h2 : ((N : ℝ) / 50) * ((n : ℝ) * (s_max : ℝ)) ≤ 6 * (s_max : ℝ) * ((N : ℝ) / (n : ℝ)) * (N : ℝ) := by
          have hs_nn : (0 : ℝ) ≤ (s_max : ℝ) := Nat.cast_nonneg s_max
          have h2a : (n : ℝ) / 50 ≤ 6 * ((N : ℝ) / (n : ℝ)) := by linarith only [hNn, hn_pos]
          have h2b := mul_le_mul_of_nonneg_right h2a (mul_nonneg hN_pos.le hs_nn)
          linarith only [h2b,
            show ((N : ℝ) / 50) * ((n : ℝ) * (s_max : ℝ)) = ((n : ℝ) / 50) * ((N : ℝ) * (s_max : ℝ)) by ring,
            show 6 * (s_max : ℝ) * ((N : ℝ) / (n : ℝ)) * (N : ℝ) = (6 * ((N : ℝ) / (n : ℝ))) * ((N : ℝ) * (s_max : ℝ)) by ring]
        have h3 : 16 * (s_max : ℝ) / (n : ℝ) * ((3 / 8 : ℝ) * (N : ℝ) ^ 2)
            ≤ 16 * (s_max : ℝ) / (n : ℝ) * (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
        linarith only [hnum_le, h1, h2, h3]
      have hmul := mul_le_mul hlam_le hdiv (by positivity) (sq_nonneg _)
      linarith [show (s_max : ℝ) ^ 2 * (16 * (s_max : ℝ) / (n : ℝ)) = 16 * (s_max : ℝ) ^ 3 / (n : ℝ) by ring]
    have ht2 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
        ≤ 16 * (s_max : ℝ) ^ 3 / (n : ℝ) := by
      have hMN_le : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hF1c0 : (F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ) ≤ 2 * (s_max : ℝ) ^ 3 / (n : ℝ) := by
        rw [div_le_iff₀ hN_pos]
        have hmul : (F₁ : ℝ) * (c₀ : ℝ) ≤ ((n : ℝ) * (s_max : ℝ) / 2) * (s_max : ℝ) ^ 2 :=
          mul_le_mul hF1_le (le_trans hc0_le hlam_le) (Nat.cast_nonneg _) (by positivity)
        have h1 : 2 * (s_max : ℝ) ^ 3 / (n : ℝ) * ((n : ℝ) ^ 2 / 4) = (n : ℝ) * (s_max : ℝ) ^ 3 / 2 := by
          field_simp [ne_of_gt hn_pos]; ring
        have h2 : 2 * (s_max : ℝ) ^ 3 / (n : ℝ) * ((n : ℝ) ^ 2 / 4) ≤ 2 * (s_max : ℝ) ^ 3 / (n : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hN_ge (by positivity)
        nlinarith only [hmul, h1, h2]
      have hnn : 0 ≤ (F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ) := div_nonneg (by positivity) hN_pos.le
      have hmul := mul_le_mul hMN_le hF1c0 hnn zero_le_one
      have hs3_nn : 0 ≤ (s_max : ℝ) ^ 3 / (n : ℝ) := div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hn_pos.le
      have h2_16 : 1 * (2 * (s_max : ℝ) ^ 3 / (n : ℝ)) ≤ 16 * (s_max : ℝ) ^ 3 / (n : ℝ) := by
        have h1 : 1 * (2 * (s_max : ℝ) ^ 3 / (n : ℝ)) = 2 * ((s_max : ℝ) ^ 3 / (n : ℝ)) := by ring
        have h2 : 16 * (s_max : ℝ) ^ 3 / (n : ℝ) = 16 * ((s_max : ℝ) ^ 3 / (n : ℝ)) := by ring
        linarith only [h1, h2, hs3_nn]
      linarith only [hmul, h2_16]
    have hs3_le : 32 * (s_max : ℝ) ^ 3 / (n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hs3 : (s_max : ℝ) ^ 3 ≤ (n : ℝ) ^ (48 / 100 : ℝ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 3
        have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 3 = (n : ℝ) ^ (48 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h1, h2]
      rw [div_le_iff₀ hn_pos]
      have hmul : (n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (95 / 100 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have hsplit : (n : ℝ) ^ (95 / 100 : ℝ) = (n : ℝ) ^ (47 / 100 : ℝ) * (n : ℝ) ^ (48 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h47 : (256 : ℝ) ≤ (n : ℝ) ^ (47 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [hs3, hmul, hsplit, h47, hrpow_pos (48 / 100 : ℝ)]
    have hsum32 : 16 * (s_max : ℝ) ^ 3 / (n : ℝ) + 16 * (s_max : ℝ) ^ 3 / (n : ℝ) = 32 * (s_max : ℝ) ^ 3 / (n : ℝ) := by ring
    dsimp only [E_cancel]; linarith only [ht1, ht2, hsum32, hs3_le]
  -- Bound `(α₂ - lam) * (exp θ - 1) ≤ (1/8) * n^{-0.05}`:
  have hfden_ge : (n : ℝ) ≤ f_den := by
    have hCqR : (C_max : ℝ) ≤ (q_cut : ℝ) := by exact_mod_cast hCq.le
    dsimp only [f_den]; linarith
  have hα₂_diff_le : (α₂ - lam) * (Real.exp θ - 1) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hdiff_eq : α₂ - lam = (2 * lam * (2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1) + Q_max) / f_den := by
      dsimp only [α₂, f_den]
      field_simp [show (n : ℝ) - 2 * (C_max : ℝ) - 2 * (s_max : ℝ) ^ 2 ≠ 0 by linarith]; ring
    have hnum_le : 2 * lam * (2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1) + Q_max ≤ 2 * Q_max := by
      have h1 : 2 * lam * (2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1)
          ≤ 2 * (n : ℝ) ^ (32 / 100 : ℝ) * (42 * (n : ℝ) ^ (32 / 100 : ℝ)) := by
        have hlam32 : lam ≤ (n : ℝ) ^ (32 / 100 : ℝ) := le_trans hlam_le hs2_le
        have hbr : 2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1 ≤ 42 * (n : ℝ) ^ (32 / 100 : ℝ) := by linarith
        have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
        have hbr_nn : 0 ≤ 2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1 := by
          have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
          have hC_nn : (0 : ℝ) ≤ (C_max : ℝ) := Nat.cast_nonneg C_max
          nlinarith only [hs1, hC_nn]
        exact mul_le_mul (by linarith) hbr hbr_nn (by positivity)
      have h64 : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (32 / 100 : ℝ) = (n : ℝ) ^ (64 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h92 : Q_max = (n : ℝ) ^ (28 / 100 : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) := by
        dsimp only [Q_max]; rw [← Real.rpow_add hn_pos]; norm_num
      have h28 : (84 : ℝ) ≤ (n : ℝ) ^ (28 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [h1, h64, h92, h28, hrpow_pos (64 / 100 : ℝ)]
    have hα₂_diff : α₂ - lam ≤ 2 * Q_max / (n : ℝ) := by
      rw [hdiff_eq]
      exact le_trans (div_le_div_of_nonneg_right hnum_le (by linarith))
        (div_le_div_of_nonneg_left (by dsimp only [Q_max]; positivity) hn_pos hfden_ge)
    have hmul : (α₂ - lam) * (Real.exp θ - 1) ≤ (2 * Q_max / (n : ℝ)) * (2 * p_M) := by
      have hexp_nn : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
      exact mul_le_mul hα₂_diff hexpθ_sub hexp_nn (by dsimp only [Q_max]; positivity)
    have hbound : (2 * Q_max / (n : ℝ)) * (2 * p_M) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hQn : Q_max / (n : ℝ) = (n : ℝ) ^ (-(8 / 100 : ℝ)) := by
        dsimp only [Q_max]
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]; norm_num
      have hrew : (2 * Q_max / (n : ℝ)) * (2 * p_M) = 4 * p_M * (n : ℝ) ^ (-(8 / 100 : ℝ)) := by
        rw [← hQn]; ring
      rw [hrew]
      have h85 : (n : ℝ) ^ (-(8 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := hrpow_mono _ _ (by norm_num)
      have h4p : 4 * p_M ≤ 1 / 8 := by linarith
      nlinarith only [h85, h4p, hrpow_pos (-(8 / 100 : ℝ)), hrpow_pos (-(1 / 20 : ℝ))]
    linarith
  -- Bound the Poisson prefix denominator `≥ 1 - (1/8) * n^{-0.05}` via `poisson_prefix_ge`:
  have hα₂_nn : 0 ≤ α₂ := by
    dsimp only [α₂, lam, Q_max]
    have hn1 : 0 ≤ (n : ℝ) - 1 := by linarith only [hn_ge1]
    have hlam_nn : 0 ≤ (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ) := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN_pos.le
    exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hlam_nn) hn1) (hrpow_pos _).le)
      (by linarith only [hfden_ge, hn_pos])
  have h4α₂ : 4 * α₂ ≤ ((C_max + 1 : ℕ) : ℝ) := by
    have hnum_le : 2 * lam * ((n : ℝ) - 1) + Q_max ≤ 2 * (s_max : ℝ) ^ 2 * (n : ℝ) + (n : ℝ) := by
      have h1 : 2 * lam * ((n : ℝ) - 1) ≤ 2 * (s_max : ℝ) ^ 2 * (n : ℝ) := by
        have : 0 ≤ (n : ℝ) - 1 := by linarith
        nlinarith only [hlam_le, this, sq_nonneg (s_max : ℝ)]
      have hQ_le_n : Q_max ≤ (n : ℝ) := by
        dsimp only [Q_max]
        calc (n : ℝ) ^ (92 / 100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono (92 / 100 : ℝ) 1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one (n : ℝ)
      linarith only [h1, hQ_le_n]
    have hα₂_le : α₂ ≤ 2 * (s_max : ℝ) ^ 2 + 1 := by
      dsimp only [α₂]
      refine le_trans (div_le_div_of_nonneg_right hnum_le (by linarith only [hfden_ge, hn_pos])) ?_
      refine le_trans (div_le_div_of_nonneg_left (by positivity) hn_pos hfden_ge) ?_
      have hrew : (2 * (s_max : ℝ) ^ 2 * (n : ℝ) + (n : ℝ)) / (n : ℝ) = 2 * (s_max : ℝ) ^ 2 + 1 := by
        field_simp [ne_of_gt hn_pos]
      linarith only [hrew]
    push_cast; linarith only [hα₂_le, hC_ge, hlogn]
  have hgeom_C : 4 * (3 / 4 : ℝ) ^ (C_max + 1) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hC1_ge : 10 * Real.log (n : ℝ) ≤ ((C_max + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith only [hC_ge, sq_nonneg (s_max : ℝ)]
    have hlog34 : Real.log (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) := by
      have h := log_one_sub_le (x := 1 / 4) (by norm_num)
      linarith [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
    have hpow_le : (3 / 4 : ℝ) ^ (C_max + 1) ≤ (n : ℝ) ^ (-(25 / 10 : ℝ)) := by
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 3 / 4) (C_max + 1)),
          Real.log_pow, Real.rpow_def_of_pos hn_pos]
      exact Real.exp_le_exp.mpr (by nlinarith only [hC1_ge, hlog34, hlogn])
    have h25 : (n : ℝ) ^ (-(25 / 10 : ℝ)) = (n : ℝ) ^ (-(49 / 20 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hinv : (n : ℝ) ^ (-(49 / 20 : ℝ)) ≤ 1 / 32 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      exact le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
    nlinarith only [hpow_le, h25, hinv, hrpow_pos (-(1 / 20 : ℝ))]
  have hden_ge : 1 - (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))
      ≤ ∑ r ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ r / (r.factorial : ℝ) :=
    le_trans (by linarith) (poisson_prefix_ge C_max hα₂_nn h4α₂)
  -- Term 1 bound: `exp(E_cancel + (α₂ - lam)*(exp θ - 1)) / den ≤ 1 + (3/4) * n^{-0.05}`!
  have hn05_small : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 100 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    exact le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
  have hterm1 :
      Real.exp (E_cancel + (α₂ - lam) * (Real.exp θ - 1))
          / (∑ r ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ r / (r.factorial : ℝ))
        ≤ 1 + (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hu : E_cancel + (α₂ - lam) * (Real.exp θ - 1) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by linarith
    have hexp_le : Real.exp (E_cancel + (α₂ - lam) * (Real.exp θ - 1))
        ≤ 1 + (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      refine le_trans (Real.exp_le_exp.mpr hu) ?_
      have hq := exp_quad_upper_on_interval (u := (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))) (by linarith)
      nlinarith only [hq, hn05_small, hrpow_pos (-(1 / 20 : ℝ))]
    have hden_pos : 0 < ∑ r ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ r / (r.factorial : ℝ) := by linarith
    rw [div_le_iff₀ hden_pos]
    have h1 : (1 + (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))) * (1 - (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)))
        ≤ (1 + (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)))
            * (∑ r ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ r / (r.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hden_ge (by positivity)
    nlinarith only [hexp_le, h1, hn05_small, hrpow_pos (-(1 / 20 : ℝ))]
  -- Bound the prefactor `exp(E_cancel - lam * (exp θ - 1)) ≤ 2` and the 3 tail terms by `(1/24) * n^{-0.05}` each!
  have hpref_le2 : Real.exp (E_cancel - lam * (Real.exp θ - 1)) ≤ 2 := by
    have hlam_nn : 0 ≤ lam * (Real.exp θ - 1) :=
      mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN_pos.le)
        (by linarith only [Real.add_one_le_exp θ, hθ_nn])
    have hstep1 : Real.exp (E_cancel - lam * (Real.exp θ - 1)) ≤ Real.exp ((1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith only [hEcancel_le, hlam_nn])
    have hq := exp_quad_upper_on_interval (u := (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)))
      (by linarith only [hn05_small])
    have hu_sq : ((1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))) ^ 2 ≤ 1 / 100 := by
      have hnn := hrpow_pos (-(1 / 20 : ℝ))
      nlinarith only [hn05_small, hnn]
    linarith only [hstep1, hq, hn05_small, hu_sq]
  -- Tail A (McDiarmid): `2 * exp(θ * C_max - Q_max^2 / (2 * n * s_max^4)) ≤ (1/24) * n^{-0.05}`:
  have htailA : 2 * Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4))
      ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hθC : θ * (C_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
      have hC_ub : (C_max : ℝ) ≤ 10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ) := Nat.floor_le (by positivity)
      have h1 : θ * (C_max : ℝ) ≤ (2 * p_M) * (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ)) :=
        mul_le_mul hθ_le hC_ub (Nat.cast_nonneg _) (by dsimp only [p_M]; positivity)
      have h2 : 20 * (p_M * Real.log (n : ℝ)) ≤ 40 := by
        have := (le_div_iff₀ (by linarith : 0 < Real.log (n : ℝ))).mp hp_hi
        linarith
      have h3 : 40 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 2 := by
        have : (80 : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) :=
          le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
        linarith
      linarith [show (2 * p_M) * (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ))
          = 20 * (p_M * (s_max : ℝ) ^ 2) + 20 * (p_M * Real.log (n : ℝ)) by ring]
    have hQ2_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (20 / 100 : ℝ) ≤ Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4) := by
      rw [le_div_iff₀ (by positivity)]
      have hQ2 : Q_max ^ 2 = (n : ℝ) ^ (184 / 100 : ℝ) := by
        dsimp only [Q_max]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hs4 : (s_max : ℝ) ^ 4 ≤ (n : ℝ) ^ (64 / 100 : ℝ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 4
        have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 4 = (n : ℝ) ^ (64 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith
      have hprod : (n : ℝ) ^ (20 / 100 : ℝ) * (n : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) = (n : ℝ) ^ (184 / 100 : ℝ) := by
        conv_lhs => lhs; rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hs4 (show 0 ≤ (n : ℝ) ^ (20 / 100 : ℝ) * (n : ℝ) by positivity)
      linarith
    have hgap : 2 * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (20 / 100 : ℝ) - (n : ℝ) ^ (16 / 100 : ℝ) := by
      have hsplit : (n : ℝ) ^ (20 / 100 : ℝ) = (n : ℝ) ^ (4 / 100 : ℝ) * (n : ℝ) ^ (16 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hlog16 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) :=
        le_trans hlog_rpow (hrpow_mono _ _ (by norm_num))
      nlinarith only [hsplit, hn04, hlog16, hrpow_pos (16 / 100 : ℝ)]
    have hexp_le : Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4))
        ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2n2 : 2 * (n : ℝ) ^ (-(2 : ℝ)) ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hsp : (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ) ^ (-(39 / 20 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(39 / 20 : ℝ)) ≤ 1 / 48 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by norm_num) ?_
        exact le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [hsp, hinv, hrpow_pos (-(1 / 20 : ℝ))]
    linarith
  -- Tail B (mid Poisson): `∑_{C_max < r < q_cut} (α_mid * exp θ)^r / r! ≤ (1/24) * n^{-0.05}`:
  have htailB : ∑ r ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp θ) ^ r / (r.factorial : ℝ)
      ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hαmid_le : α_mid ≤ (s_max : ℝ) ^ 2 := by
      dsimp only [α_mid]
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [hF_pos_ge, sq_nonneg (s_max : ℝ)]
    have h4mid : 4 * (α_mid * Real.exp θ) ≤ ((C_max + 1 : ℕ) : ℝ) := by
      have h1 : α_mid * Real.exp θ ≤ 2 * (s_max : ℝ) ^ 2 := by
        have hnn : 0 ≤ α_mid := by dsimp only [α_mid]; exact div_nonneg (by positivity) (by linarith)
        nlinarith only [hαmid_le, hexpθ_le2, hnn]
      push_cast; linarith
    have hpt := poisson_tail_le_geom C_max q_cut (by dsimp only [α_mid]; exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (Real.exp_pos _).le) h4mid
    -- Wait: `hgeom_C` gave `4 * (3/4)^(C_max+1) ≤ (1/8) * n^{-0.05}`; tighten with `1/24` using `1/96`!
    have hgeom24 : 4 * (3 / 4 : ℝ) ^ (C_max + 1) ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hC1_ge : 10 * Real.log (n : ℝ) ≤ ((C_max + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith only [hC_ge, sq_nonneg (s_max : ℝ)]
      have hlog34 : Real.log (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) := by
        have h := log_one_sub_le (x := 1 / 4) (by norm_num)
        linarith [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
      have hpow_le : (3 / 4 : ℝ) ^ (C_max + 1) ≤ (n : ℝ) ^ (-(25 / 10 : ℝ)) := by
        rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 3 / 4) (C_max + 1)),
            Real.log_pow, Real.rpow_def_of_pos hn_pos]
        exact Real.exp_le_exp.mpr (by nlinarith only [hC1_ge, hlog34, hlogn])
      have h25 : (n : ℝ) ^ (-(25 / 10 : ℝ)) = (n : ℝ) ^ (-(49 / 20 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(49 / 20 : ℝ)) ≤ 1 / 96 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by norm_num) ?_
        exact le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [hpow_le, h25, hinv, hrpow_pos (-(1 / 20 : ℝ))]
    linarith
  -- Tail C (extreme matching tail): `exp(θ * n / 2) * choose F₁ q_cut * (s_max / (n - 2 q_cut))^q_cut ≤ (1/24) * n^{-0.05}`:
  have htailC : Real.exp (θ * ((n : ℝ) / 2)) * ((F₁.choose q_cut : ℕ) : ℝ)
        * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut
      ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hq_pos : 1 ≤ q_cut := by dsimp only [q_cut]; omega
    have hch_le : ((F₁.choose q_cut : ℕ) : ℝ) ≤ (Real.exp 1 * (F₁ : ℝ) / (q_cut : ℝ)) ^ q_cut := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (q_cut : ℝ)) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]
        have hq1 : (1 : ℝ) ≤ (q_cut : ℝ) := by exact_mod_cast hq_pos
        nlinarith only [Real.pi_gt_three, hq1]
      exact le_trans (choose_le_stirling F₁ hq_pos) (div_le_self (by positivity) hsq1)
    have hq_ge : (n : ℝ) / 11 ≤ (q_cut : ℝ) := by
      have hnat : n < 10 * (n / 10) + 10 := by omega
      have hR : (n : ℝ) < 10 * ((n / 10 : ℕ) : ℝ) + 10 := by exact_mod_cast hnat
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [q_cut]; linarith
    have hn2q_ge : (n : ℝ) / 2 ≤ ((n - 2 * q_cut : ℕ) : ℝ) := by
      have hq_le : (q_cut : ℝ) ≤ (n : ℝ) / 10 := by
        dsimp only [q_cut]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 10
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hbase_le : (Real.exp 1 * (F₁ : ℝ) / (q_cut : ℝ)) * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ))
        ≤ 1 / Real.exp 1 := by
      have h1 : Real.exp 1 * (F₁ : ℝ) / (q_cut : ℝ) ≤ 17 * (s_max : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hF1 := hF_le σ hσ
        have hs_nn : (0 : ℝ) ≤ (s_max : ℝ) := Nat.cast_nonneg s_max
        nlinarith only [he3, hF1, hq_ge, hn_pos, hs_nn]
      have h2 : (s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ) ≤ 2 * (s_max : ℝ) / (n : ℝ) := by
        have := div_le_div_of_nonneg_left (Nat.cast_nonneg s_max) (by positivity : 0 < (n : ℝ) / 2) hn2q_ge
        linarith [show (s_max : ℝ) / ((n : ℝ) / 2) = 2 * (s_max : ℝ) / (n : ℝ) by ring]
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : 34 * (s_max : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 3 := by
        rw [div_le_iff₀ hn_pos]
        have h68 : (102 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
          le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
        have hmul : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (68 / 100 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hs2_le, h68, hmul, hrpow_pos (32 / 100 : ℝ)]
      have h13 : (1 / 3 : ℝ) ≤ 1 / Real.exp 1 :=
        one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      linarith [show 17 * (s_max : ℝ) * (2 * (s_max : ℝ) / (n : ℝ)) = 34 * (s_max : ℝ) ^ 2 / (n : ℝ) by ring]
    have hprod_le : ((F₁.choose q_cut : ℕ) : ℝ) * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut
        ≤ Real.exp (-(q_cut : ℝ)) := by
      calc
        ((F₁.choose q_cut : ℕ) : ℝ) * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut
            ≤ (Real.exp 1 * (F₁ : ℝ) / (q_cut : ℝ)) ^ q_cut
                * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut :=
              mul_le_mul_of_nonneg_right hch_le (by positivity)
        _ = ((Real.exp 1 * (F₁ : ℝ) / (q_cut : ℝ)) * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ))) ^ q_cut :=
              (mul_pow _ _ q_cut).symm
        _ ≤ (1 / Real.exp 1) ^ q_cut := pow_le_pow_left₀ (by positivity) hbase_le q_cut
        _ = Real.exp (-(q_cut : ℝ)) := by
              rw [one_div, ← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; ring
    have hexp_comb : Real.exp (θ * ((n : ℝ) / 2)) * Real.exp (-(q_cut : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hθn : θ * ((n : ℝ) / 2) ≤ (n : ℝ) / 50 := by nlinarith only [hθ_le, hp_le02, hn_pos]
      have h2logn : 2 * Real.log (n : ℝ) ≤ (n : ℝ) / 50 := by
        have hlog1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ) := hlog_rpow
        have h96 : (100 : ℝ) ≤ (n : ℝ) ^ (96 / 100 : ℝ) :=
          le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
        have hmul : (n : ℝ) ^ (4 / 100 : ℝ) * (n : ℝ) ^ (96 / 100 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hlog1, h96, hmul, hrpow_pos (4 / 100 : ℝ)]
      linarith
    have hn2_le : (n : ℝ) ^ (-(2 : ℝ)) ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hsp : (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ) ^ (-(39 / 20 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(39 / 20 : ℝ)) ≤ 1 / 24 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by norm_num) ?_
        exact le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [hsp, hinv, hrpow_pos (-(1 / 20 : ℝ))]
    calc
      Real.exp (θ * ((n : ℝ) / 2)) * ((F₁.choose q_cut : ℕ) : ℝ)
            * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut
          = Real.exp (θ * ((n : ℝ) / 2))
              * (((F₁.choose q_cut : ℕ) : ℝ) * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut) := by ring
      _ ≤ Real.exp (θ * ((n : ℝ) / 2)) * Real.exp (-(q_cut : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := hexp_comb
      _ ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := hn2_le
  -- Sum the 3 tails, multiply by `hpref_le2 ≤ 2`, and add `hterm1`!
  have htails_nn : 0 ≤ 2 * Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4))
      + (∑ r ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp θ) ^ r / (r.factorial : ℝ))
      + Real.exp (θ * ((n : ℝ) / 2)) * ((F₁.choose q_cut : ℕ) : ℝ)
          * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut := by
    have h1 : 0 ≤ 2 * Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4)) := by positivity
    have h2 : 0 ≤ ∑ r ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp θ) ^ r / (r.factorial : ℝ) :=
      Finset.sum_nonneg fun r _ => div_nonneg (pow_nonneg (mul_nonneg
        (div_nonneg (by positivity) (by linarith)) (Real.exp_pos _).le) r) (Nat.cast_nonneg _)
    have h3 : 0 ≤ Real.exp (θ * ((n : ℝ) / 2)) * ((F₁.choose q_cut : ℕ) : ℝ)
        * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut := by positivity
    linarith
  have htail_tot := mul_le_mul hpref_le2 (by linarith only [htailA, htailB, htailC] : _ ≤ (3 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))) htails_nn zero_le_two
  exact le_trans (add_le_add hterm1 htail_tot) (by linarith only [hrpow_pos (-(1 / 20 : ℝ))])

/-! ### Part 3: Unconditional Threshold Location, Tame-Mass Equivalence, & Region I Asymptotics -/

set_option maxHeartbeats 600000 in
/-- **Deterministic Threshold Location for `K = K_gnm n M_lo (1 / ω)` in the Engine 2 Regime:**
Combines `Z_all_gnm_le_jensen` (upper bound on `n / K`) and `Z_all_gnm_ge_equitable` (lower bound
on `n / (K + 1)`) to pin `q_lo * (n / K)` and `q_lo * (n / (K + 1))` within `1 / 200` of
`2 * log K` / `2 * log (K + 1)` without Stirling's formula or Lambert `W`. -/
theorem engine2_K_bounds_single {n M_lo : ℕ} {ω : ℝ}
    (hn : 10000 ≤ n) (hM_pos : 1 ≤ M_lo) (hM_lt : M_lo < n.choose 2)
    (hω_lo : 2 ≤ ω) (hω_hi : ω ≤ Real.log (n : ℝ))
    (hlogn : 100000 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hloglog : Real.log (Real.log (n : ℝ)) ≤ (1 / 100000 : ℝ) * Real.log (n : ℝ))
    (hp_lo : (n : ℝ) ^ (-(155 / 1000 : ℝ)) ≤ (M_lo : ℝ) / (n.choose 2 : ℝ))
    (hp_hi : (M_lo : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ)) :
    let p_lo : ℝ := (M_lo : ℝ) / (n.choose 2 : ℝ)
    let q_lo : ℝ := -Real.log (1 - p_lo)
    let K := K_gnm n M_lo (1 / ω)
    (n : ℝ) ^ (84 / 100 : ℝ) ≤ (K : ℝ)
    ∧ (10 : ℕ) ^ 94 + 1 ≤ K
    ∧ K + 1 ≤ n
    ∧ |q_lo * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ)| ≤ 1 / 200
    ∧ |q_lo * ((n : ℝ) / ((K + 1 : ℕ) : ℝ)) - 2 * Real.log ((K + 1 : ℕ) : ℝ)| ≤ 1 / 200 := by
  intro p_lo q_lo K
  set N := n.choose 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hp_pos : 0 < p_lo := div_pos (Nat.cast_pos.mpr hM_pos) hN_pos
  have hp_le_small : p_lo ≤ 1 / 50000 := by
    have h1 : 2 / Real.log (n : ℝ) ≤ 2 / 100000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn
    linarith only [hp_hi, h1]
  have hq_ge_p : p_lo ≤ q_lo := by
    dsimp only [q_lo]; linarith only [log_one_sub_le (show p_lo < 1 by linarith only [hp_le_small])]
  have hq_le_2p : q_lo ≤ p_lo + p_lo ^ 2 := by
    dsimp only [q_lo]; linarith only [le_log_one_sub_quad hp_pos.le (show p_lo ≤ 1 / 2 by linarith only [hp_le_small])]
  have hq_pos : 0 < q_lo := lt_of_lt_of_le hp_pos hq_ge_p
  have hq_le_small : q_lo ≤ 1 / 40000 := by nlinarith only [hq_le_2p, hp_le_small, hp_pos]
  have hη1 : 1 / ω ≤ 1 := (div_le_one (by linarith only [hω_lo])).mpr (by linarith only [hω_lo])
  have hKspec := K_gnm_spec (n := n) (m := M_lo) (η := 1 / ω) (by omega) hM_lt.le hη1
  have hK1 : 1 ≤ K := hKspec.1
  have hKn : K ≤ n := hKspec.2.1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  -- Step 1: Upper bound on `q_lo * (n / K)` via `Z_all_gnm_le_jensen`:
  have hjensen := Z_all_gnm_le_jensen (n := n) (m := M_lo) (k := K) hK1 (by omega) hM_lt
  dsimp only at hjensen
  have hZ_ge : 1 / ω ≤ Real.exp ((n : ℝ) * (Real.log (K : ℝ) - q_lo * ((n : ℝ) / (K : ℝ) - 1) / 2)) :=
    le_trans hKspec.2.2.1 hjensen
  have hlog_jen : -Real.log ω ≤ (n : ℝ) * (Real.log (K : ℝ) - q_lo * ((n : ℝ) / (K : ℝ) - 1) / 2) := by
    have h := Real.log_le_log (by positivity : 0 < 1 / ω) hZ_ge
    rwa [Real.log_exp, one_div, Real.log_inv] at h
  have hlogω_small : 2 * Real.log ω / (n : ℝ) ≤ 1 / 10000 := by
    rw [div_le_iff₀ hn_pos]
    have hlogω : Real.log ω ≤ Real.log (Real.log (n : ℝ)) := Real.log_le_log (by linarith only [hω_lo]) hω_hi
    have hlog_n_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by
      nlinarith only [hlog2_rpow, hlogn]
    have h999 : (n : ℝ) ^ (999 / 1000 : ℝ) ≥ 10 ^ 6 :=
      le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (999 / 1000 : ℝ) (by norm_num))
    have hmul : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (999 / 1000 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hlogω, hloglog, hlog_n_le, h999, hmul, hrpow_pos (1 / 1000 : ℝ)]
  have hqs_K_ub : q_lo * ((n : ℝ) / (K : ℝ)) ≤ 2 * Real.log (K : ℝ) + 1 / 1000 := by
    have hdiv := (div_le_iff₀ hn_pos).mpr (by linarith only [hlog_jen] :
      -Real.log ω ≤ (Real.log (K : ℝ) - q_lo * ((n : ℝ) / (K : ℝ) - 1) / 2) * (n : ℝ))
    have h1 : q_lo * ((n : ℝ) / (K : ℝ)) ≤ 2 * Real.log (K : ℝ) + q_lo + 2 * Real.log ω / (n : ℝ) := by
      have hrew : -Real.log ω / (n : ℝ) = -(Real.log ω / (n : ℝ)) := by ring
      have hrew2 : 2 * Real.log ω / (n : ℝ) = 2 * (Real.log ω / (n : ℝ)) := by ring
      linarith only [hdiv, hrew, hrew2]
    linarith only [h1, hq_le_small, hlogω_small]
  -- Deduce `n^{0.84} ≤ K` and `10^94 + 1 ≤ K`:
  have hK_ge_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (K : ℝ) := by
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hKn)
    have hnk_le : (n : ℝ) / (K : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
      have h1 : q_lo * ((n : ℝ) / (K : ℝ)) ≤ 3 * Real.log (n : ℝ) := by linarith only [hqs_K_ub, hlogK_le, hlogn]
      have h2 : (n : ℝ) / (K : ℝ) ≤ 3 * Real.log (n : ℝ) / q_lo := (le_div_iff₀ hq_pos).mpr (by linarith only [h1])
      have h3 : 3 * Real.log (n : ℝ) / q_lo ≤ 3 * Real.log (n : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ) := by
        have hq_inv : 1 / q_lo ≤ (n : ℝ) ^ (155 / 1000 : ℝ) := by
          rw [one_div_le hq_pos (hrpow_pos _), one_div, ← Real.rpow_neg hn_pos.le]
          exact le_trans hp_lo hq_ge_p
        have := mul_le_mul_of_nonneg_left hq_inv (show 0 ≤ 3 * Real.log (n : ℝ) by linarith only [hlogn])
        linarith only [this, show 3 * Real.log (n : ℝ) / q_lo = 3 * Real.log (n : ℝ) * (1 / q_lo) by ring]
      have hlog_le : 3 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (5 / 1000 : ℝ) := by
        have hlog_r : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
        have hsp : (n : ℝ) ^ (5 / 1000 : ℝ) = (n : ℝ) ^ (4 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h4 : (3 : ℝ) ≤ (n : ℝ) ^ (4 / 1000 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (4 / 1000 : ℝ) (by norm_num)))
        nlinarith only [hlog_r, hsp, h4, hrpow_pos (1 / 1000 : ℝ)]
      have hprod : (n : ℝ) ^ (5 / 1000 : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h4 := mul_le_mul_of_nonneg_right hlog_le (hrpow_pos (155 / 1000 : ℝ)).le
      linarith only [h2, h3, h4, hprod]
    have hmul : (n : ℝ) ^ (84 / 100 : ℝ) * (n : ℝ) ^ (16 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h1 := (div_le_iff₀ hK_pos).mp hnk_le
    nlinarith only [h1, hmul, hrpow_pos (16 / 100 : ℝ)]
  have hK94 : (10 : ℕ) ^ 94 + 1 ≤ K := by
    have hpow : ((10 : ℝ) ^ 6) ^ (840 : ℕ) ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (840 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hn001 840
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (840 : ℕ) = (n : ℝ) ^ (84 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have h10 : ((10 : ℝ) ^ 94 + 1 : ℝ) ≤ ((10 : ℝ) ^ 6) ^ (840 : ℕ) :=
      le_trans (by norm_num : ((10 : ℝ) ^ 94 + 1 : ℝ) ≤ ((10 : ℝ) ^ 6) ^ (16 : ℕ))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hK_ge : ((10 : ℝ) ^ 94 + 1 : ℝ) ≤ (K : ℝ) :=
      le_trans h10 (le_trans hpow (by rw [hrw]; exact hK_ge_rpow))
    exact_mod_cast hK_ge
  -- Step 2: Upper bound on `K` (lower bound on `q_lo * (n / (K + 1))`) via `Z_all_gnm_ge_equitable`!
  set L_nq : ℝ := Real.log ((n : ℝ) * q_lo)
  have hnq_ge : (n : ℝ) ^ (845 / 1000 : ℝ) ≤ (n : ℝ) * q_lo := by
    have hsp : (n : ℝ) ^ (845 / 1000 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(155 / 1000 : ℝ)) := by
      conv_lhs => rw [show (845 / 1000 : ℝ) = 1 + -(155 / 1000 : ℝ) by norm_num,
        Real.rpow_add hn_pos, Real.rpow_one]
    have := mul_le_mul_of_nonneg_left (le_trans hp_lo hq_ge_p) hn_pos.le
    linarith only [hsp, this]
  have hLnq_ge : (845 / 1000 : ℝ) * Real.log (n : ℝ) ≤ L_nq := by
    dsimp only [L_nq]
    have h := Real.log_le_log (hrpow_pos _) hnq_ge
    rwa [Real.log_rpow hn_pos] at h
  have hLnq_le : L_nq ≤ Real.log (n : ℝ) := by
    dsimp only [L_nq]
    exact Real.log_le_log (mul_pos hn_pos hq_pos) (by nlinarith only [hq_le_small, hn_pos])
  have hLnq_pos : 0 < L_nq := by linarith only [hLnq_ge, hlogn]
  have hlog2L_le : Real.log (2 * L_nq) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) := by
    have h1 : Real.log (2 * L_nq) ≤ Real.log (2 * Real.log (n : ℝ)) :=
      Real.log_le_log (by linarith only [hLnq_pos]) (by linarith only [hLnq_le])
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogn_pos)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, hlog2, hloglog, hlogn]
  set s_test : ℝ := (2 * (L_nq - Real.log (2 * L_nq)) - 1 / 500) / q_lo
  have hs_test_ge : (16 / 10 : ℝ) * Real.log (n : ℝ) / q_lo ≤ s_test := by
    dsimp only [s_test]
    exact div_le_div_of_nonneg_right (by linarith only [hLnq_ge, hlog2L_le, hlogn]) hq_pos.le
  have hs_test_le : s_test ≤ 2 * L_nq / q_lo := by
    dsimp only [s_test]
    have hlog2L_nn : 0 ≤ Real.log (2 * L_nq) := Real.log_nonneg (by linarith only [hLnq_ge, hlogn])
    exact div_le_div_of_nonneg_right (by linarith only [hlog2L_nn]) hq_pos.le
  have hs_test_pos : 0 < s_test := lt_of_lt_of_le (by positivity) hs_test_ge
  set k_hi := Nat.ceil ((n : ℝ) / s_test)
  have hk_hi_ge : (n : ℝ) / s_test ≤ (k_hi : ℝ) := Nat.le_ceil _
  have hk_hi_le : (k_hi : ℝ) ≤ (n : ℝ) / s_test + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hk_hi_ge_nq : (n : ℝ) * q_lo / (2 * L_nq) ≤ (k_hi : ℝ) := by
    have h1 : (n : ℝ) * q_lo / (2 * L_nq) = (n : ℝ) / (2 * L_nq / q_lo) := by
      field_simp [ne_of_gt hq_pos, ne_of_gt hLnq_pos]
    rw [h1]
    exact le_trans (div_le_div_of_nonneg_left hn_pos.le hs_test_pos hs_test_le) hk_hi_ge
  have hk_hi_pos : 1 ≤ k_hi := by
    have h1 : (1 : ℝ) ≤ (k_hi : ℝ) := by
      have h2 : (n : ℝ) ^ (845 / 1000 : ℝ) / (2 * Real.log (n : ℝ)) ≤ (k_hi : ℝ) := by
        have ha := div_le_div_of_nonneg_right hnq_ge (show 0 ≤ 2 * L_nq by linarith only [hLnq_pos])
        have hb := div_le_div_of_nonneg_left (hrpow_pos (845 / 1000 : ℝ)).le (by linarith only [hLnq_pos])
          (show 2 * L_nq ≤ 2 * Real.log (n : ℝ) by linarith only [hLnq_le])
        linarith only [ha, hb, hk_hi_ge_nq]
      have hlog_small : 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (845 / 1000 : ℝ) := by
        have hlr : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
        have hsp : (n : ℝ) ^ (845 / 1000 : ℝ) = (n : ℝ) ^ (844 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h844 : (2 : ℝ) ≤ (n : ℝ) ^ (844 / 1000 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (844 / 1000 : ℝ) (by norm_num)))
        nlinarith only [hlr, hsp, h844, hrpow_pos (1 / 1000 : ℝ)]
      have hge1 : 1 ≤ (n : ℝ) ^ (845 / 1000 : ℝ) / (2 * Real.log (n : ℝ)) :=
        (one_le_div (by positivity)).mpr hlog_small
      linarith only [hge1, h2]
    exact_mod_cast h1
  have hs_test_ge10 : 10 ≤ s_test := by
    have h1 : (16 / 10 : ℝ) * Real.log (n : ℝ) / q_lo ≥ (16 / 10 : ℝ) * 100000 / (1 / 40000) := by
      have ha : (16 / 10 : ℝ) * 100000 / (1 / 40000) ≤ (16 / 10 : ℝ) * Real.log (n : ℝ) / (1 / 40000) :=
        div_le_div_of_nonneg_right (by linarith only [hlogn]) (by norm_num)
      have hb : (16 / 10 : ℝ) * Real.log (n : ℝ) / (1 / 40000) ≤ (16 / 10 : ℝ) * Real.log (n : ℝ) / q_lo :=
        div_le_div_of_nonneg_left (by positivity) hq_pos hq_le_small
      linarith only [ha, hb]
    linarith only [hs_test_ge, h1]
  have hk_hi_le_n : k_hi + 1 ≤ n := by
    have h1 : (n : ℝ) / s_test ≤ (n : ℝ) / 10 :=
      div_le_div_of_nonneg_left hn_pos.le (by norm_num) hs_test_ge10
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsum : ((k_hi + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith only [hk_hi_le, h1, hnR]
    exact_mod_cast hsum
  -- Apply `Z_all_gnm_ge_equitable` at `k_hi` to prove `1 ≤ Z_all_gnm n M_lo k_hi`, hence `K ≤ k_hi`!
  have hs_hi_le : (n : ℝ) / (k_hi : ℝ) ≤ s_test := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hk_hi_pos)]
    have := (div_le_iff₀ hs_test_pos).mp hk_hi_ge
    linarith only [this]
  have hs_test_rpow : s_test ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
    have h1 : 2 * L_nq / q_lo ≤ 2 * Real.log (n : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ) := by
      have hq_inv : 1 / q_lo ≤ (n : ℝ) ^ (155 / 1000 : ℝ) := by
        rw [one_div_le hq_pos (hrpow_pos _), one_div, ← Real.rpow_neg hn_pos.le]; exact le_trans hp_lo hq_ge_p
      have hmul := mul_le_mul (show 2 * L_nq ≤ 2 * Real.log (n : ℝ) by linarith only [hLnq_le]) hq_inv
        (by positivity) (by positivity)
      linarith only [hmul, show 2 * L_nq / q_lo = 2 * L_nq * (1 / q_lo) by ring]
    have h2 : 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (5 / 1000 : ℝ) := by
      have hlr : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
      have hsp : (n : ℝ) ^ (5 / 1000 : ℝ) = (n : ℝ) ^ (4 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h4 : (2 : ℝ) ≤ (n : ℝ) ^ (4 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (4 / 1000 : ℝ) (by norm_num)))
      nlinarith only [hlr, hsp, h4, hrpow_pos (1 / 1000 : ℝ)]
    have hprod : (n : ℝ) ^ (5 / 1000 : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 (hrpow_pos (155 / 1000 : ℝ)).le
    linarith only [hs_test_le, h1, h3, hprod]
  have hFeq_le : (equitableMonoPairs n k_hi : ℝ) ≤ (n : ℝ) * (s_test + 1) / 2 := by
    set b := n / k_hi
    set r := n % k_hi
    have hb_le : (b : ℝ) ≤ (n : ℝ) / (k_hi : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hk_hi_pos)]; exact_mod_cast Nat.div_mul_le_self n k_hi
    have hch1 : 2 * (b.choose 2) = b * (b - 1) := by
      rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self b).two_dvd
    have hch2 : 2 * ((b + 1).choose 2) = (b + 1) * b := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
      have hev : Even ((b + 1) * b) := by rw [mul_comm]; exact Nat.even_mul_succ_self b
      exact Nat.div_mul_cancel hev.two_dvd
    have hnat : 2 * equitableMonoPairs n k_hi ≤ n * (b + 1) := by
      unfold equitableMonoPairs
      change 2 * ((k_hi - r) * b.choose 2 + r * (b + 1).choose 2) ≤ n * (b + 1)
      have h1 : 2 * ((k_hi - r) * b.choose 2 + r * (b + 1).choose 2)
          = (k_hi - r) * (b * (b - 1)) + r * ((b + 1) * b) := by
        have ha : 2 * ((k_hi - r) * b.choose 2) = (k_hi - r) * (2 * b.choose 2) := by ring
        have hb' : 2 * (r * (b + 1).choose 2) = r * (2 * (b + 1).choose 2) := by ring
        rw [mul_add, ha, hb', hch1, hch2]
      have hsum_eq : (k_hi - r) * b + r * (b + 1) = n := by
        have hr_lt : r < k_hi := Nat.mod_lt n hk_hi_pos
        have hdiv : k_hi * b + r = n := by have := Nat.div_add_mod n k_hi; omega
        have hkr : (k_hi - r) + r = k_hi := by omega
        calc (k_hi - r) * b + r * (b + 1) = ((k_hi - r) + r) * b + r := by ring
          _ = k_hi * b + r := by rw [hkr]
          _ = n := hdiv
      have hA : (k_hi - r) * (b * (b - 1)) ≤ ((k_hi - r) * b) * (b + 1) := by
        have : (k_hi - r) * (b * (b - 1)) = ((k_hi - r) * b) * (b - 1) := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (le_trans (Nat.sub_le b 1) (Nat.le_succ b))
      have hB : r * ((b + 1) * b) ≤ (r * (b + 1)) * (b + 1) := by
        have : r * ((b + 1) * b) = (r * (b + 1)) * b := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ b)
      calc
        2 * ((k_hi - r) * b.choose 2 + r * (b + 1).choose 2)
            = (k_hi - r) * (b * (b - 1)) + r * ((b + 1) * b) := h1
        _ ≤ ((k_hi - r) * b) * (b + 1) + (r * (b + 1)) * (b + 1) := Nat.add_le_add hA hB
        _ = ((k_hi - r) * b + r * (b + 1)) * (b + 1) := by ring
        _ = n * (b + 1) := by rw [hsum_eq]
    have hR : 2 * (equitableMonoPairs n k_hi : ℝ) ≤ (n : ℝ) * ((b : ℝ) + 1) := by exact_mod_cast hnat
    have hmul : (n : ℝ) * ((b : ℝ) + 1) ≤ (n : ℝ) * (s_test + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb_le, hs_hi_le]) hn_pos.le
    linarith only [hR, hmul]
  have hFeq_div_N : (equitableMonoPairs n k_hi : ℝ) / (N : ℝ) ≤ (n : ℝ) ^ (-(80 / 100 : ℝ)) := by
    rw [div_le_iff₀ hN_pos]
    have hst1 : s_test + 1 ≤ 2 * (n : ℝ) ^ (16 / 100 : ℝ) := by linarith only [hs_test_rpow, hs_test_ge10]
    have h1 : (n : ℝ) * (s_test + 1) / 2 ≤ (n : ℝ) ^ (116 / 100 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hst1 hn_pos.le
      have hrw : (n : ℝ) * (n : ℝ) ^ (16 / 100 : ℝ) = (n : ℝ) ^ (116 / 100 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      linarith only [hmul, hrw]
    have h2 : (n : ℝ) ^ (116 / 100 : ℝ) ≤ (n : ℝ) ^ (-(80 / 100 : ℝ)) * ((n : ℝ) ^ 2 / 4) := by
      have hmul : (n : ℝ) ^ (-(80 / 100 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (120 / 100 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have hsp : (n : ℝ) ^ (120 / 100 : ℝ) = (n : ℝ) ^ (4 / 100 : ℝ) * (n : ℝ) ^ (116 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (4 / 100 : ℝ) (by norm_num)))
      nlinarith only [hmul, hsp, h4, hrpow_pos (116 / 100 : ℝ)]
    have h3 := mul_le_mul_of_nonneg_left hN_ge (hrpow_pos (-(80 / 100 : ℝ))).le
    linarith only [hFeq_le, h1, h2, h3]
  have hn80_small : (n : ℝ) ^ (-(80 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (80 / 100 : ℝ) (by norm_num)))
  have hMF_lt : M_lo + equitableMonoPairs n k_hi < N := by
    have hM_le : (M_lo : ℝ) ≤ (N : ℝ) / 4 := by
      have := (div_le_iff₀ hN_pos).mp hp_le_small; linarith only [this, hN_pos]
    have hF_le : (equitableMonoPairs n k_hi : ℝ) ≤ (N : ℝ) / 4 := by
      have := (div_le_iff₀ hN_pos).mp (le_trans hFeq_div_N hn80_small); linarith only [this, hN_pos]
    have hsum : ((M_lo + equitableMonoPairs n k_hi : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith only [hM_le, hF_le, hN_pos]
    exact_mod_cast hsum
  have hZ_khi_ge1 : 1 ≤ Z_all_gnm n M_lo k_hi := by
    have heq := Z_all_gnm_ge_equitable (n := n) (M := M_lo) (k := k_hi) (by omega) hk_hi_pos (by omega) hMF_lt
    refine le_trans ?_ heq
    conv_lhs => rw [← Real.exp_zero]
    refine Real.exp_le_exp.mpr ?_
    set F_eq := equitableMonoPairs n k_hi
    set p_eff := (M_lo : ℝ) / ((N - F_eq : ℕ) : ℝ)
    set q_eff := -Real.log (1 - p_eff)
    -- Show `q_eff - q_lo ≤ 4 * p_lo * n^{-0.8}` so `q_eff * (n / k_hi + 1) / 2 ≤ q_lo * s_test / 2 + 1/10000`!
    have hNFeq_ge : (1 - (n : ℝ) ^ (-(80 / 100 : ℝ))) * (N : ℝ) ≤ ((N - F_eq : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have := (div_le_iff₀ hN_pos).mp hFeq_div_N
      linarith only [this]
    have hNFeq_pos : (0 : ℝ) < ((N - F_eq : ℕ) : ℝ) := by nlinarith only [hNFeq_ge, hn80_small, hN_pos]
    have hp_eff_le : p_eff ≤ p_lo * (1 + 2 * (n : ℝ) ^ (-(80 / 100 : ℝ))) := by
      dsimp only [p_eff, p_lo]
      have h1 : (M_lo : ℝ) / ((N - F_eq : ℕ) : ℝ) ≤ (M_lo : ℝ) / ((1 - (n : ℝ) ^ (-(80 / 100 : ℝ))) * (N : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by nlinarith only [hn80_small, hN_pos]) hNFeq_ge
      have hinv : 1 / (1 - (n : ℝ) ^ (-(80 / 100 : ℝ))) ≤ 1 + 2 * (n : ℝ) ^ (-(80 / 100 : ℝ)) := by
        rw [div_le_iff₀ (by linarith only [hn80_small])]
        nlinarith only [hn80_small, hrpow_pos (-(80 / 100 : ℝ))]
      have hrew : (M_lo : ℝ) / ((1 - (n : ℝ) ^ (-(80 / 100 : ℝ))) * (N : ℝ))
          = ((M_lo : ℝ) / (N : ℝ)) * (1 / (1 - (n : ℝ) ^ (-(80 / 100 : ℝ)))) := by
        rw [div_mul_div_comm, mul_one, mul_comm (N : ℝ)]
      rw [hrew] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hinv hp_pos.le)
    have hq_diff : q_eff - q_lo ≤ 4 * p_lo * (n : ℝ) ^ (-(80 / 100 : ℝ)) := by
      have hp_eff_lt1 : p_eff ≤ 1 / 2 := by nlinarith only [hp_eff_le, hp_le_small, hn80_small, hp_pos]
      have h1m_pos : 0 < 1 - p_eff := by linarith only [hp_eff_lt1]
      have h1mlo_pos : 0 < 1 - p_lo := by linarith only [hp_le_small]
      have hsub : q_eff - q_lo = -Real.log ((1 - p_eff) / (1 - p_lo)) := by
        dsimp only [q_eff, q_lo]; rw [Real.log_div (ne_of_gt h1m_pos) (ne_of_gt h1mlo_pos)]; ring
      rw [hsub]
      have hratio_eq : (1 - p_eff) / (1 - p_lo) = 1 - (p_eff - p_lo) / (1 - p_lo) := by
        field_simp [ne_of_gt h1mlo_pos]; ring
      rw [hratio_eq]
      have hdp_nn : 0 ≤ (p_eff - p_lo) / (1 - p_lo) := by
        have hpe_ge : p_lo ≤ p_eff := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hNFeq_pos (by exact_mod_cast Nat.sub_le N F_eq)
        exact div_nonneg (by linarith only [hpe_ge]) h1mlo_pos.le
      have hdp_le : (p_eff - p_lo) / (1 - p_lo) ≤ 3 * p_lo * (n : ℝ) ^ (-(80 / 100 : ℝ)) := by
        rw [div_le_iff₀ h1mlo_pos]
        have h23 : 2 / 3 ≤ 1 - p_lo := by linarith only [hp_le_small]
        have h1 : p_eff - p_lo ≤ 2 * p_lo * (n : ℝ) ^ (-(80 / 100 : ℝ)) := by nlinarith only [hp_eff_le]
        have h2 : 2 * p_lo * (n : ℝ) ^ (-(80 / 100 : ℝ)) ≤ 3 * p_lo * (n : ℝ) ^ (-(80 / 100 : ℝ)) * (1 - p_lo) := by
          have hmul := mul_le_mul_of_nonneg_left h23 (show 0 ≤ 3 * p_lo * (n : ℝ) ^ (-(80 / 100 : ℝ)) by positivity)
          linarith only [hmul]
        linarith only [h1, h2]
      have hdp_half : (p_eff - p_lo) / (1 - p_lo) ≤ 1 / 3 := by
        nlinarith only [hdp_le, hp_le_small, hn80_small, hp_pos, hrpow_pos (-(80 / 100 : ℝ))]
      have hql := le_log_one_sub_quad hdp_nn (by linarith only [hdp_half])
      nlinarith only [hql, hdp_nn, hdp_le, hdp_half]
    have hqeff_s : q_eff * ((n : ℝ) / (k_hi : ℝ) + 1) / 2 ≤ L_nq - Real.log (2 * L_nq) - 1 / 1000 + 1 / 5000 := by
      have hq_nn : 0 ≤ q_eff := by
        dsimp only [q_eff]; have : p_eff ≤ 1 / 2 := by nlinarith only [hp_eff_le, hp_le_small, hn80_small, hp_pos]
        have : 0 ≤ p_eff := by dsimp only [p_eff]; positivity
        linarith only [Real.log_nonpos (show 0 ≤ 1 - p_eff by linarith) (show 1 - p_eff ≤ 1 by linarith)]
      have h1 : q_eff * ((n : ℝ) / (k_hi : ℝ) + 1) / 2 ≤ q_eff * (s_test + 1) / 2 := by
        nlinarith only [hs_hi_le, hq_nn]
      have h2 : q_lo * s_test / 2 = L_nq - Real.log (2 * L_nq) - 1 / 1000 := by
        dsimp only [s_test]; field_simp [ne_of_gt hq_pos]; ring
      have h3 : (q_eff - q_lo) * s_test / 2 ≤ 1 / 10000 := by
        have ha : (q_eff - q_lo) * s_test ≤ (4 * p_lo * (n : ℝ) ^ (-(80 / 100 : ℝ))) * (n : ℝ) ^ (16 / 100 : ℝ) :=
          mul_le_mul hq_diff hs_test_rpow hs_test_pos.le (by positivity)
        have hmul : (n : ℝ) ^ (-(80 / 100 : ℝ)) * (n : ℝ) ^ (16 / 100 : ℝ) = (n : ℝ) ^ (-(64 / 100 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h64 : (n : ℝ) ^ (-(64 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by positivity)
            (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (64 / 100 : ℝ) (by norm_num)))
        nlinarith only [ha, hmul, h64, hp_le_small, hp_pos]
      have h4 : q_eff / 2 ≤ 1 / 10000 := by nlinarith only [hq_diff, hq_le_small, hp_le_small, hn80_small, hp_pos]
      have hsplit : q_eff * (s_test + 1) / 2 = q_lo * s_test / 2 + (q_eff - q_lo) * s_test / 2 + q_eff / 2 := by ring
      linarith only [h1, h2, h3, h4, hsplit]
    have hlog_khi_ge : L_nq - Real.log (2 * L_nq) ≤ Real.log (k_hi : ℝ) := by
      have h1 := Real.log_le_log (div_pos (mul_pos hn_pos hq_pos) (by linarith only [hLnq_pos])) hk_hi_ge_nq
      rw [Real.log_div (ne_of_gt (mul_pos hn_pos hq_pos)) (by linarith only [hLnq_pos])] at h1
      exact h1
    have hpen_le : (k_hi : ℝ) * (2 * Real.log (n : ℝ) + 5) ≤ (n : ℝ) * (1 / 5000) := by
      have hk_ub : (k_hi : ℝ) ≤ 2 * (n : ℝ) / s_test := by
        have h1 : 1 ≤ (n : ℝ) / s_test := by
          have : s_test ≤ (n : ℝ) := by
            calc s_test ≤ (n : ℝ) ^ (16 / 100 : ℝ) := hs_test_rpow
              _ ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono (16 / 100 : ℝ) 1 (by norm_num)
              _ = (n : ℝ) := Real.rpow_one (n : ℝ)
          exact (one_le_div hs_test_pos).mpr this
        have hrew : 2 * (n : ℝ) / s_test = 2 * ((n : ℝ) / s_test) := by ring
        linarith only [hk_hi_le, h1, hrew]
      have hdiv : (2 * Real.log (n : ℝ) + 5) / s_test ≤ 1 / 10000 := by
        rw [div_le_iff₀ hs_test_pos]
        have h1 : 2 * Real.log (n : ℝ) + 5 ≤ 3 * Real.log (n : ℝ) := by linarith only [hlogn]
        have h2 : (1 / 10000 : ℝ) * ((16 / 10 : ℝ) * Real.log (n : ℝ) / q_lo) ≥ 3 * Real.log (n : ℝ) := by
          have hrew : (1 / 10000 : ℝ) * ((16 / 10 : ℝ) * Real.log (n : ℝ) / q_lo)
              = ((16 / 100000 : ℝ) / q_lo) * Real.log (n : ℝ) := by ring
          rw [hrew]
          have h3 : (3 : ℝ) ≤ (16 / 100000 : ℝ) / q_lo := by
            rw [le_div_iff₀ hq_pos]; linarith only [hq_le_small]
          nlinarith only [h3, hlogn_pos]
        linarith only [h1, h2, mul_le_mul_of_nonneg_left hs_test_ge (by norm_num : (0 : ℝ) ≤ 1 / 10000)]
      have hmul := mul_le_mul_of_nonneg_right hk_ub (show 0 ≤ 2 * Real.log (n : ℝ) + 5 by linarith only [hlogn])
      have hrew : 2 * (n : ℝ) / s_test * (2 * Real.log (n : ℝ) + 5) = 2 * (n : ℝ) * ((2 * Real.log (n : ℝ) + 5) / s_test) := by ring
      nlinarith only [hmul, hrew, hdiv, hn_pos]
    have hmain_pos : (1 / 5000 : ℝ) * (n : ℝ) ≤ (n : ℝ) * (Real.log (k_hi : ℝ) - q_eff * ((n : ℝ) / (k_hi : ℝ) + 1) / 2) := by
      nlinarith only [hlog_khi_ge, hqeff_s, hn_pos]
    linarith only [hmain_pos, hpen_le]
  have hK_le_khi : K ≤ k_hi := by
    by_contra hgt; push Not at hgt
    have hlt := hKspec.2.2.2 k_hi hk_hi_pos hgt
    linarith only [hlt, hZ_khi_ge1, hη1]
  -- Deduce `2 * log (K + 1) - 1 / 300 ≤ q_lo * (n / (K + 1))`!
  have hK1_le_n : K + 1 ≤ n := by omega
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hlog_K1_ub : Real.log ((K + 1 : ℕ) : ℝ) ≤ L_nq - Real.log (2 * L_nq) + 1 / 1000 := by
    have hk_ub : ((K + 1 : ℕ) : ℝ) ≤ (n : ℝ) / s_test + 2 := by
      have : (K : ℝ) ≤ (k_hi : ℝ) := by exact_mod_cast hK_le_khi
      push_cast; linarith only [this, hk_hi_le]
    have h2_small : 2 ≤ (1 / 10000 : ℝ) * ((n : ℝ) / s_test) := by
      have h1 : (n : ℝ) / (n : ℝ) ^ (16 / 100 : ℝ) ≤ (n : ℝ) / s_test :=
        div_le_div_of_nonneg_left hn_pos.le hs_test_pos hs_test_rpow
      have h84 : (n : ℝ) / (n : ℝ) ^ (16 / 100 : ℝ) = (n : ℝ) ^ (84 / 100 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]; norm_num
      have hge : (20000 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (84 / 100 : ℝ) (by norm_num)))
      linarith only [h1, h84, hge]
    have hst_ge_L : (1 - 1 / 2000) * (2 * L_nq / q_lo) ≤ s_test := by
      dsimp only [s_test]
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hq_pos.le
      have h1 : Real.log (2 * L_nq) ≤ (1 / 5000 : ℝ) * L_nq := by linarith only [hlog2L_le, hLnq_ge, hlogn_pos]
      linarith only [h1, hLnq_ge, hlogn]
    have hK1_le_frac : ((K + 1 : ℕ) : ℝ) ≤ (1 + 1 / 1000) * ((n : ℝ) * q_lo / (2 * L_nq)) := by
      have ha : ((K + 1 : ℕ) : ℝ) ≤ (1 + 1 / 10000) * ((n : ℝ) / s_test) := by linarith only [hk_ub, h2_small]
      have hb : (n : ℝ) / s_test ≤ (n : ℝ) / ((1 - 1 / 2000) * (2 * L_nq / q_lo)) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) hst_ge_L
      have hrew : (n : ℝ) / ((1 - 1 / 2000) * (2 * L_nq / q_lo))
          = (1 / (1 - 1 / 2000 : ℝ)) * ((n : ℝ) * q_lo / (2 * L_nq)) := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hLnq_pos]
      rw [hrew] at hb
      have hc : (1 + 1 / 10000 : ℝ) * (1 / (1 - 1 / 2000 : ℝ)) ≤ 1 + 1 / 1000 := by norm_num
      have hpos_f : 0 ≤ (n : ℝ) * q_lo / (2 * L_nq) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1 + 1 / 10000)
      nlinarith only [ha, h1, hc, hpos_f]
    have hlog := Real.log_le_log hK1_pos hK1_le_frac
    rw [Real.log_mul (by norm_num) (ne_of_gt (div_pos (mul_pos hn_pos hq_pos) (by linarith only [hLnq_pos]))),
        Real.log_div (ne_of_gt (mul_pos hn_pos hq_pos)) (by linarith only [hLnq_pos])] at hlog
    have hlog1 : Real.log (1 + 1 / 1000 : ℝ) ≤ 1 / 1000 := log_one_add_le (by norm_num)
    linarith only [hlog, hlog1]
  have hqs_K1_lb : 2 * Real.log ((K + 1 : ℕ) : ℝ) - 1 / 200 ≤ q_lo * ((n : ℝ) / ((K + 1 : ℕ) : ℝ)) := by
    have hq_st : q_lo * s_test = 2 * (L_nq - Real.log (2 * L_nq)) - 1 / 500 := by
      dsimp only [s_test]; field_simp [ne_of_gt hq_pos]
    have h2_tiny : 2 ≤ (1 / (10000 * Real.log (n : ℝ))) * ((n : ℝ) / s_test) := by
      have h1' : (n : ℝ) / (n : ℝ) ^ (16 / 100 : ℝ) ≤ (n : ℝ) / s_test :=
        div_le_div_of_nonneg_left hn_pos.le hs_test_pos hs_test_rpow
      have h84 : (n : ℝ) / (n : ℝ) ^ (16 / 100 : ℝ) = (n : ℝ) ^ (84 / 100 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]; norm_num
      have hlr : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
      have hsp : (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) ^ (839 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h839 : (20000 : ℝ) ≤ (n : ℝ) ^ (839 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (839 / 1000 : ℝ) (by norm_num)))
      have hbig : 20000 * Real.log (n : ℝ) ≤ (n : ℝ) / s_test := by
        nlinarith only [h1', h84, hlr, hsp, h839, hrpow_pos (1 / 1000 : ℝ)]
      have hmul := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 1 / (10000 * Real.log (n : ℝ)) by positivity)
      have hcan : 1 / (10000 * Real.log (n : ℝ)) * (20000 * Real.log (n : ℝ)) = 2 := by
        field_simp [ne_of_gt hlogn_pos]; ring
      linarith only [hmul, hcan]
    have hk_ub2 : ((K + 1 : ℕ) : ℝ) ≤ (1 + 1 / (10000 * Real.log (n : ℝ))) * ((n : ℝ) / s_test) := by
      have : (K : ℝ) ≤ (k_hi : ℝ) := by exact_mod_cast hK_le_khi
      have hk_ub0 : ((K + 1 : ℕ) : ℝ) ≤ (n : ℝ) / s_test + 2 := by push_cast; linarith only [this, hk_hi_le]
      linarith only [hk_ub0, h2_tiny]
    have hdiv_ge2 : (1 - 1 / (10000 * Real.log (n : ℝ))) * s_test ≤ (n : ℝ) / ((K + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hK1_pos]
      have hpos_l : 0 ≤ 1 - 1 / (10000 * Real.log (n : ℝ)) := by
        have : 1 / (10000 * Real.log (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hlogn]
        linarith only [this]
      have hmul := mul_le_mul_of_nonneg_left hk_ub2 (mul_nonneg hpos_l hs_test_pos.le)
      have hrew : (1 - 1 / (10000 * Real.log (n : ℝ))) * s_test
            * ((1 + 1 / (10000 * Real.log (n : ℝ))) * ((n : ℝ) / s_test))
          = (1 - (1 / (10000 * Real.log (n : ℝ))) ^ 2) * (n : ℝ) := by
        field_simp [ne_of_gt hs_test_pos]; ring
      rw [hrew] at hmul
      nlinarith only [hmul, hn_pos, sq_nonneg (1 / (10000 * Real.log (n : ℝ)))]
    have hmul_q := mul_le_mul_of_nonneg_left hdiv_ge2 hq_pos.le
    have hrew_q : q_lo * ((1 - 1 / (10000 * Real.log (n : ℝ))) * s_test)
        = (1 - 1 / (10000 * Real.log (n : ℝ))) * (q_lo * s_test) := by ring
    rw [hrew_q, hq_st] at hmul_q
    have hrem : (1 / (10000 * Real.log (n : ℝ))) * (2 * (L_nq - Real.log (2 * L_nq)) - 1 / 500) ≤ 1 / 5000 := by
      have h1 : 2 * (L_nq - Real.log (2 * L_nq)) - 1 / 500 ≤ 2 * Real.log (n : ℝ) := by
        have hnn : 0 ≤ Real.log (2 * L_nq) := Real.log_nonneg (by linarith only [hLnq_ge, hlogn])
        linarith only [hLnq_le, hnn]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (10000 * Real.log (n : ℝ)) by positivity)
      have hcan : 1 / (10000 * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ)) = 1 / 5000 := by
        field_simp [ne_of_gt hlogn_pos]; ring
      linarith only [h2, hcan]
    linarith only [hmul_q, hrem, hlog_K1_ub]
  -- Finish both `abs_le` bounds cleanly!
  have hK_le_K1 : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
  have hlog_mono : Real.log (K : ℝ) ≤ Real.log ((K + 1 : ℕ) : ℝ) := Real.log_le_log hK_pos hK_le_K1
  have hdiv_anti : (n : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ (n : ℝ) / (K : ℝ) :=
    div_le_div_of_nonneg_left hn_pos.le hK_pos hK_le_K1
  have hqs_K1_ub : q_lo * ((n : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤ 2 * Real.log ((K + 1 : ℕ) : ℝ) + 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hdiv_anti hq_pos.le
    linarith only [this, hqs_K_ub, hlog_mono]
  have hqs_K_lb : 2 * Real.log (K : ℝ) - 1 / 200 ≤ q_lo * ((n : ℝ) / (K : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hdiv_anti hq_pos.le
    linarith only [this, hqs_K1_lb, hlog_mono]
  refine ⟨hK_ge_rpow, hK94, hK1_le_n, abs_le.mpr ⟨by linarith only [hqs_K_lb], by linarith only [hqs_K_ub]⟩,
    abs_le.mpr ⟨by linarith only [hqs_K1_lb], by linarith only [hqs_K1_ub]⟩⟩

private lemma gnmExp_coloringSubsetCount_le_card_coloring (n M k : ℕ) (A : Finset (Fin n → Fin k)) :
    gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))
      ≤ gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
  rw [gnmExp_coloringSubsetCount, gnmExp_card_coloring]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity

set_option maxHeartbeats 800000 in
/-- **Unconditional Engine 2 Threshold Location, Tame-Profile Mass Equivalence, & Unit-Step Lower Bound:**
For ANY `ε ∈ (0, 2)`, ANY edge-density sequence `p : ℕ → ℝ` eventually in
`[n^{-0.15}, (2 - ε) / log n]`, and ANY slowly diverging `ω : ℕ → ℝ` (`ω → ∞`, `ω n ≤ log n`),
eventually in `n`, setting `M_lo := M_minus n (p n) (ω n)` and `K := K_gnm n M_lo (1 / ω n)`,
EVERY `M ≤ C(n, 2)` in the typical edge window `|M - p n * C(n, 2)| ≤ ω n * √(p n * (1 - p n) * C(n, 2))`
simultaneously satisfies:
- threshold location `|q_M * s - 2 * log (K + 1)| ≤ 1 / 100`,
- gap `q_M * t_cap / 2 ≤ 1 - ε / 16` and `s + t_cap ≤ n^{0.16} - 1`,
- tame-profile mass `(E[Y_all] - E[Y_tame]) / E[Y_tame] ≤ 4 * (K + 1)^{-ε/32}`,
- first-moment unit-step lower bound `exp ((1 / 4) * s * log (K + 1)) ≤ E[Y_tame(K + 1)] / (K + 1)!`. -/
theorem engine2_threshold_and_tame_asymptotics {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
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
        let s : ℝ := (n : ℝ) / (k : ℝ)
        let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
        let L2_cap : ℝ := 2 * (k : ℝ) / q_M
        10000 ≤ n
        ∧ (10 : ℕ) ^ 94 + 1 ≤ k
        ∧ k ≤ n
        ∧ 1 ≤ M ∧ M < n.choose 2
        ∧ (n : ℝ) ^ (-(155 / 1000 : ℝ)) ≤ p_M
        ∧ p_M ≤ (2 - ε / 2) / Real.log (n : ℝ)
        ∧ (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ)
        ∧ |q_M * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100
        ∧ q_M * t_cap / 2 ≤ 1 - ε / 64
        ∧ t_cap ≤ s / 10
        ∧ s + t_cap ≤ (n : ℝ) ^ (16 / 100 : ℝ) - 1
        ∧ 0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
        ∧ (gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
            - gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)))
            / gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
          ≤ 4 * (k : ℝ) ^ (-(ε / 32 : ℝ))
        ∧ Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ))
            ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 10) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hloglog : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 1 / 100000 :=
    tendsto_log_log_div_log_zero.eventually (Iic_mem_nhds (by norm_num))
  have hkpow_ev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ)) ≤ 1 / (8 * (10 : ℝ) ^ 10) :=
    ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 84 / 100 * (ε / 32))).comp
      tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds (by positivity))
  have hω2 : ∀ᶠ n : ℕ in atTop, 2 ≤ ω n := hω_top.eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop 10000, hp_lo, hp_hi, hω2, hω_ub, hlog_big, hn001_big,
    hlog2_rpow, hloglog, hkpow_ev] with n hn hplo hphi hωlo hωhi hlogbig hn001 hlog2div hll hkpow
  intro M_lo K k M hM_le hM_win p_M q_M s t_cap L2_cap
  set N := n.choose 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hlogn10 : (10 : ℝ) ^ 10 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogbig
  have hlogn : 100000 ≤ Real.log (n : ℝ) := le_trans (by norm_num) hlogn10
  have hlogn_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogbig
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by
    have := (div_le_one (hrpow_pos (1 / 1000 : ℝ))).mp hlog2div; exact this
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_le, hlogn]
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ (1 / 100000 : ℝ) * Real.log (n : ℝ) :=
    (div_le_iff₀ hlogn_pos).mp hll
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hp_pos : 0 < p n := lt_of_lt_of_le (hrpow_pos _) hplo
  have hp_lt_small : p n ≤ 2 / Real.log (n : ℝ) := by
    have : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
    linarith only [hphi, this]
  have hp_le_half : p n ≤ 1 / 50000 := by
    have : 2 / Real.log (n : ℝ) ≤ 2 / 100000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn
    linarith only [hp_lt_small, this]
  -- Edge-window fluctuation bound: `ΔW + 1 ≤ p n * N * n^{-0.8}`!
  set ΔW : ℝ := ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))
  have hΔW_small : (ΔW + 1) / (p n * (N : ℝ)) ≤ (n : ℝ) ^ (-(80 / 100 : ℝ)) := by
    have hpN_ge : (n : ℝ) ^ (185 / 100 : ℝ) / 4 ≤ p n * (N : ℝ) := by
      have hmul := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
      have hrw : (n : ℝ) ^ (-(15 / 100 : ℝ)) * ((n : ℝ) ^ 2 / 4) = (n : ℝ) ^ (185 / 100 : ℝ) / 4 := by
        have h2 : (n : ℝ) ^ (-(15 / 100 : ℝ)) * (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (185 / 100 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
        rw [← mul_div_assoc, h2]
      linarith only [hmul, hrw]
    have hΔW_le : ΔW ≤ Real.log (n : ℝ) * Real.sqrt (p n * (N : ℝ)) := by
      dsimp only [ΔW]
      have hsq : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ Real.sqrt (p n * (N : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
      exact mul_le_mul hωhi hsq (Real.sqrt_nonneg _) hlogn_pos.le
    have hsq_pN_ge : (n : ℝ) ^ (925 / 1000 : ℝ) / 2 ≤ Real.sqrt (p n * (N : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hrw : ((n : ℝ) ^ (925 / 1000 : ℝ) / 2) ^ 2 = (n : ℝ) ^ (185 / 100 : ℝ) / 4 := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [hrw]; exact hpN_ge
    rw [div_le_iff₀ (mul_pos hp_pos hN_pos)]
    have h1 : ΔW + 1 ≤ 2 * Real.log (n : ℝ) * Real.sqrt (p n * (N : ℝ)) := by
      have hge1 : 1 ≤ Real.log (n : ℝ) * Real.sqrt (p n * (N : ℝ)) := by
        have h925 : (2 : ℝ) ≤ (n : ℝ) ^ (925 / 1000 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (925 / 1000 : ℝ) (by norm_num)))
        nlinarith only [hsq_pN_ge, h925, hlogn]
      linarith only [hΔW_le, hge1]
    have h2 : 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (-(80 / 100 : ℝ)) * Real.sqrt (p n * (N : ℝ)) := by
      have hsp : (n : ℝ) ^ (-(80 / 100 : ℝ)) * (n : ℝ) ^ (925 / 1000 : ℝ) = (n : ℝ) ^ (125 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hsp2 : (n : ℝ) ^ (125 / 1000 : ℝ) = (n : ℝ) ^ (124 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h124 : (4 : ℝ) ≤ (n : ℝ) ^ (124 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (124 / 1000 : ℝ) (by norm_num)))
      have hmul := mul_le_mul_of_nonneg_left hsq_pN_ge (hrpow_pos (-(80 / 100 : ℝ))).le
      nlinarith only [hmul, hsp, hsp2, h124, hlog_rpow, hrpow_pos (1 / 1000 : ℝ)]
    have hmul2 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (p n * (N : ℝ)))
    have hsq_eq : Real.sqrt (p n * (N : ℝ)) * Real.sqrt (p n * (N : ℝ)) = p n * (N : ℝ) :=
      Real.mul_self_sqrt (mul_pos hp_pos hN_pos).le
    have hrew : (n : ℝ) ^ (-(80 / 100 : ℝ)) * Real.sqrt (p n * (N : ℝ)) * Real.sqrt (p n * (N : ℝ))
        = (n : ℝ) ^ (-(80 / 100 : ℝ)) * (p n * (N : ℝ)) := by rw [mul_assoc, hsq_eq]
    linarith only [h1, hmul2, hrew]
  have hn80_small : (n : ℝ) ^ (-(80 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (80 / 100 : ℝ) (by norm_num)))
  -- Density comparison for BOTH `M_lo` and `M`:
  have hM_lo_win : |(M_lo : ℝ) - p n * (N : ℝ)| ≤ ΔW + 1 := by
    dsimp only [M_lo, M_minus]
    have hpos_sub : 0 ≤ p n * (N : ℝ) - ΔW := by
      have := (div_le_iff₀ (mul_pos hp_pos hN_pos)).mp (le_trans hΔW_small hn80_small)
      nlinarith only [this, hp_pos, hN_pos]
    rw [max_eq_right hpos_sub]
    have hfl1 : (Nat.floor (p n * (N : ℝ) - ΔW) : ℝ) ≤ p n * (N : ℝ) - ΔW := Nat.floor_le hpos_sub
    have hfl2 : p n * (N : ℝ) - ΔW - 1 ≤ (Nat.floor (p n * (N : ℝ) - ΔW) : ℝ) := by
      linarith [Nat.lt_floor_add_one (p n * (N : ℝ) - ΔW)]
    have hΔW_nn : 0 ≤ ΔW := by dsimp only [ΔW]; positivity
    exact abs_le.mpr ⟨by linarith only [hfl2], by linarith only [hfl1, hΔW_nn]⟩
  have hM_ge_lo : M_lo ≤ M := by
    dsimp only [M_lo, M_minus]
    have hpos_sub : 0 ≤ p n * (N : ℝ) - ΔW := by
      have := (div_le_iff₀ (mul_pos hp_pos hN_pos)).mp (le_trans hΔW_small hn80_small)
      nlinarith only [this, hp_pos, hN_pos]
    rw [max_eq_right hpos_sub]
    exact Nat.floor_le_of_le (by linarith only [(abs_le.mp hM_win).1])
  have hdens_of_win : ∀ M' : ℕ, |(M' : ℝ) - p n * (N : ℝ)| ≤ ΔW + 1 →
      1 ≤ M' ∧ M' < N
      ∧ p n * (1 - (n : ℝ) ^ (-(80 / 100 : ℝ))) ≤ (M' : ℝ) / (N : ℝ)
      ∧ (M' : ℝ) / (N : ℝ) ≤ p n * (1 + (n : ℝ) ^ (-(80 / 100 : ℝ)))
      ∧ (n : ℝ) ^ (-(155 / 1000 : ℝ)) ≤ (M' : ℝ) / (N : ℝ)
      ∧ (M' : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := fun M' hwin => by
    have hΔW_pN : ΔW + 1 ≤ (n : ℝ) ^ (-(80 / 100 : ℝ)) * (p n * (N : ℝ)) :=
      (div_le_iff₀ (mul_pos hp_pos hN_pos)).mp hΔW_small
    have hloM : p n * (N : ℝ) * (1 - (n : ℝ) ^ (-(80 / 100 : ℝ))) ≤ (M' : ℝ) := by
      linarith only [(abs_le.mp hwin).1, hΔW_pN]
    have hhiM : (M' : ℝ) ≤ p n * (N : ℝ) * (1 + (n : ℝ) ^ (-(80 / 100 : ℝ))) := by
      linarith only [(abs_le.mp hwin).2, hΔW_pN]
    have hM'1 : 1 ≤ M' := by
      have hpN_big : 10 ≤ p n * (N : ℝ) := by
        have h1 := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
        have h2 : (n : ℝ) ^ (-(15 / 100 : ℝ)) * ((n : ℝ) ^ 2 / 4) = (n : ℝ) ^ (185 / 100 : ℝ) / 4 := by
          have h2' : (n : ℝ) ^ (-(15 / 100 : ℝ)) * (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (185 / 100 : ℝ) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
          rw [← mul_div_assoc, h2']
        have h185 : (40 : ℝ) ≤ (n : ℝ) ^ (185 / 100 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (185 / 100 : ℝ) (by norm_num)))
        linarith only [h1, h2, h185]
      have : (1 : ℝ) ≤ (M' : ℝ) := by nlinarith only [hloM, hpN_big, hn80_small]
      exact_mod_cast this
    have hM'lt : M' < N := by
      have h12 : p n * (1 + (n : ℝ) ^ (-(80 / 100 : ℝ))) < 1 := by
        nlinarith only [hp_le_half, hn80_small, hp_pos, hrpow_pos (-(80 / 100 : ℝ))]
      have : (M' : ℝ) < (N : ℝ) := by nlinarith only [hhiM, h12, hN_pos]
      exact_mod_cast this
    have hdiv_lo : p n * (1 - (n : ℝ) ^ (-(80 / 100 : ℝ))) ≤ (M' : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; linarith only [hloM]
    have hdiv_hi : (M' : ℝ) / (N : ℝ) ≤ p n * (1 + (n : ℝ) ^ (-(80 / 100 : ℝ))) := by
      rw [div_le_iff₀ hN_pos]; linarith only [hhiM]
    have hrpow_lo : (n : ℝ) ^ (-(155 / 1000 : ℝ)) ≤ (M' : ℝ) / (N : ℝ) := by
      have h5 : (n : ℝ) ^ (-(155 / 1000 : ℝ)) = (n : ℝ) ^ (-(5 / 1000 : ℝ)) * (n : ℝ) ^ (-(15 / 100 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h5s : (n : ℝ) ^ (-(5 / 1000 : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num)
          (le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (5 / 1000 : ℝ) (by norm_num))))
      nlinarith only [hdiv_lo, hplo, hn80_small, h5, h5s, hrpow_pos (-(15 / 100 : ℝ))]
    have hhi_ε : (M' : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
      have h1 : p n * (1 + (n : ℝ) ^ (-(80 / 100 : ℝ))) ≤ ((2 - ε) / Real.log (n : ℝ)) * (1 + (n : ℝ) ^ (-(80 / 100 : ℝ))) :=
        mul_le_mul_of_nonneg_right hphi (by linarith only [hrpow_pos (-(80 / 100 : ℝ))])
      have h2 : (2 - ε) * (n : ℝ) ^ (-(80 / 100 : ℝ)) ≤ ε / 2 := by
        have hε_big : 4 / ε ≤ (n : ℝ) ^ (80 / 100 : ℝ) := by
          have h1' : (4 / ε) ^ 2 ≤ (10 : ℝ) ^ 12 / ε ^ 2 := by
            rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
          have h2' : 4 / ε ≤ Real.log (n : ℝ) := by
            have hge1 : 1 ≤ 4 / ε := (one_le_div hε0).mpr (by linarith only [hε2])
            nlinarith only [h1', hlogn_ε, hge1]
          exact le_trans (le_trans h2' hlog_rpow) (hrpow_mono (1 / 1000 : ℝ) (80 / 100 : ℝ) (by norm_num))
        have hinv : (n : ℝ) ^ (-(80 / 100 : ℝ)) ≤ ε / 4 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          have h := one_div_le_one_div_of_le (by positivity : 0 < 4 / ε) hε_big
          linarith only [h, show 1 / (4 / ε) = ε / 4 by field_simp [ne_of_gt hε0]]
        nlinarith only [hinv, hε0, hε2]
      have h3 : ((2 - ε) / Real.log (n : ℝ)) * (1 + (n : ℝ) ^ (-(80 / 100 : ℝ))) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith only [h2]) hlogn_pos.le
      linarith only [hdiv_hi, h1, h3]
    exact ⟨hM'1, hM'lt, hdiv_lo, hdiv_hi, hrpow_lo, hhi_ε⟩
  obtain ⟨hMlo1, hMlo_lt, hplo_lo, hplo_hi, hplo_rpow, hplo_ε⟩ := hdens_of_win M_lo hM_lo_win
  obtain ⟨hM1, hM_lt, hpM_lo, hpM_hi, hpM_rpow, hpM_ε⟩ := hdens_of_win M (by linarith only [hM_win])
  have hplo_2 : (M_lo : ℝ) / (N : ℝ) ≤ 2 / Real.log (n : ℝ) :=
    le_trans hplo_ε (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hpM_2 : p_M ≤ 2 / Real.log (n : ℝ) :=
    le_trans hpM_ε (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  -- Apply `engine2_K_bounds_single` at `M_lo`:
  have hKb := engine2_K_bounds_single hn hMlo1 hMlo_lt hωlo hωhi hlogn hn001 hlog2_le hll_le hplo_rpow hplo_2
  dsimp only at hKb
  obtain ⟨hK_rpow, hK94, hk_le_n, hqlo_K, hqlo_k⟩ := hKb
  set p_lo : ℝ := (M_lo : ℝ) / (N : ℝ)
  set q_lo : ℝ := -Real.log (1 - p_lo)
  have hqM_ge_p : p_M ≤ q_M := by
    dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by
      have : 2 / Real.log (n : ℝ) ≤ 1 / 50000 := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hlogn; linarith only [this]
      linarith only [hpM_2, this])]
  have hqM_le_2p : q_M ≤ p_M + p_M ^ 2 := by
    dsimp only [q_M]
    have hpM_small : p_M ≤ 1 / 50000 := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hlogn; linarith only [hpM_2, this]
    have h1 := le_log_one_sub_quad (show 0 ≤ p_M by dsimp only [p_M]; positivity) (by linarith only [hpM_small])
    linarith only [h1]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le (lt_of_lt_of_le (hrpow_pos _) hpM_rpow) hqM_ge_p
  have hqlo_ge_p : p_lo ≤ q_lo := by
    dsimp only [q_lo]; linarith only [log_one_sub_le (show p_lo < 1 by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hlogn; linarith only [hplo_2, this])]
  have hqlo_pos : 0 < q_lo := lt_of_lt_of_le (lt_of_lt_of_le (hrpow_pos _) hplo_rpow) hqlo_ge_p
  have hqM_le_qlo_diff : |q_M - q_lo| ≤ 4 * p n * (n : ℝ) ^ (-(80 / 100 : ℝ)) := by
    have hp_diff : |p_M - p_lo| ≤ 2 * p n * (n : ℝ) ^ (-(80 / 100 : ℝ)) :=
      abs_le.mpr ⟨by linarith only [hpM_lo, hplo_hi], by linarith only [hpM_hi, hplo_lo]⟩
    have hq_ge : q_lo ≤ q_M := by
      dsimp only [q_lo, q_M]
      have hle : p_lo ≤ p_M := div_le_div_of_nonneg_right (by exact_mod_cast hM_ge_lo) hN_pos.le
      have h1m : 0 < 1 - p_M := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hlogn; linarith only [hpM_2, this]
      linarith only [Real.log_le_log h1m (by linarith only [hle] : 1 - p_M ≤ 1 - p_lo)]
    rw [abs_of_nonneg (by linarith only [hq_ge])]
    have h1m_M : 0 < 1 - p_M := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hlogn; linarith only [hpM_2, this]
    have h1m_lo : 0 < 1 - p_lo := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hlogn; linarith only [hplo_2, this]
    have hsub : q_M - q_lo = -Real.log (1 - (p_M - p_lo) / (1 - p_lo)) := by
      dsimp only [q_M, q_lo]
      have hratio : 1 - (p_M - p_lo) / (1 - p_lo) = (1 - p_M) / (1 - p_lo) := by
        field_simp [ne_of_gt h1m_lo]; ring
      rw [hratio, Real.log_div (ne_of_gt h1m_M) (ne_of_gt h1m_lo)]; ring
    rw [hsub]
    have hdp_nn : 0 ≤ (p_M - p_lo) / (1 - p_lo) :=
      div_nonneg (by linarith only [div_le_div_of_nonneg_right (by exact_mod_cast hM_ge_lo : (M_lo : ℝ) ≤ (M : ℝ)) hN_pos.le]) h1m_lo.le
    have hdp_le : (p_M - p_lo) / (1 - p_lo) ≤ 3 * p n * (n : ℝ) ^ (-(80 / 100 : ℝ)) := by
      rw [div_le_iff₀ h1m_lo]
      have h1m_ge : 2 / 3 ≤ 1 - p_lo := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hlogn; linarith only [hplo_2, this]
      have h1 := (abs_le.mp hp_diff).2
      have h2 : 2 * p n * (n : ℝ) ^ (-(80 / 100 : ℝ)) ≤ 3 * p n * (n : ℝ) ^ (-(80 / 100 : ℝ)) * (1 - p_lo) := by
        have hmul := mul_le_mul_of_nonneg_left h1m_ge (show 0 ≤ 3 * p n * (n : ℝ) ^ (-(80 / 100 : ℝ)) by positivity)
        linarith only [hmul]
      linarith only [h1, h2]
    have hdp_half : (p_M - p_lo) / (1 - p_lo) ≤ 1 / 3 := by
      have h1 : 3 * p n * (n : ℝ) ^ (-(80 / 100 : ℝ)) ≤ 1 / 3 := by
        nlinarith only [hp_le_half, hn80_small, hp_pos, hrpow_pos (-(80 / 100 : ℝ))]
      linarith only [hdp_le, h1]
    have hql := le_log_one_sub_quad hdp_nn (by linarith only [hdp_half])
    nlinarith only [hql, hdp_nn, hdp_le, hdp_half]
  -- Transfer `|q_lo * s - 2 * log k| ≤ 1 / 200` to `|q_M * s - 2 * log k| ≤ 1 / 100`!
  have hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ) := by
    have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_succ K
    linarith only [hK_rpow, this]
  have hs_le_rpow : s ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
    dsimp only [s]; rw [div_le_iff₀ (by positivity)]
    have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hk_rpow, hmul, hrpow_pos (16 / 100 : ℝ)]
  have hqM_s_close : |q_M * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := by
    have hdiff_s : |q_M - q_lo| * s ≤ 1 / 200 := by
      have h1 := mul_le_mul hqM_le_qlo_diff hs_le_rpow (by dsimp only [s]; positivity) (by positivity)
      have hmul : (n : ℝ) ^ (-(80 / 100 : ℝ)) * (n : ℝ) ^ (16 / 100 : ℝ) = (n : ℝ) ^ (-(64 / 100 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h64 : (n : ℝ) ^ (-(64 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity)
          (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (64 / 100 : ℝ) (by norm_num)))
      nlinarith only [h1, hmul, h64, hp_le_half, hp_pos]
    have htri : |q_M * s - 2 * Real.log (k : ℝ)|
        ≤ |q_M - q_lo| * s + |q_lo * s - 2 * Real.log (k : ℝ)| := by
      have hrew : q_M * s - 2 * Real.log (k : ℝ) = (q_M - q_lo) * s + (q_lo * s - 2 * Real.log (k : ℝ)) := by ring
      rw [hrew]
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      have := abs_add_le ((q_M - q_lo) * s) (q_lo * s - 2 * Real.log (k : ℝ))
      rwa [abs_mul, abs_of_nonneg hs_nn] at this
    linarith only [htri, hdiff_s, hqlo_k]
  -- Gap `q_M * t_cap / 2 ≤ 1 - ε / 16`, `t_cap ≤ s / 10`, and `s + t_cap ≤ n^{0.16} - 1`:
  have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (hrpow_pos _) hk_rpow
    rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hk_le_n)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn]
  have hqM_logn : q_M * Real.log (n : ℝ) ≤ 2 - ε / 3 := by
    have h1 : p_M * Real.log (n : ℝ) ≤ 2 - ε / 2 := (le_div_iff₀ hlogn_pos).mp hpM_ε
    have h2 : p_M ^ 2 * Real.log (n : ℝ) ≤ 4 / Real.log (n : ℝ) := by
      have ha : p_M ^ 2 ≤ (2 / Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by dsimp only [p_M]; positivity) hpM_2 2
      have hmul := mul_le_mul_of_nonneg_right ha hlogn_pos.le
      have hrew : (2 / Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) = 4 / Real.log (n : ℝ) := by
        field_simp [ne_of_gt hlogn_pos]; ring
      linarith only [hmul, hrew]
    have h3 : 4 / Real.log (n : ℝ) ≤ ε / 6 := by
      rw [div_le_iff₀ hlogn_pos]
      have h1' : (24 / ε) ≤ (10 : ℝ) ^ 12 / ε ^ 2 := by
        have : 24 * ε ≤ (10 : ℝ) ^ 12 := by linarith only [hε2]
        rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
        nlinarith only [this, hε0]
      have : 24 / ε ≤ Real.log (n : ℝ) := le_trans h1' hlogn_ε
      have hmul := mul_le_mul_of_nonneg_left this hε0.le
      have hcan : ε * (24 / ε) = 24 := mul_div_cancel₀ 24 (ne_of_gt hε0)
      linarith only [hmul, hcan]
    have hmul := mul_le_mul_of_nonneg_right hqM_le_2p hlogn_pos.le
    linarith only [hmul, h1, h2, h3]
  have hqtcap_gap : q_M * t_cap / 2 ≤ 1 - ε / 64 := by
    have hsq : (q_M * t_cap / 2) ^ 2 ≤ (1 - ε / 64) ^ 2 := by
      have ht2 : t_cap ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_M :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) hlogk_pos.le) hqM_pos.le)
      have hrew : (q_M * t_cap / 2) ^ 2 = (2 + ε / 4) * (q_M * Real.log (k : ℝ)) / 4 := by
        rw [div_pow, mul_pow, ht2]; field_simp [ne_of_gt hqM_pos]; ring
      rw [hrew]
      have hqk_le : q_M * Real.log (k : ℝ) ≤ 2 - ε / 3 := by
        have := mul_le_mul_of_nonneg_left hlogk_le hqM_pos.le; linarith only [this, hqM_logn]
      have hnum : (2 + ε / 4) * (q_M * Real.log (k : ℝ)) ≤ (2 + ε / 4) * (2 - ε / 3) :=
        mul_le_mul_of_nonneg_left hqk_le (by linarith only [hε0])
      have halg : (2 + ε / 4) * (2 - ε / 3) / 4 ≤ (1 - ε / 64) ^ 2 := by
        have hdiff : (1 - ε / 64) ^ 2 - (2 + ε / 4) * (2 - ε / 3) / 4
            = ε * (1 / 96 + (1 / 4096 + 1 / 48) * ε) := by ring
        nlinarith only [hdiff, hε0]
      linarith only [hnum, halg]
    have hnn : 0 ≤ q_M * t_cap / 2 := mul_nonneg (mul_nonneg hqM_pos.le (Real.sqrt_nonneg _)) (by norm_num)
    nlinarith only [hsq, hnn, hε0, hε2]
  have htcap_le_s10 : t_cap ≤ s / 10 := by
    have hqs_ge : (3 / 2 : ℝ) * Real.log (k : ℝ) ≤ q_M * s := by
      linarith only [(abs_le.mp hqM_s_close).1, hlogk_ge, hlogn]
    have hqt_le : q_M * t_cap ≤ 2 := by linarith only [hqtcap_gap, hε0]
    have h1 : 10 * (q_M * t_cap) ≤ q_M * s := by linarith only [hqt_le, hqs_ge, hlogk_ge, hlogn]
    have h2 : q_M * (10 * t_cap) ≤ q_M * s := by linarith only [h1]
    have h3 : 10 * t_cap ≤ s := (mul_le_mul_iff_right₀ hqM_pos).mp h2
    linarith only [h3]
  have hs_tcap_rpow : s + t_cap ≤ (n : ℝ) ^ (16 / 100 : ℝ) - 1 := by
    have hs_ub_q : s ≤ 3 * Real.log (n : ℝ) / q_M := by
      rw [le_div_iff₀ hqM_pos]
      have h1 : q_M * s ≤ 2 * Real.log (k : ℝ) + 1 / 100 := by linarith only [(abs_le.mp hqM_s_close).2]
      linarith only [h1, hlogk_le, hlogn]
    have hq_inv : 1 / q_M ≤ (n : ℝ) ^ (155 / 1000 : ℝ) := by
      rw [one_div_le hqM_pos (hrpow_pos _), one_div, ← Real.rpow_neg hn_pos.le]
      exact le_trans hpM_rpow hqM_ge_p
    have hs_ub2 : s ≤ 3 * Real.log (n : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hq_inv (show 0 ≤ 3 * Real.log (n : ℝ) by linarith only [hlogn])
      linarith only [hs_ub_q, h, show 3 * Real.log (n : ℝ) / q_M = 3 * Real.log (n : ℝ) * (1 / q_M) by ring]
    have hlog_small : 4 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (5 / 1000 : ℝ) / 2 := by
      have hsp : (n : ℝ) ^ (5 / 1000 : ℝ) = (n : ℝ) ^ (4 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h4 : (8 : ℝ) ≤ (n : ℝ) ^ (4 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (4 / 1000 : ℝ) (by norm_num)))
      nlinarith only [hsp, h4, hlog_rpow, hrpow_pos (1 / 1000 : ℝ)]
    have hprod : (n : ℝ) ^ (5 / 1000 : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h16_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (16 / 100 : ℝ) (by norm_num)))
    have hmul := mul_le_mul_of_nonneg_right hlog_small (hrpow_pos (155 / 1000 : ℝ)).le
    have hsum_le : s + t_cap ≤ 4 * Real.log (n : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ) := by
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      nlinarith only [hs_ub2, htcap_le_s10, hs_nn]
    linarith only [hsum_le, hmul, hprod, h16_ge2]
  -- Helper calling `engine2_tame_mass_single` at any `(M', k')` in our regime (used for `(M, k)` AND `(M_lo, K)`!):
  have hcall_tame : ∀ (M' k' : ℕ), 1 ≤ M' → M' < N → (10 : ℕ) ^ 94 + 1 ≤ k' → k' ≤ n →
      (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k' : ℝ) →
      (n : ℝ) ^ (-(155 / 1000 : ℝ)) ≤ (M' : ℝ) / (N : ℝ) →
      (M' : ℝ) / (N : ℝ) ≤ 2 / Real.log (n : ℝ) →
      |(-Real.log (1 - (M' : ℝ) / (N : ℝ))) * ((n : ℝ) / (k' : ℝ)) - 2 * Real.log (k' : ℝ)| ≤ 1 / 100 →
      let q' : ℝ := -Real.log (1 - (M' : ℝ) / (N : ℝ))
      let tc' : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k' : ℝ) / q')
      let L2' : ℝ := 2 * (k' : ℝ) / q'
      0 < gnmExp n M' (fun G => (tameColoringCount G k' tc' L2' : ℝ))
      ∧ (gnmExp n M' (fun G => (Fintype.card (G.Coloring (Fin k')) : ℝ))
          - gnmExp n M' (fun G => (tameColoringCount G k' tc' L2' : ℝ)))
          / gnmExp n M' (fun G => (tameColoringCount G k' tc' L2' : ℝ))
        ≤ 4 * (k' : ℝ) ^ (-(ε / 32 : ℝ)) := fun M' k' hM'1 hM'lt hk'94 hk'n hk'rpow hp'lo hp'hi hq's => by
    intro q' tc' L2'
    have hp'_le : (M' : ℝ) / (N : ℝ) ≤ 1 / 50000 := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hlogn; linarith only [hp'hi, this]
    have hq'_ge : (M' : ℝ) / (N : ℝ) ≤ q' := by
      dsimp only [q']; linarith only [log_one_sub_le (show (M' : ℝ) / (N : ℝ) < 1 by linarith only [hp'_le])]
    have hq'_pos : 0 < q' := lt_of_lt_of_le (lt_of_lt_of_le (hrpow_pos _) hp'lo) hq'_ge
    have hq'_le_2p : q' ≤ (M' : ℝ) / (N : ℝ) + ((M' : ℝ) / (N : ℝ)) ^ 2 := by
      dsimp only [q']
      have h := le_log_one_sub_quad (show (0 : ℝ) ≤ (M' : ℝ) / (N : ℝ) by positivity) (by linarith only [hp'_le])
      linarith only [h]
    have hq'_small : q' ≤ 1 / (25000 : ℝ) ^ 2 := by
      have hp'_log : (M' : ℝ) / (N : ℝ) ≤ 2 / (10 : ℝ) ^ 10 :=
        le_trans hp'hi (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn10)
      have hp'_nn : (0 : ℝ) ≤ (M' : ℝ) / (N : ℝ) := by positivity
      nlinarith only [hq'_le_2p, hp'_log, hp'_nn]
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := by positivity
    have hlogk'_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k' : ℝ) := by
      have h := Real.log_le_log (hrpow_pos _) hk'rpow
      rwa [Real.log_rpow hn_pos] at h
    have hqs'_ge : Real.log (n : ℝ) ≤ q' * ((n : ℝ) / (k' : ℝ)) := by
      linarith only [(abs_le.mp hq's).1, hlogk'_ge, hlogn]
    have hs'_lo : 200 / q' ≤ (n : ℝ) / (k' : ℝ) := by
      rw [div_le_iff₀ hq'_pos]
      linarith only [hqs'_ge, hlogn]
    have hs'_hi : (n : ℝ) / (k' : ℝ) ≤ (n : ℝ) / 100 := by
      have hk'_ge100 : (100 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show 100 ≤ k' by omega)
      exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk'_ge100
    have hσ'_le_n08 : 1 / Real.sqrt q' ≤ (n : ℝ) ^ (8 / 100 : ℝ) := by
      rw [one_div_le (Real.sqrt_pos.mpr hq'_pos) (hrpow_pos _), Real.le_sqrt (by positivity) hq'_pos.le, one_div]
      have hsq : ((n : ℝ) ^ (8 / 100 : ℝ))⁻¹ ^ 2 = (n : ℝ) ^ (-(16 / 100 : ℝ)) := by
        rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [hsq]
      exact le_trans (hrpow_mono _ _ (by norm_num)) (le_trans hp'lo hq'_ge)
    have hσ'_small : 1 / Real.sqrt q' ≤ (n : ℝ) / 10000 := by
      have h92 : (10000 : ℝ) ≤ (n : ℝ) ^ (92 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (92 / 100 : ℝ) (by norm_num)))
      have hmul : (n : ℝ) ^ (8 / 100 : ℝ) * (n : ℝ) ^ (92 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hσ'_le_n08, h92, hmul, hrpow_pos (8 / 100 : ℝ)]
    have hlogk'_ε : (10 : ℝ) ^ 10 / ε ^ 2 ≤ Real.log (k' : ℝ) := by
      have h1 : (10 : ℝ) ^ 10 / ε ^ 2 ≤ (84 / 100 : ℝ) * ((10 : ℝ) ^ 12 / ε ^ 2) := by
        have hrew : (84 / 100 : ℝ) * ((10 : ℝ) ^ 12 / ε ^ 2) = (84 * (10 : ℝ) ^ 10) / ε ^ 2 := by ring
        rw [hrew]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
      nlinarith only [h1, hlogn_ε, hlogk'_ge]
    -- Elementary exponential decay `(92 / 100)^k' ≤ 1 / (2000 * (k')^3)`:
    have hk'_ge10 : (10000 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show 10000 ≤ k' by omega)
    have hσ'_le_k' : 1 / Real.sqrt q' ≤ (k' : ℝ) :=
      le_trans hσ'_le_n08 (le_trans (hrpow_mono (8 / 100 : ℝ) (84 / 100 : ℝ) (by norm_num)) hk'rpow)
    have hsqrt_k'_le : Real.sqrt (k' : ℝ) ≤ (k' : ℝ) := by
      rw [Real.sqrt_le_left hk'_pos.le]; nlinarith only [hk'_ge10]
    have hpow92_le : (92 / 100 : ℝ) ^ k' ≤ 1 / (2000 * (k' : ℝ) ^ 3) := by
      have hlog92 : Real.log (92 / 100 : ℝ) ≤ -(8 / 100 : ℝ) := by
        have h := log_one_sub_le (x := 8 / 100) (by norm_num)
        linarith [show (1 : ℝ) - 8 / 100 = 92 / 100 by norm_num]
      have hexp1 : (92 / 100 : ℝ) ^ k' ≤ Real.exp (-(8 / 100 : ℝ) * (k' : ℝ)) := by
        rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 92 / 100) k'), Real.log_pow]
        exact Real.exp_le_exp.mpr (by nlinarith only [hlog92, hk'_pos])
      have hexp_ge : 2000 * (k' : ℝ) ^ 3 ≤ Real.exp ((8 / 100 : ℝ) * (k' : ℝ)) := by
        have hx_nn : 0 ≤ (8 / 100 : ℝ) * (k' : ℝ) := by positivity
        have hsum := Real.sum_le_exp_of_nonneg hx_nn 5
        have hterm4 : ((8 / 100 : ℝ) * (k' : ℝ)) ^ 4 / ((4 : ℕ).factorial : ℝ)
            ≤ ∑ i ∈ Finset.range 5, ((8 / 100 : ℝ) * (k' : ℝ)) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i => ((8 / 100 : ℝ) * (k' : ℝ)) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (by simp)
        have h4 : 2000 * (k' : ℝ) ^ 3 ≤ ((8 / 100 : ℝ) * (k' : ℝ)) ^ 4 / ((4 : ℕ).factorial : ℝ) := by
          have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
          rw [hfac]
          have hrew : ((8 / 100 : ℝ) * (k' : ℝ)) ^ 4 / 24 = (4096 / 2400000000 : ℝ) * (k' : ℝ) * (k' : ℝ) ^ 3 := by ring
          rw [hrew]
          have hbig : (2000 : ℝ) ≤ (4096 / 2400000000 : ℝ) * (k' : ℝ) := by
            have hk94R : ((10 : ℝ) ^ 94 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k' by omega)
            linarith only [hk94R]
          exact mul_le_mul_of_nonneg_right hbig (pow_nonneg hk'_pos.le 3)
        linarith only [hsum, hterm4, h4]
      rw [neg_mul, Real.exp_neg] at hexp1
      exact le_trans hexp1 (by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) hexp_ge)
    have hhigh' : Real.sqrt (k' : ℝ) * (1 / Real.sqrt q') * (3 / 4 : ℝ) ^ k' ≤ 1 / 1600 := by
      have h34 : (3 / 4 : ℝ) ^ k' ≤ (92 / 100 : ℝ) ^ k' := pow_le_pow_left₀ (by norm_num) (by norm_num) k'
      have h1 : Real.sqrt (k' : ℝ) * (1 / Real.sqrt q') ≤ (k' : ℝ) ^ 2 := by
        have h := mul_le_mul hsqrt_k'_le hσ'_le_k' (by positivity) hk'_pos.le
        linarith only [h, show (k' : ℝ) * (k' : ℝ) = (k' : ℝ) ^ 2 by ring]
      have h2 := mul_le_mul h1 (le_trans h34 hpow92_le) (by positivity) (sq_nonneg _)
      have h3 : (k' : ℝ) ^ 2 * (1 / (2000 * (k' : ℝ) ^ 3)) = 1 / (2000 * (k' : ℝ)) := by
        field_simp [ne_of_gt hk'_pos]
      have h4 : 1 / (2000 * (k' : ℝ)) ≤ 1 / 1600 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [hk'_ge10])
      linarith only [h2, h3, h4]
    have hl2_tail' : 1000 * Real.sqrt (k' : ℝ) * (1 / Real.sqrt q') * (92 / 100 : ℝ) ^ k'
        ≤ (1 / 2 : ℝ) * (k' : ℝ) ^ (-(ε / 32 : ℝ)) := by
      have h1 : Real.sqrt (k' : ℝ) * (1 / Real.sqrt q') ≤ (k' : ℝ) ^ 2 := by
        have h := mul_le_mul hsqrt_k'_le hσ'_le_k' (by positivity) hk'_pos.le
        linarith only [h, show (k' : ℝ) * (k' : ℝ) = (k' : ℝ) ^ 2 by ring]
      have h2 : 1000 * Real.sqrt (k' : ℝ) * (1 / Real.sqrt q') * (92 / 100 : ℝ) ^ k'
          ≤ 1000 * (k' : ℝ) ^ 2 * (1 / (2000 * (k' : ℝ) ^ 3)) := by
        have ha : 1000 * (Real.sqrt (k' : ℝ) * (1 / Real.sqrt q')) ≤ 1000 * (k' : ℝ) ^ 2 := by linarith only [h1]
        have hb := mul_le_mul ha hpow92_le (by positivity) (by positivity)
        linarith only [hb, show 1000 * Real.sqrt (k' : ℝ) * (1 / Real.sqrt q') * (92 / 100 : ℝ) ^ k'
            = 1000 * (Real.sqrt (k' : ℝ) * (1 / Real.sqrt q')) * (92 / 100 : ℝ) ^ k' by ring]
      have h3 : 1000 * (k' : ℝ) ^ 2 * (1 / (2000 * (k' : ℝ) ^ 3)) = (1 / 2 : ℝ) * (k' : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg hk'_pos.le, Real.rpow_one, inv_eq_one_div]
        field_simp [ne_of_gt hk'_pos]; ring
      have h4 : (k' : ℝ) ^ (-(1 : ℝ)) ≤ (k' : ℝ) ^ (-(ε / 32 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hk'_ge10]) (by linarith only [hε2])
      linarith only [h2, h3, h4]
    have hk'_pow_small : 4 * (10 : ℝ) ^ 10 * (k' : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 / 2 := by
      have hk'_neg : (k' : ℝ) ^ (-(ε / 32 : ℝ)) ≤ (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ)) := by
        have h1 : ((n : ℝ) ^ (84 / 100 : ℝ)) ^ (-(ε / 32 : ℝ)) = (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        rw [← h1]
        exact Real.rpow_le_rpow_of_nonpos (hrpow_pos _) hk'rpow (by linarith only [hε0])
      have hcomb := le_trans hk'_neg hkpow
      linarith only [hcomb]
    exact engine2_tame_mass_single hε0 hε2 hn hk'94 hk'n hM'1 hM'lt (le_trans (by norm_num) hlogn)
      hp'hi hq'_small hs'_lo hs'_hi hqs'_ge hσ'_small hlogk'_ε hhigh' hl2_tail' hk'_pow_small
  -- Invoke `hcall_tame` at `(M, k)`, `(M_lo, K)`, and `(M_lo, k)`!
  have htame_Mk := hcall_tame M k hM1 hM_lt (by omega) hk_le_n hk_rpow hpM_rpow hpM_2 hqM_s_close
  dsimp only at htame_Mk
  have htame_MloK := hcall_tame M_lo K hMlo1 hMlo_lt hK94 (by omega) hK_rpow hplo_rpow hplo_2
    (le_trans hqlo_K (by norm_num))
  dsimp only at htame_MloK
  have htame_Mlok := hcall_tame M_lo k hMlo1 hMlo_lt (by omega) hk_le_n hk_rpow hplo_rpow hplo_2
    (le_trans hqlo_k (by norm_num))
  dsimp only at htame_Mlok
  -- Step 4: Unit-step lower bound `exp ((1 / 4) * s * log k) ≤ E_{G(n, M)}[Y_tame(k)] / k!`!
  -- First, `Z_all_gnm n M_lo k ≥ exp ((1 / 2) * s * log k)` via `gnm_step_tame_lower_bound` at `(M_lo, K)`:
  have hZ_Mlo_k : Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ)) ≤ Z_all_gnm n M_lo k := by
    set s_K : ℝ := (n : ℝ) / (K : ℝ)
    set tc_K : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (K : ℝ) / q_lo)
    set L2_K : ℝ := 2 * (K : ℝ) / q_lo
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hlogK_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K : ℝ) := by
      have h := Real.log_le_log (hrpow_pos _) hK_rpow
      rwa [Real.log_rpow hn_pos] at h
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hK_pos (by exact_mod_cast (show K ≤ n by omega))
    have hqlo_le_2p : q_lo ≤ p_lo + p_lo ^ 2 := by
      dsimp only [q_lo]
      have hp_sm : p_lo ≤ 2 / 100000 := by
        dsimp only [p_lo]
        exact le_trans hplo_2 (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 100000) hlogn)
      have h1 := le_log_one_sub_quad (show 0 ≤ p_lo by dsimp only [p_lo]; positivity) (by linarith only [hp_sm])
      linarith only [h1]
    have hqlo_logn : q_lo * Real.log (n : ℝ) ≤ 2 := by
      have h1 : p_lo * Real.log (n : ℝ) ≤ 2 - ε / 2 := (le_div_iff₀ hlogn_pos).mp hplo_ε
      have h2 : p_lo ^ 2 * Real.log (n : ℝ) ≤ 4 / Real.log (n : ℝ) := by
        have ha : p_lo ^ 2 ≤ (2 / Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by dsimp only [p_lo]; positivity) hplo_2 2
        have hmul := mul_le_mul_of_nonneg_right ha hlogn_pos.le
        have hrew : (2 / Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) = 4 / Real.log (n : ℝ) := by
          field_simp [ne_of_gt hlogn_pos]; ring
        linarith only [hmul, hrew]
      have h3 : 4 / Real.log (n : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ hlogn_pos]
        have h1' : 8 / ε ≤ (10 : ℝ) ^ 12 / ε ^ 2 := by
          rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith only [hε0, hε2]
        have h2' : 8 / ε ≤ Real.log (n : ℝ) := le_trans h1' hlogn_ε
        have hmul := mul_le_mul_of_nonneg_left h2' hε0.le
        linarith only [hmul, mul_div_cancel₀ 8 (ne_of_gt hε0)]
      have hmul := mul_le_mul_of_nonneg_right hqlo_le_2p hlogn_pos.le
      linarith only [hmul, h1, h2, h3]
    have hqlo_tcK : q_lo * tc_K ≤ 3 := by
      have hsq : (q_lo * tc_K) ^ 2 ≤ 9 := by
        have ht2 : tc_K ^ 2 = (2 + ε / 4) * Real.log (K : ℝ) / q_lo :=
          Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) (by linarith only [hlogK_ge, hlogn])) hqlo_pos.le)
        have hrew : (q_lo * tc_K) ^ 2 = (2 + ε / 4) * (q_lo * Real.log (K : ℝ)) := by
          rw [mul_pow, ht2]; field_simp [ne_of_gt hqlo_pos]
        rw [hrew]
        have hqk : q_lo * Real.log (K : ℝ) ≤ 2 := by
          have := mul_le_mul_of_nonneg_left hlogK_le hqlo_pos.le; linarith only [this, hqlo_logn]
        nlinarith only [hqk, hε0, hε2]
      have hnn : 0 ≤ q_lo * tc_K := mul_nonneg hqlo_pos.le (Real.sqrt_nonneg _)
      nlinarith only [hsq, hnn]
    have hs_le_sK : s ≤ s_K :=
      div_le_div_of_nonneg_left hn_pos.le hK_pos (by exact_mod_cast Nat.le_succ K)
    have htcK_le : tc_K ≤ s_K / 20 := by
      have hqsK_ge : Real.log (n : ℝ) ≤ q_lo * s_K := by
        linarith only [(abs_le.mp hqlo_K).1, hlogK_ge, hlogn]
      have h1 : q_lo * (20 * tc_K) ≤ q_lo * s_K := by linarith only [hqlo_tcK, hqsK_ge, hlogn]
      have h2 : 20 * tc_K ≤ s_K := (mul_le_mul_iff_right₀ hqlo_pos).mp h1
      linarith only [h2]
    have hsK_ge1000 : 1000 ≤ s_K := by
      have hqsK_ge : Real.log (n : ℝ) ≤ q_lo * s_K := by
        linarith only [(abs_le.mp hqlo_K).1, hlogK_ge, hlogn]
      have hqlo_sm : q_lo ≤ 1 / 10000 := by
        have hp_sm : p_lo ≤ 2 / 100000 := by
          dsimp only [p_lo]
          exact le_trans hplo_2 (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 100000) hlogn)
        nlinarith only [hqlo_le_2p, hp_sm, show (0 : ℝ) ≤ p_lo by dsimp only [p_lo]; positivity]
      have hsK_nn : 0 ≤ s_K := by dsimp only [s_K]; positivity
      nlinarith only [hqsK_ge, hqlo_sm, hlogn, hsK_nn]
    set s_min : ℕ := Nat.floor (s_K - tc_K)
    have hs_min_ge : (9 / 10 : ℝ) * s_K ≤ (s_min : ℝ) := by
      have hfl : s_K - tc_K - 1 ≤ (s_min : ℝ) := by linarith [Nat.lt_floor_add_one (s_K - tc_K)]
      linarith only [hfl, htcK_le, hsK_ge1000]
    have hs_min_le_K : s_min ≤ K := by
      have hsK_le : s_K ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
        dsimp only [s_K]; rw [div_le_iff₀ hK_pos]
        have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hK_rpow, hmul, hrpow_pos (16 / 100 : ℝ)]
      have hfl : (s_min : ℝ) ≤ s_K - tc_K := Nat.floor_le (by linarith only [htcK_le, hsK_ge1000])
      have hleR : (s_min : ℝ) ≤ (K : ℝ) := by
        have htc_nn : 0 ≤ tc_K := Real.sqrt_nonneg _
        have h16_84 : (n : ℝ) ^ (16 / 100 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) := hrpow_mono _ _ (by norm_num)
        linarith only [hfl, htc_nn, hsK_le, h16_84, hK_rpow]
      exact_mod_cast hleR
    have hs_min_ge1 : 1 ≤ s_min := by
      have : (1 : ℝ) ≤ (s_min : ℝ) := by linarith only [hs_min_ge, hsK_ge1000]
      exact_mod_cast this
    have hA_min : ∀ σ ∈ tameColorings n K tc_K L2_K, ∀ c : Fin K, s_min ≤ (colorClassFinset σ c).card := by
      intro σ hσ c
      have hpt := (Finset.mem_filter.mp hσ).2.1 c
      exact Nat.floor_le_of_le (by linarith only [(abs_le.mp hpt).1])
    have hN1 : 1 ≤ N := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by nlinarith only [hN_ge, hnR]
      exact_mod_cast h1
    have hstep := gnm_step_tame_lower_bound (n := n) (M := M_lo) (k := K) (s₀ := s_min) (s_min := s_min)
      hN1 hMlo_lt hs_min_le_K le_rfl hs_min_ge1 (tameColorings n K tc_K L2_K) hA_min
    dsimp only at hstep
    -- Tame mass at `(M_lo, K)` gives `1 / (2 * ω n) ≤ E[Y_tame(K)] / K!`:
    have hEtameK_ge : 1 / (2 * ω n) ≤ gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) / (K.factorial : ℝ) := by
      have hK_pow1 : 4 * (K : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 := by
        have h1 : (K : ℝ) ^ (-(ε / 32 : ℝ)) ≤ (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ)) := by
          have hrw : ((n : ℝ) ^ (84 / 100 : ℝ)) ^ (-(ε / 32 : ℝ)) = (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ)) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
          rw [← hrw]
          exact Real.rpow_le_rpow_of_nonpos (hrpow_pos _) hK_rpow (by linarith only [hε0])
        linarith only [h1, hkpow]
      have hrat : gnmExp n M_lo (fun G => (Fintype.card (G.Coloring (Fin K)) : ℝ))
          ≤ 2 * gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) := by
        have h := (div_le_iff₀ htame_MloK.1).mp (le_trans htame_MloK.2 hK_pow1)
        linarith only [h]
      have hKspec := K_gnm_spec (n := n) (m := M_lo) (η := 1 / ω n) (by omega) hMlo_lt.le
        ((div_le_one (by linarith only [hωlo])).mpr (by linarith only [hωlo]))
      have hZ_lo : 1 / ω n ≤ gnmExp n M_lo (fun G => (Fintype.card (G.Coloring (Fin K)) : ℝ)) / (K.factorial : ℝ) := by
        rw [← Z_all_gnm_eq_div_factorial]; exact hKspec.2.2.1
      have hfac_pos : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
      have hdiv := div_le_div_of_nonneg_right hrat hfac_pos.le
      linarith only [hZ_lo, hdiv, show 1 / (2 * ω n) = (1 / ω n) / 2 by ring,
        show 2 * gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) / (K.factorial : ℝ)
            = 2 * (gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) / (K.factorial : ℝ)) by ring]
    have hfac_ratio : (1 : ℝ) ≤ (s_min : ℝ) ^ s_min / (s_min.factorial : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos s_min))]
      exact_mod_cast Nat.factorial_le_pow s_min
    have hcount_eq : gnmExp n M_lo (fun G => (coloringSubsetCount (tameColorings n K tc_K L2_K) G : ℝ))
        = gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) := rfl
    rw [hcount_eq] at hstep
    set ΔF : ℕ := s_min * (s_min - 1) - s_min.choose 2
    have hΔF_ge : (39 / 100 : ℝ) * s ^ 2 ≤ (ΔF : ℝ) := by
      have hnat : 2 * ΔF = s_min * (s_min - 1) := by
        have hch : 2 * s_min.choose 2 = s_min * (s_min - 1) := by
          rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self s_min).two_dvd
        have hle : s_min.choose 2 ≤ s_min * (s_min - 1) := by omega
        dsimp only [ΔF]; omega
      have hR : 2 * (ΔF : ℝ) = (s_min : ℝ) * ((s_min : ℝ) - 1) := by
        have h := (show (2 * ΔF : ℝ) = ((s_min * (s_min - 1) : ℕ) : ℝ) by exact_mod_cast hnat)
        rw [Nat.cast_mul, Nat.cast_sub hs_min_ge1, Nat.cast_one] at h; exact h
      have hsmin_s : (9 / 10 : ℝ) * s ≤ (s_min : ℝ) := by linarith only [hs_min_ge, hs_le_sK]
      have hsmin1_s : (89 / 100 : ℝ) * s ≤ (s_min : ℝ) - 1 := by
        have hs100 : 100 ≤ s := by
          have : (n : ℝ) / ((K + 1 : ℕ) : ℝ) ≥ s_K / 2 := by
            dsimp only [s_K]
            have hK2 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
              have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
              push_cast; linarith only [this]
            have h := div_le_div_of_nonneg_left hn_pos.le (by positivity) hK2
            linarith only [h, show (n : ℝ) / (2 * (K : ℝ)) = (n : ℝ) / (K : ℝ) / 2 by ring]
          linarith only [this, hsK_ge1000]
        linarith only [hsmin_s, hs100]
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      nlinarith only [hR, hsmin_s, hsmin1_s, hs_nn]
    have hpow_eq : (1 - p_lo) ^ ΔF = Real.exp (-q_lo * (ΔF : ℝ)) := by
      have h1m : 0 < 1 - p_lo := by
        have hp_sm : p_lo ≤ 2 / 100000 := by
          dsimp only [p_lo]
          exact le_trans hplo_2 (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 100000) hlogn)
        linarith only [hp_sm]
      rw [← Real.exp_log (pow_pos h1m ΔF), Real.log_pow]
      dsimp only [q_lo]; congr 1; ring
    have hstep_comb : 1 / ((k : ℝ) * (2 * ω n)) ≤ Real.exp (-q_lo * (ΔF : ℝ)) * Z_all_gnm n M_lo k := by
      rw [← hpow_eq]
      have h1 : 1 / ((k : ℝ) * (2 * ω n))
          ≤ (1 / ((K + 1 : ℕ) : ℝ)) * ((s_min : ℝ) ^ s_min / (s_min.factorial : ℝ))
              * (gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) / (K.factorial : ℝ)) := by
        have ha : (1 / ((k : ℝ))) * (1 / (2 * ω n)) ≤ (1 / ((k : ℝ))) * (gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) / (K.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hEtameK_ge (by positivity)
        have hb : (1 / ((k : ℝ))) * (gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) / (K.factorial : ℝ))
            ≤ ((1 / ((k : ℝ))) * ((s_min : ℝ) ^ s_min / (s_min.factorial : ℝ)))
              * (gnmExp n M_lo (fun G => (tameColoringCount G K tc_K L2_K : ℝ)) / (K.factorial : ℝ)) := by
          have h1' : (1 / (k : ℝ)) ≤ (1 / (k : ℝ)) * ((s_min : ℝ) ^ s_min / (s_min.factorial : ℝ)) :=
            le_mul_of_one_le_right (by positivity) hfac_ratio
          exact mul_le_mul_of_nonneg_right h1' (div_nonneg htame_MloK.1.le (by positivity))
        have hrew : 1 / ((k : ℝ) * (2 * ω n)) = (1 / (k : ℝ)) * (1 / (2 * ω n)) := by ring
        linarith only [hrew, ha, hb]
      exact le_trans h1 hstep
    have hZ_ge_exp : Real.exp (q_lo * (ΔF : ℝ)) / ((k : ℝ) * (2 * ω n)) ≤ Z_all_gnm n M_lo k := by
      have hmul := mul_le_mul_of_nonneg_left hstep_comb (Real.exp_pos (q_lo * (ΔF : ℝ))).le
      have hcan : Real.exp (q_lo * (ΔF : ℝ)) * (Real.exp (-q_lo * (ΔF : ℝ)) * Z_all_gnm n M_lo k)
          = Z_all_gnm n M_lo k := by
        rw [← mul_assoc, ← Real.exp_add, show q_lo * (ΔF : ℝ) + -q_lo * (ΔF : ℝ) = 0 by ring, Real.exp_zero, one_mul]
      linarith only [hmul, hcan, show Real.exp (q_lo * (ΔF : ℝ)) * (1 / ((k : ℝ) * (2 * ω n)))
          = Real.exp (q_lo * (ΔF : ℝ)) / ((k : ℝ) * (2 * ω n)) by ring]
    -- Show `(1 / 2) * s * log k + log(k * 2 * ω n) ≤ q_lo * ΔF`:
    have hexp_margin : Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ))
        ≤ Real.exp (q_lo * (ΔF : ℝ)) / ((k : ℝ) * (2 * ω n)) := by
      have hden_pos : 0 < (k : ℝ) * (2 * ω n) := mul_pos (by positivity) (by linarith only [hωlo])
      rw [le_div_iff₀ hden_pos, ← Real.exp_log hden_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hqs_lo : (19 / 10 : ℝ) * Real.log (k : ℝ) ≤ q_lo * s := by
        linarith only [(abs_le.mp hqlo_k).1, hlogk_ge, hlogn]
      have hqΔF : (74 / 100 : ℝ) * s * Real.log (k : ℝ) ≤ q_lo * (ΔF : ℝ) := by
        have h1 : q_lo * ((39 / 100 : ℝ) * s ^ 2) ≤ q_lo * (ΔF : ℝ) :=
          mul_le_mul_of_nonneg_left hΔF_ge hqlo_pos.le
        have h2 : (39 / 100 : ℝ) * s * ((19 / 10 : ℝ) * Real.log (k : ℝ)) ≤ (39 / 100 : ℝ) * s * (q_lo * s) :=
          mul_le_mul_of_nonneg_left hqs_lo (by dsimp only [s]; positivity)
        have h3 : (39 / 100 : ℝ) * s * (q_lo * s) = q_lo * ((39 / 100 : ℝ) * s ^ 2) := by ring
        have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
        nlinarith only [h1, h2, h3, hs_nn, hlogk_pos]
      have hlog_den : Real.log ((k : ℝ) * (2 * ω n)) ≤ 3 * Real.log (k : ℝ) := by
        rw [Real.log_mul (by positivity) (by linarith only [hωlo])]
        have h2ω : 2 * ω n ≤ (k : ℝ) ^ 2 := by
          have hk_ge : (10 : ℝ) ^ 94 ≤ (k : ℝ) := by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega)
          have hωk : ω n ≤ (k : ℝ) :=
            le_trans hωhi (le_trans hlog_rpow (le_trans (hrpow_mono _ _ (by norm_num)) hk_rpow))
          nlinarith only [hωk, hk_ge]
        have h := Real.log_le_log (by linarith only [hωlo]) h2ω
        rw [Real.log_pow] at h; push_cast at h
        linarith only [h]
      have hs_ge100 : 100 ≤ s := by
        have h1 : Real.log (k : ℝ) ≤ q_lo * s := by linarith only [hqs_lo, hlogk_pos]
        have hqlo_sm : q_lo ≤ 1 / 10000 := by
          have hp_sm : p_lo ≤ 2 / 100000 := by
            dsimp only [p_lo]
            exact le_trans hplo_2 (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 100000) hlogn)
          nlinarith only [hqlo_le_2p, hp_sm, show (0 : ℝ) ≤ p_lo by dsimp only [p_lo]; positivity]
        have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
        nlinarith only [h1, hqlo_sm, hlogk_ge, hlogn, hs_nn]
      nlinarith only [hqΔF, hlog_den, hs_ge100, hlogk_pos]
    exact le_trans hexp_margin hZ_ge_exp
  -- Second, transfer `Z_all_gnm n M_lo k` to `E_{G(n, M)}[Y_tame(k)] / k!` via `choose_sub_div_choose_window_ratio_ge`!
  have hEtame_Mk_ge : Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ))
      ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
    set tc_lo : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_lo)
    set L2_lo : ℝ := 2 * (k : ℝ) / q_lo
    set A_lo := tameColorings n k tc_lo L2_lo
    -- At `(M_lo, k)`, `E_{M_lo}[Y_{A_lo}] / k! ≥ (1 / 2) * Z_all_gnm n M_lo k`:
    have hk_pow1 : 4 * (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 := by
      have h1 : (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ)) := by
        have hrw : ((n : ℝ) ^ (84 / 100 : ℝ)) ^ (-(ε / 32 : ℝ)) = (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        rw [← hrw]
        exact Real.rpow_le_rpow_of_nonpos (hrpow_pos _) hk_rpow (by linarith only [hε0])
      linarith only [h1, hkpow]
    have hElo_ge : (1 / 2 : ℝ) * Z_all_gnm n M_lo k
        ≤ gnmExp n M_lo (fun G => (coloringSubsetCount A_lo G : ℝ)) / (k.factorial : ℝ) := by
      have hrat := (div_le_iff₀ htame_Mlok.1).mp (le_trans htame_Mlok.2 hk_pow1)
      have hcnt : gnmExp n M_lo (fun G => (coloringSubsetCount A_lo G : ℝ))
          = gnmExp n M_lo (fun G => (tameColoringCount G k tc_lo L2_lo : ℝ)) := rfl
      rw [hcnt, Z_all_gnm_eq_div_factorial]
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hdiv := div_le_div_of_nonneg_right (show gnmExp n M_lo (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
          ≤ 2 * gnmExp n M_lo (fun G => (tameColoringCount G k tc_lo L2_lo : ℝ)) by linarith only [hrat]) hfac_pos.le
      linarith only [hdiv, show 2 * gnmExp n M_lo (fun G => (tameColoringCount G k tc_lo L2_lo : ℝ)) / (k.factorial : ℝ)
          = 2 * (gnmExp n M_lo (fun G => (tameColoringCount G k tc_lo L2_lo : ℝ)) / (k.factorial : ℝ)) by ring]
    -- Every `σ ∈ A_lo` has `F(σ) ≤ n * s`:
    have htc_lo_le : tc_lo ≤ s := by
      have hqlo_le_2p : q_lo ≤ p_lo + p_lo ^ 2 := by
        dsimp only [q_lo]
        have hp_sm : p_lo ≤ 2 / 100000 := by
          dsimp only [p_lo]
          exact le_trans hplo_2 (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 100000) hlogn)
        have h1 := le_log_one_sub_quad (show 0 ≤ p_lo by dsimp only [p_lo]; positivity) (by linarith only [hp_sm])
        linarith only [h1]
      have hqlo_logn : q_lo * Real.log (n : ℝ) ≤ 3 := by
        have h1 : p_lo * Real.log (n : ℝ) ≤ 2 := (le_div_iff₀ hlogn_pos).mp hplo_2
        have hp_sm : p_lo ≤ 2 / 100000 := by
          dsimp only [p_lo]
          exact le_trans hplo_2 (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 100000) hlogn)
        have hmul := mul_le_mul_of_nonneg_right hqlo_le_2p hlogn_pos.le
        nlinarith only [hmul, h1, hp_sm, show (0 : ℝ) ≤ p_lo by dsimp only [p_lo]; positivity]
      have hqtc : q_lo * tc_lo ≤ 4 := by
        have hsq : (q_lo * tc_lo) ^ 2 ≤ 16 := by
          have ht2 : tc_lo ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_lo :=
            Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) hlogk_pos.le) hqlo_pos.le)
          have hrew : (q_lo * tc_lo) ^ 2 = (2 + ε / 4) * (q_lo * Real.log (k : ℝ)) := by
            rw [mul_pow, ht2]; field_simp [ne_of_gt hqlo_pos]
          rw [hrew]
          have hqk : q_lo * Real.log (k : ℝ) ≤ 3 := by
            have := mul_le_mul_of_nonneg_left hlogk_le hqlo_pos.le; linarith only [this, hqlo_logn]
          nlinarith only [hqk, hε0, hε2]
        have hnn : 0 ≤ q_lo * tc_lo := mul_nonneg hqlo_pos.le (Real.sqrt_nonneg _)
        nlinarith only [hsq, hnn]
      have hqs_ge : Real.log (n : ℝ) ≤ q_lo * s := by
        linarith only [(abs_le.mp hqlo_k).1, hlogk_ge, hlogn]
      exact (mul_le_mul_iff_right₀ hqlo_pos).mp (by linarith only [hqtc, hqs_ge, hlogn])
    have hF_Alo_le : ∀ σ ∈ A_lo, ((monoEdges σ).card : ℝ) ≤ (n : ℝ) * s := by
      intro σ hσ
      rw [card_monoEdges σ]; push_cast
      have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * s := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset σ c).card : ℝ) ≤ 2 * s := by
          linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).2, htc_lo_le]
        have hc_nn : (0 : ℝ) ≤ ((colorClassFinset σ c).card : ℝ) := Nat.cast_nonneg _
        nlinarith only [hc, hc_nn]
      have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by
        exact_mod_cast sum_card_colorClassFinset σ
      calc
        ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
            ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * s := hsum
        _ = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ)) * s := (Finset.sum_mul _ _ _).symm
        _ = (n : ℝ) * s := by rw [htot]
    -- Window transfer factor `exp(-(1 / 10) * s * log k) ≤ (1 - (n * s) / (N - M))^(M - M_lo)`:
    have hNM_ge : (N : ℝ) / 2 ≤ ((N - M : ℕ) : ℝ) := by
      rw [Nat.cast_sub hM_lt.le]
      have hpM_sm : p_M ≤ 2 / 100000 :=
        le_trans hpM_2 (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 100000) hlogn)
      have hM_le : (M : ℝ) ≤ (N : ℝ) / 50000 := by
        have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this]
      linarith only [hM_le, hN_pos]
    have hns_small : (n : ℝ) * s / ((N - M : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith only [hNM_ge, hN_pos])]
      have hs_n100 : s ≤ (n : ℝ) / 100 := by
        have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
        dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk100
      nlinarith only [hs_n100, hN_ge, hNM_ge, hn_pos]
    have htransfer_exp : Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ))
        ≤ (1 - (n : ℝ) * s / ((N - M : ℕ) : ℝ)) ^ (M - M_lo) := by
      have hbase_pos : 0 < 1 - (n : ℝ) * s / ((N - M : ℕ) : ℝ) := by linarith only [hns_small]
      rw [← Real.exp_log (pow_pos hbase_pos _), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have hlog_ge : -2 * ((n : ℝ) * s / ((N - M : ℕ) : ℝ)) ≤ Real.log (1 - (n : ℝ) * s / ((N - M : ℕ) : ℝ)) := by
        have hx_nn : 0 ≤ (n : ℝ) * s / ((N - M : ℕ) : ℝ) :=
          div_nonneg (mul_nonneg hn_pos.le (by dsimp only [s]; positivity)) (by linarith only [hNM_ge, hN_pos])
        have hq := le_log_one_sub_quad hx_nn hns_small
        nlinarith only [hq, hx_nn, hns_small]
      have hMdiff : ((M - M_lo : ℕ) : ℝ) ≤ 2 * (ΔW + 1) := by
        rw [Nat.cast_sub hM_ge_lo]
        linarith only [(abs_le.mp hM_win).2, (abs_le.mp hM_lo_win).1]
      have hΔW1_le : 2 * (ΔW + 1) ≤ 4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
        have hΔW_le : ΔW ≤ Real.log (n : ℝ) * Real.sqrt (p n * (N : ℝ)) := by
          dsimp only [ΔW]
          exact mul_le_mul hωhi (Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)]))
            (Real.sqrt_nonneg _) hlogn_pos.le
        have hpN_le : p n * (N : ℝ) ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
          have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
            dsimp only [N]; rw [choose_two_cast]; nlinarith only [hn_pos]
          have hmul := mul_le_mul hp_lt_small hN_le (Nat.cast_nonneg _) (by positivity)
          linarith only [hmul, show 2 / Real.log (n : ℝ) * ((n : ℝ) ^ 2 / 2) = (n : ℝ) ^ 2 / Real.log (n : ℝ) by ring]
        have hsq_le : Real.sqrt (p n * (N : ℝ)) ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
          rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hlogn_pos.le]; exact hpN_le
        have hprod : Real.log (n : ℝ) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) = (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
          have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
            Real.mul_self_sqrt hlogn_pos.le
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hlogn_pos)]
          linarith only [hsq, show (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))
              = (n : ℝ) * (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) by ring]
        have hΔW_bound : ΔW ≤ (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hsq_le hlogn_pos.le
          linarith only [hΔW_le, this, hprod]
        have h1_le : 1 ≤ (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
          have hsq1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.one_le_sqrt.mpr (by linarith only [hlogn])
          nlinarith only [hn_ge1, hsq1]
        linarith only [hΔW_bound, h1_le]
      have hfrac_le : (n : ℝ) * s / ((N - M : ℕ) : ℝ) ≤ 8 * s / (n : ℝ) := by
        rw [div_le_div_iff₀ (by linarith only [hNM_ge, hN_pos]) hn_pos]
        have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
        nlinarith only [hNM_ge, hN_ge, hs_nn, hn_pos]
      have hprod_le : ((M - M_lo : ℕ) : ℝ) * (2 * ((n : ℝ) * s / ((N - M : ℕ) : ℝ)))
          ≤ (1 / 10 : ℝ) * s * Real.log (k : ℝ) := by
        have h1 : ((M - M_lo : ℕ) : ℝ) * (2 * ((n : ℝ) * s / ((N - M : ℕ) : ℝ)))
            ≤ (4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) * (2 * (8 * s / (n : ℝ))) := by
          exact mul_le_mul (le_trans hMdiff hΔW1_le) (by linarith only [hfrac_le])
            (by positivity) (by positivity)
        have h2 : (4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) * (2 * (8 * s / (n : ℝ)))
            = 64 * s * Real.sqrt (Real.log (n : ℝ)) := by field_simp [ne_of_gt hn_pos]; ring
        have h3 : 64 * Real.sqrt (Real.log (n : ℝ)) ≤ (1 / 10 : ℝ) * Real.log (k : ℝ) := by
          have hsq : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / 1000 := by
            rw [Real.sqrt_le_left (by positivity)]
            have h106 : (10 : ℝ) ^ 6 ≤ Real.log (n : ℝ) := le_trans (by norm_num) hlogn10
            nlinarith only [h106, hlogn_pos]
          linarith only [hsq, hlogk_ge, hlogn_pos]
        have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
        nlinarith only [h1, h2, h3, hs_nn]
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg (M - M_lo))
      linarith only [hmul, hprod_le]
    -- Sum `choose_sub_div_choose_window_ratio_ge` over `σ ∈ A_lo`:
    have hEM_all_ge : Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ))
        * (gnmExp n M_lo (fun G => (coloringSubsetCount A_lo G : ℝ)) / (k.factorial : ℝ))
        ≤ Z_all_gnm n M k := by
      have hAlo_le_all : gnmExp n M (fun G => (coloringSubsetCount A_lo G : ℝ)) / (k.factorial : ℝ) ≤ Z_all_gnm n M k := by
        rw [Z_all_gnm_eq_div_factorial]
        exact div_le_div_of_nonneg_right (gnmExp_coloringSubsetCount_le_card_coloring n M k A_lo) (Nat.cast_nonneg _)
      refine le_trans ?_ hAlo_le_all
      rw [gnmExp_coloringSubsetCount (n := n) (m := M_lo) A_lo,
          gnmExp_coloringSubsetCount (n := n) (m := M) A_lo,
          mul_div_assoc', Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ hσ => ?_) (Nat.cast_nonneg _)
      have hF_le := hF_Alo_le σ hσ
      have hFM_le : (monoEdges σ).card + M ≤ N := by
        have h1 : ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 4 := by
          have hs_n100 : s ≤ (n : ℝ) / 100 := by
            have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
            dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk100
          nlinarith only [hF_le, hs_n100, hN_ge, hn_pos]
        have h2 : (M : ℝ) ≤ (N : ℝ) / 4 := by
          have hpM_sm : p_M ≤ 2 / 100000 :=
            le_trans hpM_2 (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 100000) hlogn)
          have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
        have hsumR : ((monoEdges σ).card : ℝ) + (M : ℝ) ≤ (N : ℝ) := by linarith only [h1, h2, hN_pos]
        exact_mod_cast (show (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hsumR])
      rw [← card_monoEdges σ]
      have hwin_σ := choose_sub_div_choose_window_ratio_ge (N := N) (F := (monoEdges σ).card)
        (m₁ := M_lo) (m₂ := M) hM_ge_lo hFM_le hM_lt
      have hbase_le : 1 - (n : ℝ) * s / ((N - M : ℕ) : ℝ) ≤ 1 - ((monoEdges σ).card : ℝ) / ((N - M : ℕ) : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right hF_le (show (0 : ℝ) ≤ ((N - M : ℕ) : ℝ) by positivity)
        linarith only [hdiv]
      have hpow_le : (1 - (n : ℝ) * s / ((N - M : ℕ) : ℝ)) ^ (M - M_lo)
          ≤ (1 - ((monoEdges σ).card : ℝ) / ((N - M : ℕ) : ℝ)) ^ (M - M_lo) :=
        pow_le_pow_left₀ (by linarith only [hns_small]) hbase_le (M - M_lo)
      have hprob_nn : 0 ≤ (((N - (monoEdges σ).card).choose M_lo : ℕ) : ℝ) / (N.choose M_lo : ℝ) := by positivity
      exact le_trans (mul_le_mul_of_nonneg_right (le_trans htransfer_exp hpow_le) hprob_nn) hwin_σ
    -- Finally, `E_M[Y_tame(k)] / k! ≥ (1 / 2) * Z_all_gnm n M k`:
    have hEtame_half : (1 / 2 : ℝ) * Z_all_gnm n M k
        ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
      have hrat := (div_le_iff₀ htame_Mk.1).mp (le_trans htame_Mk.2 hk_pow1)
      rw [Z_all_gnm_eq_div_factorial]
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hle2 : gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
          ≤ 2 * gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := by
        dsimp only [t_cap, L2_cap, q_M, p_M]; linarith only [hrat]
      have hdiv := div_le_div_of_nonneg_right hle2 hfac_pos.le
      linarith only [hdiv, show 2 * gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ)
          = 2 * (gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ)) by ring]
    have hcomb1 : (1 / 4 : ℝ) * Real.exp ((4 / 10 : ℝ) * s * Real.log (k : ℝ))
        ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
      have h1 : (1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ))
          ≤ gnmExp n M_lo (fun G => (coloringSubsetCount A_lo G : ℝ)) / (k.factorial : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hZ_Mlo_k (by norm_num)) hElo_ge
      have h2 : Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ)) * ((1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ)))
          ≤ Z_all_gnm n M k :=
        le_trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hEM_all_ge
      have h3 : (1 / 2 : ℝ) * (Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ))
          * ((1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ))))
          = (1 / 4 : ℝ) * Real.exp ((4 / 10 : ℝ) * s * Real.log (k : ℝ)) := by
        have hadd : Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ)) * Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ))
            = Real.exp ((4 / 10 : ℝ) * s * Real.log (k : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith only [hadd, show (1 / 2 : ℝ) * (Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ))
            * ((1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ))))
            = (1 / 4 : ℝ) * (Real.exp (-(1 / 10 : ℝ) * s * Real.log (k : ℝ))
                * Real.exp ((1 / 2 : ℝ) * s * Real.log (k : ℝ))) by ring]
      exact le_trans (by linarith only [h3, mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)]) hEtame_half
    have h14_le : Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ))
        ≤ (1 / 4 : ℝ) * Real.exp ((4 / 10 : ℝ) * s * Real.log (k : ℝ)) := by
      have h4_le : (4 : ℝ) ≤ Real.exp ((3 / 20 : ℝ) * s * Real.log (k : ℝ)) := by
        have hqs_ge : Real.log (n : ℝ) ≤ q_M * s := by linarith only [(abs_le.mp hqM_s_close).1, hlogk_ge, hlogn]
        have hs_ge1 : 1 ≤ s := by
          have hqM_sm : q_M ≤ 1 := by
            have hp_sm : p_M ≤ 2 / 100000 :=
              le_trans hpM_2 (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 100000) hlogn)
            nlinarith only [hqM_le_2p, hp_sm, show (0 : ℝ) ≤ p_M by dsimp only [p_M]; positivity]
          have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
          nlinarith only [hqs_ge, hqM_sm, hlogn, hs_nn]
        have harg : (4 : ℝ) ≤ (3 / 20 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hs_ge1, hlogk_ge, hlogn]
        linarith only [Real.add_one_le_exp ((3 / 20 : ℝ) * s * Real.log (k : ℝ)), harg]
      have hmul := mul_le_mul_of_nonneg_left h4_le (Real.exp_pos ((1 / 4 : ℝ) * s * Real.log (k : ℝ))).le
      have hadd : Real.exp ((1 / 4 : ℝ) * s * Real.log (k : ℝ)) * Real.exp ((3 / 20 : ℝ) * s * Real.log (k : ℝ))
          = Real.exp ((4 / 10 : ℝ) * s * Real.log (k : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith only [hmul, hadd]
    exact le_trans h14_le hcomb1
  exact ⟨hn, by omega, hk_le_n, hM1, hM_lt, hpM_rpow, hpM_ε, hk_rpow, hqM_s_close, hqtcap_gap, htcap_le_s10,
    hs_tcap_rpow, htame_Mk.1, htame_Mk.2, hEtame_Mk_ge⟩

/-- **Unconditional Tame-Profile Mass Equivalence (`E[Z_tame] / E[Z_all] → 1`) in `G(n, m(n))`:**
For any `ε ∈ (0, 2)`, any `p(n) ∈ [n^{-0.15}, (2 - ε) / log n]`, and `m(n) := ⌊p(n) C(n, 2)⌋₊`,
the tame-profile fraction of proper `(K + 1)`-colorings converges to `1`! -/
theorem engine2_tame_mass_tendsto_one_gnm {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(15 / 100 : ℝ)) ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        let K := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
        let k := K + 1
        let p_m : ℝ := (m : ℝ) / (n.choose 2 : ℝ)
        let q_m : ℝ := -Real.log (1 - p_m)
        let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_m)
        let L2_cap : ℝ := 2 * (k : ℝ) / q_m
        gnmExp n m (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
          / gnmExp n m (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)))
      atTop (nhds 1) := by
  have hmain := engine2_threshold_and_tame_asymptotics hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hlo_lim : Tendsto (fun n : ℕ => 1 / (1 + 4 * (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ)))) atTop (nhds 1) := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 84 / 100 * (ε / 32))).comp tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun n : ℕ => 1 + 4 * (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ))) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
  have hlog_big : ∀ᶠ n : ℕ in atTop, (100000 : ℝ) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hω2 : ∀ᶠ n : ℕ in atTop, 2 ≤ ω n := hω_top.eventually_ge_atTop 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hmain, eventually_ge_atTop 10000, hp_lo, hp_hi, hω2, hlog_big] with n hm hn hplo hphi hωlo hlogn
    set m := Nat.floor (p n * (n.choose 2 : ℝ))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    have hp_pos : 0 < p n := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hplo
    have hp_lt1 : p n ≤ 1 / 2 := by
      have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / 100000 :=
        le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlogn]))
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn)
      linarith only [hphi, h1]
    have hm_le : m ≤ n.choose 2 := Nat.floor_le_of_le (by nlinarith only [hp_lt1, hN_ge, hn_pos])
    have hm_win : |(m : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
      have h1 : |(m : ℝ) - p n * (n.choose 2 : ℝ)| ≤ 1 := by
        have hfl1 : (m : ℝ) ≤ p n * (n.choose 2 : ℝ) := Nat.floor_le (by positivity)
        have hfl2 : p n * (n.choose 2 : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.lt_floor_add_one (p n * (n.choose 2 : ℝ))]
        exact abs_le.mpr ⟨by linarith only [hfl2], by linarith only [hfl1]⟩
      have hvar_ge1 : 1 ≤ p n * (1 - p n) * (n.choose 2 : ℝ) := by
        have h1' : (n : ℝ) ^ (-(15 / 100 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (185 / 100 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
        have hge8 : (8 : ℝ) ≤ (n : ℝ) ^ (185 / 100 : ℝ) := by
          have hn10 : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          calc (8 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hn10]
            _ ≤ (n : ℝ) ^ (185 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hn10]) (by norm_num)
        have hmul := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
        nlinarith only [hmul, h1', hge8, hp_lt1]
      have hsq1 : 1 ≤ Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := Real.one_le_sqrt.mpr hvar_ge1
      nlinarith only [h1, hωlo, hsq1]
    have hspec := hm m hm_le hm_win
    dsimp only at hspec
    obtain ⟨_, _, _, _, _, _, _, hk_rpow, _, _, _, _, hEpos, hrat, _⟩ := hspec
    set K := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
    set k := K + 1
    set p_m : ℝ := (m : ℝ) / (n.choose 2 : ℝ)
    set q_m : ℝ := -Real.log (1 - p_m)
    set t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_m)
    set L2_cap : ℝ := 2 * (k : ℝ) / q_m
    set Etame := gnmExp n m (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
    set Eall := gnmExp n m (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
    have hk_neg : (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ)) := by
      have hrw : ((n : ℝ) ^ (84 / 100 : ℝ)) ^ (-(ε / 32 : ℝ)) = (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ)) := by
        rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
      rw [← hrw]
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hk_rpow (by linarith only [hε0])
    have hEall_le : Eall ≤ (1 + 4 * (n : ℝ) ^ (-(84 / 100 * (ε / 32) : ℝ))) * Etame := by
      have h1 := (div_le_iff₀ hEpos).mp hrat
      have h2 := mul_le_mul_of_nonneg_right hk_neg (show 0 ≤ 4 * Etame by linarith only [hEpos])
      linarith only [h1, h2]
    have hEall_pos : 0 < Eall := by
      have hle : Etame ≤ Eall := gnmExp_coloringSubsetCount_le_card_coloring n m k _
      linarith only [hEpos, hle]
    rw [div_le_div_iff₀ (by positivity) hEall_pos, one_mul, mul_comm]
    exact hEall_le
  · filter_upwards with n
    set m := Nat.floor (p n * (n.choose 2 : ℝ))
    set K := K_gnm n (M_minus n (p n) (ω n)) (1 / ω n)
    set k := K + 1
    set p_m : ℝ := (m : ℝ) / (n.choose 2 : ℝ)
    set q_m : ℝ := -Real.log (1 - p_m)
    set t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_m)
    set L2_cap : ℝ := 2 * (k : ℝ) / q_m
    have hle : gnmExp n m (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
        ≤ gnmExp n m (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) :=
      gnmExp_coloringSubsetCount_le_card_coloring n m k _
    exact div_le_one_of_le₀ hle (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- **Unconditional Engine 2 Region-I Asymptotic Closure (`R_I ≤ 1 + n^{-1/20}`):**
Uniformly across the entire typical edge window `|M - p(n) C(n, 2)| ≤ ω(n) √(p(n)(1 - p(n)) C(n, 2))`
for EVERY `p(n) ∈ [n^{-0.15}, (2 - ε) / log n]`, the Region I (`r₀ = 3`) second-moment contribution
of `tameColorings n (K + 1) t_cap L2_cap` satisfies `R_I ≤ 1 + n^{-1/20}`! -/
theorem engine2_regionI_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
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
        gnmSecondMomentRegion (n := n) (m := M) (tameColorings n k t_cap L2_cap) (isRegionI 3)
          ≤ 1 + (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  have hmain := engine2_threshold_and_tame_asymptotics hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (100000 : ℝ) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hn04_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 100)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog_rpow : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) ^ (4 / 100 : ℝ) ≤ 1 := by
    have h := (tendsto_log_pow_div_rpow_zero 1 (by norm_num : (0 : ℝ) < 4 / 100)).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h] with n hn; simpa only [pow_one] using hn
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hmain, hlog_big, hn001_big, hn04_big, hlog_rpow, hlog2_rpow] with n hth hlogn hn001 hn04 hlogr hlog2r
  intro M_lo K k M hM_le hM_win p_M q_M t_cap L2_cap
  have hspec := hth M hM_le hM_win
  dsimp only at hspec
  obtain ⟨hn, hk94, hk_le_n, hM1, hM_lt, hpM_rpow, hpM_ε, hk_rpow, hqs_close, _, htcap_s10, hs_tcap_rpow, hEpos, _, _⟩ := hspec
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set s_max : ℕ := Nat.ceil (s + t_cap)
  have hs_ub : s + t_cap ≤ (s_max : ℝ) := Nat.le_ceil _
  have hs_max_le : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
    have hfl : (s_max : ℝ) ≤ s + t_cap + 1 := (Nat.ceil_lt_add_one (by dsimp only [s]; positivity)).le
    dsimp only [t_cap, q_M, p_M, k, K, M_lo] at hfl
    linarith only [hfl, hs_tcap_rpow]
  have hs_max_1 : 1 ≤ s_max := by
    have hpos : 0 < s + t_cap := add_pos_of_pos_of_nonneg (by dsimp only [s]; positivity) (Real.sqrt_nonneg _)
    exact Nat.ceil_pos.mpr hpos
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ) := by
    have h := (div_le_one (Real.rpow_pos_of_pos hn_pos (4 / 100 : ℝ))).mp (by simpa using hlogr)
    exact h
  have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ))).mp hlog2r
  have hp_hi : p_M ≤ 2 / Real.log (n : ℝ) :=
    le_trans hpM_ε (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlogn]))
  have hps2 : p_M * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 1000 := by
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hk_le_n)
    have hpM_le_qM : p_M ≤ q_M := by
      have hpM_lt1 : p_M < 1 := by
        dsimp only [p_M]; rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hM_lt
      dsimp only [q_M]; linarith only [log_one_sub_le hpM_lt1]
    have hps_le : p_M * s ≤ 3 * Real.log (n : ℝ) := by
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      have h1 : p_M * s ≤ q_M * s := mul_le_mul_of_nonneg_right hpM_le_qM hs_nn
      linarith only [h1, (abs_le.mp hqs_close).2, hlogk_le, hlogn]
    have hs_max_le2 : (s_max : ℝ) ≤ 2 * s := by
      have hfl : (s_max : ℝ) ≤ s + t_cap + 1 := (Nat.ceil_lt_add_one (by dsimp only [s]; positivity)).le
      have hs_ge2 : 2 ≤ s := by
        have hqM_pos : 0 < q_M := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hM1) (Nat.cast_pos.mpr (by omega))) hpM_le_qM
        have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
          have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_rpow
          rwa [Real.log_rpow hn_pos] at h
        have hp_sm : p_M ≤ 2 / 100000 :=
          le_trans hp_hi (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 100000) hlogn)
        have hqM_le1 : q_M ≤ 1 := by
          dsimp only [q_M]
          have hq := le_log_one_sub_quad (show 0 ≤ p_M by dsimp only [p_M]; positivity) (by linarith only [hp_sm])
          nlinarith only [hq, hp_sm, show (0 : ℝ) ≤ p_M by dsimp only [p_M]; positivity]
        have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
        dsimp only [q_M, p_M, k, K, M_lo] at hqM_le1 hlogk_ge
        nlinarith only [(abs_le.mp hqs_close).1, hlogk_ge, hlogn, hqM_le1, hs_nn]
      dsimp only [t_cap, q_M, p_M, k, K, M_lo] at hfl
      linarith only [hfl, htcap_s10, hs_ge2]
    have hps2_step : p_M * (s_max : ℝ) ^ 2 ≤ 12 * Real.log (n : ℝ) * s := by
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      have hp_nn : 0 ≤ p_M := by dsimp only [p_M]; positivity
      have h1 : (s_max : ℝ) ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_max_le2 2
      have h2 := mul_le_mul_of_nonneg_left h1 hp_nn
      have h3 := mul_le_mul_of_nonneg_right hps_le hs_nn
      linarith only [h2, h3, show p_M * (2 * s) ^ 2 = 4 * (p_M * s * s) by ring]
    have hs_ub2 : s ≤ 3 * Real.log (n : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ) := by
      have hqM_pos : 0 < q_M := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hM1) (Nat.cast_pos.mpr (by omega))) hpM_le_qM
      have hqs_ub : q_M * s ≤ 3 * Real.log (n : ℝ) := by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn]
      have h1 : s ≤ 3 * Real.log (n : ℝ) / q_M := (le_div_iff₀ hqM_pos).mpr (by linarith only [hqs_ub])
      have hq_inv : 1 / q_M ≤ (n : ℝ) ^ (155 / 1000 : ℝ) := by
        rw [one_div_le hqM_pos (Real.rpow_pos_of_pos hn_pos _), one_div, ← Real.rpow_neg hn_pos.le]
        exact le_trans hpM_rpow hpM_le_qM
      have hmul := mul_le_mul_of_nonneg_left hq_inv (show 0 ≤ 3 * Real.log (n : ℝ) by linarith only [hlogn])
      linarith only [h1, hmul, show 3 * Real.log (n : ℝ) / q_M = 3 * Real.log (n : ℝ) * (1 / q_M) by ring]
    have hlog2_small : 36 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (5 / 1000 : ℝ) / 1000 := by
      have hsp : (n : ℝ) ^ (5 / 1000 : ℝ) = (n : ℝ) ^ (4 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h4_ge : (36000 : ℝ) ≤ (n : ℝ) ^ (4 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      nlinarith only [hsp, h4_ge, hlog2_le, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
    have hprod : (n : ℝ) ^ (5 / 1000 : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hmul1 : 12 * Real.log (n : ℝ) * s ≤ 36 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (155 / 1000 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hs_ub2 (show 0 ≤ 12 * Real.log (n : ℝ) by linarith only [hlogn])
      linarith only [h, show 12 * Real.log (n : ℝ) * (3 * Real.log (n : ℝ) * (n : ℝ) ^ (155 / 1000 : ℝ))
          = 36 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (155 / 1000 : ℝ) by ring]
    have hmul2 := mul_le_mul_of_nonneg_right hlog2_small (Real.rpow_pos_of_pos hn_pos (155 / 1000 : ℝ)).le
    linarith only [hps2_step, hmul1, hmul2, hprod]
  exact engine2_regionI_single hn (by omega) hs_max_1 hM_lt hEpos hs_ub hs_max_le (le_trans (by norm_num) hlogn)
    hp_hi hps2 hn04 hlog_le

set_option maxHeartbeats 600000 in
/-- **Deterministic Residual Light-Table Bound (Paper 13 Lemma 5.4(a) for Region III):**
On any residual vertex set of size `n'` with `n / 2 ≤ n' ≤ n`, for any two colorings `σ', τ' : Fin n' → Fin k`
with all class sizes `≤ s_max ≤ n^{0.16}` and any `0 ≤ θ ≤ 4 / log n`, the light-permutation exponential tilt
satisfies `(∑ π : Equiv.Perm (Fin n'), if (∀ i j, M(σ', τ' ∘ π)_{ij} ≤ 2) then exp (θ * N₂(π)) else 0) / n'!
  ≤ 2 * exp (lam' * (exp θ - 1))`, where `lam' = F(σ') * F(τ') / C(n', 2)`. -/
theorem engine2_residual_light_table_single {n n' k s_max : ℕ} {θ : ℝ}
    (hn : 10000 ≤ n) (hn'_lo : n / 2 ≤ n') (hn'_hi : n' ≤ n) (hs_max : 1 ≤ s_max)
    (σ' τ' : Fin n' → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card ≤ s_max)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card ≤ s_max)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ ≤ 4 / Real.log (n : ℝ))
    (hs_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ))
    (hlogn : 100000 ≤ Real.log (n : ℝ))
    (hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hθs2 : θ * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 1000) :
    let lam' : ℝ := ((monoEdges σ').card : ℝ) * ((monoEdges τ').card : ℝ) / (n'.choose 2 : ℝ)
    (∑ π : Equiv.Perm (Fin n'),
        if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π w)) i j ≤ 2
        then Real.exp (θ * (overlapBadEdges σ' (fun w => τ' (π w)) : ℝ)) else 0)
      / (n'.factorial : ℝ)
      ≤ 2 * Real.exp (lam' * (Real.exp θ - 1)) := by
  intro lam'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn'_ge : (n : ℝ) / 3 ≤ (n' : ℝ) := by
    have hnat : n ≤ 2 * (n / 2) + 1 := by omega
    have hR : (n : ℝ) ≤ 2 * (n' : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * n' + 1 by omega)
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hR, hnR]
  have hn'_le : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_hi
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by linarith only [hn'_ge, hn_pos]
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  set C_max : ℕ := Nat.floor (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ))
  set q_cut : ℕ := n' / 10
  set Q_max : ℝ := (n : ℝ) ^ (92 / 100 : ℝ)
  have hF_le : ∀ ρ : Fin n' → Fin k, (∀ c, (colorClassFinset ρ c).card ≤ s_max) →
      ((monoEdges ρ).card : ℝ) ≤ (n' : ℝ) * (s_max : ℝ) / 2 := fun ρ hρ => by
    rw [card_monoEdges ρ]; push_cast
    have hsum : ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset ρ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ c
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) = (n' : ℝ) := by
      exact_mod_cast sum_card_colorClassFinset ρ
    calc
      ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) * (s_max : ℝ) / 2 := hsum
      _ = (∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ)) * (s_max : ℝ) / 2 := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
      _ = (n' : ℝ) * (s_max : ℝ) / 2 := by rw [htot]
  have hN'_ge : (n' : ℝ) ^ 2 / 4 ≤ (n'.choose 2 : ℝ) := by
    rw [choose_two_cast]
    have hn'R : (1000 : ℝ) ≤ (n' : ℝ) := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hn'_ge, hnR]
    nlinarith only [hn'R]
  have hN'_pos : (0 : ℝ) < (n'.choose 2 : ℝ) := by linarith only [hN'_ge, show (0 : ℝ) < (n' : ℝ) ^ 2 / 4 by positivity]
  have hlam'_le : lam' ≤ (s_max : ℝ) ^ 2 := by
    dsimp only [lam']
    have h1 := hF_le σ' hσ'
    have h2 := hF_le τ' hτ'
    have hmul := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    rw [div_le_iff₀ hN'_pos]
    nlinarith only [hmul, hN'_ge, sq_nonneg (s_max : ℝ)]
  have hs2_le : (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (32 / 100 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 2
    have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 2 = (n : ℝ) ^ (32 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h1, h2]
  have hC_le : (C_max : ℝ) ≤ 20 * (n : ℝ) ^ (32 / 100 : ℝ) := by
    have hfl : (C_max : ℝ) ≤ 10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have hlog32 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (32 / 100 : ℝ) := le_trans hlog_rpow (hrpow_mono _ _ (by norm_num))
    linarith only [hfl, hs2_le, hlog32]
  have hC_ge : 10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ) - 1 ≤ (C_max : ℝ) := by
    linarith [Nat.lt_floor_add_one (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ))]
  have hQ_half : (C_max : ℝ) * (s_max : ℝ) ^ 2 ≤ Q_max / 2 := by
    have h1 := mul_le_mul hC_le hs2_le (sq_nonneg _) (by positivity)
    have h64 : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (32 / 100 : ℝ) = (n : ℝ) ^ (64 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h92 : Q_max = (n : ℝ) ^ (28 / 100 : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) := by
      dsimp only [Q_max]; rw [← Real.rpow_add hn_pos]; norm_num
    have h28 : (40 : ℝ) ≤ (n : ℝ) ^ (28 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
    nlinarith only [h1, h64, h92, h28, hrpow_pos (64 / 100 : ℝ)]
  have hCq : C_max < q_cut := by
    have h32_sm : 20 * (n : ℝ) ^ (32 / 100 : ℝ) + 2 ≤ (n : ℝ) / 30 := by
      have h68 : (700 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      have hmul : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (68 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h32_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (32 / 100 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      nlinarith only [h68, hmul, h32_ge1]
    have hq_ge : (n' : ℝ) / 10 - 1 ≤ (q_cut : ℝ) := by
      have hnat : n' < 10 * (n' / 10) + 10 := by omega
      have hR : (n' : ℝ) < 10 * ((n' / 10 : ℕ) : ℝ) + 10 := by exact_mod_cast hnat
      dsimp only [q_cut]; linarith only [hR]
    have hlt : (C_max : ℝ) < (q_cut : ℝ) := by linarith only [hC_le, h32_sm, hq_ge, hn'_ge]
    exact_mod_cast hlt
  have hqn : 2 * q_cut < n' := by dsimp only [q_cut]; omega
  have hF_pos_ge : (n' : ℝ) / 2 ≤ (n' : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2 := by
    have hq_le : (q_cut : ℝ) ≤ (n' : ℝ) / 10 := by
      dsimp only [q_cut]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n' 10
    have hs2_n10 : 2 * (s_max : ℝ) ^ 2 ≤ (n' : ℝ) / 10 := by
      have h68 : (60 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      have hmul : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (68 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hs2_le, h68, hmul, hrpow_pos (32 / 100 : ℝ), hn'_ge]
    linarith only [hq_le, hs2_n10]
  have hperm := engine2_perm_exp_tilt_bound (n := n') (k := k) (s_max := s_max) (C_max := C_max)
    (q_cut := q_cut) (by omega) hs_max σ' τ' hσ' hτ' hθ0 (hrpow_pos (92 / 100 : ℝ)) hQ_half hCq hqn
    (by linarith only [hF_pos_ge, hn'_pos])
  dsimp only at hperm
  refine le_trans hperm ?_
  set f_den : ℝ := 2 * ((n' : ℝ) - 2 * (C_max : ℝ) - 2 * (s_max : ℝ) ^ 2)
  set α₂ : ℝ := (2 * lam' * ((n' : ℝ) - 1) + Q_max) / f_den
  set α_mid : ℝ := (n' : ℝ) * (s_max : ℝ) ^ 2 / (2 * ((n' : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2))
  have hθ_sm : θ ≤ 4 / 100000 :=
    le_trans hθ_hi (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn)
  have hexpθ_sub : Real.exp θ - 1 ≤ 2 * θ := by
    have hq := exp_quad_upper_on_interval (u := θ) (by linarith only [hθ_sm])
    nlinarith only [hq, hθ0, hθ_sm]
  have hexpθ_le2 : Real.exp θ ≤ 2 := by linarith only [hexpθ_sub, hθ_sm]
  have hfden_ge : (n' : ℝ) ≤ f_den := by
    have hCqR : (C_max : ℝ) ≤ (q_cut : ℝ) := by exact_mod_cast hCq.le
    dsimp only [f_den]; linarith only [hF_pos_ge, hCqR]
  have hα₂_diff : α₂ - lam' ≤ 6 * Q_max / (n : ℝ) := by
    have hdiff_eq : α₂ - lam' = (2 * lam' * (2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1) + Q_max) / f_den := by
      dsimp only [α₂, f_den]
      field_simp [show (n' : ℝ) - 2 * (C_max : ℝ) - 2 * (s_max : ℝ) ^ 2 ≠ 0 by linarith only [hfden_ge, hn'_pos]]; ring
    have hnum_le : 2 * lam' * (2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1) + Q_max ≤ 2 * Q_max := by
      have hlam32 : lam' ≤ (n : ℝ) ^ (32 / 100 : ℝ) := le_trans hlam'_le hs2_le
      have hbr : 2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1 ≤ 42 * (n : ℝ) ^ (32 / 100 : ℝ) := by
        linarith only [hC_le, hs2_le]
      have hbr_nn : 0 ≤ 2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1 := by
        have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
        have hC_nn : (0 : ℝ) ≤ (C_max : ℝ) := Nat.cast_nonneg C_max
        nlinarith only [hs1, hC_nn]
      have h1 := mul_le_mul (show 2 * lam' ≤ 2 * (n : ℝ) ^ (32 / 100 : ℝ) by linarith only [hlam32]) hbr hbr_nn (by positivity)
      have h64 : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (32 / 100 : ℝ) = (n : ℝ) ^ (64 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h92 : Q_max = (n : ℝ) ^ (28 / 100 : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) := by
        dsimp only [Q_max]; rw [← Real.rpow_add hn_pos]; norm_num
      have h28 : (84 : ℝ) ≤ (n : ℝ) ^ (28 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [h1, h64, h92, h28, hrpow_pos (64 / 100 : ℝ)]
    rw [hdiff_eq]
    have h1 : (2 * lam' * (2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1) + Q_max) / f_den ≤ (2 * Q_max) / f_den :=
      div_le_div_of_nonneg_right hnum_le (by linarith only [hfden_ge, hn'_pos])
    have h2 : (2 * Q_max) / f_den ≤ (2 * Q_max) / ((n : ℝ) / 3) :=
      div_le_div_of_nonneg_left (show 0 ≤ 2 * Q_max by dsimp only [Q_max]; positivity)
        (by linarith only [hn'_ge, hn_pos] : 0 < (n : ℝ) / 3) (le_trans hn'_ge hfden_ge)
    have hrew_q : (2 * Q_max) / ((n : ℝ) / 3) = 6 * Q_max / (n : ℝ) := by ring
    linarith only [h1, h2, hrew_q]
  have hα₂_diff_exp : (α₂ - lam') * (Real.exp θ - 1) ≤ 1 / 10 := by
    have hQn : Q_max / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; dsimp only [Q_max]
      calc (n : ℝ) ^ (92 / 100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono _ _ (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have hexp_nn : 0 ≤ Real.exp θ - 1 := by linarith only [Real.add_one_le_exp θ, hθ0]
    have h1 := mul_le_mul hα₂_diff hexpθ_sub hexp_nn (by dsimp only [Q_max]; positivity)
    have hrew : 6 * Q_max / (n : ℝ) * (2 * θ) = 12 * (Q_max / (n : ℝ)) * θ := by ring
    nlinarith only [h1, hrew, hQn, hθ_sm, hθ0]
  have hα₂_nn : 0 ≤ α₂ := by
    dsimp only [α₂, lam', Q_max]
    have hlam_nn : 0 ≤ ((monoEdges σ').card : ℝ) * ((monoEdges τ').card : ℝ) / (n'.choose 2 : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN'_pos.le
    have hn'1 : (1 : ℝ) ≤ (n' : ℝ) := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hn'_ge, hnR]
    exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hlam_nn) (by linarith only [hn'1]))
      (hrpow_pos _).le) (by linarith only [hfden_ge, hn'_pos])
  have h4α₂ : 4 * α₂ ≤ ((C_max + 1 : ℕ) : ℝ) := by
    have hnum_le : 2 * lam' * ((n' : ℝ) - 1) + Q_max ≤ 2 * (s_max : ℝ) ^ 2 * (n' : ℝ) + 3 * (n' : ℝ) := by
      have hlam_nn : 0 ≤ lam' := by
        dsimp only [lam']; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN'_pos.le
      have h1 : 2 * lam' * ((n' : ℝ) - 1) ≤ 2 * (s_max : ℝ) ^ 2 * (n' : ℝ) := by
        nlinarith only [hlam'_le, hlam_nn, hn'_pos, sq_nonneg (s_max : ℝ)]
      have hQ_le : Q_max ≤ 3 * (n' : ℝ) := by
        have hQn : Q_max ≤ (n : ℝ) := by
          dsimp only [Q_max]; calc (n : ℝ) ^ (92 / 100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono _ _ (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        linarith only [hQn, hn'_ge]
      linarith only [h1, hQ_le]
    have hα₂_le : α₂ ≤ 2 * (s_max : ℝ) ^ 2 + 3 := by
      dsimp only [α₂]
      refine le_trans (div_le_div_of_nonneg_right hnum_le (by linarith only [hfden_ge, hn'_pos])) ?_
      refine le_trans (div_le_div_of_nonneg_left (by positivity) hn'_pos hfden_ge) ?_
      have hrew : (2 * (s_max : ℝ) ^ 2 * (n' : ℝ) + 3 * (n' : ℝ)) / (n' : ℝ) = 2 * (s_max : ℝ) ^ 2 + 3 := by
        field_simp [ne_of_gt hn'_pos]
      linarith only [hrew]
    push_cast; linarith only [hα₂_le, hC_ge, hlogn]
  have hgeom_C : 4 * (3 / 4 : ℝ) ^ (C_max + 1) ≤ 1 / 10 := by
    have hC1_ge : 10 * Real.log (n : ℝ) ≤ ((C_max + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith only [hC_ge, sq_nonneg (s_max : ℝ)]
    have hlog34 : Real.log (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) := by
      have h := log_one_sub_le (x := 1 / 4) (by norm_num)
      linarith [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
    have hpow_le : (3 / 4 : ℝ) ^ (C_max + 1) ≤ Real.exp (-20) := by
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 3 / 4) (C_max + 1)), Real.log_pow]
      exact Real.exp_le_exp.mpr (by nlinarith only [hC1_ge, hlog34, hlogn])
    have hexp20 : Real.exp (-20 : ℝ) ≤ 1 / 40 := by
      rw [Real.exp_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have h1 : (1 + (20 : ℝ)) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
      have hsq : Real.exp 20 = Real.exp 10 * Real.exp 10 := by rw [← Real.exp_add]; norm_num
      have h10 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      nlinarith only [hsq, h10]
    linarith only [hpow_le, hexp20]
  have hden_ge : 9 / 10 ≤ ∑ r ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ r / (r.factorial : ℝ) :=
    le_trans (by linarith only [hgeom_C]) (poisson_prefix_ge C_max hα₂_nn h4α₂)
  have hlam'_nn : 0 ≤ lam' := by
    dsimp only [lam']; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN'_pos.le
  have hexp_lam_ge1 : 1 ≤ Real.exp (lam' * (Real.exp θ - 1)) :=
    Real.one_le_exp (mul_nonneg hlam'_nn (by linarith only [Real.add_one_le_exp θ, hθ0]))
  -- Term 1 ≤ 3/2 * exp(lam' * (exp θ - 1)):
  have hterm1 : Real.exp (α₂ * (Real.exp θ - 1))
      / (∑ r ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ r / (r.factorial : ℝ))
      ≤ (3 / 2 : ℝ) * Real.exp (lam' * (Real.exp θ - 1)) := by
    have hsplit : Real.exp (α₂ * (Real.exp θ - 1))
        = Real.exp ((α₂ - lam') * (Real.exp θ - 1)) * Real.exp (lam' * (Real.exp θ - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hexp_sm : Real.exp ((α₂ - lam') * (Real.exp θ - 1)) ≤ 12 / 10 := by
      refine le_trans (Real.exp_le_exp.mpr hα₂_diff_exp) ?_
      have hq := exp_quad_upper_on_interval (u := 1 / 10) (by norm_num)
      linarith only [hq]
    rw [div_le_iff₀ (by linarith only [hden_ge])]
    have h1 := mul_le_mul_of_nonneg_right hexp_sm (Real.exp_pos (lam' * (Real.exp θ - 1))).le
    have h2 := mul_le_mul_of_nonneg_left hden_ge (show 0 ≤ (3 / 2 : ℝ) * Real.exp (lam' * (Real.exp θ - 1)) by positivity)
    linarith only [h1, h2, Real.exp_pos (lam' * (Real.exp θ - 1))]
  -- Tail A ≤ 1/10:
  have htailA : 2 * Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n' : ℝ) * (s_max : ℝ) ^ 4)) ≤ 1 / 10 := by
    have hθC : θ * (C_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
      have hC_ub : (C_max : ℝ) ≤ 10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ) := Nat.floor_le (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hC_ub hθ0
      have h2 : 10 * (θ * Real.log (n : ℝ)) ≤ 40 := by
        have := (le_div_iff₀ (by linarith only [hlogn] : 0 < Real.log (n : ℝ))).mp hθ_hi
        linarith only [this]
      have h3 : 40 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 2 := by
        have : (80 : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) :=
          le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
        linarith only [this]
      linarith only [h1, h2, h3, hθs2, show θ * (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ))
          = 10 * (θ * (s_max : ℝ) ^ 2) + 10 * (θ * Real.log (n : ℝ)) by ring]
    have hQ2_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (20 / 100 : ℝ) ≤ Q_max ^ 2 / (2 * (n' : ℝ) * (s_max : ℝ) ^ 4) := by
      rw [le_div_iff₀ (by positivity)]
      have hQ2 : Q_max ^ 2 = (n : ℝ) ^ (184 / 100 : ℝ) := by
        dsimp only [Q_max]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hs4 : (s_max : ℝ) ^ 4 ≤ (n : ℝ) ^ (64 / 100 : ℝ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 4
        have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 4 = (n : ℝ) ^ (64 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h1, h2]
      have hprod : (n : ℝ) ^ (20 / 100 : ℝ) * (n : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) = (n : ℝ) ^ (184 / 100 : ℝ) := by
        conv_lhs => lhs; rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      have h1 : (1 / 2 : ℝ) * (n : ℝ) ^ (20 / 100 : ℝ) * (2 * (n' : ℝ) * (s_max : ℝ) ^ 4)
          ≤ (n : ℝ) ^ (20 / 100 : ℝ) * (n : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) := by
        have ha : (n' : ℝ) * (s_max : ℝ) ^ 4 ≤ (n : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) :=
          mul_le_mul hn'_le hs4 (by positivity) hn_pos.le
        have hb := mul_le_mul_of_nonneg_left ha (hrpow_pos (20 / 100 : ℝ)).le
        linarith only [hb]
      linarith only [h1, hprod, hQ2]
    have hgap : 20 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (20 / 100 : ℝ) - (n : ℝ) ^ (16 / 100 : ℝ) := by
      have hsp : (n : ℝ) ^ (20 / 100 : ℝ) = (n : ℝ) ^ (4 / 100 : ℝ) * (n : ℝ) ^ (16 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h16 : (1 : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      nlinarith only [hsp, hn04, h16]
    have hexp_le : Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n' : ℝ) * (s_max : ℝ) ^ 4)) ≤ Real.exp (-20) :=
      Real.exp_le_exp.mpr (by linarith only [hθC, hQ2_ge, hgap])
    have hexp20 : Real.exp (-20 : ℝ) ≤ 1 / 40 := by
      rw [Real.exp_neg, inv_eq_one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
      have hsq : Real.exp 20 = Real.exp 10 * Real.exp 10 := by rw [← Real.exp_add]; norm_num
      have h10 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      nlinarith only [hsq, h10]
    linarith only [hexp_le, hexp20]
  -- Tail B ≤ 1/10:
  have htailB : ∑ r ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp θ) ^ r / (r.factorial : ℝ) ≤ 1 / 10 := by
    have hαmid_le : α_mid ≤ (s_max : ℝ) ^ 2 := by
      dsimp only [α_mid]; rw [div_le_iff₀ (by linarith only [hF_pos_ge, hn'_pos])]
      nlinarith only [hF_pos_ge, sq_nonneg (s_max : ℝ)]
    have h4mid : 4 * (α_mid * Real.exp θ) ≤ ((C_max + 1 : ℕ) : ℝ) := by
      have hnn : 0 ≤ α_mid := by dsimp only [α_mid]; exact div_nonneg (by positivity) (by linarith only [hF_pos_ge, hn'_pos])
      push_cast; nlinarith only [hαmid_le, hexpθ_le2, hnn, hC_ge, hlogn]
    have hpt := poisson_tail_le_geom C_max q_cut
      (by dsimp only [α_mid]; exact mul_nonneg (div_nonneg (by positivity) (by linarith only [hF_pos_ge, hn'_pos])) (Real.exp_pos _).le) h4mid
    linarith only [hpt, hgeom_C]
  -- Tail C ≤ 1/10:
  have htailC : Real.exp (θ * ((n' : ℝ) / 2)) * (((monoEdges σ').card.choose q_cut : ℕ) : ℝ)
        * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut ≤ 1 / 10 := by
    have hq_pos : 1 ≤ q_cut := by dsimp only [q_cut]; omega
    have hch_le : (((monoEdges σ').card.choose q_cut : ℕ) : ℝ)
        ≤ (Real.exp 1 * ((monoEdges σ').card : ℝ) / (q_cut : ℝ)) ^ q_cut := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (q_cut : ℝ)) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]
        have hq1 : (1 : ℝ) ≤ (q_cut : ℝ) := by exact_mod_cast hq_pos
        nlinarith only [Real.pi_gt_three, hq1]
      exact le_trans (choose_le_stirling (monoEdges σ').card hq_pos) (div_le_self (by positivity) hsq1)
    have hq_ge : (n' : ℝ) / 11 ≤ (q_cut : ℝ) := by
      have hnat : n' < 10 * (n' / 10) + 10 := by omega
      have hR : (n' : ℝ) < 10 * ((n' / 10 : ℕ) : ℝ) + 10 := by exact_mod_cast hnat
      have hn'R : (1000 : ℝ) ≤ (n' : ℝ) := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hn'_ge, hnR]
      dsimp only [q_cut]; linarith only [hR, hn'R]
    have hn2q_ge : (n' : ℝ) / 2 ≤ ((n' - 2 * q_cut : ℕ) : ℝ) := by
      have hq_le : (q_cut : ℝ) ≤ (n' : ℝ) / 10 := by
        dsimp only [q_cut]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n' 10
      rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hq_le]
    have hbase_le : (Real.exp 1 * ((monoEdges σ').card : ℝ) / (q_cut : ℝ))
        * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ)) ≤ 1 / Real.exp 1 := by
      have h1 : Real.exp 1 * ((monoEdges σ').card : ℝ) / (q_cut : ℝ) ≤ 17 * (s_max : ℝ) := by
        rw [div_le_iff₀ (by linarith only [hq_ge, hn'_pos])]
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hF1 := hF_le σ' hσ'
        nlinarith only [he3, hF1, hq_ge, hn'_pos, (Nat.cast_nonneg s_max : (0 : ℝ) ≤ _)]
      have h2 : (s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ) ≤ 2 * (s_max : ℝ) / (n' : ℝ) := by
        have := div_le_div_of_nonneg_left (Nat.cast_nonneg s_max) (by positivity : 0 < (n' : ℝ) / 2) hn2q_ge
        linarith only [this, show (s_max : ℝ) / ((n' : ℝ) / 2) = 2 * (s_max : ℝ) / (n' : ℝ) by ring]
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : 34 * (s_max : ℝ) ^ 2 / (n' : ℝ) ≤ 1 / 3 := by
        rw [div_le_iff₀ hn'_pos]
        have h68 : (306 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
          le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
        have hmul : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (68 / 100 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hs2_le, h68, hmul, hrpow_pos (32 / 100 : ℝ), hn'_ge]
      have h13 : (1 / 3 : ℝ) ≤ 1 / Real.exp 1 :=
        one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      linarith only [h3, h4, h13, show 17 * (s_max : ℝ) * (2 * (s_max : ℝ) / (n' : ℝ)) = 34 * (s_max : ℝ) ^ 2 / (n' : ℝ) by ring]
    have hprod_le : (((monoEdges σ').card.choose q_cut : ℕ) : ℝ)
        * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut ≤ Real.exp (-(q_cut : ℝ)) := by
      calc
        (((monoEdges σ').card.choose q_cut : ℕ) : ℝ) * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut
            ≤ (Real.exp 1 * ((monoEdges σ').card : ℝ) / (q_cut : ℝ)) ^ q_cut
                * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut :=
              mul_le_mul_of_nonneg_right hch_le (by positivity)
        _ = ((Real.exp 1 * ((monoEdges σ').card : ℝ) / (q_cut : ℝ))
              * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ))) ^ q_cut := (mul_pow _ _ q_cut).symm
        _ ≤ (1 / Real.exp 1) ^ q_cut := pow_le_pow_left₀ (by positivity) hbase_le q_cut
        _ = Real.exp (-(q_cut : ℝ)) := by rw [one_div, ← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; ring
    have hexp_comb : Real.exp (θ * ((n' : ℝ) / 2)) * Real.exp (-(q_cut : ℝ)) ≤ Real.exp (-20) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hθn : θ * ((n' : ℝ) / 2) ≤ (n' : ℝ) / 100 := by nlinarith only [hθ_sm, hn'_pos]
      have hn'R : (1000 : ℝ) ≤ (n' : ℝ) := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hn'_ge, hnR]
      linarith only [hθn, hq_ge, hn'R]
    have hexp20 : Real.exp (-20 : ℝ) ≤ 1 / 10 := by
      rw [Real.exp_neg, inv_eq_one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
      linarith [Real.add_one_le_exp (20 : ℝ)]
    calc
      Real.exp (θ * ((n' : ℝ) / 2)) * (((monoEdges σ').card.choose q_cut : ℕ) : ℝ)
            * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut
          = Real.exp (θ * ((n' : ℝ) / 2))
              * ((((monoEdges σ').card.choose q_cut : ℕ) : ℝ)
                  * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut) := by ring
      _ ≤ Real.exp (θ * ((n' : ℝ) / 2)) * Real.exp (-(q_cut : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ ≤ Real.exp (-20) := hexp_comb
      _ ≤ 1 / 10 := hexp20
  dsimp only [Q_max] at htailA
  linarith only [hterm1, htailA, htailB, htailC, hexp_lam_ge1]

end ChiGnpE2E
