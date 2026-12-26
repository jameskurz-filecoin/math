module

public import ChiGnpE2E.MainTheorem11
import Mathlib.Tactic

/-!
# Generic Subset Second-Moment Engine (Coarse & Sharp Region II)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Factors the already-proved single-scale Engine 1 and Engine 2 Region I, Region II, and Region III
engines so they apply uniformly to **any** profile-invariant, color-permutation-invariant tame
coloring family `A = tameColorings n k t_A L2_A ⊆ tameColorings n k t_cap L2_cap` — in particular
to both `tameColorings n k t_cap L2_cap` (at arbitrary near-threshold `k`, including `k = K` for
one-point concentration and `k = K + 1` or `k ∈ [K + 1, K + o(K / log K)]`) and to
`equitableColorings n k` (via the exact finset identity
`equitableColorings n k = tameColorings n k (1 - 1 / (2 * k)) k`).

Main exports:
- `equitableColorings_eq_tameColorings`: exact identity for all `n, k` with `0 < k`.
- `regionII_fixedH_subregion_IIA_sharp_le`: sharp Subregion II-A bound `≤ 2 * exp ((1 + δ) * s)`
  using `l2_budget_cluster_sum_bound` (Paper 13 Eq. (5.5)) and `factorial_le_e_mul_pow_div_e`.
- `generic_subset_second_moment_unified_coarse`: full-range single-scale second-moment ratio
  `E[Y_A²] / E[Y_A]² ≤ 1 + 2 / log n + (k! / E[Y_A]) * 4 * exp (3001 * s)` across
  `(1/2) n^{-2/3} (log n)^2 ≤ p_M ≤ (2 - ε/2) / log n`.
- `generic_subset_second_moment_unified_sharp`: sharp full-range single-scale second-moment ratio
  `E[Y_A²] / E[Y_A]² ≤ 1 + 2 / log n + (k! / E[Y_A]) * 4 * exp ((1 + δ) * s)` for any `δ ∈ (0, 1]`,
  powering exact `(1 + o(1)) / log n` almost-everywhere one-point concentration (Theorems 1.1(b) & 1.4(b)).
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: Exact Equitable-to-Tame Identity and Symmetry Helpers -/

/-- Exact finset identity: for every `n, k : ℕ` with `0 < k`, `equitableColorings n k` coincides
with `tameColorings n k (1 - 1 / (2 * k)) k`. -/
theorem equitableColorings_eq_tameColorings {n k : ℕ} (hk : 0 < k) :
    equitableColorings n k = tameColorings n k (1 - 1 / (2 * (k : ℝ))) (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdivR : (n : ℝ) / (k : ℝ) = ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) / (k : ℝ) := by
    have hnat : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
    have hR : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hR]; field_simp [hk_pos.ne']
  have hrm_le : ((n % k : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
    have hlt : n % k < k := Nat.mod_lt n hk
    have hle : n % k + 1 ≤ k := hlt
    have hR : ((n % k : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle
    linarith
  have hfrac_le : ((n % k : ℕ) : ℝ) / (k : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    rw [div_le_iff₀ hk_pos]
    have : (1 - 1 / (k : ℝ)) * (k : ℝ) = (k : ℝ) - 1 := by field_simp [hk_pos.ne']
    linarith
  have hfrac_nn : 0 ≤ ((n % k : ℕ) : ℝ) / (k : ℝ) := by positivity
  have h12k : 1 / (2 * (k : ℝ)) < 1 / (k : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hk_pos]; linarith
  ext σ
  simp only [equitableColorings, tameColorings, isEquitableProfile, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hσ
    have hσ_mem : σ ∈ equitableColorings n k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩
    obtain ⟨_, hl2⟩ := equitable_sum_sq_dev_le hk hσ_mem
    refine ⟨fun c => ?_, le_trans hl2 (by linarith)⟩
    rcases hσ c with h | h <;> rw [h, hdivR]
    · rw [abs_le]; constructor <;> linarith
    · push_cast; rw [abs_le]
      by_cases hr0 : n % k = 0
      · -- Impossible if `n % k = 0`? Wait: `|1 - 0| = 1`, wait — can `card = n / k + 1` when `n % k = 0`?
        -- No! By `equitable_class_counts`, the number of `n/k + 1` classes is `n % k = 0`!
        obtain ⟨hhi, _⟩ := equitable_class_counts hk hσ_mem
        rw [hr0, Finset.card_eq_zero] at hhi
        have hc_mem : c ∈ (Finset.univ : Finset (Fin k)).filter
            (fun c => (colorClassFinset σ c).card = n / k + 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hhi] at hc_mem
        exact absurd hc_mem (Finset.notMem_empty c)
      · have hr1 : (1 : ℝ) ≤ ((n % k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n % k by omega)
        have hfrac_ge : 1 / (k : ℝ) ≤ ((n % k : ℕ) : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hr1 hk_pos.le
        constructor <;> linarith
  · intro ⟨hpt, _⟩ c
    have h1 := abs_le.mp (hpt c)
    rw [hdivR] at h1
    set a := (colorClassFinset σ c).card
    set q := n / k
    have hpos2 : 0 < 1 / (2 * (k : ℝ)) := by positivity
    have hlo : (q : ℝ) - 1 < (a : ℝ) := by linarith
    have hhi : (a : ℝ) < (q : ℝ) + 2 := by
      have hlt1 : ((n % k : ℕ) : ℝ) / (k : ℝ) < 1 := by linarith [div_pos one_pos hk_pos]
      linarith
    have ha_ge : q ≤ a := by
      have hR : (q : ℝ) < (a : ℝ) + 1 := by linarith
      have hnat : q < a + 1 := by exact_mod_cast hR
      omega
    have ha_le : a ≤ q + 1 := by
      have hR : (a : ℝ) < ((q + 2 : ℕ) : ℝ) := by push_cast; linarith
      have hnat : a < q + 2 := by exact_mod_cast hR
      omega
    omega

/-- `tameColorings` is profile-invariant. -/
lemma tameColorings_profile_inv (n k : ℕ) (t_cap L2_cap : ℝ) :
    ∀ σ τ : Fin n → Fin k,
      (∀ c : Fin k, (colorClassFinset σ c).card = (colorClassFinset τ c).card) →
      (σ ∈ tameColorings n k t_cap L2_cap ↔ τ ∈ tameColorings n k t_cap L2_cap) := by
  intro σ τ hcard
  simp only [tameColorings, Finset.mem_filter, Finset.mem_univ, true_and, hcard]

/-- `tameColorings` is color-permutation-invariant. -/
lemma tameColorings_perm_inv (n k : ℕ) (t_cap L2_cap : ℝ) :
    ∀ σ ∈ tameColorings n k t_cap L2_cap, ∀ π : Equiv.Perm (Fin k),
      (fun v => π (σ v)) ∈ tameColorings n k t_cap L2_cap := by
  intro σ hσ π
  obtain ⟨_, hpt, hl2⟩ := Finset.mem_filter.mp hσ
  have hcard : ∀ c : Fin k, (colorClassFinset (fun v => π (σ v)) c).card
      = (colorClassFinset σ (π.symm c)).card := by
    intro c
    congr 1; ext v
    simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by rw [← h, π.symm_apply_apply], fun h => by rw [h, π.apply_symm_apply]⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_, ?_⟩
  · rw [hcard c]; exact hpt (π.symm c)
  · simp_rw [hcard]
    have hsum : ∑ c : Fin k, (((colorClassFinset σ (π.symm c)).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
        = ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 :=
      Fintype.sum_equiv π.symm _ _ fun _ => rfl
    rw [hsum]; exact hl2

/-- Elementary convexity upper bound on `[0, 4]`: `exp z ≤ 1 + 14 * z` for all `0 ≤ z ≤ 4`. -/
private lemma exp_le_one_add_fourteen_mul {z : ℝ} (hz0 : 0 ≤ z) (hz4 : z ≤ 4) :
    Real.exp z ≤ 1 + 14 * z := by
  have hconv : Real.exp z ≤ (1 - z / 4) * Real.exp 0 + (z / 4) * Real.exp 4 := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (4 : ℝ))
      (show 0 ≤ 1 - z / 4 by linarith) (show 0 ≤ z / 4 by linarith) (by ring)
    simpa [smul_eq_mul, show (1 - z / 4) * 0 + z / 4 * 4 = z by ring] using h
  have he4 : Real.exp 4 ≤ 55 := by
    have h1 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
    have h2 : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
    have h3 : (Real.exp 1) ^ (4 : ℕ) ≤ (2719 / 1000 : ℝ) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h2 4
    have h4 : (2719 / 1000 : ℝ) ^ (4 : ℕ) ≤ 55 := by norm_num
    linarith
  rw [Real.exp_zero, mul_one] at hconv
  nlinarith only [hconv, he4, hz0]

/-! ### Part 2: Sharp Subregion II-A (`≤ 2 * exp ((1 + δ) * s)`) & Sharp Oriented Region II Sum -/

set_option maxHeartbeats 1200000 in
/-- **Sharp Subregion II-A Fixed-`H`, Fixed-`M` Bound (`1 ≤ M ≤ ⌊s * k^{0.14}⌋₊`):**
Refines `regionII_fixedH_subregion_IIA_le` via Paper 13 Eq. (5.5) (`l2_budget_cluster_sum_bound`),
`exp z ≤ 1 + 14 z` on `[0, 4]`, and `factorial_le_e_mul_pow_div_e` to achieve the sharp exponent
`≤ 2 * exp ((1 + 3 * δ / 4) * s)` for any `δ ∈ (0, 1]`. -/
theorem regionII_fixedH_subregion_IIA_sharp_le {n k r₁ s_max M : ℕ} {q_M t_cap δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hr₁ : 500 ≤ r₁) (hM1 : 1 ≤ M)
    (hq_pos : 0 < q_M) (htcap_nn : 0 ≤ t_cap)
    (hs_ge : (10 : ℝ) ^ 5 ≤ (n : ℝ) / (k : ℝ))
    (hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ))
    (hqs_sharp : |q_M * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ min (1 / 100 : ℝ) (δ / 40))
    (hqtcap_le : q_M * t_cap ≤ 2)
    (hqtcap4 : 2 * q_M * t_cap + q_M * (r₁ : ℝ) ≤ 4)
    (hqr1_sharp : q_M * (r₁ : ℝ) ≤ min (1 / 1000 : ℝ) (δ / 40))
    (hq_sharp : 4 * q_M ≤ δ / 40)
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / 10000)
    (hr1_s : (r₁ : ℝ) ≤ ((n : ℝ) / (k : ℝ)) / 10000)
    (hsmax_le : (s_max : ℝ) ≤ ((n : ℝ) / (k : ℝ)) + t_cap)
    (hM_ub : (M : ℝ) ≤ ((n : ℝ) / (k : ℝ)) * (k : ℝ) ^ (14 / 100 : ℝ))
    (hr1_ratio : Real.exp 1 * ((n : ℝ) / (k : ℝ)) / (r₁ : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (k : ℝ) ^ (-(60 / 100 : ℝ)))
    (hr1_c_crush : (n : ℝ) / (k : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (5 / 100 : ℝ) * (r₁ : ℝ) * Real.log (k : ℝ))
    (hqy_small : 4000 * q_M * ((n : ℝ) / (k : ℝ)) * (k : ℝ) ^ (-(86 / 100 : ℝ)) ≤ δ)
    (hlogn_s : Real.log (n : ℝ) + 4 ≤ (δ / 4) * ((n : ℝ) / (k : ℝ)))
    (a H_out c : Fin k → ℕ)
    (ha_sum : ∑ j : Fin k, a j = n)
    (ha_tame : ∀ j : Fin k, |(a j : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (ha_l2 : ∑ j : Fin k, ((a j : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 ≤ 2 * (k : ℝ) / q_M)
    (ha_le_smax : ∀ j : Fin k, a j ≤ s_max)
    (hc_dich : ∀ j : Fin k, c j = 0 ∨ r₁ ≤ c j)
    (hH_dich : ∀ j : Fin k, H_out j = 0 ∨ r₁ ≤ H_out j)
    (hH_le : ∀ j : Fin k, H_out j ≤ a j) :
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
      ≤ 2 * Real.exp ((1 + 3 * δ / 4) * s) := by
  intro s a'' validDE
  have hqs_close : |q_M * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := le_trans hqs_sharp (min_le_left _ _)
  have hqs_δ : |q_M * s - 2 * Real.log (k : ℝ)| ≤ δ / 40 := le_trans hqs_sharp (min_le_right _ _)
  have hqr1_le : q_M * (r₁ : ℝ) ≤ 1 / 1000 := le_trans hqr1_sharp (min_le_left _ _)
  have hqr1_δ : q_M * (r₁ : ℝ) ≤ δ / 40 := le_trans hqr1_sharp (min_le_right _ _)
  have hs_pos : 0 < s := by dsimp only [s]; linarith only [hs_ge]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge10 : (10 : ℝ) ^ 94 ≤ (k : ℝ) := by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
    rw [this]; exact mul_pos hk_pos hs_pos
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_big]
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
  -- Define `a`-dependent column parameter `y j := v * exp (-q_M * (a j - r₁ / 2))`:
  let y : Fin k → ℝ := fun j => v * Real.exp (-q_M * ((a j : ℝ) - (r₁ : ℝ) / 2))
  have hy_pos : ∀ j : Fin k, 0 < y j := fun j => by dsimp only [y]; positivity
  -- Uniform bound `y j ≤ 20 * (M / k)` and `14 * q_M * y j ≤ δ / 20`, so `exp (14 * q_M * y j) ≤ 1 + δ / 10`!
  have hy_eq : ∀ j : Fin k,
      y j = ((M : ℝ) / (k : ℝ))
        * Real.exp (q_M * (s - (a j : ℝ)) + (2 * Real.log (k : ℝ) - q_M * s) + q_M * (r₁ : ℝ) / 2) := by
    intro j
    dsimp only [y, v]
    have hk2 : (k : ℝ) = (1 / (k : ℝ)) * Real.exp (2 * Real.log (k : ℝ)) := by
      have h1 : Real.exp (2 * Real.log (k : ℝ)) = (k : ℝ) ^ (2 : ℕ) := by
        rw [show (2 : ℝ) * Real.log (k : ℝ) = ((2 : ℕ) : ℝ) * Real.log (k : ℝ) by norm_num,
          Real.exp_natCast_mul, Real.exp_log hk_pos]
      rw [h1]; field_simp [hk_pos.ne']
    have hlhs : (M : ℝ) * (k : ℝ) * Real.exp (-q_M * ((a j : ℝ) - (r₁ : ℝ) / 2))
        = ((M : ℝ) / (k : ℝ)) * (Real.exp (2 * Real.log (k : ℝ)) * Real.exp (-q_M * ((a j : ℝ) - (r₁ : ℝ) / 2))) := by
      conv_lhs => rw [hk2]
      ring
    rw [hlhs, ← Real.exp_add]; congr 2; ring
  have hy_ub : ∀ j : Fin k, y j ≤ 20 * (M : ℝ) / (k : ℝ) := by
    intro j
    rw [hy_eq j]
    have harg : q_M * (s - (a j : ℝ)) + (2 * Real.log (k : ℝ) - q_M * s) + q_M * (r₁ : ℝ) / 2 ≤ 2.1 := by
      have h1 : q_M * (s - (a j : ℝ)) ≤ q_M * t_cap :=
        mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (ha_tame j)).1]) hq_pos.le
      linarith only [h1, hqtcap_le, (abs_le.mp hqs_close).1, hqr1_le]
    have he21 : Real.exp (2.1 : ℝ) ≤ 20 := by
      have h07 : Real.exp (7 / 10 : ℝ) ≤ 268 / 100 := by
        have hq := exp_quad_upper_on_interval (u := 7 / 10) (by norm_num); linarith
      have h21 : Real.exp (2.1 : ℝ) = (Real.exp (7 / 10 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.exp_natCast_mul]; norm_num
      have h3 := pow_le_pow_left₀ (Real.exp_pos _).le h07 3
      have h4 : (268 / 100 : ℝ) ^ (3 : ℕ) ≤ 20 := by norm_num
      linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr harg) he21)
      (div_nonneg hM_pos.le hk_pos.le)
    linarith only [hmul, show (M : ℝ) / (k : ℝ) * 20 = 20 * (M : ℝ) / (k : ℝ) by ring]
  have h14qy_le : ∀ j : Fin k, 14 * q_M * y j ≤ δ / 14 := by
    intro j
    have hM_div_k : (M : ℝ) / (k : ℝ) ≤ s * (k : ℝ) ^ (-(86 / 100 : ℝ)) := by
      rw [div_le_iff₀ hk_pos]
      have hrew : s * (k : ℝ) ^ (-(86 / 100 : ℝ)) * (k : ℝ) = s * (k : ℝ) ^ (14 / 100 : ℝ) := by
        rw [mul_assoc]; congr 1; conv_lhs => rhs; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos]; norm_num
      linarith only [hM_ub, hrew]
    have h1 := hy_ub j
    have h2 : 14 * q_M * y j ≤ 280 * q_M * ((M : ℝ) / (k : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 14 * q_M)
      linarith only [this, show 14 * q_M * (20 * (M : ℝ) / (k : ℝ)) = 280 * q_M * ((M : ℝ) / (k : ℝ)) by ring]
    have h3 : 280 * q_M * ((M : ℝ) / (k : ℝ)) ≤ 280 * q_M * (s * (k : ℝ) ^ (-(86 / 100 : ℝ))) :=
      mul_le_mul_of_nonneg_left hM_div_k (by positivity)
    have h4 : 280 * q_M * (s * (k : ℝ) ^ (-(86 / 100 : ℝ)))
        = (280 / 4000 : ℝ) * (4000 * q_M * s * (k : ℝ) ^ (-(86 / 100 : ℝ))) := by ring
    have h5 : (280 / 4000 : ℝ) * (4000 * q_M * s * (k : ℝ) ^ (-(86 / 100 : ℝ))) ≤ (280 / 4000 : ℝ) * δ :=
      mul_le_mul_of_nonneg_left hqy_small (by norm_num)
    linarith only [h2, h3, h4, h5, hδ0]
  have hexp_14qy : ∀ j : Fin k, Real.exp (14 * q_M * y j) ≤ 1 + δ / 10 := by
    intro j
    have hz := h14qy_le j
    have hz_nn : 0 ≤ 14 * q_M * y j := by positivity
    have hq := exp_quad_upper_on_interval (u := 14 * q_M * y j) (by linarith only [hz, hδ1])
    have hsq : 2 * (14 * q_M * y j) ^ 2 ≤ (δ / 14) * (1 / 7) := by
      have : (14 * q_M * y j) ^ 2 ≤ (δ / 14) ^ 2 := pow_le_pow_left₀ hz_nn hz 2
      nlinarith only [this, hδ0, hδ1]
    linarith only [hq, hsq, hz, hδ0]
  -- Step 1: Factorize via `(u, v)` (identical to `regionII_fixedH_subregion_IIA_le`):
  let colWeight : Fin k → ℕ → ℕ → ℝ := fun j dj ej =>
    if |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
      ((a'' j).choose dj : ℝ) * u ^ dj * (v ^ ej / (ej.factorial : ℝ))
        * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
            - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
        * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
    else 0
  have hfactor :
      ∑ de ∈ validDE, ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
        ≤ (u * v) ^ (-(M : ℤ))
            * ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), colWeight j dj ej := by
    have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (pow_pos huv_pos M), mul_comm, Finset.mul_sum]
    have hprod_expand :
        (∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), colWeight j dj ej)
          = ∑ de ∈ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun _ => Finset.range (s_max + 1)),
              ∏ j : Fin k, colWeight j (de.1 j) (de.2 j) := by
      have h1 : ∀ j : Fin k,
          (∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), colWeight j dj ej)
            = ∑ p ∈ Finset.range (a'' j + 1) ×ˢ Finset.range (s_max + 1), colWeight j p.1 p.2 :=
        fun j => (Finset.sum_product (Finset.range (a'' j + 1)) (Finset.range (s_max + 1))
          (fun p : ℕ × ℕ => colWeight j p.1 p.2)).symm
      simp_rw [h1]
      rw [prod_sum_eq_sum_piFinset]
      refine Finset.sum_bij (fun f _ => (fun j => (f j).1, fun j => (f j).2)) ?_ ?_ ?_ ?_
      · intro f hf
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, Fintype.mem_piFinset.mpr fun j => ?_⟩
        · exact (Finset.mem_product.mp (Fintype.mem_piFinset.mp hf j)).1
        · exact (Finset.mem_product.mp (Fintype.mem_piFinset.mp hf j)).2
      · intro f₁ _ f₂ _ h
        funext j
        exact Prod.ext (congrFun (congrArg Prod.fst h) j) (congrFun (congrArg Prod.snd h) j)
      · intro de hde
        obtain ⟨hd, he⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hde)
        refine ⟨fun j => (de.1 j, de.2 j), Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hd j, Fintype.mem_piFinset.mp he j⟩), rfl⟩
      · intro _ _; rfl
    rw [hprod_expand]
    have hsub : validDE ⊆ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
        Fintype.piFinset (fun _ => Finset.range (s_max + 1)) := Finset.filter_subset _ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun de _ _ =>
      Finset.prod_nonneg fun j _ => by dsimp only [colWeight]; split_ifs <;> positivity)
    refine Finset.sum_le_sum fun de hde => ?_
    obtain ⟨_, hdM, heM, htame⟩ := Finset.mem_filter.mp hde
    have hpow_split : (u * v) ^ M = ∏ j : Fin k, (u ^ (de.1 j) * v ^ (de.2 j)) := by
      rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hdM, heM]
    rw [hpow_split, ← Finset.prod_mul_distrib]
    refine le_of_eq (Finset.prod_congr rfl fun j _ => ?_)
    dsimp only [colWeight]; simp only [htame j, ↓reduceIte]; ring
  -- Step 2: Sharp per-column bound `G j ≤ (1 + 3 * k^{-10}) * exp (y j + a j * u * (1 + δ / 10))`!
  have hcol_le : ∀ j : Fin k,
      ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), colWeight j dj ej
        ≤ (1 + 3 * (k : ℝ) ^ (-(10 : ℝ))) * Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10)) := by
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
    have hexp_mono_base : Real.exp ((a j : ℝ) * u) ≤ Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10)) := by
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ (a j : ℝ) * u * (δ / 10) := by positivity
      linarith only [hy_pos j, hnn]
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
        · have h1 : p1 ej := ⟨hle, her⟩; have h2 : ¬ p2 ej := fun h => by omega
          have h3 : ¬ p3 ej := fun h => by linarith
          simp [h1, h2, h3]
        · have h1 : ¬ p1 ej := fun h => her h.2; have h2 : p2 ej := ⟨hle, by omega⟩
          have h3 : ¬ p3 ej := fun h => by linarith
          simp [h1, h2, h3]
      · push Not at hle
        have h1 : ¬ p1 ej := fun h => by linarith [h.1]
        have h2 : ¬ p2 ej := fun h => by linarith [h.1]
        have h3 : p3 ej := hle
        simp [h1, h2, h3]
    rw [hsplit]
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
    -- Case A1 (SHARP): `≤ exp (y j + a j * u * (1 + δ / 10))`!
    have hA1 : ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
        (if p1 ej then colWeight j dj ej else 0)
        ≤ Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10)) := by
      by_cases hzero : c j = 0 ∧ H_out j = 0
      · rcases hzero with ⟨hc0, hH0⟩
        have ha''_eq : a'' j = a j := by dsimp only [a'']; rw [hH0, Nat.sub_zero]
        -- For every `dj ≤ a j`, if there is a tame `ej ≤ r₁`, then `q_M * dj ≤ 4` and
        -- `b_j - ej/2 - r₁/2 ≥ a j - dj - r₁/2`, so the `ej` sum is `≤ exp (y j) * (exp (14 * q_M * y j))^dj`!
        have hdj_inner : ∀ dj ∈ Finset.range (a'' j + 1),
            ∑ ej ∈ Finset.range (s_max + 1), (if p1 ej then colWeight j dj ej else 0)
              ≤ ((a'' j).choose dj : ℝ) * (u * Real.exp (14 * q_M * y j)) ^ dj * Real.exp (y j) := by
          intro dj hdj
          have hdj_le : dj ≤ a j := by rw [← ha''_eq]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hdj)
          by_cases hqd4 : q_M * (dj : ℝ) ≤ 4
          · have hterm : ∀ ej ∈ Finset.range (s_max + 1),
                (if p1 ej then colWeight j dj ej else 0)
                  ≤ ((a'' j).choose dj : ℝ) * u ^ dj
                      * ((y j * Real.exp (q_M * (dj : ℝ))) ^ ej / (ej.factorial : ℝ)) := by
              intro ej _
              split_ifs with hp1
              · dsimp only [colWeight]; split_ifs with htame
                · have hkpow1 : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) = 1 := by
                    rw [hc0, hH0]; simp
                  rw [hkpow1, mul_one]
                  have hb_cast : ((a'' j - dj + c j + ej : ℕ) : ℝ) = (a j : ℝ) - (dj : ℝ) + (ej : ℝ) := by
                    rw [ha''_eq, hc0, add_zero, Nat.cast_add, Nat.cast_sub hdj_le]
                  have hej_le_r1 : (ej : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hp1.2
                  have harg : (a j : ℝ) - (dj : ℝ) - (r₁ : ℝ) / 2
                      ≤ ((a'' j - dj + c j + ej : ℕ) : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2 := by
                    rw [hb_cast, hc0, add_zero]; linarith only [hej_le_r1]
                  have hbase : v * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                        - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))
                      ≤ y j * Real.exp (q_M * (dj : ℝ)) := by
                    have hrhs : y j * Real.exp (q_M * (dj : ℝ))
                        = v * Real.exp (-q_M * ((a j : ℝ) - (dj : ℝ) - (r₁ : ℝ) / 2)) := by
                      dsimp only [y]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
                    rw [hrhs]
                    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [harg, hq_pos])) hv_pos.le
                  have hpow_exp : Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                        - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                      = (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                        - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej := by
                    rw [← Real.exp_natCast_mul, mul_comm (ej : ℝ)]
                  rw [hpow_exp, mul_assoc (((a'' j).choose dj : ℝ) * u ^ dj)]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rw [div_mul_eq_mul_div, ← mul_pow]
                  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase ej) (Nat.cast_nonneg _)
                · positivity
              · positivity
            have hsum1 : ∑ ej ∈ Finset.range (s_max + 1), (if p1 ej then colWeight j dj ej else 0)
                ≤ ((a'' j).choose dj : ℝ) * u ^ dj * Real.exp (y j * Real.exp (q_M * (dj : ℝ))) := by
              calc
                _ ≤ ∑ ej ∈ Finset.range (s_max + 1),
                      ((a'' j).choose dj : ℝ) * u ^ dj
                        * ((y j * Real.exp (q_M * (dj : ℝ))) ^ ej / (ej.factorial : ℝ)) :=
                  Finset.sum_le_sum hterm
                _ = ((a'' j).choose dj : ℝ) * u ^ dj
                      * ∑ ej ∈ Finset.range (s_max + 1),
                          (y j * Real.exp (q_M * (dj : ℝ))) ^ ej / (ej.factorial : ℝ) :=
                  (Finset.mul_sum _ _ _).symm
                _ ≤ ((a'' j).choose dj : ℝ) * u ^ dj * Real.exp (y j * Real.exp (q_M * (dj : ℝ))) :=
                  mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)
            have hexp_cvx : Real.exp (y j * Real.exp (q_M * (dj : ℝ)))
                ≤ Real.exp (y j) * (Real.exp (14 * q_M * y j)) ^ dj := by
              have h1 := exp_le_one_add_fourteen_mul (by positivity : 0 ≤ q_M * (dj : ℝ)) hqd4
              have h2 : y j * Real.exp (q_M * (dj : ℝ)) ≤ y j + (dj : ℝ) * (14 * q_M * y j) := by
                have := mul_le_mul_of_nonneg_left h1 (hy_pos j).le
                linarith only [this, show y j * (1 + 14 * (q_M * (dj : ℝ))) = y j + (dj : ℝ) * (14 * q_M * y j) by ring]
              calc Real.exp (y j * Real.exp (q_M * (dj : ℝ)))
                  ≤ Real.exp (y j + (dj : ℝ) * (14 * q_M * y j)) := Real.exp_le_exp.mpr h2
                _ = Real.exp (y j) * Real.exp ((dj : ℝ) * (14 * q_M * y j)) := Real.exp_add _ _
                _ = Real.exp (y j) * (Real.exp (14 * q_M * y j)) ^ dj := by rw [Real.exp_natCast_mul]
            refine le_trans hsum1 (le_trans (mul_le_mul_of_nonneg_left hexp_cvx (by positivity)) (le_of_eq ?_))
            rw [mul_pow]; ring
          · -- If `4 < q_M * dj`, NO `ej ≤ r₁` can satisfy `htame`! Every term is `0`!
            push Not at hqd4
            have hzero_sum : ∑ ej ∈ Finset.range (s_max + 1), (if p1 ej then colWeight j dj ej else 0) = 0 := by
              refine Finset.sum_eq_zero fun ej _ => ?_
              split_ifs with hp1
              · dsimp only [colWeight]; split_ifs with htame
                · exfalso
                  have hb_cast : ((a'' j - dj + c j + ej : ℕ) : ℝ) = (a j : ℝ) - (dj : ℝ) + (ej : ℝ) := by
                    rw [ha''_eq, hc0, add_zero, Nat.cast_add, Nat.cast_sub hdj_le]
                  have hb_ge : s - t_cap ≤ (a j : ℝ) - (dj : ℝ) + (ej : ℝ) := by
                    rw [← hb_cast]; linarith only [(abs_le.mp htame).1]
                  have ha_le : (a j : ℝ) ≤ s + t_cap := by linarith only [(abs_le.mp (ha_tame j)).2]
                  have hej_le : (ej : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hp1.2
                  have hdj_ub : (dj : ℝ) ≤ 2 * t_cap + (r₁ : ℝ) := by linarith only [hb_ge, ha_le, hej_le]
                  have hmul := mul_le_mul_of_nonneg_left hdj_ub hq_pos.le
                  linarith only [hmul, hqtcap4, hqd4,
                    show q_M * (2 * t_cap + (r₁ : ℝ)) = 2 * q_M * t_cap + q_M * (r₁ : ℝ) by ring]
                · rfl
              · rfl
            rw [hzero_sum]; positivity
        calc
          ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
              (if p1 ej then colWeight j dj ej else 0)
              ≤ ∑ dj ∈ Finset.range (a'' j + 1),
                  ((a'' j).choose dj : ℝ) * (u * Real.exp (14 * q_M * y j)) ^ dj * Real.exp (y j) :=
                Finset.sum_le_sum hdj_inner
          _ = (∑ dj ∈ Finset.range (a'' j + 1),
                  ((a'' j).choose dj : ℝ) * (u * Real.exp (14 * q_M * y j)) ^ dj) * Real.exp (y j) :=
                (Finset.sum_mul _ _ _).symm
          _ = (1 + u * Real.exp (14 * q_M * y j)) ^ (a'' j) * Real.exp (y j) := by
                congr 1
                have h := add_pow (u * Real.exp (14 * q_M * y j)) 1 (a'' j)
                rw [add_comm] at h; rw [h]
                refine Finset.sum_congr rfl fun dj _ => by rw [one_pow, mul_one, mul_comm]
          _ ≤ Real.exp ((a j : ℝ) * (u * Real.exp (14 * q_M * y j))) * Real.exp (y j) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                rw [ha''_eq]
                calc (1 + u * Real.exp (14 * q_M * y j)) ^ (a j)
                    ≤ (Real.exp (u * Real.exp (14 * q_M * y j))) ^ (a j) :=
                      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (u * Real.exp (14 * q_M * y j))]) _
                  _ = Real.exp ((a j : ℝ) * (u * Real.exp (14 * q_M * y j))) := (Real.exp_natCast_mul _ _).symm
          _ ≤ Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10)) := by
                rw [← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                have h1 := mul_le_mul_of_nonneg_left (hexp_14qy j) (mul_nonneg (Nat.cast_nonneg (a j)) hu_pos.le)
                linarith only [h1, show (a j : ℝ) * (u * Real.exp (14 * q_M * y j)) = (a j : ℝ) * u * Real.exp (14 * q_M * y j) by ring]
      · -- When `c j > 0 ∨ H_out j > 0`, `c j + H_out j ≥ r₁`, so `k^{-0.15 * (c j + H_out j)}` crushes `exp (s * k^{-0.65})`!
        have hcr1 : r₁ ≤ c j + H_out j := by
          rcases not_and_or.mp hzero with hcne | hHne
          · have := (hc_dich j).resolve_left hcne; omega
          · have := (hH_dich j).resolve_left hHne; omega
        have hcrush : Real.exp (s * (k : ℝ) ^ (-(65 / 100 : ℝ)))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) ≤ 1 := by
          have hkexp : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
              = Real.exp (Real.log (k : ℝ) * (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) :=
            Real.rpow_def_of_pos hk_pos _
          rw [hkexp, ← Real.exp_add]
          refine Real.exp_le_one_iff.mpr ?_
          have hcr1R : (r₁ : ℝ) ≤ ((c j + H_out j : ℕ) : ℝ) := by exact_mod_cast hcr1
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
                    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) by positivity)
                    refine le_trans (le_of_eq ?_) (le_trans h3 (le_of_eq ?_)) <;> ring
                  · positivity
                · positivity
          _ ≤ Real.exp ((a j : ℝ) * u) * (Real.exp (s * (k : ℝ) ^ (-(65 / 100 : ℝ)))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) :=
                mul_le_mul hu_sum
                  (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity))
                  (by positivity) (Real.exp_pos _).le
          _ ≤ Real.exp ((a j : ℝ) * u) * 1 := mul_le_mul_of_nonneg_left hcrush (Real.exp_pos _).le
          _ ≤ Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10)) := by rw [mul_one]; exact hexp_mono_base
    -- Case A2: `ej + c j ≤ s / 6 ∧ r₁ < ej`: `≤ k^{-10} * exp (y j + a j * u * (1 + δ / 10))`!
    have hA2 : ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
        (if p2 ej then colWeight j dj ej else 0)
        ≤ (k : ℝ) ^ (-(10 : ℝ)) * Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10)) := by
      have hkpow_le1 : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk_ge10])
          (by nlinarith only [(Nat.cast_nonneg (c j + H_out j) : (0 : ℝ) ≤ _)])
      have hratio_ej : ∀ ej : ℕ, r₁ < ej →
          (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / (ej.factorial : ℝ) ≤ ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ ej := by
        intro ej hej
        have hfac : ((ej : ℝ) / Real.exp 1) ^ ej ≤ (ej.factorial : ℝ) := by
          have hst := Stirling.le_factorial_stirling ej
          have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (ej : ℝ)) := by
            rw [Real.le_sqrt zero_le_one (by positivity)]
            have h1 : (1 : ℝ) ≤ (ej : ℝ) := by exact_mod_cast (show 1 ≤ ej by omega)
            nlinarith only [Real.pi_gt_three, h1]
          have hnn : 0 ≤ ((ej : ℝ) / Real.exp 1) ^ ej := by positivity
          linarith [mul_le_mul_of_nonneg_right hsq1 hnn]
        have hr1_le : ((r₁ : ℝ) / Real.exp 1) ^ ej ≤ ((ej : ℝ) / Real.exp 1) ^ ej :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hej.le) (Real.exp_pos 1).le) ej
        have hbase_le : (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) / ((r₁ : ℝ) / Real.exp 1) ≤ (k : ℝ) ^ (-(60 / 100 : ℝ)) := by
          have hrw : (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) / ((r₁ : ℝ) / Real.exp 1)
              = Real.exp 1 * s / (r₁ : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) := by
            field_simp [(Real.exp_pos 1).ne', show (r₁ : ℝ) ≠ 0 by positivity]
          rw [hrw]; exact hr1_ratio
        calc
          (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / (ej.factorial : ℝ)
              ≤ (s * (k : ℝ) ^ (-(65 / 100 : ℝ))) ^ ej / ((r₁ : ℝ) / Real.exp 1) ^ ej :=
                div_le_div_of_nonneg_left (by positivity) (pow_pos (by positivity) ej) (le_trans hr1_le hfac)
          _ = ((s * (k : ℝ) ^ (-(65 / 100 : ℝ))) / ((r₁ : ℝ) / Real.exp 1)) ^ ej := (div_pow _ _ ej).symm
          _ ≤ ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ ej := pow_le_pow_left₀ (by positivity) hbase_le ej
      have htail_sum : ∑ ej ∈ Finset.range (s_max + 1),
            (if r₁ < ej then ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ ej else 0)
          ≤ (k : ℝ) ^ (-(10 : ℝ)) := by
        have hq_le : (k : ℝ) ^ (-(60 / 100 : ℝ)) ≤ 1 / 2 := by
          rw [Real.rpow_neg hk_pos.le, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have h1 : (2 : ℝ) ≤ (10 : ℝ) ^ (56 : ℕ) := by norm_num
          have h2 : (10 : ℝ) ^ (56 : ℕ) ≤ ((10 : ℝ) ^ 94) ^ (60 / 100 : ℝ) := by
            have hrw : ((10 : ℝ) ^ 94) ^ (60 / 100 : ℝ) = (10 : ℝ) ^ (564 / 10 : ℝ) := by
              rw [show ((10 : ℝ) ^ 94) = (10 : ℝ) ^ (94 : ℝ) by norm_cast, ← Real.rpow_mul (by norm_num)]; norm_num
            rw [hrw, show (10 : ℝ) ^ (56 : ℕ) = (10 : ℝ) ^ (56 : ℝ) by norm_cast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          exact le_trans h1 (le_trans h2 (Real.rpow_le_rpow (by positivity) hk_ge10 (by norm_num)))
        have hpow_le : ∀ ej : ℕ, r₁ < ej → ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ ej
            ≤ ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ (r₁ + 1) * (1 / 2 : ℝ) ^ (ej - (r₁ + 1)) := by
          intro ej hej
          have hsplit' : ej = (r₁ + 1) + (ej - (r₁ + 1)) := by omega
          conv_lhs => rw [hsplit', pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq_le _) (by positivity)
        have hgeo : ∑ ej ∈ Finset.range (s_max + 1), (if r₁ < ej then (1 / 2 : ℝ) ^ (ej - (r₁ + 1)) else 0) ≤ 2 := by
          have hsub : (Finset.range (s_max + 1)).filter (fun ej => r₁ < ej)
              ⊆ (Finset.range (s_max + 1)).image (fun t => t + (r₁ + 1)) := by
            intro ej hej
            obtain ⟨hm, hgt⟩ := Finset.mem_filter.mp hej
            refine Finset.mem_image.mpr ⟨ej - (r₁ + 1), Finset.mem_range.mpr ?_, by omega⟩
            have := Finset.mem_range.mp hm; omega
          rw [← Finset.sum_filter]
          calc
            ∑ ej ∈ (Finset.range (s_max + 1)).filter (fun ej => r₁ < ej), (1 / 2 : ℝ) ^ (ej - (r₁ + 1))
                ≤ ∑ ej ∈ (Finset.range (s_max + 1)).image (fun t => t + (r₁ + 1)), (1 / 2 : ℝ) ^ (ej - (r₁ + 1)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = ∑ t ∈ Finset.range (s_max + 1), (1 / 2 : ℝ) ^ t := by
                  rw [Finset.sum_image (fun a _ b _ h => by omega)]
                  exact Finset.sum_congr rfl fun t _ => by simp
            _ = ((1 / 2 : ℝ) ^ (s_max + 1) - 1) / ((1 / 2 : ℝ) - 1) := geom_sum_eq (by norm_num) _
            _ ≤ 2 := by
                  have hnn : 0 ≤ (1 / 2 : ℝ) ^ (s_max + 1) := by positivity
                  have heq : ((1 / 2 : ℝ) ^ (s_max + 1) - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (s_max + 1) := by ring
                  linarith
        have hstep1 : ∑ ej ∈ Finset.range (s_max + 1), (if r₁ < ej then ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ ej else 0)
            ≤ 2 * ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ (r₁ + 1) := by
          calc
            _ ≤ ∑ ej ∈ Finset.range (s_max + 1),
                  ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ (r₁ + 1) * (if r₁ < ej then (1 / 2 : ℝ) ^ (ej - (r₁ + 1)) else 0) :=
                Finset.sum_le_sum fun ej _ => by split_ifs with h <;> [exact hpow_le ej h; simp]
            _ = ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ (r₁ + 1)
                  * ∑ ej ∈ Finset.range (s_max + 1), (if r₁ < ej then (1 / 2 : ℝ) ^ (ej - (r₁ + 1)) else 0) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ (r₁ + 1) * 2 :=
                mul_le_mul_of_nonneg_left hgeo (by positivity)
            _ = 2 * ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ (r₁ + 1) := mul_comm _ _
        have hstep2 : 2 * ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ (r₁ + 1) ≤ (k : ℝ) ^ (-(10 : ℝ)) := by
          have hrw : ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ (r₁ + 1) = (k : ℝ) ^ (-(60 / 100 : ℝ) * ((r₁ + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
          rw [hrw]
          have h2le : (2 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hk_ge10]
          have hexp : -(60 / 100 : ℝ) * ((r₁ + 1 : ℕ) : ℝ) + 1 ≤ -(10 : ℝ) := by
            have hr1R : (500 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
            push_cast; linarith only [hr1R]
          calc
            2 * (k : ℝ) ^ (-(60 / 100 : ℝ) * ((r₁ + 1 : ℕ) : ℝ))
                ≤ (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(60 / 100 : ℝ) * ((r₁ + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right h2le (by positivity)
            _ = (k : ℝ) ^ (-(60 / 100 : ℝ) * ((r₁ + 1 : ℕ) : ℝ) + 1) := by
                  rw [← Real.rpow_add hk_pos, add_comm]
            _ ≤ (k : ℝ) ^ (-(10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hk_ge10]) hexp
        exact le_trans hstep1 hstep2
      calc
        ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
            (if p2 ej then colWeight j dj ej else 0)
            ≤ (∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * u ^ dj)
                * (∑ ej ∈ Finset.range (s_max + 1),
                    if r₁ < ej then ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ ej else 0) := by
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
                      ≤ ((k : ℝ) ^ (-(60 / 100 : ℝ))) ^ ej := by
                    rw [div_mul_eq_mul_div, ← mul_pow]
                    exact le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase_j ej) (Nat.cast_nonneg _))
                      (hratio_ej ej hgt)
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
              · exact absurd hp2.2 hgt
              · positivity
              · positivity
        _ ≤ Real.exp ((a j : ℝ) * u) * (k : ℝ) ^ (-(10 : ℝ)) :=
              mul_le_mul hu_sum htail_sum (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Real.exp_pos _).le
        _ ≤ (k : ℝ) ^ (-(10 : ℝ)) * Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10)) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hexp_mono_base (by positivity)
    -- Case A3: `s / 6 < ej + c j`: identical to `regionII_fixedH_subregion_IIA_le`, `≤ k^{-10}`!
    have hA3 : ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
        (if p3 ej then colWeight j dj ej else 0)
        ≤ (k : ℝ) ^ (-(10 : ℝ)) * Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10)) := by
      have ha''_le : a'' j ≤ s_max := le_trans (Nat.sub_le (a j) (H_out j)) (ha_le_smax j)
      have hterm_le : ∀ dj ∈ Finset.range (a'' j + 1), ∀ ej ∈ Finset.range (s_max + 1),
          (if p3 ej then colWeight j dj ej else 0)
            ≤ Real.exp (-(6 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
        intro dj hdj ej _
        have hdj_le : dj ≤ a'' j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdj)
        split_ifs with hp3
        · dsimp only [colWeight]; split_ifs with htame
          · set b_nat := a'' j - dj + c j + ej
            set γ : ℝ := (ej : ℝ) / s
            set ζ : ℝ := (c j : ℝ) / s
            set η : ℝ := (H_out j : ℝ) / s
            have hγ_nn : 0 ≤ γ := by positivity
            have hζ_nn : 0 ≤ ζ := by positivity
            have hη_nn : 0 ≤ η := by positivity
            have hγζ_lo : 1 / 6 < γ + ζ := by
              dsimp only [γ, ζ]; rw [← add_div, lt_div_iff₀ hs_pos]
              have hcast : ((ej + c j : ℕ) : ℝ) = (ej : ℝ) + (c j : ℝ) := by push_cast; rfl
              linarith only [hp3, hcast]
            have hγζ_hi : γ + ζ ≤ 1001 / 1000 := by
              dsimp only [γ, ζ]; rw [← add_div, div_le_iff₀ hs_pos]
              have hle_b : ((ej + c j : ℕ) : ℝ) ≤ (b_nat : ℝ) := by dsimp only [b_nat]; exact_mod_cast (by omega : ej + c j ≤ a'' j - dj + c j + ej)
              have hb_ub : (b_nat : ℝ) ≤ s + t_cap := by linarith only [(abs_le.mp htame).2]
              push_cast at hle_b; linarith only [hle_b, hb_ub, htcap_s]
            have hdj_lb : (max (γ + ζ - η) 0) * s - 2 * t_cap ≤ (dj : ℝ) := by
              rw [max_mul_of_nonneg _ _ hs_pos.le, zero_mul, sub_le_iff_le_add]
              refine max_le ?_ (by linarith only [(Nat.cast_nonneg dj : (0 : ℝ) ≤ _), htcap_nn])
              have hbal : (b_nat : ℝ) = (a j : ℝ) - (H_out j : ℝ) - (dj : ℝ) + (c j : ℝ) + (ej : ℝ) := by
                dsimp only [b_nat, a'']
                rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hdj_le, Nat.cast_sub (hH_le j)]
              have ha_lb : s - t_cap ≤ (a j : ℝ) := by linarith only [(abs_le.mp (ha_tame j)).1]
              have hb_ub : (b_nat : ℝ) ≤ s + t_cap := by linarith only [(abs_le.mp htame).2]
              have hrw : (γ + ζ - η) * s = (ej : ℝ) + (c j : ℝ) - (H_out j : ℝ) := by
                dsimp only [γ, ζ, η]; field_simp [ne_of_gt hs_pos]
              linarith only [hbal, ha_lb, hb_ub, hrw]
            have hf1 : ((a'' j).choose dj : ℝ) ≤ Real.exp s := by
              have h1 : (a'' j).choose dj ≤ 2 ^ (a'' j) := Nat.choose_le_two_pow (a'' j) dj
              have h2 : ((a'' j).choose dj : ℝ) ≤ (2 : ℝ) ^ (a'' j) := by exact_mod_cast h1
              have h3 : (2 : ℝ) ^ (a'' j) ≤ Real.exp ((a'' j : ℝ) * Real.log 2) := by
                conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
                rw [← Real.exp_natCast_mul]
              have h4 : (a'' j : ℝ) ≤ (10001 / 10000 : ℝ) * s := by
                have : (a'' j : ℝ) ≤ (a j : ℝ) := by exact_mod_cast Nat.sub_le (a j) (H_out j)
                linarith only [this, (abs_le.mp (ha_tame j)).2, htcap_s]
              have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
              exact le_trans h2 (le_trans h3 (Real.exp_le_exp.mpr (by nlinarith only [h4, hlog2, hs_pos, Real.log_pos (by norm_num : (1 : ℝ) < 2)])))
            have hf2 : u ^ dj ≤ Real.exp (-(86 / 100 : ℝ) * max (γ + ζ - η) 0 * s * Real.log (k : ℝ)
                + (2 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
              have h1 : u ^ dj ≤ ((k : ℝ) ^ (-(86 / 100 : ℝ))) ^ dj := pow_le_pow_left₀ hu_pos.le hu_le dj
              rw [← Real.rpow_natCast ((k : ℝ) ^ (-(86 / 100 : ℝ))) dj, ← Real.rpow_mul hk_pos.le, Real.rpow_def_of_pos hk_pos] at h1
              refine le_trans h1 (Real.exp_le_exp.mpr ?_)
              have h2 : (86 / 100 : ℝ) * (2 * t_cap) ≤ (2 / 10000 : ℝ) * s := by
                have hst : t_cap ≤ s / 10000 := htcap_s
                linarith only [hst, hs_pos]
              have h3 := mul_le_mul_of_nonneg_left hdj_lb (by norm_num : (0 : ℝ) ≤ 86 / 100)
              have h4 := mul_le_mul_of_nonneg_right (by linarith only [h2, h3] : (86 / 100 : ℝ) * max (γ + ζ - η) 0 * s - (2 / 10000 : ℝ) * s ≤ (86 / 100 : ℝ) * (dj : ℝ)) hlogk_pos.le
              linarith only [h4]
            have hf3 : v ^ ej / (ej.factorial : ℝ) ≤ Real.exp (2 * s + (114 / 100 : ℝ) * γ * s * Real.log (k : ℝ)) := by
              have h1 : v ^ ej / (ej.factorial : ℝ) ≤ (s ^ ej / (ej.factorial : ℝ)) * ((k : ℝ) ^ (114 / 100 : ℝ)) ^ ej := by
                have ha := div_le_div_of_nonneg_right (pow_le_pow_left₀ hv_pos.le hv_le ej) (Nat.cast_nonneg ej.factorial)
                have hb : (s * (k : ℝ) ^ (114 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ)
                    = (s ^ ej / (ej.factorial : ℝ)) * ((k : ℝ) ^ (114 / 100 : ℝ)) ^ ej := by
                  rw [mul_pow, mul_div_right_comm]
                linarith only [ha, hb]
              have hse : s ^ ej / (ej.factorial : ℝ) ≤ Real.exp s := by
                have hsum := Real.sum_le_exp_of_nonneg hs_pos.le (ej + 1)
                exact le_trans (Finset.single_le_sum (f := fun i => s ^ i / (i.factorial : ℝ))
                  (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self ej))) hsum
              have hkpow : ((k : ℝ) ^ (114 / 100 : ℝ)) ^ ej = Real.exp ((114 / 100 : ℝ) * γ * s * Real.log (k : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, Real.rpow_def_of_pos hk_pos]
                congr 1; dsimp only [γ]; field_simp [ne_of_gt hs_pos]
              rw [hkpow] at h1
              have h2 := mul_le_mul_of_nonneg_right hse (Real.exp_pos ((114 / 100 : ℝ) * γ * s * Real.log (k : ℝ))).le
              rw [← Real.exp_add] at h2
              exact le_trans h1 (le_trans h2 (Real.exp_le_exp.mpr (by linarith only [hs_pos])))
            have hf4 : Real.exp (-q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                ≤ Real.exp ((γ * (γ + ζ) - 2 * γ + 5 / 10000) * s * Real.log (k : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hb_lb : s - t_cap ≤ (b_nat : ℝ) := by linarith only [(abs_le.mp htame).1]
              have harg_ge : (1 - (γ + ζ) / 2 - 2 / 10000) * s ≤ (b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2 := by
                have hce : ((ej + c j : ℕ) : ℝ) = (γ + ζ) * s := by
                  push_cast; dsimp only [γ, ζ]; field_simp [ne_of_gt hs_pos]
                linarith only [hb_lb, htcap_s, hr1_s, hce]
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
            have hf5 : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                = Real.exp (-(15 / 100 : ℝ) * (ζ + η) * s * Real.log (k : ℝ)) := by
              rw [Real.rpow_def_of_pos hk_pos]; congr 1
              push_cast; dsimp only [ζ, η]; field_simp [ne_of_gt hs_pos]
            have hprod5 : ((a'' j).choose dj : ℝ) * u ^ dj * (v ^ ej / (ej.factorial : ℝ))
                  * Real.exp (-q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                ≤ Real.exp (3 * s + (γ * (γ + ζ) - (86 / 100 : ℝ) * γ - (86 / 100 : ℝ) * max (γ + ζ - η) 0
                    - (15 / 100 : ℝ) * ζ - (15 / 100 : ℝ) * η + 7 / 10000) * s * Real.log (k : ℝ)) := by
              rw [hf5]
              have h12 := mul_le_mul hf1 hf2 (by positivity) (Real.exp_pos _).le
              have h123 := mul_le_mul h12 hf3 (by positivity) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
              have h1234 := mul_le_mul h123 hf4 (Real.exp_pos _).le (by positivity)
              have h12345 := mul_le_mul_of_nonneg_right h1234
                (Real.exp_pos (-(15 / 100 : ℝ) * (ζ + η) * s * Real.log (k : ℝ))).le
              refine le_trans h12345 (le_of_eq ?_)
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            refine le_trans hprod5 (Real.exp_le_exp.mpr ?_)
            have hmarg := subregion_IIA_heavy_col_margin hγ_nn hζ_nn hη_nn hγζ_lo.le hγζ_hi
            have h3s : 3 * s ≤ (1 / 10000 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hlogk_big, hs_pos]
            have hmulm := mul_le_mul_of_nonneg_right hmarg (mul_pos hs_pos hlogk_pos).le
            nlinarith only [hmulm, h3s, hs_pos, hlogk_pos]
          · positivity
        · positivity
      have hsum_le : ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
            (if p3 ej then colWeight j dj ej else 0)
          ≤ ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) * Real.exp (-(6 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
        calc
          _ ≤ ∑ _dj ∈ Finset.range (a'' j + 1), ∑ _ej ∈ Finset.range (s_max + 1),
                Real.exp (-(6 / 10000 : ℝ) * s * Real.log (k : ℝ)) :=
              Finset.sum_le_sum fun dj hdj => Finset.sum_le_sum fun ej hej => hterm_le dj hdj ej hej
          _ = ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) * Real.exp (-(6 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
              simp [mul_assoc]
      have hcnt_le : ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) ≤ Real.exp (2 * s) := by
        have h1 : ((s_max + 1 : ℕ) : ℝ) ≤ 2 * s := by push_cast; linarith only [hsmax_le, htcap_s, hs_ge]
        have h2 : ((a'' j + 1 : ℕ) : ℝ) ≤ ((s_max + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ ha''_le
        have h3 : ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) ≤ (2 * s) ^ 2 := by
          nlinarith only [h1, h2, (Nat.cast_nonneg (a'' j + 1) : (0 : ℝ) ≤ _), hs_pos]
        have h4 : (2 * s) ^ 2 ≤ Real.exp (2 * s) := by
          have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * s by positivity) 4
          have ht3 := Finset.single_le_sum (f := fun i => (2 * s) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (show 3 ∈ Finset.range 4 by simp)
          have h3ge : (2 * s) ^ 2 ≤ (2 * s) ^ 3 / ((3 : ℕ).factorial : ℝ) := by
            have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
            rw [hfac, le_div_iff₀ (by norm_num)]; nlinarith only [hs_ge]
          linarith only [hsum, ht3, h3ge]
        linarith only [h3, h4]
      have hexp_k10 : Real.exp (2 * s) * Real.exp (-(6 / 10000 : ℝ) * s * Real.log (k : ℝ)) ≤ (k : ℝ) ^ (-(10 : ℝ)) := by
        rw [← Real.exp_add, Real.rpow_def_of_pos hk_pos]
        refine Real.exp_le_exp.mpr ?_
        have h2s : 2 * s ≤ (1 / 10000 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hlogk_big, hs_pos]
        have h10 : 10 * Real.log (k : ℝ) ≤ (5 / 10000 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hs_ge, hlogk_pos]
        linarith only [h2s, h10]
      have hge1 : 1 ≤ Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10)) :=
        Real.one_le_exp (by positivity)
      exact le_trans (le_trans hsum_le (mul_le_mul_of_nonneg_right hcnt_le (Real.exp_pos _).le))
        (le_trans hexp_k10 (le_mul_of_one_le_right (by positivity) hge1))
    have hcomb_1 : Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10))
        + (k : ℝ) ^ (-(10 : ℝ)) * Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10))
        + (k : ℝ) ^ (-(10 : ℝ)) * Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10))
        ≤ (1 + 3 * (k : ℝ) ^ (-(10 : ℝ))) * Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10)) := by
      have hpos : 0 < (k : ℝ) ^ (-(10 : ℝ)) * Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10)) := by positivity
      linarith only [hpos]
    linarith only [hA1, hA2, hA3, hcomb_1]
  -- Step 3: Multiply over `j : Fin k` using `l2_budget_cluster_sum_bound`!
  have hsum_y_le : ∑ j : Fin k, y j ≤ (1 + δ / 10) * (M : ℝ) := by
    have hsum_zero : ∑ j : Fin k, (s - (a j : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have haR : ∑ j : Fin k, (a j : ℝ) = (n : ℝ) := by exact_mod_cast ha_sum
      rw [haR]; dsimp only [s]; field_simp [hk_pos.ne']; ring
    have hcap : ∀ j : Fin k, |q_M * (s - (a j : ℝ))| ≤ 2 := by
      intro j
      rw [abs_mul, abs_of_pos hq_pos, abs_sub_comm]
      exact le_trans (mul_le_mul_of_nonneg_left (ha_tame j) hq_pos.le) hqtcap_le
    have hcl := l2_budget_cluster_sum_bound (by omega : 0 < k) q_M s (fun j => (a j : ℝ)) hsum_zero hcap
    have hsq_eq : ∑ j : Fin k, (s - (a j : ℝ)) ^ 2 = ∑ j : Fin k, ((a j : ℝ) - s) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsq_eq] at hcl
    have havg_le : (1 / (k : ℝ)) * ∑ j : Fin k, Real.exp (q_M * (s - (a j : ℝ))) ≤ 1 + 4 * q_M := by
      have h1 := mul_le_mul_of_nonneg_left ha_l2 (by positivity : 0 ≤ 2 * q_M ^ 2 / (k : ℝ))
      have h2 : 2 * q_M ^ 2 / (k : ℝ) * (2 * (k : ℝ) / q_M) = 4 * q_M := by
        field_simp [hk_pos.ne', hq_pos.ne']; ring
      linarith only [hcl, h1, h2]
    have hsum_exp : ∑ j : Fin k, Real.exp (q_M * (s - (a j : ℝ))) ≤ (1 + 4 * q_M) * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right havg_le hk_pos.le
      rw [mul_comm (1 / (k : ℝ)), mul_assoc, one_div_mul_cancel hk_pos.ne', mul_one] at this
      exact this
    have hpref_arg : (2 * Real.log (k : ℝ) - q_M * s) + q_M * (r₁ : ℝ) / 2 ≤ δ / 25 := by
      linarith only [(abs_le.mp hqs_δ).1, hqr1_δ, hδ0]
    have hpref_le : Real.exp ((2 * Real.log (k : ℝ) - q_M * s) + q_M * (r₁ : ℝ) / 2) ≤ 1 + δ / 20 := by
      have h1 := Real.exp_le_exp.mpr hpref_arg
      have hq := exp_quad_upper_on_interval (u := δ / 25) (by linarith only [hδ1])
      have hsq : 2 * (δ / 25) ^ 2 ≤ δ / 100 := by nlinarith only [hδ0, hδ1]
      linarith only [h1, hq, hsq]
    have hsum_y_eq : ∑ j : Fin k, y j
        = ((M : ℝ) / (k : ℝ)) * Real.exp ((2 * Real.log (k : ℝ) - q_M * s) + q_M * (r₁ : ℝ) / 2)
            * ∑ j : Fin k, Real.exp (q_M * (s - (a j : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hy_eq j, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hsum_y_eq]
    have hprod_le : Real.exp ((2 * Real.log (k : ℝ) - q_M * s) + q_M * (r₁ : ℝ) / 2) * (1 + 4 * q_M) ≤ 1 + δ / 10 := by
      have h1 : 1 + 4 * q_M ≤ 1 + δ / 40 := by linarith only [hq_sharp]
      have h2 := mul_le_mul hpref_le h1 (by positivity) (by positivity)
      nlinarith only [h2, hδ0, hδ1]
    calc
      ((M : ℝ) / (k : ℝ)) * Real.exp ((2 * Real.log (k : ℝ) - q_M * s) + q_M * (r₁ : ℝ) / 2)
          * ∑ j : Fin k, Real.exp (q_M * (s - (a j : ℝ)))
          ≤ ((M : ℝ) / (k : ℝ)) * Real.exp ((2 * Real.log (k : ℝ) - q_M * s) + q_M * (r₁ : ℝ) / 2)
              * ((1 + 4 * q_M) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_exp (by positivity)
      _ = (Real.exp ((2 * Real.log (k : ℝ) - q_M * s) + q_M * (r₁ : ℝ) / 2) * (1 + 4 * q_M)) * (M : ℝ) := by
            field_simp [hk_pos.ne']
      _ ≤ (1 + δ / 10) * (M : ℝ) := mul_le_mul_of_nonneg_right hprod_le hM_pos.le
  have hprod_le :
      ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), colWeight j dj ej
        ≤ 2 * Real.exp ((2 + δ / 5) * (M : ℝ)) := by
    calc
      _ ≤ ∏ j : Fin k, ((1 + 3 * (k : ℝ) ^ (-(10 : ℝ))) * Real.exp (y j + (a j : ℝ) * u * (1 + δ / 10))) :=
            Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [colWeight]; split_ifs <;> positivity)
              (fun j _ => hcol_le j)
      _ = (1 + 3 * (k : ℝ) ^ (-(10 : ℝ))) ^ k * Real.exp (∑ j : Fin k, (y j + (a j : ℝ) * u * (1 + δ / 10))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_sum]
      _ ≤ 2 * Real.exp ((2 + δ / 5) * (M : ℝ)) := by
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
            have hsum_le : ∑ j : Fin k, (y j + (a j : ℝ) * u * (1 + δ / 10)) ≤ (2 + δ / 5) * (M : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
              have haR : ∑ j : Fin k, (a j : ℝ) = (n : ℝ) := by exact_mod_cast ha_sum
              rw [haR]
              have hnu : (n : ℝ) * u = (M : ℝ) := by dsimp only [u]; field_simp [hn_pos.ne']
              rw [hnu]; linarith only [hsum_y_le]
            exact mul_le_mul h1 (Real.exp_le_exp.mpr hsum_le) (Real.exp_pos _).le (by norm_num)
  -- Step 4: Combine with `M! ≤ e * M * (M / e)^M` (`factorial_le_e_mul_pow_div_e`)!
  have huv_eq : u * v = (M : ℝ) ^ 2 / s := by dsimp only [u, v, s]; field_simp [hn_pos.ne', hk_pos.ne']
  have hMfac_le : (M.factorial : ℝ) ≤ Real.exp 1 * (M : ℝ) * ((M : ℝ) / Real.exp 1) ^ M :=
    factorial_le_e_mul_pow_div_e hM1
  have hcomb : (M.factorial : ℝ) * ((u * v) ^ (-(M : ℤ)) * (2 * Real.exp ((2 + δ / 5) * (M : ℝ))))
      ≤ 2 * (Real.exp 1 * (M : ℝ)) * (Real.exp (1 + δ / 5) * s / (M : ℝ)) ^ M := by
    rw [huv_eq, zpow_neg, zpow_natCast, inv_eq_one_div, div_pow, one_div_div]
    have h1 : (M.factorial : ℝ) * (s ^ M / ((M : ℝ) ^ 2) ^ M * (2 * Real.exp ((2 + δ / 5) * (M : ℝ))))
        ≤ (Real.exp 1 * (M : ℝ) * ((M : ℝ) / Real.exp 1) ^ M)
            * (s ^ M / ((M : ℝ) ^ 2) ^ M * (2 * Real.exp ((2 + δ / 5) * (M : ℝ)))) :=
      mul_le_mul_of_nonneg_right hMfac_le (by positivity)
    have h2 : (Real.exp 1 * (M : ℝ) * ((M : ℝ) / Real.exp 1) ^ M)
            * (s ^ M / ((M : ℝ) ^ 2) ^ M * (2 * Real.exp ((2 + δ / 5) * (M : ℝ))))
        = 2 * (Real.exp 1 * (M : ℝ)) * (Real.exp (1 + δ / 5) * s / (M : ℝ)) ^ M := by
      have hexpM : Real.exp ((2 + δ / 5) * (M : ℝ)) = (Real.exp (2 + δ / 5)) ^ M := by
        rw [← Real.exp_natCast_mul, mul_comm (M : ℝ)]
      have hesplit : Real.exp (2 + δ / 5) = Real.exp 1 * Real.exp (1 + δ / 5) := by
        rw [← Real.exp_add]; congr 1; ring
      have hrhs : (Real.exp (1 + δ / 5) * s / (M : ℝ)) ^ M
          = (Real.exp (1 + δ / 5)) ^ M * s ^ M / (M : ℝ) ^ M := by rw [div_pow, mul_pow]
      rw [hexpM, hesplit, mul_pow, div_pow, hrhs, pow_right_comm (M : ℝ) 2 M, sq ((M : ℝ) ^ M)]
      have hMp_ne : (M : ℝ) ^ M ≠ 0 := pow_ne_zero M hM_pos.ne'
      have hep_ne : (Real.exp 1) ^ M ≠ 0 := pow_ne_zero M (Real.exp_pos 1).ne'
      field_simp [hMp_ne, hep_ne]
    linarith only [h1, h2]
  have hmax_pow : (Real.exp (1 + δ / 5) * s / (M : ℝ)) ^ M ≤ Real.exp ((1 + δ / 2) * s) := by
    have hbase_pos : 0 < Real.exp (1 + δ / 5) * s / (M : ℝ) := by positivity
    rw [← Real.exp_log (pow_pos hbase_pos M), Real.log_pow]
    refine Real.exp_le_exp.mpr ?_
    have hlog_le : Real.log (Real.exp (1 + δ / 5) * s / (M : ℝ))
        = 1 + Real.log (Real.exp (δ / 5) * s / (M : ℝ)) := by
      have hrw : Real.exp (1 + δ / 5) * s / (M : ℝ) = Real.exp 1 * (Real.exp (δ / 5) * s / (M : ℝ)) := by
        rw [Real.exp_add]; ring
      rw [hrw, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    have hlog1 : Real.log (Real.exp (δ / 5) * s / (M : ℝ)) ≤ Real.exp (δ / 5) * s / (M : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h1 : (M : ℝ) * Real.log (Real.exp (1 + δ / 5) * s / (M : ℝ)) ≤ Real.exp (δ / 5) * s := by
      rw [hlog_le]
      have hmul := mul_le_mul_of_nonneg_left
        (show 1 + Real.log (Real.exp (δ / 5) * s / (M : ℝ)) ≤ Real.exp (δ / 5) * s / (M : ℝ) by linarith only [hlog1])
        hM_pos.le
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at hmul
    have heδ : Real.exp (δ / 5) ≤ 1 + δ / 2 := by
      have hq := exp_quad_upper_on_interval (u := δ / 5) (by linarith only [hδ1])
      nlinarith only [hq, hδ0, hδ1]
    exact le_trans h1 (mul_le_mul_of_nonneg_right heδ hs_pos.le)
  have heM_le : Real.exp 1 * (M : ℝ) ≤ Real.exp ((δ / 4) * s) := by
    have hM_le_n : (M : ℝ) ≤ (n : ℝ) := by
      have hnk : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [hk_pos.ne']
      have hk14 : (k : ℝ) ^ (14 / 100 : ℝ) ≤ (k : ℝ) := by
        calc (k : ℝ) ^ (14 / 100 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hk_ge10]) (by norm_num)
          _ = (k : ℝ) := Real.rpow_one _
      have := mul_le_mul_of_nonneg_left hk14 hs_pos.le
      linarith only [hM_ub, hnk, this]
    have h1 : Real.exp 1 * (M : ℝ) ≤ Real.exp (1 + Real.log (n : ℝ)) := by
      rw [Real.exp_add, Real.exp_log hn_pos]
      exact mul_le_mul_of_nonneg_left hM_le_n (Real.exp_pos 1).le
    exact le_trans h1 (Real.exp_le_exp.mpr (by linarith only [hlogn_s]))
  have hstep1 := mul_le_mul_of_nonneg_left (le_trans hfactor (mul_le_mul_of_nonneg_left hprod_le (by positivity)))
    (Nat.cast_nonneg M.factorial)
  have hstep2 : 2 * (Real.exp 1 * (M : ℝ)) * (Real.exp (1 + δ / 5) * s / (M : ℝ)) ^ M
      ≤ 2 * Real.exp ((1 + 3 * δ / 4) * s) := by
    have hmul := mul_le_mul heM_le hmax_pow (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    have hrw : (δ / 4) * s + (1 + δ / 2) * s = (1 + 3 * δ / 4) * s := by ring
    rw [hrw] at hmul
    linarith only [hmul,
      show 2 * (Real.exp 1 * (M : ℝ)) * (Real.exp (1 + δ / 5) * s / (M : ℝ)) ^ M
        = 2 * ((Real.exp 1 * (M : ℝ)) * (Real.exp (1 + δ / 5) * s / (M : ℝ)) ^ M) by ring]
  linarith only [hstep1, hcomb, hstep2]

/-! ### Part 3: Unified Scale-Implication Helper & Generic Engine 1 / Engine 2 Second-Moment Closures -/

set_option maxHeartbeats 800000 in
/-- **Sharp Single-Scale Oriented Region II Sum Bound (`≤ 4 * exp ((1 + δ) * s)`):**
Unified across BOTH Engine 1 and Engine 2 scales! Takes a tame coloring `σ ∈ tameColorings n k t_cap L2_cap`
and sharp scale hypotheses (`|q_M * s - 2 * log k| ≤ min (1/100) (δ/40)`), combining
`card_coloring_of_Hde_le`, `regionII_col_energy_ge`, `regionII_H_off_sum_le`,
`regionII_fixedH_subregion_IIA_sharp_le`, and `regionII_fixedH_subregion_IIB_le`. -/
theorem regionII_oriented_sum_sharp_core {n M k : ℕ} {t_cap L2_cap δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (_hM_lt : M < n.choose 2)
    (hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ))
    (hs_ge : (10 : ℝ) ^ 6 ≤ (n : ℝ) / (k : ℝ))
    (_hk_015 : (10 : ℝ) ^ 8 ≤ (k : ℝ) ^ (15 / 100 : ℝ))
    (hlogk_s : 1000 * Real.log (k : ℝ) ≤ (n : ℝ) / (k : ℝ))
    (hqs_sharp : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)|
      ≤ min (1 / 100 : ℝ) (δ / 40))
    (hqtcap_le : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * t_cap ≤ 2)
    (hqtcap4 : 2 * (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * t_cap
      + (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((max 500 (Nat.ceil (((n : ℝ) / (k : ℝ)) / (Real.log (k : ℝ)) ^ 2)) : ℕ) : ℝ) ≤ 4)
    (htcap_nn : 0 ≤ t_cap)
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / 10000)
    (hpM_sm : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 100000)
    (hq_sharp : 4 * (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) ≤ δ / 40)
    (hqr1_sharp : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))
      * ((max 500 (Nat.ceil (((n : ℝ) / (k : ℝ)) / (Real.log (k : ℝ)) ^ 2)) : ℕ) : ℝ) ≤ min (1 / 1000 : ℝ) (δ / 40))
    (hr1_s : ((max 500 (Nat.ceil (((n : ℝ) / (k : ℝ)) / (Real.log (k : ℝ)) ^ 2)) : ℕ) : ℝ)
      ≤ ((n : ℝ) / (k : ℝ)) / 10000)
    (hr1_ratio : Real.exp 1 * ((n : ℝ) / (k : ℝ))
        / ((max 500 (Nat.ceil (((n : ℝ) / (k : ℝ)) / (Real.log (k : ℝ)) ^ 2)) : ℕ) : ℝ)
        * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (k : ℝ) ^ (-(60 / 100 : ℝ)))
    (hr1_c_crush : (n : ℝ) / (k : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ))
      ≤ (5 / 100 : ℝ) * ((max 500 (Nat.ceil (((n : ℝ) / (k : ℝ)) / (Real.log (k : ℝ)) ^ 2)) : ℕ) : ℝ) * Real.log (k : ℝ))
    (hr1_hoff : Real.exp 1 * ((n : ℝ) / (k : ℝ) + t_cap)
        / ((max 500 (Nat.ceil (((n : ℝ) / (k : ℝ)) / (Real.log (k : ℝ)) ^ 2)) : ℕ) : ℝ)
        * (k : ℝ) ^ (-(29 / 1000 : ℝ)) ≤ (k : ℝ) ^ (-(20 / 1000 : ℝ)))
    (hqy_small : 4000 * (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) * (k : ℝ) ^ (-(86 / 100 : ℝ)) ≤ δ)
    (hlogn_s : Real.log (n : ℝ) + 4 ≤ (δ / 4) * ((n : ℝ) / (k : ℝ)))
    (hL2_def : L2_cap = 2 * (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))))
    (σ : Fin n → Fin k) (hσ : σ ∈ tameColorings n k t_cap L2_cap) :
    ∑ τ ∈ (tameColorings n k t_cap L2_cap).filter (isOptimalOriented (1 / 4 : ℝ) σ),
        gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
          / gnmProb n M (fun G => isProperMap G σ)
      ≤ 4 * Real.exp ((1 + δ) * ((n : ℝ) / (k : ℝ))) := by
  set N := n.choose 2
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set A := tameColorings n k t_cap L2_cap
  set a : Fin k → ℕ := fun i => (colorClassFinset σ i).card
  set r₁ : ℕ := max 500 (Nat.ceil (s / (Real.log (k : ℝ)) ^ 2))
  set s_max : ℕ := Nat.floor (s + t_cap)
  have hqs_close : |q_M * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := le_trans hqs_sharp (min_le_left _ _)
  have hqr1_le : q_M * (r₁ : ℝ) ≤ 1 / 1000 := le_trans hqr1_sharp (min_le_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := by linarith only [hs_ge]
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_big]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hp_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hp_pos hqM_ge_p
  have hqM_sm : q_M ≤ 2 / 100000 := by
    dsimp only [q_M]; have h := le_log_one_sub_quad hp_pos.le (by linarith only [hpM_sm]); nlinarith only [h, hpM_sm, hp_pos]
  have hr1_ge500 : 500 ≤ r₁ := le_max_left _ _
  have hsmax_le : (s_max : ℝ) ≤ s + t_cap := Nat.floor_le (by positivity)
  have hsmax_ge : s / 2 ≤ (s_max : ℝ) := by
    have hfl : s + t_cap - 1 ≤ (s_max : ℝ) := by linarith [Nat.lt_floor_add_one (s + t_cap)]
    linarith only [hfl, htcap_nn, hs_ge]
  have ha_tame : ∀ i : Fin k, |(a i : ℝ) - s| ≤ t_cap := (Finset.mem_filter.mp hσ).2.1
  have ha_l2 : ∑ i : Fin k, ((a i : ℝ) - s) ^ 2 ≤ 2 * (k : ℝ) / q_M := by
    rw [← hL2_def]; exact (Finset.mem_filter.mp hσ).2.2
  have ha_le_smax : ∀ i : Fin k, a i ≤ s_max := fun i =>
    Nat.le_floor (by linarith only [(abs_le.mp (ha_tame i)).2])
  have hF_le_N8 : ∀ τ ∈ A, ((monoEdges τ).card : ℝ) ≤ (N : ℝ) / 8 := fun τ hτ => by
    rw [card_monoEdges τ]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset τ c).card.choose 2 : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := by
      have ha : ∑ c : Fin k, ((colorClassFinset τ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset τ c).card : ℝ) * (s_max : ℝ) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset τ c).card : ℝ) ≤ (s_max : ℝ) := by
          exact_mod_cast Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hτ).2.1 c)).2])
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset τ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset τ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset τ
      rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha; exact ha
    have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by
      have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1000 ≤ k by omega)
      have hs_le : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
      linarith only [hsmax_le, htcap_s, hs_le, hn_pos]
    nlinarith only [h1, hsmax_n, hN_ge, hn_pos]
  have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hM_le_NF : M ≤ N - (monoEdges σ).card := by
    have hR : ((M + (monoEdges σ).card : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast; linarith only [hF_le_N8 σ hσ, hM_N8, hN_pos]
    have hnat : M + (monoEdges σ).card ≤ N := by exact_mod_cast hR
    omega
  have hNF_pos : 1 ≤ N - (monoEdges σ).card := by
    have hR : (1 : ℝ) ≤ (N : ℝ) - ((monoEdges σ).card : ℝ) := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hF_le_N8 σ hσ, hN_ge, hnR]
    have hle : (monoEdges σ).card ≤ N := by omega
    have hcast : ((N - (monoEdges σ).card : ℕ) : ℝ) = (N : ℝ) - ((monoEdges σ).card : ℝ) := Nat.cast_sub hle
    exact_mod_cast (by linarith only [hR, hcast] : (1 : ℝ) ≤ ((N - (monoEdges σ).card : ℕ) : ℝ))
  -- Pointwise conditional properness bound `≤ (∏ k^{-0.029 H_{ij}}) * ∏_j (exp(...) * k^{-0.15 (c_j + H_out_j)})`:
  have hcond_le : ∀ τ ∈ A.filter (isOptimalOriented (1 / 4 : ℝ) σ),
      let H := medMat r₁ σ τ
      let a'' : Fin k → ℕ := fun j => a j - matRowSum H j
      gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
          / gnmProb n M (fun G => isProperMap G σ)
        ≤ (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
            * ∏ j : Fin k,
                (Real.exp (-q_M * (((a'' j - lightOut r₁ σ τ j + matColSum H j + lightIn r₁ σ τ j : ℕ) : ℝ)
                    - ((lightIn r₁ σ τ j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (lightIn r₁ σ τ j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))) := by
    intro τ hτ
    obtain ⟨hτA, hopt⟩ := Finset.mem_filter.mp hτ
    set H := medMat r₁ σ τ
    set a'' : Fin k → ℕ := fun j => a j - matRowSum H j
    have hc1 := gnmProb_cond_isProperMap_le (m := M) σ τ hM_le_NF hNF_pos
    have hbase_le : 1 - (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ) ≤ Real.exp (-q_M) := by
      have h1m_pos : 0 < 1 - p_M := by linarith only [hpM_sm]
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
    have hb_eq : ∀ j : Fin k, (colorClassFinset τ j).card = a'' j - lightOut r₁ σ τ j + matColSum H j + lightIn r₁ σ τ j := fun j => by
      have hrow := row_decomp_med_light r₁ σ τ j
      have hcol := col_decomp_med_light r₁ σ τ j
      dsimp only [a'', a, H] at *; omega
    have hcol_sum_ge :
        ∑ j : Fin k, ((((a'' j - lightOut r₁ σ τ j + matColSum H j + lightIn r₁ σ τ j : ℕ) : ℝ)
            - ((lightIn r₁ σ τ j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (lightIn r₁ σ τ j : ℝ)
            + (165 / 1000 : ℝ) * s * (matColSum H j : ℝ))
        ≤ ∑ j : Fin k, ((((colorClassFinset τ j).card : ℝ) ^ 2 - ∑ i : Fin k, (overlapMatrix σ τ i j : ℝ) ^ 2) / 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hge := regionII_col_energy_ge (r₁ := r₁) hσ hτA hopt (by linarith only [htcap_s, hs_pos]) j
      dsimp only at hge
      have hcast_e : ((lightIn r₁ σ τ j + matColSum H j : ℕ) : ℝ) = (lightIn r₁ σ τ j : ℝ) + (matColSum H j : ℝ) := by push_cast; rfl
      rw [hcast_e, ← hb_eq j]
      simpa only [H, s] using hge
    have hsum_H : ∑ j : Fin k, (matColSum H j : ℝ) = ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) := by
      unfold matColSum; push_cast; exact Finset.sum_comm
    have hsum_Hrow : ∑ j : Fin k, (matRowSum H j : ℝ) = ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) := by
      unfold matRowSum; push_cast; rfl
    have hrhs_exp :
        (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
          * ∏ j : Fin k,
              (Real.exp (-q_M * (((a'' j - lightOut r₁ σ τ j + matColSum H j + lightIn r₁ σ τ j : ℕ) : ℝ)
                  - ((lightIn r₁ σ τ j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (lightIn r₁ σ τ j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))
        = Real.exp (-(329 / 1000 : ℝ) * Real.log (k : ℝ) * (∑ j : Fin k, (matColSum H j : ℝ))
            - q_M * ∑ j : Fin k, (((a'' j - lightOut r₁ σ τ j + matColSum H j + lightIn r₁ σ τ j : ℕ) : ℝ)
                - ((lightIn r₁ σ τ j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (lightIn r₁ σ τ j : ℝ)) := by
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
      have h3 : ∑ j : Fin k, -q_M * (((a'' j - lightOut r₁ σ τ j + matColSum H j + lightIn r₁ σ τ j : ℕ) : ℝ)
            - ((lightIn r₁ σ τ j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (lightIn r₁ σ τ j : ℝ)
          = -q_M * ∑ j : Fin k, (((a'' j - lightOut r₁ σ τ j + matColSum H j + lightIn r₁ σ τ j : ℕ) : ℝ)
            - ((lightIn r₁ σ τ j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (lightIn r₁ σ τ j : ℝ) := by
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
  -- Stratify by `H := medMat r₁ σ τ ∈ Hset`:
  let Hset : Finset (Fin k → Fin k → ℕ) :=
    Fintype.piFinset fun i => Fintype.piFinset fun j =>
      if i = j then {0} else ({0} ∪ Finset.Icc r₁ s_max)
  have hmaps_H : ∀ τ ∈ A.filter (isOptimalOriented (1 / 4 : ℝ) σ), medMat r₁ σ τ ∈ Hset := by
    intro τ _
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
  -- Bound each `H`-fiber by `(∏_{i, j} C(a i, H i j) * k^{-0.029 H_{ij}}) * (2 * exp ((1 + δ) * s))`!
  have hH_fib : ∀ H ∈ Hset,
      ∑ τ ∈ (A.filter (isOptimalOriented (1 / 4 : ℝ) σ)).filter (fun τ => medMat r₁ σ τ = H),
          gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
            / gnmProb n M (fun G => isProperMap G σ)
        ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
            * (2 * Real.exp ((1 + δ) * s)) := by
    intro H hH
    set TH := (A.filter (isOptimalOriented (1 / 4 : ℝ) σ)).filter (fun τ => medMat r₁ σ τ = H)
    by_cases hTH_empty : TH = ∅
    · rw [hTH_empty, Finset.sum_empty]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    · obtain ⟨τ₀, hτ₀⟩ := Finset.ne_empty_iff_nonempty.mp hTH_empty
      have hH_eq₀ : medMat r₁ σ τ₀ = H := (Finset.mem_filter.mp hτ₀).2
      have hH_le : ∀ i : Fin k, matRowSum H i ≤ a i := fun i => by
        rw [← hH_eq₀]; have := row_decomp_med_light r₁ σ τ₀ i; dsimp only [a]; omega
      have hEntry_dich : ∀ i j : Fin k, H i j = 0 ∨ r₁ ≤ H i j := fun i j => by
        have hmem := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hH i) j
        by_cases hij : i = j
        · subst hij; simp at hmem; left; exact hmem
        · simp only [hij, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hmem
          rcases hmem with h0' | hIcc
          · left; exact h0'
          · right; exact hIcc.1
      have hc_dich : ∀ j : Fin k, matColSum H j = 0 ∨ r₁ ≤ matColSum H j := fun j => by
        by_cases h0 : matColSum H j = 0
        · left; exact h0
        · right
          have hex : ∃ i : Fin k, H i j ≠ 0 := by
            by_contra hall; push Not at hall; exact h0 (Finset.sum_eq_zero fun i _ => hall i)
          rcases hex with ⟨i, hi⟩
          exact le_trans ((hEntry_dich i j).resolve_left hi)
            (Finset.single_le_sum (f := fun i => H i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have hH_dich : ∀ i : Fin k, matRowSum H i = 0 ∨ r₁ ≤ matRowSum H i := fun i => by
        by_cases h0 : matRowSum H i = 0
        · left; exact h0
        · right
          have hex : ∃ j : Fin k, H i j ≠ 0 := by
            by_contra hall; push Not at hall; exact h0 (Finset.sum_eq_zero fun j _ => hall j)
          rcases hex with ⟨j, hj⟩
          exact le_trans ((hEntry_dich i j).resolve_left hj)
            (Finset.single_le_sum (f := fun j => H i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      have hmaps_M : ∀ τ ∈ TH, (∑ i : Fin k, lightOut r₁ σ τ i) ∈ Finset.range (n / 4 + 1) := by
        intro τ hτ
        have hopt := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
        have hmov_le : (movedVertices σ τ 1 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := hopt.1
        have hsum_le : ∑ i : Fin k, lightOut r₁ σ τ i ≤ movedVertices σ τ 1 := sum_lightOut_le_movedVertices r₁ σ τ
        have h4le : 4 * (∑ i : Fin k, lightOut r₁ σ τ i) ≤ n := by
          exact_mod_cast (show 4 * ((∑ i : Fin k, lightOut r₁ σ τ i : ℕ) : ℝ) ≤ (n : ℝ) by
            have h1 : ((∑ i : Fin k, lightOut r₁ σ τ i : ℕ) : ℝ) ≤ (movedVertices σ τ 1 : ℝ) := by exact_mod_cast hsum_le
            linarith only [h1, hmov_le])
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_M]
      set a'' : Fin k → ℕ := fun j => a j - matRowSum H j
      let W_de : (Fin k → ℕ) × (Fin k → ℕ) → ℝ := fun de =>
        ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))
      have hM_fib : ∀ M_mov ∈ Finset.range (n / 4 + 1),
          ∑ τ ∈ TH.filter (fun τ => (∑ i : Fin k, lightOut r₁ σ τ i) = M_mov),
              gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
                / gnmProb n M (fun G => isProperMap G σ)
            ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                * ((M_mov.factorial : ℝ)
                    * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                        Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
                          (∑ j : Fin k, de.1 j = M_mov) ∧ (∑ j : Fin k, de.2 j = M_mov) ∧
                          (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                          (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))),
                        W_de de) := by
        intro M_mov _
        set THM := TH.filter (fun τ => (∑ i : Fin k, lightOut r₁ σ τ i) = M_mov)
        set validDE := (Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
          Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
            (∑ j : Fin k, de.1 j = M_mov) ∧ (∑ j : Fin k, de.2 j = M_mov) ∧
            (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
            (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))
        have hmaps_de : ∀ τ ∈ THM, (lightOut r₁ σ τ, lightIn r₁ σ τ) ∈ validDE := by
          intro τ hτ
          obtain ⟨hτTH, hM_eq⟩ := Finset.mem_filter.mp hτ
          obtain ⟨hτT, hH_eq⟩ := Finset.mem_filter.mp hτTH
          obtain ⟨hτA, _⟩ := Finset.mem_filter.mp hτT
          have hb_eq : ∀ j : Fin k, (colorClassFinset τ j).card = a'' j - lightOut r₁ σ τ j + matColSum H j + lightIn r₁ σ τ j := fun j => by
            have hrow := row_decomp_med_light r₁ σ τ j; have hcol := col_decomp_med_light r₁ σ τ j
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
        set fib := THM.filter (fun τ => (lightOut r₁ σ τ, lightIn r₁ σ τ) = de)
        have hfib_sub : fib ⊆ (Finset.univ : Finset (Fin n → Fin k)).filter
            (fun τ => medMat r₁ σ τ = H ∧ lightOut r₁ σ τ = de.1 ∧ lightIn r₁ σ τ = de.2) := by
          intro τ hτ
          obtain ⟨hτTHM, hde_eq⟩ := Finset.mem_filter.mp hτ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hτTHM).1).2,
            congrArg Prod.fst hde_eq, congrArg Prod.snd hde_eq⟩
        have hcard_le : (fib.card : ℝ) * (∏ j : Fin k, ((de.2 j).factorial : ℝ))
            ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                * (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) * (M_mov.factorial : ℝ) := by
          exact_mod_cast le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hfib_sub))
            (card_coloring_of_Hde_le (by omega) σ H de.1 de.2 hdM heM)
        have hfac_pos : (0 : ℝ) < ∏ j : Fin k, ((de.2 j).factorial : ℝ) :=
          Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hcard_div := (le_div_iff₀ hfac_pos).mpr hcard_le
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
          rw [hH_eq, hd_eq, he_eq] at h; exact h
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
                    = W_de de := by
                  dsimp only [W_de]; rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
                  exact Finset.prod_congr rfl fun j _ => by ring
                rw [← hprod1, ← hprod2]; simp only [div_eq_mul_inv]; ring
      refine le_trans (Finset.sum_le_sum hM_fib) ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      rw [Finset.sum_range_succ']
      have hM0_le :
          ((0 : ℕ).factorial : ℝ) * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
                (∑ j : Fin k, de.1 j = 0) ∧ (∑ j : Fin k, de.2 j = 0) ∧
                (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))),
              W_de de ≤ 1 := by
        simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
        have hsub0 : ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
            Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
              (∑ j : Fin k, de.1 j = 0) ∧ (∑ j : Fin k, de.2 j = 0) ∧
              (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
              (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M)))
            ⊆ {((fun _ : Fin k => (0 : ℕ)), (fun _ : Fin k => (0 : ℕ)))} := by
          intro de hde; obtain ⟨_, hd0, he0, _, _⟩ := Finset.mem_filter.mp hde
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
      have hMpos_le : ∀ m ∈ Finset.range (n / 4),
          (((m + 1).factorial : ℝ) * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
                (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))),
              W_de de)
          ≤ 2 * Real.exp ((1 + 3 * δ / 4) * s) := by
        intro m hm
        have hm_le_n4 : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
          have hm1 : m + 1 ≤ n / 4 := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
          have hR : 4 * ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 * (m + 1) ≤ n by omega)
          linarith only [hR]
        rcases le_or_gt ((m + 1 : ℕ) : ℝ) (s * (k : ℝ) ^ (14 / 100 : ℝ)) with hIIA | hIIB
        · have hdrop :
              ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
                  (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                  (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                  (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M)))
              ⊆ (Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                  Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
                    (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                    (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap)) := by
            intro de hde; obtain ⟨h1, h2, h3, h4, _⟩ := Finset.mem_filter.mp hde
            exact Finset.mem_filter.mpr ⟨h1, h2, h3, h4⟩
          have hle_drop := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (f := W_de) hdrop fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            (Nat.cast_nonneg (m + 1).factorial)
          exact le_trans hle_drop (regionII_fixedH_subregion_IIA_sharp_le hδ0 hδ1 hk94 hr1_ge500 (by omega)
            hqM_pos htcap_nn (by linarith only [hs_ge]) hlogk_big hqs_sharp hqtcap_le hqtcap4
            hqr1_sharp hq_sharp htcap_s hr1_s hsmax_le hIIA
            hr1_ratio hr1_c_crush hqy_small hlogn_s a (matRowSum H) (matColSum H)
            (sum_card_colorClassFinset σ) ha_tame ha_l2 ha_le_smax hc_dich hH_dich hH_le)
        · have hk_015' : (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ 1 / 1000 := by
            rw [Real.rpow_neg hk_pos.le, inv_eq_one_div]
            refine one_div_le_one_div_of_le (by norm_num) ?_
            rw [Real.rpow_def_of_pos hk_pos]
            have h1 : (1000 : ℝ) ≤ Real.log (k : ℝ) * (15 / 1000 : ℝ) + 1 := by linarith only [hlogk_big]
            exact le_trans h1 (Real.add_one_le_exp _)
          have hB := regionII_fixedH_subregion_IIB_le hk94 hkn hr1_ge500 hqM_pos (by linarith only [hqM_sm]) htcap_nn
            hs_ge hk_015' hlogk_big (by linarith only [hlogk_s]) hqs_close (by linarith only [hqtcap_le]) hqr1_le htcap_s hr1_s
            hsmax_le (by push_cast; linarith [Nat.lt_floor_add_one (s + t_cap), htcap_nn]) hIIB hm_le_n4 a (matRowSum H) (matColSum H) (sum_card_colorClassFinset σ)
            ha_tame ha_l2 ha_le_smax hH_le
          have h1n_le : 1 / (n : ℝ) ≤ 2 * Real.exp ((1 + 3 * δ / 4) * s) := by
            have h1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge1
            have h2 : 1 ≤ Real.exp ((1 + 3 * δ / 4) * s) := Real.one_le_exp (by positivity)
            linarith only [h1, h2]
          exact le_trans hB h1n_le
      have hsum_pos : ∑ m ∈ Finset.range (n / 4),
          (((m + 1).factorial : ℝ) * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
                (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap) ∧
                (∑ j : Fin k, ((((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s) ^ 2) ≤ 2 * (k : ℝ) / q_M))),
              W_de de)
          ≤ (n : ℝ) * (2 * Real.exp ((1 + 3 * δ / 4) * s)) := by
        calc
          _ ≤ ∑ _m ∈ Finset.range (n / 4), (2 * Real.exp ((1 + 3 * δ / 4) * s)) := Finset.sum_le_sum hMpos_le
          _ = ((n / 4 : ℕ) : ℝ) * (2 * Real.exp ((1 + 3 * δ / 4) * s)) := by simp
          _ ≤ (n : ℝ) * (2 * Real.exp ((1 + 3 * δ / 4) * s)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self n 4) (by positivity)
      have hn1_le : (n : ℝ) + 1 ≤ Real.exp ((δ / 4) * s) := by
        have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith only [hn_ge1]
        have h2 : 2 * (n : ℝ) ≤ Real.exp (Real.log (n : ℝ) + 4) := by
          rw [Real.exp_add, Real.exp_log hn_pos]
          have h2e4 : (2 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
          nlinarith only [h2e4, hn_pos]
        exact le_trans h1 (le_trans h2 (Real.exp_le_exp.mpr hlogn_s))
      have hexp1 : 1 ≤ 2 * Real.exp ((1 + 3 * δ / 4) * s) := by
        have : 1 ≤ Real.exp ((1 + 3 * δ / 4) * s) := Real.one_le_exp (by positivity); linarith only [this]
      have h1 : 1 + (n : ℝ) * (2 * Real.exp ((1 + 3 * δ / 4) * s))
          ≤ ((n : ℝ) + 1) * (2 * Real.exp ((1 + 3 * δ / 4) * s)) := by nlinarith only [hexp1, hn_pos]
      have h2 := mul_le_mul_of_nonneg_right hn1_le (show 0 ≤ 2 * Real.exp ((1 + 3 * δ / 4) * s) by positivity)
      have h3 : Real.exp ((δ / 4) * s) * (2 * Real.exp ((1 + 3 * δ / 4) * s)) = 2 * Real.exp ((1 + δ) * s) := by
        rw [mul_comm _ (2 * _), mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith only [hM0_le, hsum_pos, h1, h2, h3]
  -- Sum over `H ∈ Hset` via `regionII_H_off_sum_le` (`≤ 2`)!
  have hk_big : (4 : ℝ) ≤ (k : ℝ) ^ (2 / 100 : ℝ) := by
    have h1 : (4 : ℝ) ≤ ((10 : ℝ) ^ 94) ^ (2 / 100 : ℝ) := by
      have : (4 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) := by norm_num
      exact le_trans this (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (1 : ℝ) ≤ 94 * (2 / 100) by norm_num))
        (by rw [Real.rpow_mul (by norm_num), show (10 : ℝ) ^ (94 : ℝ) = (10 : ℝ) ^ (94 : ℕ) from Real.rpow_natCast 10 94]))
    exact le_trans h1 (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega)) (by norm_num))
  have hbase_H : Real.exp 1 * (s_max : ℝ) / (r₁ : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ)) ≤ (k : ℝ) ^ (-(2 / 100 : ℝ)) := by
    have h1 : Real.exp 1 * (s_max : ℝ) / (r₁ : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ))
        ≤ Real.exp 1 * (s + t_cap) / (r₁ : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsmax_le (Real.exp_pos 1).le) (by positivity)) (by positivity)
    exact le_trans h1 (by simpa only [show -(20 / 1000 : ℝ) = -(2 / 100 : ℝ) by norm_num] using hr1_hoff)
  have hH_sum := regionII_H_off_sum_le (k := k) (r₁ := r₁) (s_max := s_max) (by omega) hr1_ge500 a ha_le_smax hbase_H hk_big
  dsimp only at hH_sum
  calc
    ∑ H ∈ Hset, ∑ τ ∈ (A.filter (isOptimalOriented (1 / 4 : ℝ) σ)).filter (fun τ => medMat r₁ σ τ = H),
        gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ) / gnmProb n M (fun G => isProperMap G σ)
        ≤ ∑ H ∈ Hset, (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
            * (2 * Real.exp ((1 + δ) * s)) := Finset.sum_le_sum hH_fib
    _ = (∑ H ∈ Hset, ∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
          * (2 * Real.exp ((1 + δ) * s)) := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * (2 * Real.exp ((1 + δ) * s)) := mul_le_mul_of_nonneg_right hH_sum (by positivity)
    _ = 4 * Real.exp ((1 + δ) * s) := by ring

/-! ### Part 4: Generic Engine 1 Region-I Single-Scale Closure (`≤ 1 + 1 / log n`) -/

set_option maxHeartbeats 800000 in
/-- **Generic Single-Scale Engine 1 Region-I Bound (`≤ 1 + 1 / log n`):**
Applies `engine1_dp_single` + `hypergeom_poisson_mgf_cancellation_sharp` to ANY profile-invariant
subset `A ⊆ tameColorings n k t_cap L2_cap` on the Engine 1 scale! -/
theorem generic_engine1_regionI_single {n M k : ℕ} {t_cap L2_cap : ℝ}
    (A : Finset (Fin n → Fin k))
    (hA_sub : A ⊆ tameColorings n k t_cap L2_cap)
    (hprof_inv : ∀ σ τ : Fin n → Fin k,
      (∀ c : Fin k, (colorClassFinset σ c).card = (colorClassFinset τ c).card) → (σ ∈ A ↔ τ ∈ A))
    (hEpos : 0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)))
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hqs_close : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (htcap_nn : 0 ≤ t_cap) (htcap_ge1 : 1 ≤ t_cap)
    (htcap_sq : t_cap ^ 2 ≤ 2 * ((n : ℝ) / (k : ℝ)))
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / (Real.log (n : ℝ)) ^ 3) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let ρ_D : ℕ := engine1Cutoff n (Nat.floor (s + t_cap))
    gnmSecondMomentRegion (n := n) (m := M) A (isRegionI ρ_D) ≤ 1 + 1 / Real.log (n : ℝ) := by
  intro s ρ_D
  set N : ℕ := n.choose 2
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s_max : ℕ := Nat.floor (s + t_cap)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_le, hlogn]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hn14_sm : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
  have hpM_sm : p_M ≤ 1 / 50000 := by linarith only [hpM_hi, hn14_sm]
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have ht_s10 : t_cap ≤ (1 / 10 : ℝ) * s := by
    have hlog2 : (100 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
    have hlog3 : (10 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn, hlog2]
    have h1' := (le_div_iff₀ (pow_pos hlogn_pos 3)).mp htcap_s
    nlinarith only [h1', hlog3, htcap_nn]
  have hs_max_lo : s ≤ (s_max : ℝ) := by
    have hfl : s + t_cap - 1 ≤ (s_max : ℝ) := by linarith [Nat.lt_floor_add_one (s + t_cap)]
    linarith only [hfl, htcap_ge1]
  have hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * s :=
    le_trans (Nat.floor_le (by positivity)) (by linarith only [ht_s10])
  have hsmax_pos : (0 : ℝ) < (s_max : ℝ) := lt_of_lt_of_le hs_pos hs_max_lo
  have hs_max_le_n23 : (s_max : ℝ) ≤ 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
    have hps_ub : p_M * s ≤ 3 * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hqM_ge_p hs_pos.le
      linarith only [h1, (abs_le.mp hqs_close).2, hlogk_le, hlogn]
    have hs_ub : s ≤ 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hpM_lo hs_pos.le
      have h1 : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * s ≤ 3 * Real.log (n : ℝ) :=
        le_trans hmul hps_ub
      rw [le_div_iff₀ hlogn_pos]
      have hpow : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).le
      have hrew : (n : ℝ) ^ (2 / 3 : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * s)
          = (1 / 2 : ℝ) * Real.log (n : ℝ) * (s * Real.log (n : ℝ)) := by
        calc _ = ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) * ((1 / 2 : ℝ) * Real.log (n : ℝ) * (s * Real.log (n : ℝ))) := by ring
          _ = (1 / 2 : ℝ) * Real.log (n : ℝ) * (s * Real.log (n : ℝ)) := by rw [hpow, one_mul]
      rw [hrew] at h2
      nlinarith only [h2, hlogn_pos]
    have hmul := mul_le_mul_of_nonneg_left hs_ub (by norm_num : (0 : ℝ) ≤ 11 / 10)
    linarith only [hs_max_hi, hmul, show (11 / 10 : ℝ) * (6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ))
        = (66 / 10 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring,
      show 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 10 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring,
      show (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) by positivity]
  have hF_le : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := fun σ hσ => by
    rw [card_monoEdges σ]; push_cast
    have ha : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset σ c).card : ℝ) ≤ (s_max : ℝ) := by
        exact_mod_cast Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp (hA_sub hσ)).2.1 c)).2])
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha; exact ha
  have hF_N16 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 16 := fun σ hσ => by
    have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1000 ≤ k by omega)
    have hs_le : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
    have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by linarith only [hs_max_hi, hs_le, hn_pos]
    nlinarith only [hF_le σ hσ, hsmax_n, hN_ge, hn_pos]
  have hM_N16 : (M : ℝ) ≤ (N : ℝ) / 16 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hF_sum : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ N := fun σ hσ τ hτ => by
    exact_mod_cast (show (((monoEdges σ).card + (monoEdges τ).card : ℕ) : ℝ) ≤ (N : ℝ) by
      push_cast; linarith only [hF_N16 σ hσ, hF_N16 τ hτ, hN_pos])
  have hmA : ∀ σ ∈ A, M ≤ N - (monoEdges σ).card := fun σ hσ => by
    have hnat : (monoEdges σ).card + M ≤ N := by
      exact_mod_cast (show (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (N : ℝ) by
        push_cast; linarith only [hF_N16 σ hσ, hM_N16, hN_pos])
    omega
  refine gnm_secondMomentRegion_le_of_profile_avg A (isRegionI ρ_D) hM_lt.le hprof_inv hF_sum hmA hEpos ?_
  intro σ hσ τ₀ hτ₀
  set b : Fin k → ℕ := fun c => (colorClassFinset τ₀ c).card
  have hτ₀_mem : τ₀ ∈ mapsWithProfile (n := n) b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  dsimp only
  rw [avg_mapsWithProfile_eq_avg_perm b τ₀ hτ₀_mem]
  set F₁ : ℕ := (monoEdges σ).card
  set F₂ : ℕ := (monoEdges τ₀).card
  have hF4_N : 4 * (F₁ + F₂) ≤ N := by
    exact_mod_cast (show ((4 * (F₁ + F₂) : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_N16 σ hσ, hF_N16 τ₀ hτ₀, hN_pos])
  have hM2_N : 2 * M ≤ N := by
    exact_mod_cast (show ((2 * M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hM_N16, hN_pos])
  set M0 : ℕ := N - F₁ - F₂ + 0 + 1
  set θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ))
  have hperm_le :
      (∑ π : Equiv.Perm (Fin n),
          if isRegionI ρ_D σ (fun v => τ₀ (π v)) then
            gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G (fun v => τ₀ (π v)))
              / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G (fun v => τ₀ (π v))))
          else 0) / (n.factorial : ℝ)
        ≤ hypergeomOverlapRatio N M F₁ F₂ 0
            * ((∑ π : Equiv.Perm (Fin n),
                if isRegionI ρ_D σ (fun v => τ₀ (π v)) then Real.exp (θ * (overlapBadEdges σ (fun v => τ₀ (π v)) : ℝ)) else 0)
              / (n.factorial : ℝ)) := by
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => ?_) (Nat.cast_nonneg _)
    split_ifs with hreg
    · have hFτ_eq : (monoEdges (fun v => τ₀ (π v))).card = F₂ := by
        dsimp only [F₂]; rw [card_monoEdges, card_monoEdges]
        refine Finset.sum_congr rfl fun j _ => congrArg (fun x : ℕ => x.choose 2) ?_
        refine Finset.card_bij (fun v _ => π v) ?_ ?_ ?_
        · intro v hv; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
        · intro u _ v _ h; exact π.injective h
        · intro w hw; refine ⟨π.symm w, ?_, π.apply_symm_apply w⟩
          simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; simpa using hw
      have htan := gnm_pair_ratio_le_tangent_envelope (n := n) (m := M) σ (fun v => τ₀ (π v))
        (by rw [hFτ_eq]; omega) (by rw [hFτ_eq]; omega) 0
      dsimp only at htan; rw [hFτ_eq] at htan
      dsimp only [N, F₁, M0, θ]
      simpa only [Nat.cast_zero, sub_zero, mul_comm _ (Real.log _)] using htan
    · simp only [mul_zero, le_rfl]
  have hM0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M0 : ℝ) := by
    have hR : 3 * (N : ℝ) ≤ 4 * (M0 : ℝ) := by exact_mod_cast (show 3 * N ≤ 4 * M0 by dsimp only [M0]; omega)
    linarith only [hR]
  have hM0_le : (M0 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show M0 ≤ N + 1 by dsimp only [M0]; omega)
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by linarith only [hM0_ge, hN_pos]
  have hM0m_pos : (0 : ℝ) < ((M0 - M : ℕ) : ℝ) := by exact_mod_cast (show 0 < M0 - M by dsimp only [M0]; omega)
  have hθ_eq : θ = -Real.log (1 - (M : ℝ) / (M0 : ℝ)) := by
    dsimp only [θ]
    have hrew : 1 - (M : ℝ) / (M0 : ℝ) = ((M0 - M : ℕ) : ℝ) / (M0 : ℝ) := by
      rw [Nat.cast_sub (by dsimp only [M0]; omega)]; field_simp [hM0_pos.ne']
    rw [hrew, Real.log_div hM0m_pos.ne' hM0_pos.ne', Real.log_div hM0_pos.ne' hM0m_pos.ne']; ring
  have hMM0_le : (M : ℝ) / (M0 : ℝ) ≤ (4 / 3 : ℝ) * p_M := by
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (3 / 4 : ℝ) * (N : ℝ)) hM0_ge
    linarith only [h1, show (M : ℝ) / ((3 / 4 : ℝ) * (N : ℝ)) = (4 / 3 : ℝ) * p_M by dsimp only [p_M]; ring]
  have hMM0_ge : (1 / 2 : ℝ) * p_M ≤ (M : ℝ) / (M0 : ℝ) := by
    have h1n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) hM0_pos (show (M0 : ℝ) ≤ 2 * (N : ℝ) by linarith only [hM0_le, hN_ge, h1n2])
    linarith only [h1, show (M : ℝ) / (2 * (N : ℝ)) = (1 / 2 : ℝ) * p_M by dsimp only [p_M]; ring]
  have hθ_lo : (1 / 2 : ℝ) * p_M ≤ θ := by
    rw [hθ_eq]; linarith only [log_one_sub_le (show (M : ℝ) / (M0 : ℝ) < 1 by linarith only [hMM0_le, hpM_sm]), hMM0_ge]
  have hθ_hi : θ ≤ 2 * p_M := by
    rw [hθ_eq]
    have hMM0_nn : 0 ≤ (M : ℝ) / (M0 : ℝ) := by positivity
    have h1 := le_log_one_sub_quad hMM0_nn (by linarith only [hMM0_le, hpM_sm])
    nlinarith only [h1, hMM0_le, hMM0_nn, hpM_sm, hpM_pos]
  have hσ_hi : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max := fun i =>
    Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp (hA_sub hσ)).2.1 i)).2])
  have hτ_hi : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max := fun j =>
    Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp (hA_sub hτ₀)).2.1 j)).2])
  have hdef_0 : ∑ i : Fin k, max (0 : ℝ) ((s_max : ℝ) - 2 * t_cap - ((colorClassFinset σ i).card : ℝ)) ≤ ((n - n : ℕ) : ℝ) := by
    rw [Nat.sub_self, Nat.cast_zero]
    refine le_of_eq (Finset.sum_eq_zero fun i _ => max_eq_left ?_)
    have h1 : (s_max : ℝ) ≤ s + t_cap := Nat.floor_le (by positivity)
    have h2 : s - t_cap ≤ ((colorClassFinset σ i).card : ℝ) := by linarith only [(abs_le.mp ((Finset.mem_filter.mp (hA_sub hσ)).2.1 i)).1]
    linarith only [h1, h2]
  have hktop_0 : (((Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ i).card < s_max)).card : ℝ)
      * ((s_max : ℝ) / 2) ≤ ((n - n : ℕ) : ℝ) := by
    have hempty : (Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ i).card < s_max) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _
      have h1 : (9 / 10 : ℝ) * s ≤ ((colorClassFinset σ i).card : ℝ) := by
        linarith only [(abs_le.mp ((Finset.mem_filter.mp (hA_sub hσ)).2.1 i)).1, ht_s10]
      have hnat : s_max ≤ 4 * (colorClassFinset σ i).card := by
        exact_mod_cast (show (s_max : ℝ) ≤ 4 * ((colorClassFinset σ i).card : ℝ) by linarith only [h1, hs_max_hi, hs_pos])
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul, Nat.sub_self, Nat.cast_zero]
  have hdp := engine1_dp_single (n := n) (n' := n) (k := k) (s_max := s_max) (t := θ) (t_cap := t_cap)
    hn (Nat.div_le_self n 2) le_rfl hk94 hkn hlogn hn001 hlog2_le hk_lo hk_hi
    (by linarith only [hθ_lo, hpM_lo]) (by linarith only [hθ_hi, hpM_hi, Real.rpow_pos_of_pos hn_pos (-(14 / 100 : ℝ))])
    (by
      have hq_101 : q_M ≤ (101 / 100 : ℝ) * p_M := by
        dsimp only [q_M]; have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm]); nlinarith only [h1, hpM_pos, hpM_sm]
      have h1 : (49 / 100 : ℝ) * q_M ≤ θ := by nlinarith only [hθ_lo, hq_101, hpM_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
      have hqs_ge : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1, hlogk_ge, hlogn]
      linarith only [h2, hqs_ge, hlogn_pos])
    (by
      have h1 := mul_le_mul_of_nonneg_right (le_trans hθ_hi (show 2 * p_M ≤ 2 * q_M by linarith only [hqM_ge_p])) hs_pos.le
      linarith only [h1, (abs_le.mp hqs_close).2, hlogk_le, hlogn])
    hs_max_lo hs_max_hi htcap_nn htcap_sq σ τ₀ hσ_hi hτ_hi hdef_0 hktop_0
  dsimp only at hdp; rw [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero] at hdp
  have hcancel := hypergeom_poisson_mgf_cancellation_sharp (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := 0)
    (by exact_mod_cast (show 0 < N by exact_mod_cast hN_pos)) hF4_N hM2_N (Nat.zero_le _) (Nat.zero_le _) (by rw [Nat.cast_zero]; positivity)
  dsimp only at hcancel
  have hR_pos : 0 < hypergeomOverlapRatio N M F₁ F₂ 0 := by
    unfold hypergeomOverlapRatio
    have h1 : 0 < ((N - F₁ - F₂ + 0).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : 0 < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : 0 < ((N - F₁).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4 : 0 < ((N - F₂).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  have hcomb : hypergeomOverlapRatio N M F₁ F₂ 0
      * Real.exp ((Real.exp θ - 1) * ((F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)) + (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)))
      ≤ Real.exp (1 / (2 * Real.log (n : ℝ))) := by
    rw [← Real.exp_log hR_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    set lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
    have hlam_le : lam ≤ (s_max : ℝ) ^ 2 := by
      dsimp only [lam]; rw [div_le_iff₀ hN_pos]
      have h1 := mul_le_mul (hF_le σ hσ) (hF_le τ₀ hτ₀) (Nat.cast_nonneg _) (by positivity)
      nlinarith only [h1, hN_ge, sq_nonneg (s_max : ℝ)]
    have hF12_div : ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hF_le σ hσ, hF_le τ₀ hτ₀, hN_ge, hsmax_pos, hn_pos]
    have hM_div_Nm : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 2 * p_M := by
      have hNM : (N : ℝ) / 2 ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N16, hN_pos]
      have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (N : ℝ) / 2) hNM
      linarith only [h1, show (M : ℝ) / ((N : ℝ) / 2) = 2 * p_M by dsimp only [p_M]; ring]
    have hps_le : p_M * (s_max : ℝ) ≤ 4 * Real.log (n : ℝ) := by
      have h1 := mul_le_mul hqM_ge_p hs_max_hi hsmax_pos.le hqM_pos.le
      linarith only [h1, (abs_le.mp hqs_close).2, hlogk_le, hlogn]
    have herr1 : 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
          * (((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ))
        ≤ 1 / (8 * Real.log (n : ℝ)) := by
      have hsum_div : ((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) + p_M := by
        have : ((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ) = ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) + p_M := by dsimp only [p_M]; ring
        linarith only [this, hF12_div]
      have hpartA : 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ))
          ≤ 1 / (16 * Real.log (n : ℝ)) := by
        have hrew : 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ))
            = 1280 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) ^ 3 / (n : ℝ) ^ 2) := by ring
        rw [hrew]
        have hs3 : (s_max : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 1000 / (Real.log (n : ℝ)) ^ 3 := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_max_le_n23 3
          have h2 : (10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) ^ 3 = 1000 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by
            rw [div_pow, mul_pow, show (10 : ℝ) ^ 3 = 1000 by norm_num,
              show ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
          rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
          linarith only [h1, h2, show 1000 / (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ 2 = 1000 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 by ring]
        have hmul := mul_le_mul (show 1280 * (p_M * (s_max : ℝ)) ≤ 5120 * Real.log (n : ℝ) by linarith only [hps_le])
          hs3 (by positivity) (by positivity)
        have hcan : 5120 * Real.log (n : ℝ) * (1000 / (Real.log (n : ℝ)) ^ 3) = 5120000 / (Real.log (n : ℝ)) ^ 2 := by
          field_simp [hlogn_pos.ne']; ring
        have hdiv_le : 5120000 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / (16 * Real.log (n : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by positivity)]; nlinarith only [hlogn]
        linarith only [hmul, hcan, hdiv_le]
      have hpartB : 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * p_M
          ≤ 1 / (16 * Real.log (n : ℝ)) := by
        have hrew : 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * p_M
            = 320 * (p_M * (s_max : ℝ)) ^ 2 * ((s_max : ℝ) / (n : ℝ)) := by ring
        rw [hrew]
        have hps2 : (p_M * (s_max : ℝ)) ^ 2 ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hps_le 2; linarith only [this]
        have hsdiv : (s_max : ℝ) / (n : ℝ) ≤ 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
          rw [div_le_iff₀ hn_pos]
          have hsp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
          rw [show 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) * (n : ℝ)
              = 10 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) / Real.log (n : ℝ) by ring, hsp]
          exact hs_max_le_n23
        have hmul := mul_le_mul (show 320 * (p_M * (s_max : ℝ)) ^ 2 ≤ 5120 * (Real.log (n : ℝ)) ^ 2 by linarith only [hps2])
          hsdiv (by positivity) (by positivity)
        have hcan : 5120 * (Real.log (n : ℝ)) ^ 2 * (10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
            = 51200 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by field_simp [hlogn_pos.ne']; ring
        have hsmall : 51200 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) ≤ 1 / (16 * Real.log (n : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hl2 := mul_le_mul_of_nonneg_right hlog2_le (Real.rpow_pos_of_pos hn_pos (-(1 / 3 : ℝ))).le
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
          rw [hsp] at hl2
          linarith only [hl2, hinv,
            show 51200 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) * (16 * Real.log (n : ℝ))
                = 819200 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) by ring]
        linarith only [hmul, hcan, hsmall]
      have hcomb_e1 : 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
            * (((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ))
          ≤ 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ) + p_M) := by
        have h1 := mul_le_mul (show 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) ≤ 80 * p_M by linarith only [hM_div_Nm])
          hlam_le (by dsimp only [lam]; positivity) (by positivity)
        have h2 := mul_le_mul h1 hF12_div (by positivity) (by positivity)
        exact mul_le_mul h2 hsum_div (by positivity) (by positivity)
      linarith only [hcomb_e1, hpartA, hpartB,
        show 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ) + p_M)
            = 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ))
              + 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * p_M by ring,
        show 1 / (16 * Real.log (n : ℝ)) + 1 / (16 * Real.log (n : ℝ)) = 1 / (8 * Real.log (n : ℝ)) by ring]
    have herr2 : 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((0 : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ))
        ≤ 1 / (8 * Real.log (n : ℝ)) := by
      simp only [Nat.cast_zero, zero_div, zero_add]
      have h1 : 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (1 / (N : ℝ)) ≤ 8 * p_M * (s_max : ℝ) ^ 2 / (N : ℝ) := by
        have ha := mul_le_mul (show 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) ≤ 8 * p_M by linarith only [hM_div_Nm])
          hlam_le (by dsimp only [lam]; positivity) (by positivity)
        have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 / (N : ℝ) by positivity)
        linarith only [hb, show 8 * p_M * (s_max : ℝ) ^ 2 * (1 / (N : ℝ)) = 8 * p_M * (s_max : ℝ) ^ 2 / (N : ℝ) by ring]
      have h2 : 8 * p_M * (s_max : ℝ) ^ 2 / (N : ℝ) ≤ 1 / (8 * Real.log (n : ℝ)) := by
        rw [div_le_div_iff₀ hN_pos (by positivity)]
        have hs_le : (s_max : ℝ) ≤ (n : ℝ) := by
          have h10 : 10 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn]
          have h23 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
            calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
              _ = (n : ℝ) := Real.rpow_one _
          nlinarith only [hs_max_le_n23, h10, h23, Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ),
            show 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = (10 / Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) by ring]
        have hmul : 64 * (p_M * (s_max : ℝ)) * Real.log (n : ℝ) * (s_max : ℝ) ≤ 256 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) := by
          have ha : 64 * (p_M * (s_max : ℝ)) * Real.log (n : ℝ) ≤ 256 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hps_le, hlogn_pos]
          exact mul_le_mul ha hs_le (Nat.cast_nonneg _) (by positivity)
        have hlog2_n : 256 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / 4 := by
          have hsp : (n : ℝ) = (n : ℝ) ^ (999 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          have h999 : (1024 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
            le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          nlinarith only [hlog2_le, hsp, h999, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
        have hrew : 8 * p_M * (s_max : ℝ) ^ 2 * (8 * Real.log (n : ℝ)) = 64 * (p_M * (s_max : ℝ)) * Real.log (n : ℝ) * (s_max : ℝ) := by ring
        nlinarith only [hmul, hlog2_n, hN_ge, hrew, hn_pos]
      exact le_trans h1 h2
    have h18_log : (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / (4 * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hlog_rpow (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) by positivity)
      have hsp : (n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(49 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h49 : (n : ℝ) ^ (-(49 / 1000 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
        exact Real.one_le_rpow hn_ge1 (by norm_num)
      linarith only [h1, hsp, h49,
        show (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) * (4 * Real.log (n : ℝ)) = (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) * Real.log (n : ℝ) by ring,
        show (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ)) by ring]
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hcancel
    linarith only [hcancel, herr1, herr2, h18_log,
      show 1 / (8 * Real.log (n : ℝ)) + 1 / (8 * Real.log (n : ℝ)) + 1 / (4 * Real.log (n : ℝ)) = 1 / (2 * Real.log (n : ℝ)) by ring]
  have hexp_log : Real.exp (1 / (2 * Real.log (n : ℝ))) ≤ 1 + 1 / Real.log (n : ℝ) := by
    have hu : 1 / (2 * Real.log (n : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlogn]
    have hq := exp_quad_upper_on_interval (u := 1 / (2 * Real.log (n : ℝ))) (by linarith only [hu])
    have hsq : 2 * (1 / (2 * Real.log (n : ℝ))) ^ 2 ≤ 1 / (2 * Real.log (n : ℝ)) := by
      have h1 : 1 / (2 * Real.log (n : ℝ)) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlogn]
      nlinarith only [h1, div_pos zero_lt_one (show 0 < 2 * Real.log (n : ℝ) by positivity)]
    linarith only [hq, hsq, show 1 / (2 * Real.log (n : ℝ)) + 1 / (2 * Real.log (n : ℝ)) = 1 / Real.log (n : ℝ) by ring]
  exact le_trans hperm_le (le_trans (mul_le_mul_of_nonneg_left hdp hR_pos.le) (le_trans hcomb hexp_log))

/-! ### Part 5: Unified Full-Range Generic Second-Moment Theorems (Coarse & Sharp) -/

set_option maxHeartbeats 1400000 in
/-- **UNIFIED GENERIC SUBSET SECOND-MOMENT CLOSURE (FULL RANGE, SHARP REGION II):**
For ANY `ε ∈ (0, 2)`, ANY `δ ∈ (0, 1]`, ANY `n, M, k` with `(1/2) n^{-2/3} (log n)^2 ≤ p_M ≤ (2 - ε/2) / log n`
and `|q_M * (n / k) - 2 * log k| ≤ min (1/100) (δ/40)`, and ANY tame family
`A = tameColorings n k t_A L2_A ⊆ tameColorings n k t_cap L2_cap` (`0 ≤ t_A ≤ t_cap`) with
`1 ≤ E_{G(n, M)}[Y_A] / k!` (covering BOTH `tameColorings n k t_cap L2_cap` AND `equitableColorings n k`!),
we have unconditionally:
`E_{G(n, M)}[Y_A²] / E_{G(n, M)}[Y_A]² ≤ 1 + 2 / log n + (k! / E_{G(n, M)}[Y_A]) * 4 * exp ((1 + δ) * (n / k))`! -/
theorem generic_subset_second_moment_unified_sharp {ε δ : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {n M k : ℕ} {t_A L2_A : ℝ}
    (hn : 10000 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) (max ((10 : ℝ) ^ 12 / ε ^ 2) ((10 : ℝ) ^ 6 / δ)) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hqs_sharp : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)|
      ≤ min (1 / 100 : ℝ) (δ / 40))
    (htA_nn : 0 ≤ t_A)
    (htA_le : t_A ≤ Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))))
    (hA_sub : tameColorings n k t_A L2_A ⊆ tameColorings n k
      (Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))))
      (2 * (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))))
    (hEZ_ge1 : 1 ≤ gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_A L2_A) G : ℝ)) / (k.factorial : ℝ)) :
    let A := tameColorings n k t_A L2_A
    0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) ∧
    gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
      / (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
      ≤ 1 + 2 / Real.log (n : ℝ)
        + ((k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)))
          * (4 * Real.exp ((1 + δ) * ((n : ℝ) / (k : ℝ)))) := by
  intro A
  set N : ℕ := n.choose 2
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
  set L2_cap : ℝ := 2 * (k : ℝ) / q_M
  have hqs_close : |q_M * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := le_trans hqs_sharp (min_le_left _ _)
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlogn_ε : max ((10 : ℝ) ^ 10) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    max_le (by linarith only [hlogn12]) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogn))
  have hlogn_δ : (10 : ℝ) ^ 6 / δ ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hlog_rpow1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn12]
  have hlog_rpow4 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ) :=
    le_trans hlog_rpow1 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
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
  have hqM_le_p2 : q_M ≤ p_M + p_M ^ 2 := by
    dsimp only [q_M]; linarith only [le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])]
  have hqM_le_3log : q_M ≤ 3 / Real.log (n : ℝ) := by
    have h1 : p_M ^ 2 ≤ p_M / 2 := by nlinarith only [hpM_pos, hpM_sm]
    linarith only [hqM_le_p2, h1, hpM_2, show (3 / 2 : ℝ) * (2 / Real.log (n : ℝ)) = 3 / Real.log (n : ℝ) by ring]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hEpos : 0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) := by
    have h1 := (le_div_iff₀ hfac_pos).mp hEZ_ge1; linarith only [h1, hfac_pos]
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  -- Universal lower bound `n^{1/3} ≤ k` and `10^94 + 1 ≤ k`!
  have hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
    have h1 : q_M * s ≤ 3 * Real.log (n : ℝ) := by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn12]
    have h2 : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) / (k : ℝ)) ≤ 3 * Real.log (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_trans hpM_lo hqM_ge_p) hs_pos.le) h1
    have h3 : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ 3 * Real.log (n : ℝ) * (k : ℝ) := by
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have hmul := mul_le_mul_of_nonneg_right h2 hk_pos.le
      have hrew : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) / (k : ℝ)) * (k : ℝ)
          = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
        field_simp [hk_pos.ne']
      rw [hrew, hsp] at hmul; exact hmul
    have h4 : 6 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (Real.log (n : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) :=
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
  have hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge3, hlogn12]
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_big]
  have hs_lo_log2 : (1 / 5 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have hqs_ge : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12]
    have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hqM_le_3log hs_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hlogn_pos.le
    have hrew : Real.log (n : ℝ) * (3 / Real.log (n : ℝ) * s) = 3 * s := by field_simp [hlogn_pos.ne']
    nlinarith only [h2, hrew]
  have hs_ge : (10 : ℝ) ^ 6 ≤ s := by nlinarith only [hs_lo_log2, hlogn12]
  have hlogk_s : 1000 * Real.log (k : ℝ) ≤ s := by nlinarith only [hs_lo_log2, hlogk_le, hlogn12]
  have hk_015 : (10 : ℝ) ^ 8 ≤ (k : ℝ) ^ (15 / 100 : ℝ) := by
    have h1 : (n : ℝ) ^ (5 / 100 : ℝ) ≤ (k : ℝ) ^ (15 / 100 : ℝ) := by
      have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (15 / 100 : ℝ) = (n : ℝ) ^ (5 / 100 : ℝ) := by
        rw [← Real.rpow_mul hn_pos.le]; norm_num
      rw [← hrw]; exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le hk_lo (by norm_num)
    have h2 := pow_le_pow_left₀ (by positivity) hn001 2
    have h3 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have h4 : (10 : ℝ) ^ 8 ≤ ((10 : ℝ) ^ 6) ^ (2 : ℕ) := by norm_num
    linarith only [h1, h2, h3, h4, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 5 / 100 by norm_num)]
  have htcap_nn : 0 ≤ t_cap := Real.sqrt_nonneg _
  have htcap_sq_eq : t_cap ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_M :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) hlogk_pos.le) hqM_pos.le)
  have htcap_sq_lo : (9 / 10 : ℝ) * s ≤ t_cap ^ 2 := by
    rw [htcap_sq_eq, le_div_iff₀ hqM_pos]; nlinarith only [(abs_le.mp hqs_close).2, hlogk_big, hε0]
  have htcap_sq_hi : t_cap ^ 2 ≤ 2 * s := by
    rw [htcap_sq_eq, div_le_iff₀ hqM_pos]; nlinarith only [(abs_le.mp hqs_close).1, hlogk_big, hε2]
  have htcap_s10000 : t_cap ≤ s / 10000 := by
    have h1 : t_cap ^ 2 ≤ (s / 10000) ^ 2 := by
      have hs_big : (2 : ℝ) * (10 : ℝ) ^ 8 ≤ s := by nlinarith only [hs_lo_log2, hlogn12]
      nlinarith only [htcap_sq_hi, hs_big, hs_pos]
    nlinarith only [h1, htcap_nn, hs_pos]
  -- Sharp Region II scale parameters (uniform across BOTH Engine 1 and Engine 2!):
  set r₁ : ℕ := max 500 (Nat.ceil (s / (Real.log (k : ℝ)) ^ 2))
  have hr1_ge500 : 500 ≤ r₁ := le_max_left _ _
  have hr1_ge_div : s / (Real.log (k : ℝ)) ^ 2 ≤ (r₁ : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 500 _))
  have hr1_le : (r₁ : ℝ) ≤ 500 + s / (Real.log (k : ℝ)) ^ 2 + 1 := by
    dsimp only [r₁]; rw [Nat.cast_max]
    refine max_le (by linarith [show 0 ≤ s / (Real.log (k : ℝ)) ^ 2 by positivity]) ?_
    have h1 : (Nat.ceil (s / (Real.log (k : ℝ)) ^ 2) : ℝ) ≤ s / (Real.log (k : ℝ)) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1]
  have hqr1_sharp : q_M * (r₁ : ℝ) ≤ min (1 / 1000 : ℝ) (δ / 40) := by
    have h1 : q_M * (r₁ : ℝ) ≤ 501 * q_M + q_M * s / (Real.log (k : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hr1_le hqM_pos.le
      linarith only [this, show q_M * (500 + s / (Real.log (k : ℝ)) ^ 2 + 1) = 501 * q_M + q_M * s / (Real.log (k : ℝ)) ^ 2 by ring]
    have h2 : 501 * q_M ≤ 2000 / Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hqM_le_3log (by norm_num : (0 : ℝ) ≤ 501)
      linarith only [this, show 501 * (3 / Real.log (n : ℝ)) = 1503 / Real.log (n : ℝ) by ring,
        show (0 : ℝ) ≤ 497 / Real.log (n : ℝ) by positivity,
        show 1503 / Real.log (n : ℝ) + 497 / Real.log (n : ℝ) = 2000 / Real.log (n : ℝ) by ring]
    have h3 : q_M * s / (Real.log (k : ℝ)) ^ 2 ≤ 9 / Real.log (n : ℝ) := by
      have hqs_ub : q_M * s ≤ 3 * Real.log (k : ℝ) := by linarith only [(abs_le.mp hqs_close).2, hlogk_big]
      have ha : q_M * s / (Real.log (k : ℝ)) ^ 2 ≤ 3 / Real.log (k : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlogk_pos) hlogk_pos]
        nlinarith only [hqs_ub, hlogk_pos]
      have hb : 3 / Real.log (k : ℝ) ≤ 9 / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ hlogk_pos hlogn_pos]; linarith only [hlogk_ge3]
      exact le_trans ha hb
    have h4 : 2009 / Real.log (n : ℝ) ≤ min (1 / 1000 : ℝ) (δ / 40) := by
      refine le_min ?_ ?_
      · rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      · rw [div_le_div_iff₀ hlogn_pos (by norm_num)]
        have := (div_le_iff₀ hδ0).mp hlogn_δ; linarith only [this]
    linarith only [h1, h2, h3, h4, show 2000 / Real.log (n : ℝ) + 9 / Real.log (n : ℝ) = 2009 / Real.log (n : ℝ) by ring]
  have hq_sharp : 4 * q_M ≤ δ / 40 := by
    have h1 : 4 * q_M ≤ 12 / Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hqM_le_3log (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [this, show 4 * (3 / Real.log (n : ℝ)) = 12 / Real.log (n : ℝ) by ring]
    have h2 : 12 / Real.log (n : ℝ) ≤ δ / 40 := by
      rw [div_le_div_iff₀ hlogn_pos (by norm_num)]
      have := (div_le_iff₀ hδ0).mp hlogn_δ; linarith only [this]
    exact le_trans h1 h2
  have hr1_s : (r₁ : ℝ) ≤ s / 10000 := by
    have h1 : s / (Real.log (k : ℝ)) ^ 2 ≤ s / 20000 :=
      div_le_div_of_nonneg_left hs_pos.le (by norm_num) (by nlinarith only [hlogk_big])
    have h2 : (501 : ℝ) ≤ s / 20000 := by nlinarith only [hs_lo_log2, hlogn12]
    linarith only [hr1_le, h1, h2]
  have hsr1_le : s / (r₁ : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (r₁ : ℝ))]
    have := (div_le_iff₀ (sq_pos_of_pos hlogk_pos)).mp hr1_ge_div
    linarith only [this]
  have hlogk2_le_k005 : Real.exp 1 * (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) ^ (5 / 1000 : ℝ) := by
    have h1 : (Real.log (k : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlogk_pos.le hlogk_le 2
    have h2 : (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (k : ℝ) ^ (3 / 1000 : ℝ) := by
      have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 / 1000 : ℝ) = (n : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_mul hn_pos.le]; norm_num
      rw [← hrw]; exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le hk_lo (by norm_num)
    have h3 : Real.exp 1 ≤ (k : ℝ) ^ (2 / 1000 : ℝ) := by
      have ha : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hb : (3 : ℝ) ≤ (n : ℝ) ^ (2 / 3000 : ℝ) := by
        have h1000 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := hn001
        have hcube : (3 : ℝ) ^ (3 : ℕ) ≤ ((n : ℝ) ^ (2 / 3000 : ℝ)) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3000 : ℝ)) 3, ← Real.rpow_mul hn_pos.le]
          exact le_trans (by norm_num : (3 : ℝ) ^ (3 : ℕ) ≤ (10 : ℝ) ^ 6)
            (le_trans h1000 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 / 1000 : ℝ) ≤ 2 / 3000 * 3)))
        have hnn : 0 ≤ (n : ℝ) ^ (2 / 3000 : ℝ) := (Real.rpow_pos_of_pos hn_pos _).le
        nlinarith [sq_nonneg ((n : ℝ) ^ (2 / 3000 : ℝ) - 3)]
      have hc : (n : ℝ) ^ (2 / 3000 : ℝ) ≤ (k : ℝ) ^ (2 / 1000 : ℝ) := by
        have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (2 / 1000 : ℝ) = (n : ℝ) ^ (2 / 3000 : ℝ) := by
          rw [← Real.rpow_mul hn_pos.le]; norm_num
        rw [← hrw]; exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le hk_lo (by norm_num)
      exact le_trans ha (le_trans hb hc)
    have hmul := mul_le_mul h3 (le_trans h1 (le_trans hlog2_rpow h2)) (sq_nonneg _) (by positivity)
    have hsp : (k : ℝ) ^ (2 / 1000 : ℝ) * (k : ℝ) ^ (3 / 1000 : ℝ) = (k : ℝ) ^ (5 / 1000 : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    linarith only [hmul, hsp]
  have hr1_ratio : Real.exp 1 * s / (r₁ : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (k : ℝ) ^ (-(60 / 100 : ℝ)) := by
    have h1 : Real.exp 1 * s / (r₁ : ℝ) ≤ (k : ℝ) ^ (5 / 1000 : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left hsr1_le (Real.exp_pos 1).le
      linarith only [ha, hlogk2_le_k005, show Real.exp 1 * (s / (r₁ : ℝ)) = Real.exp 1 * s / (r₁ : ℝ) by ring]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hk_pos (-(65 / 100 : ℝ))).le
    have hsp : (k : ℝ) ^ (5 / 1000 : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) = (k : ℝ) ^ (-(645 / 1000 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    exact le_trans h2 (by rw [hsp]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k by omega)) (by norm_num))
  have hr1_hoff : Real.exp 1 * (s + t_cap) / (r₁ : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ)) ≤ (k : ℝ) ^ (-(20 / 1000 : ℝ)) := by
    have h1 : Real.exp 1 * (s + t_cap) / (r₁ : ℝ) ≤ 2 * (k : ℝ) ^ (5 / 1000 : ℝ) := by
      have ha : s + t_cap ≤ 2 * s := by linarith only [htcap_s10000, hs_pos]
      have hb := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ (r₁ : ℝ))) (Real.exp_pos 1).le
      have hc := mul_le_mul_of_nonneg_left hsr1_le (by positivity : 0 ≤ 2 * Real.exp 1)
      linarith only [hb, hc, hlogk2_le_k005,
        show Real.exp 1 * ((s + t_cap) / (r₁ : ℝ)) = Real.exp 1 * (s + t_cap) / (r₁ : ℝ) by ring,
        show Real.exp 1 * (2 * s / (r₁ : ℝ)) = 2 * Real.exp 1 * (s / (r₁ : ℝ)) by ring,
        show 2 * Real.exp 1 * (Real.log (k : ℝ)) ^ 2 = 2 * (Real.exp 1 * (Real.log (k : ℝ)) ^ 2) by ring]
    have h2 : 2 * (k : ℝ) ^ (5 / 1000 : ℝ) ≤ (k : ℝ) ^ (9 / 1000 : ℝ) := by
      have h2k : (2 : ℝ) ≤ (k : ℝ) ^ (4 / 1000 : ℝ) := by
        have h1' : (2 : ℝ) ≤ (n : ℝ) ^ (4 / 3000 : ℝ) :=
          le_trans (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ 6) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        have h2' : (n : ℝ) ^ (4 / 3000 : ℝ) ≤ (k : ℝ) ^ (4 / 1000 : ℝ) := by
          have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (4 / 1000 : ℝ) = (n : ℝ) ^ (4 / 3000 : ℝ) := by
            rw [← Real.rpow_mul hn_pos.le]; norm_num
          rw [← hrw]; exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le hk_lo (by norm_num)
        exact le_trans h1' h2'
      have hsp : (k : ℝ) ^ (4 / 1000 : ℝ) * (k : ℝ) ^ (5 / 1000 : ℝ) = (k : ℝ) ^ (9 / 1000 : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      nlinarith only [h2k, hsp, Real.rpow_pos_of_pos hk_pos (5 / 1000 : ℝ)]
    have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) (Real.rpow_pos_of_pos hk_pos (-(29 / 1000 : ℝ))).le
    have hsp : (k : ℝ) ^ (9 / 1000 : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ)) = (k : ℝ) ^ (-(20 / 1000 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    linarith only [h3, hsp]
  have hr1_c_crush : s * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (5 / 100 : ℝ) * (r₁ : ℝ) * Real.log (k : ℝ) := by
    have h1 : s * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (r₁ : ℝ) * ((Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ))) := by
      have ha := (div_le_iff₀ (by positivity : (0 : ℝ) < (r₁ : ℝ))).mp hsr1_le
      have hb := mul_le_mul_of_nonneg_right ha (Real.rpow_pos_of_pos hk_pos (-(65 / 100 : ℝ))).le
      linarith only [hb, show (Real.log (k : ℝ)) ^ 2 * (r₁ : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ))
          = (r₁ : ℝ) * ((Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ))) by ring]
    have h2 : (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (5 / 100 : ℝ) * Real.log (k : ℝ) := by
      have ha : (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) ^ (5 / 1000 : ℝ) := by
        have h1e : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        nlinarith only [hlogk2_le_k005, h1e, sq_nonneg (Real.log (k : ℝ))]
      have hb := mul_le_mul_of_nonneg_right ha (Real.rpow_pos_of_pos hk_pos (-(65 / 100 : ℝ))).le
      have hsp : (k : ℝ) ^ (5 / 1000 : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) = (k : ℝ) ^ (-(645 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hc : (k : ℝ) ^ (-(645 / 1000 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hk_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hk_pos _)]
        exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k by omega)) (by norm_num)
      linarith only [hb, hsp, hc, hlogk_big]
    exact le_trans h1 (by have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r₁); linarith only [this])
  have hqy_small : 4000 * q_M * s * (k : ℝ) ^ (-(86 / 100 : ℝ)) ≤ δ := by
    have hqs_ub : q_M * s ≤ 3 * Real.log (n : ℝ) := by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn12]
    have h1 : 4000 * q_M * s ≤ 12000 * (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hqs_ub, hlog_rpow1]
    have h2 : (k : ℝ) ^ (-(86 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(28 / 100 : ℝ)) := by
      have ha : (n : ℝ) ^ (28 / 100 : ℝ) ≤ (k : ℝ) ^ (86 / 100 : ℝ) := by
        have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (86 / 100 : ℝ) = (n : ℝ) ^ (86 / 300 : ℝ) := by
          rw [← Real.rpow_mul hn_pos.le]; norm_num
        calc (n : ℝ) ^ (28 / 100 : ℝ) ≤ (n : ℝ) ^ (86 / 300 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          _ = ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (86 / 100 : ℝ) := hrw.symm
          _ ≤ (k : ℝ) ^ (86 / 100 : ℝ) := Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le hk_lo (by norm_num)
      rw [Real.rpow_neg hk_pos.le, Real.rpow_neg hn_pos.le, inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _) ha
    have h3 := mul_le_mul h1 h2 (Real.rpow_pos_of_pos hk_pos _).le (by positivity)
    have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(28 / 100 : ℝ)) = (n : ℝ) ^ (-(279 / 1000 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h4 : 12000 * (n : ℝ) ^ (-(279 / 1000 : ℝ)) ≤ 12000 / Real.log (n : ℝ) := by
      have ha : Real.log (n : ℝ) ≤ (n : ℝ) ^ (279 / 1000 : ℝ) :=
        le_trans hlog_rpow1 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div, mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hlogn_pos ha
    have h5 : 12000 / Real.log (n : ℝ) ≤ δ := by
      rw [div_le_iff₀ hlogn_pos]; have := (div_le_iff₀ hδ0).mp hlogn_δ; linarith only [this]
    linarith only [h3, hsp, h4, h5, show 12000 * (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(28 / 100 : ℝ))
        = 12000 * ((n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(28 / 100 : ℝ))) by ring]
  have hlogn_s : Real.log (n : ℝ) + 4 ≤ (δ / 4) * s := by
    have h1 : (10 : ℝ) ^ 6 ≤ δ * Real.log (n : ℝ) := by linarith [(div_le_iff₀ hδ0).mp hlogn_δ]
    have h2 : Real.log (n : ℝ) + 4 ≤ 2 * Real.log (n : ℝ) := by linarith only [hlogn12]
    have h3 : 2 * Real.log (n : ℝ) ≤ (δ / 20) * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [h1, hlogn_pos]
    have h4 : (δ / 20) * (Real.log (n : ℝ)) ^ 2 ≤ (δ / 4) * s := by nlinarith only [hs_lo_log2, hδ0]
    linarith only [h2, h3, h4]
  have hqtcap_gap : q_M * t_cap / 2 ≤ 1 - ε / 64 := by
    have hq_ub : q_M ≤ (2 - ε / 3) / Real.log (n : ℝ) := by
      have hp2 : p_M ^ 2 ≤ 4 / (Real.log (n : ℝ)) ^ 2 := by
        have h := pow_le_pow_left₀ hpM_pos.le hpM_2 2
        have hrw : (2 / Real.log (n : ℝ)) ^ 2 = 4 / (Real.log (n : ℝ)) ^ 2 := by ring
        linarith only [h, hrw]
      have h4log : 4 / Real.log (n : ℝ) ≤ ε / 6 := by
        rw [div_le_iff₀ hlogn_pos]
        have hε2_le : (10 : ℝ) ^ 12 ≤ ε ^ 2 * Real.log (n : ℝ) := by
          linarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp (le_trans (le_max_right _ _) hlogn_ε)]
        nlinarith only [hε2_le, hε0, hε2]
      have h4log2 : 4 / (Real.log (n : ℝ)) ^ 2 ≤ (ε / 6) / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]
        have := (div_le_iff₀ hlogn_pos).mp h4log; nlinarith only [this, hlogn_pos]
      linarith only [hqM_le_p2, hpM_hi, hp2, h4log2,
        show (2 - ε / 2) / Real.log (n : ℝ) + (ε / 6) / Real.log (n : ℝ) = (2 - ε / 3) / Real.log (n : ℝ) by ring]
    have hsq : (q_M * t_cap / 2) ^ 2 ≤ (1 - ε / 64) ^ 2 := by
      have hrew : (q_M * t_cap / 2) ^ 2 = ((2 + ε / 4) / 4) * (q_M * Real.log (k : ℝ)) := by
        rw [div_pow, mul_pow, htcap_sq_eq]; field_simp [hqM_pos.ne']; ring
      rw [hrew]
      have hqlk : q_M * Real.log (k : ℝ) ≤ 2 - ε / 3 := by
        have h1 := mul_le_mul hq_ub hlogk_le hlogk_pos.le (div_nonneg (by linarith only [hε2]) hlogn_pos.le)
        rwa [div_mul_cancel₀ _ hlogn_pos.ne'] at h1
      have hmul := mul_le_mul_of_nonneg_left hqlk (by linarith only [hε0] : (0 : ℝ) ≤ (2 + ε / 4) / 4)
      nlinarith only [hmul, hε0, hε2]
    nlinarith only [hsq, hqM_pos, htcap_nn, hε0, hε2]
  have hqtcap4 : 2 * q_M * t_cap + q_M * (r₁ : ℝ) ≤ 4 := by
    have hqr1_ε : q_M * (r₁ : ℝ) ≤ ε / 32 := by
      have h1 : q_M * (r₁ : ℝ) ≤ 2009 / Real.log (n : ℝ) := by
        have h1' : q_M * (r₁ : ℝ) ≤ 501 * q_M + q_M * s / (Real.log (k : ℝ)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hr1_le hqM_pos.le
          linarith only [this, show q_M * (500 + s / (Real.log (k : ℝ)) ^ 2 + 1) = 501 * q_M + q_M * s / (Real.log (k : ℝ)) ^ 2 by ring]
        have h2' : 501 * q_M ≤ 2000 / Real.log (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hqM_le_3log (by norm_num : (0 : ℝ) ≤ 501)
          linarith only [this, show 501 * (3 / Real.log (n : ℝ)) = 1503 / Real.log (n : ℝ) by ring,
            show (0 : ℝ) ≤ 497 / Real.log (n : ℝ) by positivity,
            show 1503 / Real.log (n : ℝ) + 497 / Real.log (n : ℝ) = 2000 / Real.log (n : ℝ) by ring]
        have h3' : q_M * s / (Real.log (k : ℝ)) ^ 2 ≤ 9 / Real.log (n : ℝ) := by
          have hqs_ub : q_M * s ≤ 3 * Real.log (k : ℝ) := by linarith only [(abs_le.mp hqs_close).2, hlogk_big]
          have ha : q_M * s / (Real.log (k : ℝ)) ^ 2 ≤ 3 / Real.log (k : ℝ) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hlogk_pos) hlogk_pos]; nlinarith only [hqs_ub, hlogk_pos]
          have hb : 3 / Real.log (k : ℝ) ≤ 9 / Real.log (n : ℝ) := by
            rw [div_le_div_iff₀ hlogk_pos hlogn_pos]; linarith only [hlogk_ge3]
          exact le_trans ha hb
        linarith only [h1', h2', h3', show 2000 / Real.log (n : ℝ) + 9 / Real.log (n : ℝ) = 2009 / Real.log (n : ℝ) by ring]
      have h2 : 2009 / Real.log (n : ℝ) ≤ ε / 32 := by
        rw [div_le_iff₀ hlogn_pos]
        have hε2_le : (10 : ℝ) ^ 12 ≤ ε ^ 2 * Real.log (n : ℝ) := by
          linarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp (le_trans (le_max_right _ _) hlogn_ε)]
        nlinarith only [hε2_le, hε0, hε2]
      exact le_trans h1 h2
    linarith only [hqtcap_gap, hqr1_ε, hε0]
  -- Wait: `regionII_oriented_sum_sharp_core` takes `hqtcap_gap : q_M * t_cap ≤ 2 - 1 / 1000` ONLY so `2 * q_M * t_cap + q_M * r₁ ≤ 4`!
  -- Wait: let's check if `regionII_oriented_sum_sharp_core` uses `q_M * t_cap ≤ 2 - 1 / 1000` anywhere else!
  -- Look at `regionII_oriented_sum_sharp_core` above: it ONLY passed `by linarith only [hqtcap_gap]` to `q_M * t_cap ≤ 2` and `2 * q_M * t_cap + q_M * r₁ ≤ 4`!
  -- So in `regionII_oriented_sum_sharp_core`, let's just replace `hqtcap_gap` by `2 * q_M * t_cap + q_M * r₁ ≤ 4`! (Wait — we'll update that signature right now after finishing this proof or right here!)
  -- First prove shared Region II bound for `A` via `gnm_regionII_le_of_oriented_sum` + monotonicity `A ⊆ tameColorings`:
  have hF_le_N8 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 8 := fun σ hσ => by
    rw [card_monoEdges σ]; push_cast
    have ha : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s + t_cap) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset σ c).card : ℝ) ≤ s + t_cap := by
        linarith only [(abs_le.mp ((Finset.mem_filter.mp (hA_sub hσ)).2.1 c)).2]
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha
    have hk1000 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1000 ≤ k by omega)
    have hs_le : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
    nlinarith only [ha, htcap_s10000, hs_le, hN_ge, hn_pos]
  have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hF_sum : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ N := fun σ hσ τ hτ => by
    exact_mod_cast (show (((monoEdges σ).card + (monoEdges τ).card : ℕ) : ℝ) ≤ (N : ℝ) by
      push_cast; linarith only [hF_le_N8 σ hσ, hF_le_N8 τ hτ, hN_pos])
  have hmA : ∀ σ ∈ A, M ≤ N - (monoEdges σ).card := fun σ hσ => by
    have hnat : (monoEdges σ).card + M ≤ N := by
      exact_mod_cast (show (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (N : ℝ) by
        push_cast; linarith only [hF_le_N8 σ hσ, hM_N8, hN_pos])
    omega
  have hR2_le : gnmSecondMomentRegion (n := n) (m := M) A (isRegionII (1 / 4 : ℝ))
      ≤ ((k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) * (4 * Real.exp ((1 + δ) * s)) := by
    refine gnm_regionII_le_of_oriented_sum A hM_lt.le (by positivity)
      (tameColorings_perm_inv n k t_A L2_A) hF_sum hmA hEpos fun σ hσ => ?_
    have hsub_filt : A.filter (isOptimalOriented (1 / 4 : ℝ) σ)
        ⊆ (tameColorings n k t_cap L2_cap).filter (isOptimalOriented (1 / 4 : ℝ) σ) :=
      Finset.filter_subset_filter _ hA_sub
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_filt fun τ _ _ =>
      div_nonneg (gnmProb_nonneg _ _ _) (gnmProb_nonneg _ _ _)) ?_
    exact regionII_oriented_sum_sharp_core hδ0 hδ1 hn hk94 hkn hM1 hM_lt hlogk_big hs_ge hk_015 hlogk_s
      hqs_sharp (by linarith only [hqtcap_gap, hε0]) hqtcap4 htcap_nn htcap_s10000
      (by linarith only [hpM_sm]) hq_sharp hqr1_sharp hr1_s hr1_ratio hr1_c_crush hr1_hoff hqy_small
      hlogn_s rfl σ (hA_sub hσ)
  have hn20_log : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn_pos]
    have ha := mul_le_mul_of_nonneg_left hlog_rpow1 (Real.rpow_pos_of_pos hn_pos (-(1 / 20 : ℝ))).le
    have hsp : (n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(49 / 1000 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hle1 : (n : ℝ) ^ (-(49 / 1000 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
      exact Real.one_le_rpow hn_ge1 (by norm_num)
    linarith only [ha, hsp, hle1]
  -- Now split at `p_M ≤ n^{-0.145}` (Engine 1) vs `n^{-0.145} < p_M` (Engine 2)!
  refine ⟨hEpos, ?_⟩
  by_cases hp_split : p_M ≤ (n : ℝ) ^ (-(145 / 1000 : ℝ))
  · -- **CASE 1: ENGINE 1 (`p_M ≤ n^{-0.145}`)**
    have hpM_hi1 : p_M ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by
      have h1 : (n : ℝ) ^ (-(145 / 1000 : ℝ)) ≤ (n : ℝ) ^ (-(14 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      linarith only [hp_split, h1, Real.rpow_pos_of_pos hn_pos (-(14 / 100 : ℝ))]
    have hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := by
      have hq_le2p : q_M ≤ 2 * p_M := by nlinarith only [hqM_le_p2, hpM_sm, hpM_pos]
      have h1 : (6 / 10 : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ (-(145 / 1000 : ℝ)) * ((n : ℝ) / (k : ℝ)) :=
        le_trans (by linarith only [(abs_le.mp hqs_close).1, hlogk_ge3, hlogn12])
          (mul_le_mul_of_nonneg_right (le_trans hq_le2p (by linarith only [hp_split])) hs_pos.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
      have hsp : (n : ℝ) ^ (-(145 / 1000 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (855 / 1000 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have hrew : 2 * (n : ℝ) ^ (-(145 / 1000 : ℝ)) * ((n : ℝ) / (k : ℝ)) * (k : ℝ) = 2 * (n : ℝ) ^ (855 / 1000 : ℝ) := by
        rw [← hsp]; field_simp [hk_pos.ne']
      rw [hrew] at h2
      have h3 : (n : ℝ) ^ (855 / 1000 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      nlinarith only [h2, h3, hlogn12, hk_pos]
    have hs_ge12 : (n : ℝ) ^ (12 / 100 : ℝ) ≤ s := by
      dsimp only [s]; rw [le_div_iff₀ hk_pos]
      have hsp : (n : ℝ) ^ (12 / 100 : ℝ) * (n : ℝ) ^ (88 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hk_hi, hsp, Real.rpow_pos_of_pos hn_pos (12 / 100 : ℝ)]
    have hqtcap_le1 : q_M * t_cap / 2 ≤ 1 / 100 := by
      have hq_le2p : q_M ≤ 2 * (n : ℝ) ^ (-(145 / 1000 : ℝ)) := by
        have : q_M ≤ 2 * p_M := by nlinarith only [hqM_le_p2, hpM_sm, hpM_pos]
        linarith only [this, hp_split]
      have hsq : (q_M * t_cap / 2) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        have hrew : (q_M * t_cap / 2) ^ 2 = ((2 + ε / 4) / 4) * (q_M * Real.log (k : ℝ)) := by
          rw [div_pow, mul_pow, htcap_sq_eq]; field_simp [hqM_pos.ne']; ring
        rw [hrew]
        have hqlk : q_M * Real.log (k : ℝ) ≤ 2 * (n : ℝ) ^ (-(144 / 1000 : ℝ)) := by
          have ha := mul_le_mul hq_le2p (le_trans hlogk_le hlog_rpow1) hlogk_pos.le (by positivity)
          have hsp : (n : ℝ) ^ (-(145 / 1000 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(144 / 1000 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          linarith only [ha, hsp, show 2 * (n : ℝ) ^ (-(145 / 1000 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ)
              = 2 * ((n : ℝ) ^ (-(145 / 1000 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ)) by ring]
        have hn144 : (n : ℝ) ^ (-(144 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by positivity)
            (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [hqlk, hn144, hε0, hε2]
      nlinarith only [hsq, hqM_pos, htcap_nn]
    have htcap_ge1 : 1 ≤ t_cap := by
      have h1 : (1 : ℝ) ≤ t_cap ^ 2 := by linarith only [htcap_sq_lo, hs_ge]
      nlinarith only [h1, htcap_nn]
    have htcap_s3 : t_cap ≤ s / (Real.log (n : ℝ)) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hlogn_pos 3)]
      have hsq : (t_cap * (Real.log (n : ℝ)) ^ 3) ^ 2 ≤ s ^ 2 := by
        rw [mul_pow, show ((Real.log (n : ℝ)) ^ 3) ^ 2 = ((Real.log (n : ℝ)) ^ 2) ^ 3 by ring]
        have hlog6 : ((Real.log (n : ℝ)) ^ 2) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
          have h := pow_le_pow_left₀ (sq_nonneg _) hlog2_rpow 3
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul hn_pos.le] at h
          norm_num at h; exact h
        have h1 : 2 * (n : ℝ) ^ (3 / 1000 : ℝ) ≤ (n : ℝ) ^ (12 / 100 : ℝ) := by
          have hsp : (n : ℝ) ^ (12 / 100 : ℝ) = (n : ℝ) ^ (117 / 1000 : ℝ) * (n : ℝ) ^ (3 / 1000 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ (117 / 1000 : ℝ) :=
            le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          nlinarith only [hsp, hge2, Real.rpow_pos_of_pos hn_pos (3 / 1000 : ℝ)]
        have h2 := mul_le_mul htcap_sq_hi hlog6 (by positivity) (by positivity)
        have h3 : 2 * s * (n : ℝ) ^ (3 / 1000 : ℝ) ≤ s * (n : ℝ) ^ (12 / 100 : ℝ) := by nlinarith only [h1, hs_pos]
        nlinarith only [h2, h3, hs_ge12, hs_pos]
      nlinarith only [hsq, htcap_nn, hlogn_pos, hs_pos]
    set s_max : ℕ := Nat.floor (s + t_cap)
    set ρ_D : ℕ := engine1Cutoff n s_max
    have hs_max_lo : s ≤ (s_max : ℝ) := by
      have hfl : s + t_cap - 1 ≤ (s_max : ℝ) := by linarith [Nat.lt_floor_add_one (s + t_cap)]
      linarith only [hfl, htcap_ge1]
    have hs_max_add : (s_max : ℝ) ≤ s + t_cap := Nat.floor_le (by positivity)
    have hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * s := le_trans hs_max_add (by linarith only [htcap_s10000, hs_pos])
    have hs_max_1 : 1 ≤ s_max := by exact_mod_cast le_trans (by linarith only [hs_ge] : (1 : ℝ) ≤ s) hs_max_lo
    have hR1 : gnmSecondMomentRegion (n := n) (m := M) A (isRegionI ρ_D) ≤ 1 + 1 / Real.log (n : ℝ) :=
      generic_engine1_regionI_single A hA_sub (tameColorings_profile_inv n k t_A L2_A) hEpos
        hn hk94 hkn hM1 hM_lt hlogn12 hn001 hlog2_rpow hk_lo hk_hi hpM_lo hpM_hi1 hqs_close
        htcap_nn htcap_ge1 htcap_sq_hi htcap_s3
    have hR3 : gnmSecondMomentRegion (n := n) (m := M) A (isRegionIII ρ_D (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      refine gnm_secondMomentRegion_le_of_profile_avg A (isRegionIII ρ_D (1 / 4 : ℝ)) hM_lt.le
        (tameColorings_profile_inv n k t_A L2_A) hF_sum hmA hEpos fun σ hσ τ₀ hτ₀ => ?_
      obtain ⟨_, hσ_tame, _⟩ := Finset.mem_filter.mp (hA_sub hσ)
      obtain ⟨_, hτ_tame, _⟩ := Finset.mem_filter.mp (hA_sub hτ₀)
      exact regionIII_profile_avg_single_engine1 hn hk94 hkn hM1 hM_lt hs_max_1 hlogn12 hn001 hlog2_rpow
        hk_lo hk_hi hpM_lo hpM_hi1 hqs_close hqtcap_le1 htcap_nn htcap_ge1 htcap_sq_hi htcap_s3
        hs_max_lo hs_max_add σ τ₀ hσ_tame hτ_tame
        (fun i => Nat.le_floor (by linarith only [(abs_le.mp (hσ_tame i)).2]))
        (fun j => Nat.le_floor (by linarith only [(abs_le.mp (hτ_tame j)).2]))
    have hsep : ((k * (ρ_D - 1) : ℕ) : ℝ) < (1 - (1 / 4 : ℝ)) * (n : ℝ) := by
      have hρ_le : (ρ_D : ℝ) ≤ 301 * (s_max : ℝ) ^ 2 / (n : ℝ) + 5 * Real.log (n : ℝ) := by
        dsimp only [ρ_D, engine1Cutoff]
        have ha : (Nat.ceil (300 * (s_max : ℝ) ^ 2 / (n : ℝ)) : ℝ) ≤ 300 * (s_max : ℝ) ^ 2 / (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have hb : (Nat.ceil (4 * Real.log (n : ℝ)) : ℝ) ≤ 4 * Real.log (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        rw [Nat.cast_max]; refine max_le ?_ ?_ <;> linarith only [ha, hb, hlogn12,
          show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity,
          show 300 * (s_max : ℝ) ^ 2 / (n : ℝ) = 300 * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring,
          show 301 * (s_max : ℝ) ^ 2 / (n : ℝ) = 301 * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring]
      have hR_le : ((k * (ρ_D - 1) : ℕ) : ℝ) ≤ (k : ℝ) * (ρ_D : ℝ) := by exact_mod_cast Nat.mul_le_mul_left k (Nat.sub_le ρ_D 1)
      have hterm1 : (k : ℝ) * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
        have hsq : (s_max : ℝ) ^ 2 ≤ (121 / 100 : ℝ) * s ^ 2 := by have := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_max_hi 2; linarith only [this]
        have ha : (k : ℝ) * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 365 * s := by
          have hm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 301)) hn_pos.le) hk_pos.le
          have hrew : (k : ℝ) * (301 * ((121 / 100 : ℝ) * s ^ 2) / (n : ℝ)) = (301 * 121 / 100 : ℝ) * s := by dsimp only [s]; field_simp [hk_pos.ne', hn_pos.ne']
          linarith only [hm, hrew, hs_pos]
        have hs_n : s ≤ (n : ℝ) / 10000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast (show 10000 ≤ k by omega))
        linarith only [ha, hs_n, hn_pos]
      have hterm2 : (k : ℝ) * (5 * Real.log (n : ℝ)) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
        have hm := mul_le_mul hk_hi hlog_rpow1 hlogn_pos.le (by positivity)
        have hsp : (n : ℝ) ^ (88 / 100 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (881 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have hsp2 : (n : ℝ) = (n : ℝ) ^ (119 / 1000 : ℝ) * (n : ℝ) ^ (881 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have h119 : (20 : ℝ) ≤ (n : ℝ) ^ (119 / 1000 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [hm, hsp, hsp2, h119, Real.rpow_pos_of_pos hn_pos (881 / 1000 : ℝ)]
      have hmul := mul_le_mul_of_nonneg_left hρ_le hk_pos.le; rw [mul_add] at hmul
      linarith only [hR_le, hmul, hterm1, hterm2, hn_pos]
    have hdecomp := gnm_second_moment_three_region_decomp (n := n) (m := M) (r₀ := ρ_D) (θ_near := 1 / 4) A hsep hF_sum hmA hEpos
    linarith only [hdecomp, hR1, hR2_le, hR3, hn20_log,
      show 1 + 1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 1 + 2 / Real.log (n : ℝ) by ring]
  · -- **CASE 2: ENGINE 2 (`n^{-0.145} < p_M ≤ (2 - ε / 2) / log n`)**
    push Not at hp_split
    have hpM_rpow : (n : ℝ) ^ (-(155 / 1000 : ℝ)) ≤ p_M :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) hp_split.le
    have hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ) := by
      have h1 : q_M * s ≤ 3 * Real.log (n : ℝ) := by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn12]
      have h2 := le_trans (mul_le_mul_of_nonneg_right (le_trans hp_split.le hqM_ge_p) hs_pos.le) h1
      have h3 := mul_le_mul_of_nonneg_right h2 hk_pos.le
      have hsp : (n : ℝ) ^ (-(145 / 1000 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (855 / 1000 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have hrew : (n : ℝ) ^ (-(145 / 1000 : ℝ)) * ((n : ℝ) / (k : ℝ)) * (k : ℝ) = (n : ℝ) ^ (855 / 1000 : ℝ) := by
        rw [← hsp]; field_simp [hk_pos.ne']
      rw [hrew] at h3
      have hsp2 : (n : ℝ) ^ (855 / 1000 : ℝ) = (n : ℝ) ^ (15 / 1000 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h15 : 3 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (15 / 1000 : ℝ) := by
        have hsp3 : (n : ℝ) ^ (15 / 1000 : ℝ) = (n : ℝ) ^ (14 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hge3 : (3 : ℝ) ≤ (n : ℝ) ^ (14 / 1000 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [hsp3, hge3, hlog_rpow1, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
      have hmul := mul_le_mul_of_nonneg_right h15 hk_pos.le
      nlinarith only [h3, hsp2, hmul, Real.rpow_pos_of_pos hn_pos (15 / 1000 : ℝ)]
    have hlogk_ge84 : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at h
    have hs_lo_e2 : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s := by
      have hqs_ge : (16 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1, hlogk_ge84, hlogn12]
      have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hqM_le_3log hs_pos.le)
      have h2 := mul_le_mul_of_nonneg_left h1 hlogn_pos.le
      have hrew : Real.log (n : ℝ) * (3 / Real.log (n : ℝ) * s) = 3 * s := by field_simp [hlogn_pos.ne']
      nlinarith only [h2, hrew]
    have hs_ub2 : s ≤ 3 * Real.log (n : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ) := by
      have h1 : s ≤ 3 * Real.log (n : ℝ) / q_M := (le_div_iff₀ hqM_pos).mpr (by linarith only [(abs_le.mp hqs_close).2, hlogk_le, hlogn12])
      have hq_inv : 1 / q_M ≤ (n : ℝ) ^ (145 / 1000 : ℝ) := by
        rw [one_div_le hqM_pos (Real.rpow_pos_of_pos hn_pos _), one_div, ← Real.rpow_neg hn_pos.le]
        exact le_trans hp_split.le hqM_ge_p
      have hmul := mul_le_mul_of_nonneg_left hq_inv (show 0 ≤ 3 * Real.log (n : ℝ) by positivity)
      linarith only [h1, hmul, show 3 * Real.log (n : ℝ) / q_M = 3 * Real.log (n : ℝ) * (1 / q_M) by ring]
    have hs_tcap_rpow : s + t_cap + 1 ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
      have h1 : s + t_cap + 1 ≤ 2 * s := by linarith only [htcap_s10000, hs_ge]
      have h2 : 2 * s ≤ 6 * Real.log (n : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ) := by linarith only [hs_ub2]
      have h3 : 6 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (15 / 1000 : ℝ) := by
        have hsp : (n : ℝ) ^ (15 / 1000 : ℝ) = (n : ℝ) ^ (14 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have hge6 : (6 : ℝ) ≤ (n : ℝ) ^ (14 / 1000 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [hsp, hge6, hlog_rpow1, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
      have hsp2 : (n : ℝ) ^ (15 / 1000 : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hn_pos (145 / 1000 : ℝ)).le
      linarith only [h1, h2, hmul, hsp2]
    -- Deduce `q_M * s / 2 - log k ≤ 2 / log n` in 5 lines from `hEZ_ge1` + `Z_all_gnm_le_jensen`!
    have hqs_hi_sharp : q_M * s / 2 - Real.log (k : ℝ) ≤ 2 / Real.log (n : ℝ) := by
      have hZ_ge1 : 1 ≤ Z_all_gnm n M k := by
        have h2 : gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) / (k.factorial : ℝ) ≤ Z_all_gnm n M k := by
          rw [Z_all_gnm_eq_div_factorial]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          unfold gnmExp
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => ?_) (Nat.cast_nonneg _)
          rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
        exact le_trans hEZ_ge1 h2
      have hZ_le := Z_all_gnm_le_jensen (n := n) (m := M) (k := k) hk1 (Nat.choose_pos (by omega)) hM_lt
      dsimp only at hZ_le
      have hlog := Real.log_le_log zero_lt_one (le_trans hZ_ge1 hZ_le)
      rw [Real.log_one, Real.log_exp] at hlog
      have h0 : 0 ≤ Real.log (k : ℝ) - q_M * (s - 1) / 2 := nonneg_of_mul_nonneg_right hlog hn_pos
      linarith only [h0, hqM_le_3log,
        show (1 / 2 : ℝ) * (3 / Real.log (n : ℝ)) = 3 / (2 * Real.log (n : ℝ)) by ring,
        show 2 / Real.log (n : ℝ) - 3 / (2 * Real.log (n : ℝ)) = 1 / (2 * Real.log (n : ℝ)) by ring,
        show (0 : ℝ) ≤ 1 / (2 * Real.log (n : ℝ)) by positivity]
    -- Region I via `engine2_regionI_single` directly on `A = tameColorings n k t_A L2_A`!
    set s_max1 : ℕ := Nat.ceil (s + t_A)
    have hs1_ub : s + t_A ≤ (s_max1 : ℝ) := Nat.le_ceil _
    have hs1_rpow : (s_max1 : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
      have hfl : (s_max1 : ℝ) ≤ s + t_A + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      linarith only [hfl, htA_le, hs_tcap_rpow]
    have hs1_le2s : (s_max1 : ℝ) ≤ 2 * s := by
      have hfl : (s_max1 : ℝ) ≤ s + t_A + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      linarith only [hfl, htA_le, htcap_s10000, hs_ge]
    have hps2_gen : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * s → p_M * x ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 4000 := by
      intro x hx0 hx2
      have hps_le : p_M * s ≤ 3 * Real.log (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hqM_ge_p hs_pos.le
        linarith only [h1, (abs_le.mp hqs_close).2, hlogk_le, hlogn12]
      have h1 : p_M * x ^ 2 ≤ 4 * (p_M * s) * s := by
        have hsq := pow_le_pow_left₀ hx0 hx2 2
        have hmul := mul_le_mul_of_nonneg_left hsq hpM_pos.le
        linarith only [hmul, show p_M * (2 * s) ^ 2 = 4 * (p_M * s) * s by ring]
      have h2 : 4 * (p_M * s) * s ≤ 36 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (145 / 1000 : ℝ) := by
        have ha := mul_le_mul_of_nonneg_right hps_le hs_pos.le
        have hb := mul_le_mul_of_nonneg_left hs_ub2 (show 0 ≤ 12 * Real.log (n : ℝ) by positivity)
        linarith only [ha, hb, show 12 * Real.log (n : ℝ) * (3 * Real.log (n : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ))
            = 36 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (145 / 1000 : ℝ) by ring]
      have h3 : 36 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (15 / 1000 : ℝ) / 4000 := by
        have hsp : (n : ℝ) ^ (15 / 1000 : ℝ) = (n : ℝ) ^ (14 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have h14_ge : (144000 : ℝ) ≤ (n : ℝ) ^ (14 / 1000 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [hsp, h14_ge, hlog2_rpow, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
      have hsp2 : (n : ℝ) ^ (15 / 1000 : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hn_pos (145 / 1000 : ℝ)).le
      linarith only [h1, h2, hmul, hsp2]
    have hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ) :=
      le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
    have hR1 : gnmSecondMomentRegion (n := n) (m := M) A (isRegionI 3) ≤ 1 + (n : ℝ) ^ (-(1 / 20 : ℝ)) :=
      engine2_regionI_single hn hk1 (Nat.ceil_pos.mpr (by positivity)) hM_lt hEpos hs1_ub hs1_rpow
        (by linarith only [hlogn12]) hpM_2 (le_trans (hps2_gen _ (Nat.cast_nonneg _) hs1_le2s) (by nlinarith only [Real.rpow_pos_of_pos hn_pos (16 / 100 : ℝ)]))
        hn04 hlog_rpow4
    -- Region III via `regionIII_profile_avg_single`:
    set s_max3 : ℕ := Nat.floor (s + t_cap)
    have hs3_le : (s_max3 : ℝ) ≤ (11 / 10 : ℝ) * s := le_trans (Nat.floor_le (by positivity)) (by linarith only [htcap_s10000, hs_pos])
    have hs3_rpow : (s_max3 : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := le_trans (Nat.floor_le (by positivity)) (by linarith only [hs_tcap_rpow])
    have hs3_1 : 1 ≤ s_max3 := Nat.le_floor (by push_cast; linarith only [hs_ge, htcap_nn])
    have hR3 : gnmSecondMomentRegion (n := n) (m := M) A (isRegionIII 3 (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      refine gnm_secondMomentRegion_le_of_profile_avg A (isRegionIII 3 (1 / 4 : ℝ)) hM_lt.le
        (tameColorings_profile_inv n k t_A L2_A) hF_sum hmA hEpos fun σ hσ τ₀ hτ₀ => ?_
      obtain ⟨_, hσ_tame, hσ_l2⟩ := Finset.mem_filter.mp (hA_sub hσ)
      obtain ⟨_, hτ_tame, _⟩ := Finset.mem_filter.mp (hA_sub hτ₀)
      exact regionIII_profile_avg_single hε0 hε2 hn (by omega) hkn hM1 hM_lt hs3_1 htcap_nn hk_rpow hs3_rpow
        hlogn_ε hn001 hlog_rpow4 hpM_hi (hps2_gen _ (Nat.cast_nonneg _) (by linarith only [hs3_le, hs_pos]))
        (by linarith only [(abs_le.mp hqs_close).1]) (by linarith only [(abs_le.mp hqs_close).2])
        hqs_hi_sharp hqtcap_gap htcap_sq_lo htcap_sq_hi (by linarith only [htcap_s10000, hs_pos]) hs3_le hs_lo_e2
        σ τ₀ hσ_tame hτ_tame hσ_l2
        (fun i => Nat.le_floor (by linarith only [(abs_le.mp (hσ_tame i)).2]))
        (fun j => Nat.le_floor (by linarith only [(abs_le.mp (hτ_tame j)).2]))
    have hsep : ((k * (3 - 1) : ℕ) : ℝ) < (1 - (1 / 4 : ℝ)) * (n : ℝ) := by
      have h10k : 10 * (k : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hk_pos).mp (by linarith only [hs_ge])
      push_cast; linarith only [h10k, hk_pos]
    have hdecomp := gnm_second_moment_three_region_decomp (n := n) (m := M) (r₀ := 3) (θ_near := 1 / 4) A hsep hF_sum hmA hEpos
    linarith only [hdecomp, hR1, hR2_le, hR3, hn20_log,
      show 1 + 1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 1 + 2 / Real.log (n : ℝ) by ring]

/-- **UNIFIED GENERIC SUBSET SECOND-MOMENT CLOSURE (FULL RANGE, COARSE `3001 * s` REGION II):**
Same hypotheses as `generic_subset_second_moment_unified_sharp`, except with ONLY the fixed
`|q_M * (n / k) - 2 * log k| ≤ 1 / 100` (no `δ`), yielding
`E[Y_A²] / E[Y_A]² ≤ 1 + 2 / log n + (k! / E[Y_A]) * 4 * exp (3001 * (n / k))`!
Obtained as a 3-line corollary of `generic_subset_second_moment_unified_sharp` at `δ = 1`
(wait: for `|q_M * s - 2 * log k| ≤ 1 / 100 ≤ 1 / 40`? Almost! `1 / 100 < 1 / 40`, so `δ = 1`
LITERALLY satisfies `min (1 / 100) (1 / 40) = 1 / 100`, giving the EVEN SHARPER `4 * exp (2 * s)`!!). -/
theorem generic_subset_second_moment_unified_coarse {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {n M k : ℕ} {t_A L2_A : ℝ}
    (hn : 10000 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ))
    (hqs_close : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (htA_nn : 0 ≤ t_A)
    (htA_le : t_A ≤ Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))))
    (hA_sub : tameColorings n k t_A L2_A ⊆ tameColorings n k
      (Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))))
      (2 * (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))))
    (hEZ_ge1 : 1 ≤ gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_A L2_A) G : ℝ)) / (k.factorial : ℝ)) :
    let A := tameColorings n k t_A L2_A
    0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) ∧
    gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
      / (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
      ≤ 1 + 2 / Real.log (n : ℝ)
        + ((k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)))
          * (4 * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) := by
  have hlogn' : max ((10 : ℝ) ^ 12) (max ((10 : ℝ) ^ 12 / ε ^ 2) ((10 : ℝ) ^ 6 / 1)) ≤ Real.log (n : ℝ) := by
    have h1 := le_trans (le_max_left _ _) hlogn
    have h2 := le_trans (le_max_right _ _) hlogn
    exact max_le h1 (max_le h2 (by linarith only [h1]))
  have hqs' : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)|
      ≤ min (1 / 100 : ℝ) (1 / 40) := le_min hqs_close (by linarith only [hqs_close])
  have h := generic_subset_second_moment_unified_sharp hε0 hε2 zero_lt_one le_rfl
    hn hk1 hkn hM1 hM_lt hlogn' hn001 hlog2_rpow hpM_lo hpM_hi hqs' htA_nn htA_le hA_sub hEZ_ge1
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using h

end ChiGnpE2E
